MODULE OPV16;
(* Deep16 code generation for voc.

   Selected by model D (`voc -OD`): OPM then sizes everything in 16-bit cells
   and ADDRESS is a 16-bit word offset (OOD16VOC.md 5). This traversal replaces
   the C printer (OPV + OPC) for that model; the front end - OPS, OPP, OPT,
   OPB - is untouched.

   Covered today:
     module body, INTEGER variables, assignment;
     + - * and unary -; comparisons and NOT;
     IF / ELSIF / ELSE, WHILE, REPEAT, LOOP / EXIT;
     procedures and functions with INTEGER value parameters, recursion;
     RETURN with and without a value;
     integer and BOOLEAN constants.
   Everything else reports "OPV16: unsupported" and fails the compile, so a
   construct cannot half-emit.

   Code shape: an accumulator in R0 with the evaluation stack on the hardware
   stack (R13). A binary operation evaluates the left operand into R0, pushes
   it, evaluates the right operand into R0, pops the left into R1 and applies
   the two-operand ALU form.

   Frame layout (FP = R12, SP = R13, both full-descending):

       FP + 2 + (n-k)   parameter k of n      (pushed by the caller, left first)
       FP + 1           saved LR
       FP               saved FP
       FP - 1 .. -m     locals
       ...              caller's frame
       SP ->            next free cell

   The caller pushes the actual parameters in order, so the last one is on top;
   the callee saves LR and FP above them, which is why parameter k sits at
   FP + 2 + (n-k). LR is saved in the frame because a procedure may call
   again (recursion) before it returns.

   ISA rules that shape every emission here (doc/Deep16-Arch.md):
     - LDI writes R0 only, and one LDI cannot reach 0x4000-0xBFFF, so LoadConst
       composes the unreachable quarter from the low 14 bits plus OR;
     - ADD/SUB/MUL are two-operand, so a third address needs a MOV;
     - every branch and register jump is delayed, so Branch/Jump always write a
       slot (NOP until slots are scheduled);
     - ADD/SUB/CMP take a literal immediate, but OR/XOR/TBC/TBS take a *bit
       index*; NOT uses "XOR R0, 0" for that reason;
     - LD/ST take a 5-bit signed offset, so they are used with offset 0 and a
       register that already holds the address;
     - imm4 caps an address adjustment at 15, so frames and parameter counts
       are limited to 15 and refused beyond.
*)

  IMPORT SYSTEM, OPT, OPM, OPS;

  CONST
    R0 = 0; R1 = 1; R2 = 2; R3 = 3; R4 = 4; R5 = 5;
    ZERO = 6;   (* always 0, so a popped cell can be cleared cheaply *)
    HEAP = 11;
    FP = 12; SP = 13; LR = 14;
    (* object^.linkadr, which the C backend uses for its own purposes *)
    DSabs = 1; FPplus = 2; FPminus = 3;

  CONST
    MaxDesc = 16;
    MaxBitWords = 16;        (* 256 cells of pointer map per type *)
    MaxStrings = 64;         (* string literals kept in module data *)

  VAR
    dataEnd: LONGINT;    (* cells reserved for module-level variables *)
    varEnd: LONGINT;     (* cells used by variables, before descriptors *)
    descType: ARRAY MaxDesc OF OPT.Struct;
    descBase: ARRAY MaxDesc OF OPT.Struct;  (* base record descriptor, NIL if none *)
    descAdr: ARRAY MaxDesc OF LONGINT;
    descSize: ARRAY MaxDesc OF LONGINT;
    descWords: ARRAY MaxDesc OF INTEGER;
    descBits: ARRAY MaxDesc, MaxBitWords OF INTEGER;
    nDesc: INTEGER;
    strNode: ARRAY MaxStrings OF OPT.Node;
    strLen: ARRAY MaxStrings OF INTEGER;
    nStr: INTEGER;
    nofLabels: INTEGER;  (* label counter *)
    exitLabel: INTEGER;  (* target of EXIT, 0 when no loop is open *)
    curParams, curLocals: INTEGER;
    inProc: BOOLEAN;
    moduleEnd: INTEGER;

(* ---- output ------------------------------------------------------------ *)

  PROCEDURE WriteName(s: ARRAY OF CHAR);
    VAR i: INTEGER; ch: CHAR;
  BEGIN
    i := 0;
    WHILE (i < LEN(s)) & (s[i] # 0X) DO ch := s[i]; OPM.Write(ch); INC(i) END
  END WriteName;

  PROCEDURE Line0(s: ARRAY OF CHAR);
  BEGIN OPM.WriteString(s); OPM.WriteLn
  END Line0;

  PROCEDURE Reg(r: INTEGER);
  BEGIN OPM.Write("R"); OPM.WriteInt(r)
  END Reg;

  PROCEDURE Line1(op: ARRAY OF CHAR; r: INTEGER);
  BEGIN OPM.WriteString(op); OPM.Write(" "); Reg(r); OPM.WriteLn
  END Line1;

  PROCEDURE Line2(op: ARRAY OF CHAR; a, b: INTEGER);
  BEGIN OPM.WriteString(op); OPM.Write(" "); Reg(a); OPM.WriteString(", "); Reg(b); OPM.WriteLn
  END Line2;

  PROCEDURE Line2Imm(op: ARRAY OF CHAR; a: INTEGER; v: LONGINT);
  BEGIN OPM.WriteString(op); OPM.Write(" "); Reg(a); OPM.WriteString(", "); OPM.WriteInt(v); OPM.WriteLn
  END Line2Imm;

  PROCEDURE Line3(op: ARRAY OF CHAR; a, b: INTEGER; off: LONGINT);
  BEGIN
    OPM.WriteString(op); OPM.Write(" "); Reg(a); OPM.WriteString(", "); Reg(b);
    OPM.WriteString(", "); OPM.WriteInt(off); OPM.WriteLn
  END Line3;

  PROCEDURE LineImm(op: ARRAY OF CHAR; v: LONGINT);
  BEGIN OPM.WriteString(op); OPM.Write(" "); OPM.WriteInt(v); OPM.WriteLn
  END LineImm;

  (* A procedure is addressed as <defining module>__<name>: the exporting
     module's name is the scope of the object, which for an imported procedure
     is the module it was imported from. *)
  PROCEDURE WriteProcName(obj: OPT.Object);
  BEGIN
    (* the rule voc's C backend uses (OPC.Ident): <module>_<name>, where an
       imported object takes its module from GlbMod[-mnolev] and a local one
       from the module being compiled *)
    IF obj^.mnolev < 0 THEN WriteName(OPT.GlbMod[-obj^.mnolev].name)
    ELSE WriteName(OPT.SelfName)
    END;
    OPM.Write("_");
    WriteName(obj^.name)
  END WriteProcName;

  PROCEDURE LineProc(op: ARRAY OF CHAR; obj: OPT.Object);
  BEGIN OPM.WriteString(op); OPM.Write(" "); WriteProcName(obj); OPM.WriteLn
  END LineProc;

  PROCEDURE Unsupported(what: ARRAY OF CHAR; n: OPT.Node);
  BEGIN
    OPM.errpos := n^.pos;
    OPM.LogWStr("OPV16: unsupported ");
    OPM.LogWStr(what);
    OPM.LogWLn;
    OPM.noerr := FALSE
  END Unsupported;

(* ---- labels and branches ----------------------------------------------- *)

  PROCEDURE NewLabel(): INTEGER;
  BEGIN INC(nofLabels); RETURN nofLabels
  END NewLabel;

  (* Labels are module-qualified: two modules are linked by concatenating their
     assembly, so an unqualified L<n> would collide. *)
  PROCEDURE Label(l: INTEGER);
  BEGIN
    WriteName(OPT.SelfName); OPM.Write("L"); OPM.WriteInt(l); OPM.WriteString(":"); OPM.WriteLn
  END Label;

  (* A delayed branch: the slot executes before the transfer. The traversal
     does not schedule work into slots yet, so the slot is a NOP. *)
  PROCEDURE Branch(cond: ARRAY OF CHAR; l: INTEGER);
  BEGIN
    OPM.WriteString(cond); OPM.Write(" ");
    WriteName(OPT.SelfName); OPM.Write("L"); OPM.WriteInt(l); OPM.WriteLn;
    Line0("NOP")
  END Branch;

  (* Two kinds of unconditional jump, and the difference matters:

     LongJump reaches 16 bits through R4, but LDI writes R0 to build the
     target - so it may only be used where nothing is live in R0. Statement
     transfers (IF, loops, EXIT) qualify.

     ShortJump preserves R0 with CMP R0,R0 + JZ, which reaches 9 bits. Every
     expression helper uses it, because a boolean result or a sum is sitting in
     R0 when the jump is emitted. *)
  PROCEDURE LongJump(l: INTEGER);
  BEGIN
    OPM.WriteString("LDI ");
    WriteName(OPT.SelfName); OPM.Write("L"); OPM.WriteInt(l); OPM.WriteLn;
    Line2("MOV", R4, R0);
    Line1("JMP", R4);
    Line0("NOP")
  END LongJump;

  PROCEDURE ShortJump(l: INTEGER);
  BEGIN
    Line2("CMP", R0, R0);
    Branch("JZ", l)
  END ShortJump;

  (* R0 := 1 when `cond` holds, else 0. The flags must come from the CMP that
     immediately precedes this call - LDI and MOV both set flags, so nothing
     may sit between them and the branch. *)
  PROCEDURE BoolOf(cond: ARRAY OF CHAR);
    VAR t, d: INTEGER;
  BEGIN
    t := NewLabel(); d := NewLabel();
    Branch(cond, t);
    LineImm("LDI", 0);
    ShortJump(d);
    Label(t);
    LineImm("LDI", 1);
    Label(d)
  END BoolOf;

  (* R0 := (a < b) as 0/1, signed. Destroys the register that held a.
     Same signs: the difference cannot overflow, so N is the answer.
     Different signs: the negative operand is the smaller one. *)
  PROCEDURE Less(a, b: INTEGER);
    VAR diff, t, f, e: INTEGER;
  BEGIN
    diff := NewLabel(); t := NewLabel(); f := NewLabel(); e := NewLabel();
    Line2("MOV", R5, a);
    Line2("XOR", R5, b);
    Branch("JN", diff);
    Line2("SUB", a, b);
    Branch("JN", t);
    ShortJump(f);
    Label(diff);
    Line2Imm("CMP", a, 0);
    Branch("JN", t);
    Label(f);
    LineImm("LDI", 0);
    ShortJump(e);
    Label(t);
    LineImm("LDI", 1);
    Label(e)
  END Less;

(* ---- constants and addresses ------------------------------------------- *)

  (* 16-bit image of v, as a non-negative value 0..0FFFFH. Done with MOD and
     DIV rather than masks: Oberon's & and OR are Boolean operators, and this
     keeps the result positive for negative literals. *)
  PROCEDURE Norm(v: LONGINT): LONGINT;
    VAR x: LONGINT;
  BEGIN
    x := v;
    WHILE x < 0 DO x := x + 10000H END;
    RETURN x MOD 10000H
  END Norm;

  (* Load any 16-bit value into r. Clobbers R0 unless r = 0, because LDI has no
     destination field. ISA revision B zero-extends LDI's 15-bit field, so one
     LDI reaches 0x0000..0x7FFF; every higher pattern is the two-word recipe
     LDI (x DIV 2) followed by MOV R0, R0 << 1 (+ 1 when odd). *)
  PROCEDURE LoadConst(r: INTEGER; v: LONGINT);
    VAR x: LONGINT;
  BEGIN
    x := Norm(v);
    IF x <= 7FFFH THEN
      LineImm("LDI", x)
    ELSE
      LineImm("LDI", x DIV 2);
      IF (x MOD 2) # 0 THEN Line0("MOV R0, R0 << 1 + 1")
      ELSE Line0("MOV R0, R0 << 1")
      END
    END;
    IF r # 0 THEN Line2("MOV", r, R0) END
  END LoadConst;

  (* Address of a cell in this module's static data, relocated by the linker. *)
  PROCEDURE StaticAddr(r: INTEGER; off: LONGINT);
  BEGIN
    OPM.WriteString("LWI ");
    WriteName(OPT.SelfName); OPM.WriteString("_D+"); OPM.WriteInt(off); OPM.WriteLn;
    IF r # 0 THEN Line2("MOV", r, R0) END
  END StaticAddr;

  PROCEDURE Push(r: INTEGER);
  BEGIN Line2Imm("SUB", SP, 1); Line3("ST", r, SP, 0)
  END Push;

  (* Popping clears the cell. A conservative collector scans the frame area,
     and without this a dead temporary still reads as a pointer and keeps its
     object alive until something else overwrites the cell. *)
  PROCEDURE Pop(r: INTEGER);
  BEGIN
    Line3("LD", r, SP, 0);
    Line3("ST", ZERO, SP, 0);
    Line2Imm("ADD", SP, 1)
  END Pop;

  (* A LONGINT is two cells. Push2 puts low then high, so the high half ends
     up on top; Pop2To takes them back in the opposite order. *)
  PROCEDURE Push2;
  BEGIN Push(R0); Push(R1)
  END Push2;

  PROCEDURE Pop2To(low, high: INTEGER);
  BEGIN Pop(high); Pop(low)
  END Pop2To;

  (* Runtime trap: push the trap code and call the linked Ood16_Trap helper.
     The helper reports through the console and either returns to the resident
     shell (when launched as a .EXE) or halts; keeping the call in normal mode
     lets it honour the shell's R10:R11 far-return pair. *)
  PROCEDURE Trap(code: INTEGER);
  BEGIN
    LineImm("LDI", code);
    Push(R0);
    Line0("LDI Ood16_Trap");
    Line2("MOV", R4, R0);
    Line0("LINK");
    Line1("JMP", R4);
    Line0("NOP")
  END Trap;

  (* R0 is a pointer: trap NIL when it is zero. The branch hops over the two
     trap words; CMP leaves R0 untouched on the valid path. *)
  PROCEDURE NilCheck;
    VAR ok: INTEGER;
  BEGIN
    IF OPM.nilchk IN OPM.Options THEN
      ok := NewLabel();
      Line2Imm("CMP", R0, 0);
      Branch("JNZ", ok);
      Trap(1);
      Label(ok)
    END
  END NilCheck;

  (* The index is on top of the stack and must be in 0..hi-1. Pops it, checks
     it, and pushes it back (cleared on the way through, for the collector). *)
  PROCEDURE BoundsCheck(hi: LONGINT);
    VAR nonneg, ok: INTEGER;
  BEGIN
    IF OPM.inxchk IN OPM.Options THEN
      LoadConst(R3, hi);
      Pop(R1);
      nonneg := NewLabel(); ok := NewLabel();
      Line2Imm("CMP", R1, 0);
      Branch("JNN", nonneg);
      Trap(2);
      Label(nonneg);
      Line2("CMP", R1, R3);
      Branch("JN", ok);
      Trap(2);
      Label(ok);
      Push(R1)
    END
  END BoundsCheck;

  (* right + left into R0:R1, right in R0:R1, left in R2:R3. There is no ADC,
     so the carry out of the low half is carried by a branch on C. *)
  PROCEDURE AddPair;
    VAR c, n: INTEGER;
  BEGIN
    c := NewLabel(); n := NewLabel();
    Line2("ADD", R0, R2);
    Branch("JC", c);
    ShortJump(n);
    Label(c); Line2Imm("ADD", R1, 1);
    Label(n); Line2("ADD", R1, R3)
  END AddPair;

  PROCEDURE SubPair;
    VAR b, n: INTEGER;
  BEGIN
    b := NewLabel(); n := NewLabel();
    Line2("SUB", R2, R0);
    Branch("JC", b);
    ShortJump(n);
    Label(b); Line2Imm("SUB", R3, 1);
    Label(n); Line2("SUB", R3, R1);
    Line2("MOV", R0, R2);
    Line2("MOV", R1, R3)
  END SubPair;

  PROCEDURE NegPair;
    VAR d: INTEGER;
  BEGIN
    d := NewLabel();
    Line1("INV", R0);
    Line1("INV", R1);
    Line2Imm("ADD", R0, 1);
    Branch("JNC", d);
    Line2Imm("ADD", R1, 1);
    Label(d)
  END NegPair;

  (* 32-bit signed compare, left in R2:R3 and right in R0:R1. Differing high
     halves decide it on their own - the signed high compare cannot overflow
     when the signs differ. Equal highs fall through to an unsigned compare of
     the low halves, where C is the borrow. *)
  PROCEDURE LessPair(aLo, aHi, bLo, bHi: INTEGER);
    VAR eq, done: INTEGER;
  BEGIN
    eq := NewLabel(); done := NewLabel();
    Line2("CMP", aHi, bHi);
    Branch("JZ", eq);
    Less(aHi, bHi);
    ShortJump(done);
    Label(eq);
    Line2("CMP", aLo, bLo);
    BoolOf("JC");
    Label(done)
  END LessPair;

  PROCEDURE EqlPair(aLo, aHi, bLo, bHi: INTEGER);
    VAR ne, done: INTEGER;
  BEGIN
    ne := NewLabel(); done := NewLabel();
    Line2("CMP", aHi, bHi);
    Branch("JNZ", ne);
    Line2("CMP", aLo, bLo);
    Branch("JNZ", ne);
    LineImm("LDI", 1);
    ShortJump(done);
    Label(ne);
    LineImm("LDI", 0);
    Label(done)
  END EqlPair;

  (* Load a 32-bit constant into R0:R1. The high half is loaded first because
     LoadConst always goes through R0. *)
  PROCEDURE LoadPair(v: LONGINT);
    VAR lo, hi: LONGINT;
  BEGIN
    (* floor division, not truncation: -1 must become 0xFFFF:0xFFFF, and
       truncating would give 0x0000:0xFFFF, which is +65535 *)
    lo := Norm(v);
    hi := (v - lo) DIV 10000H;
    LoadConst(R1, hi);
    LoadConst(R0, lo)
  END LoadPair;

(* ---- lvalues and expressions ------------------------------------------- *)

  (* only scalars can live in R0; a record, array or string value is not a
     thing this traversal can materialise, and pretending otherwise would load
     the first cell of an aggregate *)
  PROCEDURE IsScalar(t: OPT.Struct): BOOLEAN;
  BEGIN
    RETURN (t # NIL) & (t^.comp = OPT.Basic) &
      ((t^.form = OPT.Int) OR (t^.form = OPT.Bool) OR
       (t^.form = OPT.Char) OR (t^.form = OPT.Byte) OR
       (t^.form = OPT.Pointer) OR (t^.form = OPT.NilTyp))
  END IsScalar;

  PROCEDURE^ DescOf(t: OPT.Struct): INTEGER;
  PROCEDURE^ Expr(n: OPT.Node);
  PROCEDURE^ ExprWide(n: OPT.Node; w: LONGINT);
  PROCEDURE^ Call(n: OPT.Node);

  (* A pointer guard's node type is the target pointer type; its descriptor is
     for the record type behind it. *)
  PROCEDURE GuardTarget(t: OPT.Struct): OPT.Struct;
  BEGIN
    IF (t # NIL) & (t^.form = OPT.Pointer) THEN RETURN t^.BaseTyp END;
    RETURN t
  END GuardTarget;

  (* The helper expects two actuals on the stack: p first, target descriptor
     second (the normal OPV16 call order). It drops both and returns p when the
     descriptor chain reaches the target, else 0. *)
  PROCEDURE CallTypeGuard;
  BEGIN
    Line0("LDI Rt_TypeGuard");
    Line2("MOV", R4, R0);
    Line0("LINK");
    Line1("JMP", R4);
    Line0("NOP")
  END CallTypeGuard;

  (* R0 holds a pointer. Nil-check it, then verify its dynamic type is the
     target record type (or an extension of it). Leaves the pointer in R0. *)
  PROCEDURE CheckGuard(target: OPT.Struct; n: OPT.Node);
    VAR k, ok: INTEGER;
  BEGIN
    IF ~(OPM.typchk IN OPM.Options) THEN RETURN END;
    k := DescOf(target);
    IF k < 0 THEN Unsupported("type guard without a descriptor", n); RETURN END;
    IF OPM.nilchk IN OPM.Options THEN NilCheck END;
    Push(R0);
    StaticAddr(R0, descAdr[k]);
    Push(R0);
    CallTypeGuard;
    ok := NewLabel();
    Line2Imm("CMP", R0, 0);
    Branch("JNZ", ok);
    Trap(3);
    Label(ok)
  END CheckGuard;

  (* p IS T: NIL answers FALSE, otherwise ask the same descriptor-chain walk
     used by guards and turn its pointer-or-zero result into 0/1. *)
  PROCEDURE TypeIs(n: OPT.Node);
    VAR l: OPT.Node; target: OPT.Struct; k: INTEGER;
  BEGIN
    l := n^.left;
    IF (n^.obj = NIL) OR (n^.obj^.typ = NIL) OR
       (l^.typ = NIL) OR (l^.typ^.form # OPT.Pointer) THEN
      Unsupported("IS on this type", n); RETURN
    END;
    target := n^.obj^.typ;
    IF (target # NIL) & (target^.form = OPT.Pointer) THEN target := target^.BaseTyp END;
    IF (target = NIL) OR (target^.comp # OPT.Record) THEN
      Unsupported("IS target is not a record", n); RETURN
    END;
    k := DescOf(target);
    IF k < 0 THEN Unsupported("IS target without a descriptor", n); RETURN END;
    Expr(l);
    Push(R0);
    StaticAddr(R0, descAdr[k]);
    Push(R0);
    CallTypeGuard;
    Line2Imm("CMP", R0, 0);
    BoolOf("JNZ")
  END TypeIs;

  (* Address of an lvalue into r. A DS-absolute object loads its offset; a
     parameter or local is FP-relative; a VAR parameter is one more indirection,
     because the caller pushed the address, not the value. *)
  PROCEDURE Addr(n: OPT.Node; r: INTEGER);
    VAR o: OPT.Object;
  BEGIN
    CASE n^.class OF
    (* Nvarpar is a separate node class: reading a VAR parameter is not an
       Nvar, even though it designates the same object *)
    | OPT.Nvar, OPT.Nvarpar:
        o := n^.obj;
        IF o^.linkadr = FPplus THEN
          Line2("MOV", r, FP); Line2Imm("ADD", r, o^.adr)
        ELSIF o^.linkadr = FPminus THEN
          Line2("MOV", r, FP); Line2Imm("SUB", r, -o^.adr)
        ELSE
          (* static data is relocated at link time: the reference is
             <module>_D+offset and the linker supplies the base, so two
             modules no longer number their globals from 0 *)
          OPM.WriteString("LWI ");
          IF o^.mnolev < 0 THEN WriteName(OPT.GlbMod[-o^.mnolev].name)
          ELSE WriteName(OPT.SelfName) END;
          OPM.WriteString("_D+"); OPM.WriteInt(o^.adr); OPM.WriteLn;
          IF r # 0 THEN Line2("MOV", r, R0) END
        END;
        (* A VAR parameter's cell holds the address of the actual. A value
           open-array parameter (ARRAY OF CHAR) is also passed as one address
           cell, so indexing it must load that pointer, not the cell's own
           address. *)
        IF (o^.mode = OPT.VarPar) OR
           ((o^.typ # NIL) & (o^.typ^.comp = OPT.DynArr) & (o^.linkadr = FPplus)) THEN
          ASSERT(o^.linkadr # DSabs);   (* a VAR param is never a global *)
          Line3("LD", r, r, 0)
        END
    | OPT.Nguard:
        (* A pointer guard is a value, not a cell: let Expr check it. *)
        Expr(n);
        IF r # R0 THEN Line2("MOV", r, R0) END
    | OPT.Nderef:
        (* p^ : the value of p IS the address, so this designator's address is
           the pointer's value, not the pointer variable's own address *)
        Expr(n^.left);
        NilCheck;
        IF r # R0 THEN Line2("MOV", r, R0) END
    | OPT.Nfield:
        (* field offsets are cell counts and can exceed imm4, so they go
           through R3 rather than an immediate ADD *)
        Addr(n^.left, r);
        IF n^.obj^.adr # 0 THEN
          LoadConst(R3, n^.obj^.adr);
          Line2("ADD", r, R3)
        END
    | OPT.Nindex:
        (* index first: Addr(base) clobbers R0, so the index waits on the
           stack; the element size is in cells, which is the point of model D *)
        Expr(n^.right);
        Push(R0);
        IF (n^.left^.typ # NIL) & (n^.left^.typ^.comp = OPT.Array) THEN
          BoundsCheck(n^.left^.typ^.n)
        END;
        Addr(n^.left, r);
        Pop(R1);
        IF n^.typ^.size # 1 THEN
          LoadConst(R0, n^.typ^.size);
          Line2("MUL", R1, R0)
        END;
        Line2("ADD", r, R1)
    ELSE
      Unsupported("lvalue", n)
    END
  END Addr;

  (* Expression convention: the value in R0, plus R1 for a LONGINT. A binary
     operator evaluates the left operand, pushes it, evaluates the right one,
     and pops the left into R2:R3, so the result can stay in R0:R1. *)
  PROCEDURE Expr(n: OPT.Node);
    VAR l, r: OPT.Node; w: LONGINT; n2: LONGINT;
  BEGIN
    ASSERT(n # NIL);
    w := n^.typ^.size;
    CASE n^.class OF
    | OPT.Nconst:
        IF w = 2 THEN LoadPair(OPM.Longint(n^.conval^.intval))
        ELSE LoadConst(R0, OPM.Longint(n^.conval^.intval))
        END
    | OPT.Nvar, OPT.Nvarpar, OPT.Nfield, OPT.Nindex, OPT.Nderef:
        IF ~IsScalar(n^.typ) THEN Unsupported("aggregate value", n); RETURN END;
        Addr(n, R2);
        Line3("LD", R0, R2, 0);
        IF w = 2 THEN Line3("LD", R1, R2, 1) END
    | OPT.Nguard:
        IF (n^.typ # NIL) & (n^.typ^.form = OPT.Pointer) THEN
          Expr(n^.left);
          CheckGuard(GuardTarget(n^.typ), n)
        ELSE
          Unsupported("record type guard", n)
        END
    | OPT.Nmop:
        l := n^.left;
        IF n^.subcl = OPT.adr THEN
          (* SYSTEM.ADR(x): the address of the designator, not its value *)
          Addr(l, R0);
          RETURN
        END;
        IF n^.subcl = OPS.is THEN
          TypeIs(n); RETURN
        END;
        Expr(l);
        CASE n^.subcl OF
        | OPS.minus:
            IF w = 2 THEN NegPair ELSE Line1("NEG", R0) END
        | OPS.not:   Line2Imm("XOR", R0, 0)   (* XOR imm is a bit index *)
        | OPT.val:
            (* SYSTEM.VAL(T, x) between equal-width types: nothing to emit.
               ADDRESS -> INTEGER is the case this exists for. *)
            IF w # l^.typ^.size THEN
              Unsupported("VAL between different widths", n)
            END
        | OPT.conv:
            (* INTEGER -> LONGINT is a sign extension; the narrowing direction
               keeps R0 and leaves the range check to the runtime, which this
               slice does not have *)
            IF (w = 2) & (l^.typ^.size = 1) THEN
              Line2("MOV", R1, R0);
              Line2Imm("SRA", R1, 15)
            END
        ELSE Unsupported("unary operator", n)
        END
    | OPT.Ndop:
        l := n^.left; r := n^.right;
        IF (n^.subcl = OPT.lsh) OR (n^.subcl = OPT.ash) THEN
          (* LSH/ASH are two-operand nodes whose count is a constant: the ISA's
             shifts take a 4-bit immediate. ASH also covers the frontend's
             rewrites of `* 2` and `DIV 2`, so a negative count is SRA. *)
          IF (r # NIL) & (r^.class = OPT.Nconst) THEN
            n2 := OPM.Longint(r^.conval^.intval);
            IF n2 < 0 THEN
              IF n2 >= -15 THEN
                Expr(l); Line2Imm("SRA", R0, -n2)
              ELSE Unsupported("shift by more than 15", n) END
            ELSE
              IF n2 <= 15 THEN
                Expr(l); Line2Imm("SL", R0, n2)
              ELSE Unsupported("shift by more than 15", n) END
            END
          ELSE
            Unsupported("shift with a variable count", n)
          END
        ELSE
        w := l^.typ^.size;
        IF r^.typ^.size > w THEN w := r^.typ^.size END;
        ExprWide(l, w);
        IF w = 2 THEN Push2 ELSE Push(R0) END;
        ExprWide(r, w);
        IF w = 2 THEN Pop2To(R2, R3) ELSE Pop(R2) END;
        IF w = 2 THEN
          CASE n^.subcl OF
          | OPS.plus:  AddPair
          | OPS.minus: SubPair
          | OPS.eql:   EqlPair(R2, R3, R0, R1)
          | OPS.neq:   EqlPair(R2, R3, R0, R1); Line2Imm("XOR", R0, 0)
          | OPS.lss:   LessPair(R2, R3, R0, R1)
          | OPS.gtr:   LessPair(R0, R1, R2, R3)
          | OPS.leq:   LessPair(R0, R1, R2, R3); Line2Imm("XOR", R0, 0)
          | OPS.geq:   LessPair(R2, R3, R0, R1); Line2Imm("XOR", R0, 0)
          ELSE Unsupported("LONGINT operator", n)
          END
        ELSE
          CASE n^.subcl OF
          | OPS.plus:  Line2("ADD", R0, R2)
          | OPS.times: Line2("MUL", R0, R2)
          | OPS.minus: Line2("SUB", R2, R0); Line2("MOV", R0, R2)
          | OPS.div:   Line2("MOV", R4, R0); Line2("MOV", R0, R2); Line2("DIV", R0, R4)
          | OPS.mod:
              (* no MOD instruction: r = a - (a DIV b) * b, which cannot
                 overflow because r has the sign of a *)
              Line2("MOV", R4, R0);
              Line2("MOV", R0, R2);
              Line2("DIV", R0, R4);
              Line2("MUL", R4, R0);
              Line2("SUB", R2, R4);
              Line2("MOV", R0, R2)
          | OPS.eql:   Line2("CMP", R2, R0); BoolOf("JZ")
          | OPS.neq:   Line2("CMP", R2, R0); BoolOf("JNZ")
          | OPS.lss:   Less(R2, R0)
          | OPS.gtr:   Less(R0, R2)
          | OPS.leq:   Less(R0, R2); Line2Imm("XOR", R0, 0)
          | OPS.geq:   Less(R2, R0); Line2Imm("XOR", R0, 0)
          ELSE Unsupported("binary operator", n)
          END
        END
        END
    | OPT.Ncall:
        Call(n)
    ELSE Unsupported("expression", n)
    END
  END Expr;

  (* voc leaves implicit widening to the C compiler, so a one-cell value
     assigned to or combined with a two-cell one arrives unextended. Sign
     extension is MOV + SRA, which is what the conv node would have done. *)
  PROCEDURE ExprWide(n: OPT.Node; w: LONGINT);
  BEGIN
    Expr(n);
    IF (w = 2) & (n^.typ^.size = 1) THEN
      Line2("MOV", R1, R0);
      Line2Imm("SRA", R1, 15)
    END
  END ExprWide;

(* ---- calls ------------------------------------------------------------- *)

  PROCEDURE ParamCount(p: OPT.Object): INTEGER;
    VAR n: INTEGER;
  BEGIN
    n := 0;
    WHILE p # NIL DO INC(n); p := p^.link END;
    RETURN n
  END ParamCount;

  PROCEDURE Call(n: OPT.Node);
    VAR proc, f: OPT.Object; a: OPT.Node; nargs: INTEGER;
  BEGIN
    (* the designator of a direct call is an Nproc node (OPV calls design() on
       it), not an Nvar, so look at the object, not the class *)
    IF (n^.left = NIL) OR (n^.left^.obj = NIL) OR
       ~(n^.left^.obj^.mode IN {OPT.LProc, OPT.XProc}) THEN
      Unsupported("call form", n); RETURN
    END;
    proc := n^.left^.obj;
    nargs := ParamCount(proc^.link);
    (* parameter k sits at FP + 2 + (n-k), and imm4 caps that at 15: n <= 14 *)
    IF nargs > 14 THEN Unsupported("more than 14 parameters", n); RETURN END;

    (* actuals left to right; a VAR parameter is passed by address *)
    a := n^.right; f := proc^.link;
    WHILE a # NIL DO
      IF (f # NIL) & (f^.typ # NIL) & (f^.typ^.comp = OPT.DynArr) THEN
        (* Open arrays travel as one DS address cell (no hidden length yet;
           the library treats ARRAY OF CHAR as NUL-terminated). A string
           literal points at its static copy in this module's data. *)
        IF (a^.class = OPT.Nconst) & (a^.typ # NIL) &
           (a^.typ^.form = OPT.String) THEN
          StaticAddr(R0, OPM.Longint(a^.conval^.intval))
        ELSIF a^.class IN {OPT.Nvar, OPT.Nvarpar, OPT.Nfield, OPT.Nderef, OPT.Nindex} THEN
          Addr(a, R2);
          Line2("MOV", R0, R2)
        ELSE
          Unsupported("open array actual", a)
        END;
        Push(R0)
      ELSIF (f # NIL) & (f^.mode = OPT.VarPar) THEN
        Addr(a, R2);
        Line2("MOV", R0, R2);
        Push(R0)
      ELSE
        Expr(a);
        IF a^.typ^.size = 2 THEN
          Unsupported("LONGINT value parameter", n)
        END;
        Push(R0)
      END;
      a := a^.link;
      IF f # NIL THEN f := f^.link END
    END;

    (* the target address is a symbol, so LDI resolves it; the assembler
       refuses a procedure above 0x3FFF, which is the right failure for a
       module that outgrew one code window *)
    LineProc("LDI", proc);
    Line2("MOV", R4, R0);
    Line0("LINK");
    Line1("JMP", R4);
    Line0("NOP")
    (* the callee's epilogue drops its own parameters; see Epilogue *)
  END Call;

(* ---- frames ------------------------------------------------------------ *)

  PROCEDURE Prologue(locals: INTEGER);
    VAR i: INTEGER;
  BEGIN
    Line2Imm("SUB", SP, 1);
    Line3("ST", LR, SP, 0);
    Line2Imm("SUB", SP, 1);
    Line3("ST", FP, SP, 0);
    Line2("MOV", FP, SP);
    IF locals > 0 THEN
      Line2Imm("SUB", SP, locals);
      (* Zero the locals. A reused frame cell - recursion, or a callee that
         took the same cells - otherwise still holds whatever pointer the
         previous occupant put there, and a conservative scan keeps that
         object alive for as long as this frame lives. *)
      i := 1;
      WHILE i <= locals DO
        Line3("ST", ZERO, FP, -i);
        INC(i)
      END
    END
  END Prologue;

  PROCEDURE Epilogue;
  BEGIN
    Line2("MOV", SP, FP);
    Line3("LD", FP, SP, 0);
    Line2Imm("ADD", SP, 1);
    Line3("LD", LR, SP, 0);
    Line2Imm("ADD", SP, 1);
    IF curParams > 0 THEN Line2Imm("ADD", SP, curParams) END;
    Line1("JMP", LR);
    Line0("NOP")
  END Epilogue;

(* ---- statements -------------------------------------------------------- *)

  PROCEDURE Stat(n: OPT.Node);
    VAR endL, thenL, falseL, bodyL, doneL, startL, savedExit, k: INTEGER; w: LONGINT;
        ifNode: OPT.Node;
  BEGIN
    WHILE (n # NIL) & OPM.noerr DO
      CASE n^.class OF
      | OPT.Nenter:
          IF n^.obj = NIL THEN (* module entry *)
            Stat(n^.right)
          ELSE
            Unsupported("nested procedure declaration", n)
          END
      | OPT.Ninittd:
      | OPT.Nassign:
          IF n^.subcl = OPT.assign THEN
            IF ~IsScalar(n^.left^.typ) THEN Unsupported("aggregate assignment", n); RETURN END;
            w := n^.left^.typ^.size;
            ExprWide(n^.right, w);
            IF w = 2 THEN Push2 ELSE Push(R0) END;
            Addr(n^.left, R2);
            IF w = 2 THEN Pop2To(R0, R1) ELSE Pop(R0) END;
            Line3("ST", R0, R2, 0);
            IF w = 2 THEN Line3("ST", R1, R2, 1) END
          ELSIF (n^.subcl = OPT.incfn) OR (n^.subcl = OPT.decfn) THEN
            IF n^.right # NIL THEN Expr(n^.right) ELSE LoadConst(R0, 1) END;
            Push(R0);
            Addr(n^.left, R2);
            Pop(R0);
            Line3("LD", R1, R2, 0);
            IF n^.subcl = OPT.decfn THEN Line2("SUB", R1, R0)
            ELSE Line2("ADD", R1, R0) END;
            Line3("ST", R1, R2, 0)
          ELSIF n^.subcl = OPT.getfn THEN
            (* SYSTEM.GET(address, var): var := Mem[address] *)
            Expr(n^.right);
            Push(R0);
            Addr(n^.left, R2);
            Pop(R0);
            Line3("LD", R1, R0, 0);
            Line3("ST", R1, R2, 0)
          ELSIF n^.subcl = OPT.putfn THEN
            (* SYSTEM.PUT(address, value): Mem[address] := value *)
            Expr(n^.left);
            Push(R0);
            Expr(n^.right);
            Pop(R1);
            Line3("ST", R0, R1, 0)
          ELSIF n^.subcl = OPT.newfn THEN
            IF (n^.left^.typ^.BaseTyp = NIL) OR
               (n^.left^.typ^.BaseTyp^.comp IN {OPT.Array, OPT.DynArr}) THEN
              Unsupported("NEW for this type", n)
            ELSE
              k := DescOf(n^.left^.typ^.BaseTyp);
              IF k < 0 THEN
                Unsupported("NEW on a type without a descriptor", n)
              ELSE
                (* size + 1: the first cell is the object header, which holds
                   the descriptor's address. The pointer refers to the object
                   itself, so field offsets are unchanged. *)
                LoadConst(R0, n^.left^.typ^.BaseTyp^.size + 1);
                Push(R0);
                Line0("LDI Heap_Alloc");
                Line2("MOV", R4, R0);
                Line0("LINK");
                Line1("JMP", R4);
                Line0("NOP");
                Push(R0);                       (* header address *)
                OPM.WriteString("LWI ");
                WriteName(OPT.SelfName); OPM.WriteString("_D+");
                OPM.WriteInt(descAdr[k]); OPM.WriteLn;
                Line2("MOV", R3, R0);           (* descriptor address *)
                Pop(R0);                        (* R0 = header *)
                Line3("ST", R3, R0, 0);         (* header = descriptor *)
                Line2Imm("ADD", R0, 1);         (* R0 = object *)
                Push(R0);
                Addr(n^.left, R2);
                Pop(R0);
                Line3("ST", R0, R2, 0)
              END
            END
          ELSE
            Unsupported("assignment form", n)
          END
      | OPT.Nifelse:
          IF (n^.subcl = OPT.assertfn) & ~(OPM.assert IN OPM.Options) THEN
            (* assertions disabled: emit nothing *)
          ELSE
            ifNode := n^.left;
            endL := NewLabel();
            WHILE ifNode # NIL DO
              thenL := NewLabel(); falseL := NewLabel();
              Expr(ifNode^.left);
              Line2Imm("CMP", R0, 0);
              Branch("JNZ", thenL);   (* short hop over the long transfer *)
              LongJump(falseL);
              Label(thenL);
              Stat(ifNode^.right);
              LongJump(endL);
              Label(falseL);
              ifNode := ifNode^.link
            END;
            IF n^.right # NIL THEN Stat(n^.right) END;
            Label(endL)
          END
      | OPT.Nwith:
          ifNode := n^.left;
          endL := NewLabel();
          WHILE ifNode # NIL DO
            thenL := NewLabel(); falseL := NewLabel();
            Expr(ifNode^.left);
            Line2Imm("CMP", R0, 0);
            Branch("JNZ", thenL);
            LongJump(falseL);
            Label(thenL);
            Stat(ifNode^.right);
            LongJump(endL);
            Label(falseL);
            ifNode := ifNode^.link
          END;
          IF n^.right # NIL THEN Stat(n^.right)
          ELSIF n^.subcl = 0 THEN Trap(3)
          END;
          Label(endL)
      | OPT.Ntrap:
          Trap(4)
      | OPT.Nwhile:
          startL := NewLabel(); bodyL := NewLabel(); endL := NewLabel();
          savedExit := exitLabel; exitLabel := endL;
          Label(startL);
          Expr(n^.left);
          Line2Imm("CMP", R0, 0);
          Branch("JNZ", bodyL);
          LongJump(endL);
          Label(bodyL);
          Stat(n^.right);
          LongJump(startL);
          Label(endL);
          exitLabel := savedExit
      | OPT.Nrepeat:
          startL := NewLabel(); doneL := NewLabel(); endL := NewLabel();
          savedExit := exitLabel; exitLabel := endL;
          Label(startL);
          Stat(n^.left);
          Expr(n^.right);
          Line2Imm("CMP", R0, 0);
          Branch("JNZ", doneL);      (* UNTIL: leave when it holds *)
          LongJump(startL);
          Label(doneL);
          Label(endL);
          exitLabel := savedExit
      | OPT.Nloop:
          startL := NewLabel(); endL := NewLabel();
          savedExit := exitLabel; exitLabel := endL;
          Label(startL);
          Stat(n^.left);
          LongJump(startL);
          Label(endL);
          exitLabel := savedExit
      | OPT.Nexit:
          IF exitLabel = 0 THEN
            Unsupported("EXIT outside a loop", n)
          ELSE
            LongJump(exitLabel)
          END
      | OPT.Ncall:
          Call(n)
      | OPT.Nreturn:
          IF n^.left # NIL THEN Expr(n^.left) END;
          IF inProc THEN Epilogue ELSE LongJump(moduleEnd) END
      ELSE Unsupported("statement", n)
      END;
      n := n^.link
    END
  END Stat;

(* ---- module and procedure bodies --------------------------------------- *)

  (* One descriptor cell per allocated record type, for now just the object
     size: the hook a collector needs, and the place a pointer bitmap goes. *)
  (* One bit per cell of the object: which cells hold pointers. A collector
     needs exactly this and nothing else from the type. *)
  PROCEDURE MarkCell(d: INTEGER; idx: LONGINT);
  BEGIN
    IF (idx < 0) OR (idx >= MaxBitWords * 16) THEN
      OPM.LogWStr("OPV16: object too large for its pointer map"); OPM.LogWLn;
      OPM.noerr := FALSE
    ELSE
      (* Oberon has no bitwise OR; the layout never marks a cell twice, so
         adding the bit is the same thing *)
      descBits[d, SHORT(idx DIV 16)] :=
        descBits[d, SHORT(idx DIV 16)] + SYSTEM.LSH(1, SHORT(idx MOD 16))
    END
  END MarkCell;

  PROCEDURE BaseOf(t: OPT.Struct): OPT.Struct;
  BEGIN
    IF (t # NIL) & (t^.BaseTyp # NIL) & (t^.BaseTyp # OPT.undftyp) &
       (t^.BaseTyp^.comp = OPT.Record) THEN
      RETURN t^.BaseTyp
    END;
    RETURN NIL
  END BaseOf;

  PROCEDURE MarkType(t: OPT.Struct; at: LONGINT; d: INTEGER);
    VAR f: OPT.Object; i, n: LONGINT;
  BEGIN
    IF (t # NIL) & (t^.comp = OPT.Record) THEN
      IF BaseOf(t) # NIL THEN MarkType(t^.BaseTyp, at, d) END;
      f := t^.link;
      WHILE (f # NIL) & (f^.mode = OPT.Fld) DO
        IF f^.typ^.form = OPT.Pointer THEN
          MarkCell(d, at + f^.adr)
        ELSIF f^.typ^.comp = OPT.Record THEN
          MarkType(f^.typ, at + f^.adr, d)
        ELSIF f^.typ^.comp = OPT.Array THEN
          n := f^.typ^.n;
          IF f^.typ^.BaseTyp^.form = OPT.Pointer THEN
            i := 0;
            WHILE i < n DO MarkCell(d, at + f^.adr + i); INC(i) END
          ELSIF f^.typ^.BaseTyp^.comp = OPT.Record THEN
            i := 0;
            WHILE i < n DO
              MarkType(f^.typ^.BaseTyp, at + f^.adr + i * f^.typ^.BaseTyp^.size, d);
              INC(i)
            END
          END
        END;
        f := f^.link
      END
    END
  END MarkType;

  PROCEDURE RegisterType(t: OPT.Struct);
    VAR k, w: INTEGER; known: BOOLEAN; base: OPT.Struct;
  BEGIN
    known := FALSE;
    k := 0;
    WHILE (k < nDesc) & ~known DO
      IF descType[k] = t THEN known := TRUE ELSE INC(k) END
    END;
    IF ~known THEN
      (* the base record must have a descriptor too: the runtime walks this
         chain for guards and IS tests *)
      base := BaseOf(t);
      IF (base # NIL) & (DescOf(base) < 0) THEN RegisterType(base) END;
      IF nDesc >= MaxDesc THEN
        OPM.LogWStr("OPV16: more than 16 allocated record types"); OPM.LogWLn;
        OPM.noerr := FALSE
      ELSE
        k := nDesc;
        OPT.TypSize(t);
        (* a fresh map: compiling two modules in one voc run must not OR the
           second type's bits onto the first's *)
        FOR w := 0 TO MaxBitWords - 1 DO descBits[k, w] := 0 END;
        descType[k] := t;
        descBase[k] := base;
        descSize[k] := t^.size;
        descWords[k] := SHORT((t^.size + 15) DIV 16);
        IF descWords[k] > MaxBitWords THEN
          OPM.LogWStr("OPV16: object too large for its pointer map"); OPM.LogWLn;
          OPM.noerr := FALSE
        ELSE
          MarkType(t, 0, k)
        END;
        INC(nDesc)
      END
    END
  END RegisterType;

  PROCEDURE DescOf(t: OPT.Struct): INTEGER;
    VAR k: INTEGER;
  BEGIN
    k := 0;
    WHILE (k < nDesc) & (descType[k] # t) DO INC(k) END;
    IF k = nDesc THEN RETURN -1 END;
    RETURN k
  END DescOf;

  PROCEDURE ScanTypes(o: OPT.Object);
  BEGIN
    IF o # NIL THEN
      ScanTypes(o^.left);
      IF (o^.mode IN {OPT.Var, OPT.VarPar}) & (o^.typ # NIL) &
         (o^.typ^.form = OPT.Pointer) & (o^.typ^.BaseTyp # NIL) &
         (o^.typ^.BaseTyp^.comp = OPT.Record) THEN
        RegisterType(o^.typ^.BaseTyp)
      END;
      (* Type declarations need descriptors even when no variable of that
         type exists, because a guard or IS test can name the type alone. *)
      IF (o^.mode = OPT.Typ) & (o^.typ # NIL) THEN
        IF o^.typ^.comp = OPT.Record THEN RegisterType(o^.typ)
        ELSIF (o^.typ^.form = OPT.Pointer) & (o^.typ^.BaseTyp # NIL) &
              (o^.typ^.BaseTyp^.comp = OPT.Record) THEN
          RegisterType(o^.typ^.BaseTyp)
        END
      END;
      (* a procedure's own scope; module-level objects point back at the module
         scope, so only follow procedure scopes *)
      IF (o^.mode IN {OPT.LProc, OPT.XProc}) & (o^.scope # NIL) THEN
        ScanTypes(o^.scope^.right)
      END;
      ScanTypes(o^.right)
    END
  END ScanTypes;

  PROCEDURE WalkModule(o: OPT.Object);
  BEGIN
    IF o # NIL THEN
      WalkModule(o^.left);
      IF o^.mode = OPT.Var THEN
        OPT.TypSize(o^.typ);
        o^.adr := dataEnd;
        o^.linkadr := DSabs;
        INC(dataEnd, o^.typ^.size)
      END;
      WalkModule(o^.right)
    END
  END WalkModule;

  PROCEDURE WalkLocals(o: OPT.Object);
  BEGIN
    IF o # NIL THEN
      WalkLocals(o^.left);
      (* parameters live in the same scope tree and were already given an
         FP+ slot by AssignFrame; only the rest are locals *)
      IF (o^.mode = OPT.Var) & (o^.linkadr # FPplus) THEN
        OPT.TypSize(o^.typ);
        curLocals := curLocals + SHORT(o^.typ^.size);
        o^.adr := -curLocals;
        o^.linkadr := FPminus
      END;
      WalkLocals(o^.right)
    END
  END WalkLocals;

  (* Parameter k of n sits at FP + 2 + (n-k): the caller pushed the actuals in
     order, then the callee saved LR and FP above them. *)
  PROCEDURE AssignFrame(proc: OPT.Object);
    VAR p: OPT.Object; n, k: INTEGER;
  BEGIN
    n := ParamCount(proc^.link);
    curParams := n;
    p := proc^.link; k := 1;
    WHILE p # NIL DO
      p^.adr := 2 + n - k;
      p^.linkadr := FPplus;
      INC(k);
      p := p^.link
    END;
    curLocals := 0;
    WalkLocals(proc^.scope^.right)
  END AssignFrame;

  PROCEDURE EmitProc(n: OPT.Node);
    VAR savedParams, savedLocals: INTEGER; savedInProc: BOOLEAN;
  BEGIN
    savedParams := curParams; savedLocals := curLocals; savedInProc := inProc;
    AssignFrame(n^.obj);
    IF curParams > 14 THEN Unsupported("more than 14 parameters", n) END;
    IF curLocals > 15 THEN Unsupported("more than 15 locals", n) END;
    inProc := TRUE;
    OPM.WriteString("; procedure "); WriteName(n^.obj^.name); OPM.WriteLn;
    WriteProcName(n^.obj); OPM.WriteString(":"); OPM.WriteLn;
    Prologue(curLocals);
    Stat(n^.right);
    Epilogue;
    inProc := savedInProc; curParams := savedParams; curLocals := savedLocals
  END EmitProc;

  PROCEDURE EmitDecls(n: OPT.Node);
  BEGIN
    WHILE n # NIL DO
      IF n^.class = OPT.Nenter THEN
        IF n^.left # NIL THEN
          Unsupported("nested procedure declaration", n)
        ELSE
          EmitProc(n)
        END
      END;
      n := n^.link
    END
  END EmitDecls;

  (* Give every string literal in the module a static copy in DS, after the
     descriptors. The node's conval.intval stores the module-relative offset. *)
  PROCEDURE CollectStrings(n: OPT.Node);
    VAR i: INTEGER; ext: OPT.ConstExt;
  BEGIN
    IF n # NIL THEN
      IF (n^.class = OPT.Nconst) & (n^.typ # NIL) & (n^.typ^.form = OPT.String) &
         (n^.conval # NIL) & (n^.conval^.intval = OPM.ConstNotAlloc) &
         (n^.conval^.ext # NIL) THEN
        ext := n^.conval^.ext;
        i := 0;
        WHILE (i < OPS.MaxStrLen - 1) & (ext^[i] # 0X) DO INC(i) END;
        INC(i);                             (* include the NUL cell *)
        IF nStr >= MaxStrings THEN
          OPM.LogWStr("OPV16: more than 64 string literals"); OPM.LogWLn;
          OPM.noerr := FALSE
        ELSE
          strNode[nStr] := n;
          strLen[nStr] := i;
          n^.conval^.intval := dataEnd;
          INC(dataEnd, i);
          INC(nStr)
        END
      END;
      CollectStrings(n^.left);
      CollectStrings(n^.right);
      CollectStrings(n^.link)
    END
  END CollectStrings;

(* ---- entry points the compiler calls ----------------------------------- *)

  PROCEDURE Init*;
  BEGIN
    dataEnd := 0;
    nofLabels := 0;
    exitLabel := 0;
    curParams := 0; curLocals := 0;
    inProc := FALSE;
    (* OPM.Write targets R[currFile]; OPC.Init used to be what selected the body
       file, and it is not called for model D. Without this line the assembly
       goes to the header stream and the .asm stays empty. *)
    OPM.currFile := OPM.BodyFile
  END Init;

  (* voc's C backend lets the C compiler place module-level variables, so their
     obj^.adr is 0. A word-addressed target places them itself: in-order over
     the declaration tree, one cell per variable, from DS offset 0. *)
  PROCEDURE AdrAndSize*(topScope: OPT.Object);
    VAR k: INTEGER;
  BEGIN
    ASSERT(OPT.inttyp # NIL);
    dataEnd := 0;
    WalkModule(topScope^.right);
    varEnd := dataEnd;
    nDesc := 0;
    ScanTypes(topScope^.right);
    FOR k := 0 TO nDesc - 1 DO
      descAdr[k] := dataEnd;
      (* descriptor: [size, base descriptor, pointer bitmap words...] *)
      INC(dataEnd, 2 + descWords[k])
    END
  END AdrAndSize;

  PROCEDURE Module*(prog: OPT.Node);
    VAR i, j, k: INTEGER; v: LONGINT;
  BEGIN
    nStr := 0;
    CollectStrings(prog);
    Line0("; ood16 OPV16 - generated, do not edit");
    OPM.WriteString("; ood16 module "); WriteName(OPT.SelfName); OPM.WriteLn;
    OPM.WriteString("; ood16 datacells "); OPM.WriteInt(dataEnd); OPM.WriteLn;
    Line0(".org 0");
    WriteName(OPT.SelfName); OPM.WriteString("_body:"); OPM.WriteLn;
    moduleEnd := NewLabel();
    LineImm("LDI", 0);
    Line2("MOV", ZERO, R0);   (* the zero register, once per module *)
    IF OPM.mainprog IN OPM.Options THEN
      (* the entry module: run the body and halt *)
      Stat(prog);
      Label(moduleEnd);
      Line0("HLT")
    ELSE
      (* a library body is called by the linker before the entry body, so it
         needs a frame and a return instead of a halt *)
      curParams := 0; curLocals := 0; inProc := TRUE;
      Prologue(0);
      Stat(prog);
      Label(moduleEnd);
      Epilogue;
      inProc := FALSE
    END;
    EmitDecls(prog^.left);
    (* static data: the linker collects this block and places it at this
       module's base *)
    IF dataEnd > 0 THEN
      Line0("; ood16 data begin");
      i := 0;
      WHILE i < varEnd DO Line0(".word 0"); INC(i) END;
      i := 0;
      WHILE i < nDesc DO
        OPM.WriteString(".word "); OPM.WriteInt(descSize[i]); OPM.WriteLn;
        OPM.WriteString(".word ");
        IF descBase[i] # NIL THEN
          k := DescOf(descBase[i]);
          IF k >= 0 THEN
            WriteName(OPT.SelfName); OPM.WriteString("_D+"); OPM.WriteInt(descAdr[k])
          ELSE OPM.WriteInt(0)
          END
        ELSE OPM.WriteInt(0)
        END;
        OPM.WriteLn;
        k := 0;
        WHILE k < descWords[i] DO
          v := descBits[i, k];
          IF v < 0 THEN v := v + 10000H END;   (* & is Boolean in Oberon *)
          OPM.WriteString(".word "); OPM.WriteInt(v); OPM.WriteLn;
          INC(k)
        END;
        INC(i)
      END;
      i := 0;
      WHILE i < nStr DO
        j := 0;
        WHILE j < strLen[i] DO
          OPM.WriteString(".word ");
          OPM.WriteInt(ORD(strNode[i]^.conval^.ext^[j]));
          OPM.WriteLn;
          INC(j)
        END;
        INC(i)
      END;
      Line0("; ood16 data end")
    END
  END Module;

END OPV16.
