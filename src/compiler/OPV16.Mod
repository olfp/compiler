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
     integer and BOOLEAN constants.
   Everything else reports "OPV16: unsupported" and fails the compile, so a
   construct cannot half-emit.

   Code shape: an accumulator in R0 with the evaluation stack on the hardware
   stack (R13). A binary operation evaluates the left operand into R0, pushes
   it, evaluates the right operand into R0, pops the left into R1 and applies
   the two-operand ALU form.

   ISA rules that shape every emission here (doc/Deep16-Arch.md):
     - LDI writes R0 only, and one LDI cannot reach 0x4000-0xBFFF, so LoadConst
       composes the unreachable quarter from the low 14 bits plus OR;
     - ADD/SUB/MUL are two-operand, so a third address needs a MOV;
     - every branch and register jump is delayed, so Branch/Jump always write a
       slot (NOP until slots are scheduled);
     - ADD/SUB/CMP take a literal immediate, but OR/XOR/TBC/TBS take a *bit
       index*; NOT uses "XOR R0, 0" for that reason;
     - LD/ST take a 5-bit signed offset, so they are used with offset 0 and a
       register that already holds the address.
*)

  IMPORT OPT, OPM, OPS;

  CONST
    R0 = 0; R1 = 1; R2 = 2; R3 = 3; SP = 13;

  VAR
    dataEnd: LONGINT;    (* cells reserved for module-level variables *)
    nofLabels: INTEGER;  (* label counter *)
    exitLabel: INTEGER;  (* target of EXIT, 0 when no loop is open *)

(* ---- output ------------------------------------------------------------ *)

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

  PROCEDURE Label(l: INTEGER);
  BEGIN OPM.Write("L"); OPM.WriteInt(l); OPM.WriteString(":"); OPM.WriteLn
  END Label;

  (* A delayed branch: the slot executes before the transfer. The traversal
     does not schedule work into slots yet, so the slot is a NOP. *)
  PROCEDURE Branch(cond: ARRAY OF CHAR; l: INTEGER);
  BEGIN
    OPM.WriteString(cond); OPM.WriteString(" L"); OPM.WriteInt(l); OPM.WriteLn;
    Line0("NOP")
  END Branch;

  (* There is no unconditional relative branch: all eight type3 codes are
     conditional, and CMP R0,R0 always sets Z. *)
  PROCEDURE Jump(l: INTEGER);
  BEGIN
    Line2("CMP", R0, R0);
    Branch("JZ", l)
  END Jump;

  (* R0 := 1 when `cond` holds, else 0. The flags must come from the CMP that
     immediately precedes this call - LDI and MOV both set flags, so nothing
     may sit between them and the branch. *)
  PROCEDURE BoolOf(cond: ARRAY OF CHAR);
    VAR t, d: INTEGER;
  BEGIN
    t := NewLabel(); d := NewLabel();
    Branch(cond, t);
    LineImm("LDI", 0);
    Jump(d);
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
    Line2("MOV", R3, a);
    Line2("XOR", R3, b);
    Branch("JN", diff);
    Line2("SUB", a, b);
    Branch("JN", t);
    Jump(f);
    Label(diff);
    Line2Imm("CMP", a, 0);
    Branch("JN", t);
    Label(f);
    LineImm("LDI", 0);
    Jump(e);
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
     destination field. *)
  PROCEDURE LoadConst(r: INTEGER; v: LONGINT);
    VAR x: LONGINT;
  BEGIN
    x := Norm(v);
    IF (x < 4000H) OR (x >= 0C000H) THEN
      LineImm("LWI", x)
    ELSE
      LineImm("LDI", x MOD 4000H);
      IF ((x DIV 4000H) MOD 2) = 1 THEN Line2Imm("OR", R0, 14) END;
      IF (x DIV 8000H) = 1 THEN Line2Imm("OR", R0, 15) END
    END;
    IF r # 0 THEN Line2("MOV", r, R0) END
  END LoadConst;

  PROCEDURE Push(r: INTEGER);
  BEGIN Line2Imm("SUB", SP, 1); Line3("ST", r, SP, 0)
  END Push;

  PROCEDURE Pop(r: INTEGER);
  BEGIN Line3("LD", r, SP, 0); Line2Imm("ADD", SP, 1)
  END Pop;

(* ---- expressions ------------------------------------------------------- *)

  PROCEDURE Expr(n: OPT.Node);
    VAR l, r: OPT.Node;
  BEGIN
    ASSERT(n # NIL);
    CASE n^.class OF
    | OPT.Nconst:
        LoadConst(R0, OPM.Longint(n^.conval^.intval))
    | OPT.Nvar:
        LoadConst(R2, n^.obj^.adr);
        Line3("LD", R0, R2, 0)
    | OPT.Nmop:
        l := n^.left;
        Expr(l);
        CASE n^.subcl OF
        | OPS.minus: Line1("NEG", R0)
        | OPS.not:   Line2Imm("XOR", R0, 0)   (* XOR imm is a bit index *)
        ELSE Unsupported("unary operator", n)
        END
    | OPT.Ndop:
        l := n^.left; r := n^.right;
        Expr(l); Push(R0); Expr(r); Pop(R1);   (* R1 = left, R0 = right *)
        CASE n^.subcl OF
        | OPS.plus:  Line2("ADD", R0, R1)
        | OPS.times: Line2("MUL", R0, R1)
        | OPS.minus: Line2("SUB", R1, R0); Line2("MOV", R0, R1)
        | OPS.eql:   Line2("CMP", R1, R0); BoolOf("JZ")
        | OPS.neq:   Line2("CMP", R1, R0); BoolOf("JNZ")
        | OPS.lss:   Less(R1, R0)
        | OPS.gtr:   Less(R0, R1)
        | OPS.leq:   Less(R0, R1); Line2Imm("XOR", R0, 0)
        | OPS.geq:   Less(R1, R0); Line2Imm("XOR", R0, 0)
        ELSE Unsupported("binary operator", n)
        END
    ELSE Unsupported("expression", n)
    END
  END Expr;

(* ---- lvalues ----------------------------------------------------------- *)

  PROCEDURE Addr(n: OPT.Node; r: INTEGER);
  BEGIN
    IF n^.class = OPT.Nvar THEN
      LoadConst(r, n^.obj^.adr)
    ELSE
      Unsupported("lvalue", n)
    END
  END Addr;

(* ---- statements -------------------------------------------------------- *)

  PROCEDURE Stat(n: OPT.Node);
    VAR l, endL, nextL, startL, savedExit: INTEGER;
        ifNode: OPT.Node;
  BEGIN
    WHILE (n # NIL) & OPM.noerr DO
      CASE n^.class OF
      | OPT.Nenter:
          IF n^.obj = NIL THEN (* module entry *)
            Stat(n^.right)
          ELSE
            Unsupported("procedure declaration", n)
          END
      | OPT.Ninittd:
      | OPT.Nassign:
          IF n^.subcl = OPT.assign THEN
            Expr(n^.right);
            Push(R0);
            Addr(n^.left, R2);
            Pop(R0);
            Line3("ST", R0, R2, 0)
          ELSE
            Unsupported("assignment form", n)
          END
      | OPT.Nifelse:
          IF n^.subcl = OPT.assertfn THEN
            Unsupported("ASSERT", n)
          ELSE
            ifNode := n^.left;
            endL := NewLabel();
            WHILE ifNode # NIL DO
              nextL := NewLabel();
              Expr(ifNode^.left);
              Line2Imm("CMP", R0, 0);
              Branch("JZ", nextL);
              Stat(ifNode^.right);
              Jump(endL);
              Label(nextL);
              ifNode := ifNode^.link
            END;
            IF n^.right # NIL THEN Stat(n^.right) END;
            Label(endL)
          END
      | OPT.Nwhile:
          startL := NewLabel(); endL := NewLabel();
          savedExit := exitLabel; exitLabel := endL;
          Label(startL);
          Expr(n^.left);
          Line2Imm("CMP", R0, 0);
          Branch("JZ", endL);
          Stat(n^.right);
          Jump(startL);
          Label(endL);
          exitLabel := savedExit
      | OPT.Nrepeat:
          startL := NewLabel(); endL := NewLabel();
          savedExit := exitLabel; exitLabel := endL;
          Label(startL);
          Stat(n^.left);
          Expr(n^.right);
          Line2Imm("CMP", R0, 0);
          Branch("JZ", startL);
          Label(endL);
          exitLabel := savedExit
      | OPT.Nloop:
          startL := NewLabel(); endL := NewLabel();
          savedExit := exitLabel; exitLabel := endL;
          Label(startL);
          Stat(n^.left);
          Jump(startL);
          Label(endL);
          exitLabel := savedExit
      | OPT.Nexit:
          IF exitLabel = 0 THEN
            Unsupported("EXIT outside a loop", n)
          ELSE
            Jump(exitLabel)
          END
      ELSE Unsupported("statement", n)
      END;
      n := n^.link
    END
  END Stat;

(* ---- entry points the compiler calls ----------------------------------- *)

  PROCEDURE Init*;
  BEGIN
    dataEnd := 0;
    nofLabels := 0;
    exitLabel := 0;
    (* OPM.Write targets R[currFile]; OPC.Init used to be what selected the body
       file, and it is not called for model D. Without this line the assembly
       goes to the header stream and the .asm stays empty. *)
    OPM.currFile := OPM.BodyFile
  END Init;

  (* voc's C backend lets the C compiler place module-level variables, so their
     obj^.adr is 0. A word-addressed target places them itself: in-order over
     the declaration tree, one cell per variable, from DS offset 0. *)
  PROCEDURE Walk(o: OPT.Object);
  BEGIN
    IF o # NIL THEN
      Walk(o^.left);
      IF o^.mode = OPT.Var THEN
        OPT.TypSize(o^.typ);
        o^.adr := dataEnd;
        INC(dataEnd, o^.typ^.size)
      END;
      Walk(o^.right)
    END
  END Walk;

  PROCEDURE AdrAndSize*(topScope: OPT.Object);
  BEGIN
    ASSERT(OPT.inttyp # NIL);
    dataEnd := 0;
    Walk(topScope^.right)
  END AdrAndSize;

  PROCEDURE Module*(prog: OPT.Node);
  BEGIN
    Line0("; ood16 OPV16 - generated, do not edit");
    Line0(".org 0");
    Stat(prog);
    Line0("HLT")
  END Module;

END OPV16.
