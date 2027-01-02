/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.CheckerCore

/-!
# Mini-C and the validation of certificates against it: definitions

A small fragment of C as an abstract syntax (`MStmt`): integer variables, assignments,
statements that only cost, conditionals, `while` and `for` loops with tests that are
conjunctions of comparisons. Its meaning is given by `lower`, a translation into the
programs of the certificate checker (`ACmd` without annotations), whose cost semantics is
that of `Language` (via `ACmd.toCmd`): **this definition is the semantics of mini-C**.

The costs of atomic statements and tests are data of the syntax (the cost model of the
analysis); the structure of the program, which variables are written, and the affine values
of assignments and tests are computed here from the syntax.

`validate c s` holds when the program of the certificate `c` is, after removing its
annotations and flattening its sequences (`nf`), the lowering of `s`. The theorem
`MiniC.validated_cost_le` (in `ImperativeOptimization.MiniC`) then bounds the cost of `s`
by the bound of the accepted certificate: the generator of certificates is not trusted.

No mathlib: compiled into the checker program.
-/

namespace ImperativeOptimization.MiniC
open Checker

/-- Integer expressions over the tracked variables. `other` is any other value (a memory
    read, a call result, a value the fragment does not model): unknown. -/
inductive MExp where
  | var (x : Nat)
  | lit (k : Int)
  | add (a b : MExp)
  | sub (a b : MExp)
  | mul (a b : MExp)
  | neg (a : MExp)
  | other
  deriving Repr, DecidableEq

inductive Cmp where
  | lt | le | gt | ge
  deriving Repr, DecidableEq

/-- Tests: comparisons, negations, conjunctions (`and`: `&&` and `a == b` in the test of a
    conditional), disjunctions (`or`: `||` in the test of a conditional); `other` is a test
    the fragment does not model. -/
inductive MCond where
  | cmp (op : Cmp) (a b : MExp)
  | not (c : MCond)
  | and (a b : MCond)
  | or (a b : MCond)
  | other
  deriving Repr, DecidableEq

/-- The operations whose result is described by facts, not by an affine value: quotient
    and remainder by a positive constant, mask by a non-negative constant. (A right shift
    by `k` is written as the quotient by `2^k`.) `sdiv` and `srem` are the quotient and the
    remainder computed in a signed type, which C rounds towards zero: something is known of them
    for a negative operand too (`tdiv_facts`). -/
inductive DivOp where
  | div | rem | and | sdiv | srem
  deriving Repr, DecidableEq

/-- What a store into a variable does to a value, by the variable's type:
    - `exact`: the value itself (a signed type that the integer promotions leave alone: an overflow is
      undefined behaviour; a pointer);
    - `upTo hi`: the value if it lies in `[0, hi]`, and an unknown value otherwise (an unsigned type at least
      as wide as `unsigned int`: C reduces the value modulo `hi + 1`; mini-C does not say to what);
    - `within lo hi`: the value if it lies in `[lo, hi]`, and some value of `[lo, hi]` otherwise (a type of
      limits `lo` and `hi`, such as `char`, `short` or `uint8_t`: C converts the value to that type). -/
inductive StoreTy where
  | exact
  | upTo (hi : Int)
  | within (lo hi : Int)
  deriving DecidableEq, Repr

/-- Statements. `assign w x e` writes the tracked variable `x` (an unknown value if `e` is
    not affine); `cost w` is a statement that writes no tracked variable; the tests of
    `ite`, `while` and `for` cost `w`. A loop test is a conjunction.
    `divStore w x op y c old` is `x = y op c` for a constant `c`: `x` receives a value of
    which only facts are known (see `divOf`). When `y` mentions `x` (`x = x / c`), `old`
    names a scratch variable, not a variable of the source, that first receives `y`. -/
inductive MStmt where
  | skip
  | assign (w x : Nat) (e : MExp)
  | divStore (w x : Nat) (op : DivOp) (y : MExp) (c : Int) (old : Option Nat)
  /-- A store into a variable of the type `ty` (`StoreTy`). -/
  | assignU (w x : Nat) (ty : StoreTy) (e : MExp)
  /-- A call of the function number `f` of the program: each argument `(x, ty, e)` is
      first stored (at no cost: the cost of evaluating the call is that of the statement
      around it) into the variable `x` of the callee's parameter, of the type `ty`;
      then the callee runs. Parameters that are not tracked integers are not
      listed. The callee is the program of function `f` in the certificate file. -/
  | call (f : Nat) (args : List (Nat × StoreTy × MExp))
  | cost (w : Nat)
  | seq (a b : MStmt)
  | ite (w : Nat) (c : MCond) (a b : MStmt)
  | while (w : Nat) (cs : List MCond) (body : MStmt)
  | for_ (init : MStmt) (w : Nat) (cs : List MCond) (inc body : MStmt)
  /-- `s`, then the variables `xs` put back to their values before it: a call of a function
      that may run the caller again, the caller's own locals being its own in C. -/
  | frame (xs : List Nat) (s : MStmt)
  /-- `x = a[e]`: the element `e` of the array number `a`, an array the function does not
      write (an unknown value if `e` is not affine). -/
  | read (w x a : Nat) (e : MExp)
  /-- A trusted assumption (`CROSSCHECK_ASSUME`): the conjunction `cs` holds here. It is no
      code of the source: it costs nothing, and the executions in which it fails stop there,
      so a bound says nothing of them beyond what they cost up to this point. The checker
      program prints every such condition as `ASSUMED`. -/
  | assume (cs : List MCond)
  deriving Repr

def padd (p q : PExp) : PExp := ⟨vadd p.sv q.sv, p.c + q.c⟩
def pscale (k : Int) (p : PExp) : PExp := ⟨vsmul k p.sv, k * p.c⟩

/-- The affine value of an expression, if it is affine. -/
def MExp.affine : MExp → Option PExp
  | .var x => some ⟨unit x, 0⟩
  | .lit k => some ⟨[], k⟩
  | .add a b => do let p ← a.affine; let q ← b.affine; pure (padd p q)
  | .sub a b => do let p ← a.affine; let q ← b.affine; pure (padd p (pscale (-1) q))
  | .neg a => do let p ← a.affine; pure (pscale (-1) p)
  | .mul a b => do
      let p ← a.affine
      let q ← b.affine
      if isZero p.sv then pure (pscale p.c q)
      else if isZero q.sv then pure (pscale q.c p)
      else none
  | .other => none

/-- A test as `g ≤ 0`, if it is a comparison of affine values. -/
def MCond.test : MCond → Option PExp
  | .cmp op a b => do
      let p ← a.affine
      let q ← b.affine
      match op with
      | .lt => pure (padd (padd p (pscale (-1) q)) ⟨[], 1⟩)
      | .le => pure (padd p (pscale (-1) q))
      | .gt => pure (padd (padd q (pscale (-1) p)) ⟨[], 1⟩)
      | .ge => pure (padd q (pscale (-1) p))
  | .not c => do let g ← c.test; pure (padd (pscale (-1) g) ⟨[], 1⟩)
  | .and _ _ => none
  | .or _ _ => none
  | .other => none

/-- Variable `0` is the choice of an unmodelled test, variable `1` the variable that
    statements which only cost write (no assertion mentions it). -/
def choiceVar : Nat := 0
def costVar : Nat := 1

/-- The empty annotations of a lowered program (the checker never sees these). -/
def noSB : SB := SB.const 0

/-- A loop of the checker without annotations (one test: `while`, otherwise `whileAnd`). -/
def loopOf (w : Nat) (gs : List PExp) (body : ACmd) : ACmd :=
  match gs with
  | [g] => .while w g [] ⟨[], 0⟩ 1 0 [] 0 (1, []) noSB body
  | _ => .whileAnd w gs [] ⟨[], 0⟩ 1 0 [] 0 (1, []) noSB body

/-- `a ; b` without annotations. -/
def seqOf (a b : ACmd) : ACmd := .seq a [] noSB noSB b

/-- A test with one guard (`if (g ≤ 0) a else b`), or a test the fragment does not model:
    a choice of `choiceVar`, then `if (choiceVar ≤ 0) a else b`. -/
def condLeaf (w : Nat) (c : MCond) (la lb : ACmd) : ACmd :=
  match c.test with
  | some g => .ite w g noSB noSB la lb
  | none => seqOf (.havoc 0 choiceVar) (.ite w ⟨unit choiceVar, 0⟩ noSB noSB la lb)

/-- The guard `x - y` of an equality `x = y`, written by the exporter as the conjunction
    `x ≤ y ∧ x ≥ y` of two comparisons of the same affine sides; `none` for any other
    conjunction. -/
def MCond.eqTest : MCond → MCond → Option PExp
  | .cmp .le x y, .cmp .ge x' y' => if x = x' ∧ y = y' then (MCond.cmp .le x y).test else none
  | _, _ => none

/-- **The lowering of a test** (jumping code, as compilers lower `&&` and `||`): `a ∧ b`
    tests `a`, then `b` if `a` holds; `a ∨ b` tests `a`, then `b` if `a` fails; the
    negation of a test without a guard of its own exchanges the branches; a comparison is
    one test, a test the fragment does not model a choice. The outer test has weight `w`,
    the others weight 0. An equality `x ≤ y ∧ x ≥ y` is the node `iteEq`, whose meaning is
    these two nested tests but whose else branch is written once. -/
def lowerCond (w : Nat) : MCond → ACmd → ACmd → ACmd
  | .and a b, la, lb =>
    match MCond.eqTest a b with
    | some g => .iteEq w g none (1, []) noSB noSB la lb
    | none => lowerCond w a (lowerCond 0 b la lb) lb
  | .or a b, la, lb => lowerCond w a la (lowerCond 0 b la lb)
  | .not c, la, lb =>
    match (MCond.not c).test with
    | some g => .ite w g noSB noSB la lb
    | none => lowerCond w c lb la
  | .cmp op x y, la, lb => condLeaf w (.cmp op x y) la lb
  | .other, la, lb => condLeaf w .other la lb

/-- `k·a - b + cst`. -/
def linComb (a : PExp) (k : Int) (b : PExp) (cst : Int) : PExp :=
  ⟨vadd (vsmul k a.sv) (vsmul (-1) b.sv), k * a.c - b.c + cst⟩

/-- What is known of `x = y op c`: the facts that hold when `y ≥ 0`, and those that hold
    for every `y`. For `y ≥ 0`: `c·x ≤ y ≤ c·x + c - 1` (quotient), `0 ≤ x ≤ c - 1` and
    `x ≤ y` (remainder), `0 ≤ x ≤ c` and `x ≤ y` (mask). For a negative `y` nothing is
    said of a quotient or a remainder (C rounds towards zero, and a shift of a negative
    value is implementation-defined); a mask by `c ≥ 0` always lies in `[0, c]`. For the
    signed operations and `y < 0`: `y ≤ c·x ≤ y + c - 1` and `x ≤ 0` (quotient), `1 - c ≤ x ≤ 0`
    and `y ≤ x` (remainder). -/
def divFacts (op : DivOp) (x : Nat) (y : PExp) (c : Int) : List PExp × List PExp :=
  let xv : PExp := ⟨unit x, 0⟩
  match op with
  | .div => ([linComb xv c y 0, linComb y 1 ⟨vsmul c xv.sv, 0⟩ (-(c - 1))], [])
  | .rem => ([⟨vsmul (-1) xv.sv, 0⟩, ⟨xv.sv, -(c - 1)⟩, linComb xv 1 y 0], [])
  | .and => ([⟨vsmul (-1) xv.sv, 0⟩, ⟨xv.sv, -c⟩, linComb xv 1 y 0],
             [⟨vsmul (-1) xv.sv, 0⟩, ⟨xv.sv, -c⟩])
  | .sdiv => ([linComb xv c y 0, linComb y 1 ⟨vsmul c xv.sv, 0⟩ (-(c - 1))],
              [⟨xv.sv, 0⟩, linComb y 1 ⟨vsmul c xv.sv, 0⟩ 0, linComb xv c y (-(c - 1))])
  | .srem => ([⟨vsmul (-1) xv.sv, 0⟩, ⟨xv.sv, -(c - 1)⟩, linComb xv 1 y 0],
              [⟨xv.sv, 0⟩, ⟨vsmul (-1) xv.sv, -(c - 1)⟩, linComb y 1 xv 0])

/-- `x := ?` such that the constraints `cs` hold (no constraint: any value). -/
def storeOf (w x : Nat) (cs : List PExp) : ACmd :=
  match cs with
  | [] => .havoc w x
  | _ => .havocC w x cs

/-- `x = y op c` for an affine `y` that does not mention `x`: a test of `y ≥ 0` (of weight
    0: it is not code of the source) selecting the facts. -/
def divOf (w x : Nat) (op : DivOp) (y : PExp) (c : Int) : ACmd :=
  let f := divFacts op x y c
  .ite 0 ⟨vsmul (-1) y.sv, -y.c⟩ noSB noSB (storeOf w x f.1) (storeOf w x f.2)

/-- `lo ≤ x ≤ hi`. -/
def rangeOf (x : Nat) (lo hi : Int) : List PExp := [⟨unit x, -hi⟩, ⟨vsmul (-1) (unit x), lo⟩]

/-- `a` is a constant between `lo` and `hi`. -/
def constIn (a : PExp) (lo hi : Int) : Bool := isZero a.sv && decide (lo ≤ a.c) && decide (a.c ≤ hi)

/-- The store of a value (`none`: unknown) into the variable `x` of the type `ty`. The tests of its range,
    of weight 0, are not code of the source; a constant of the type needs none. -/
def storeTy (w x : Nat) (ty : StoreTy) (a : Option PExp) : ACmd :=
  match ty, a with
  | .exact, some a => .assign w x a
  | .exact, none => .havoc w x
  | .upTo hi, some a =>
      if constIn a 0 hi then .assign w x a else
      .ite 0 ⟨a.sv, a.c - hi⟩ noSB noSB
        (.ite 0 (pscale (-1) a) noSB noSB (.assign w x a) (.havoc w x))
        (.havoc w x)
  | .upTo _, none => .havoc w x
  | .within lo hi, some a =>
      if constIn a lo hi then .assign w x a else
      .ite 0 ⟨a.sv, a.c - hi⟩ noSB noSB
        (.ite 0 ⟨vsmul (-1) a.sv, lo - a.c⟩ noSB noSB (.assign w x a) (.havocC w x (rangeOf x lo hi)))
        (.havocC w x (rangeOf x lo hi))
  | .within lo hi, none => .havocC w x (rangeOf x lo hi)

/-- The store of one argument of a call into the callee's parameter variable. -/
def storeArg (a : Nat × StoreTy × MExp) : ACmd := storeTy 0 a.1 a.2.1 a.2.2.affine

/-- **The semantics of mini-C**, as a program of the checker. `none`: not in the fragment
    (a loop test that is not a conjunction of comparisons). A `for` loop is its
    initialisation followed by a `while` loop whose body is the body and the increment. -/
def lower : MStmt → Option ACmd
  | .skip => some .skip
  | .assign w x e => some (match e.affine with
      | some a => .assign w x a
      | none => .havoc w x)
  | .read w x a e => some (match e.affine with
      | some p => .read w x a p
      | none => .havoc w x)
  | .assignU w x ty e => some (storeTy w x ty e.affine)
  | .call f args =>
      some (args.foldr (fun a acc => seqOf (storeArg a) acc)
        (.call 0 f (args.map (fun a => ⟨unit a.1, 0⟩)) [] [] []))
  | .divStore w x op y c old =>
      if (op = .and ∧ c < 0) ∨ (op ≠ .and ∧ c < 1) then none
      else match y.affine with
        | none => some (.havoc w x)
        | some a => match old with
          | none => if coeff a.sv x = 0 then some (divOf w x op a c) else none
          | some t =>
              if t = x ∨ t = choiceVar ∨ t = costVar then none
              else some (seqOf (.assign 0 t a) (divOf w x op ⟨unit t, 0⟩ c))
  | .cost w => some (.havoc w costVar)
  | .seq a b => do
      let la ← lower a
      let lb ← lower b
      pure (seqOf la lb)
  | .ite w c a b => do
      let la ← lower a
      let lb ← lower b
      pure (lowerCond w c la lb)
  | .while w cs body => do
      let gs ← cs.mapM MCond.test
      let lb ← lower body
      pure (loopOf w gs lb)
  | .for_ init w cs inc body => do
      let li ← lower init
      let gs ← cs.mapM MCond.test
      let lb ← lower body
      let lc ← lower inc
      pure (seqOf li (loopOf w gs (seqOf lb lc)))
  | .frame xs s => do
      let ls ← lower s
      pure (.frame xs ls)
  | .assume cs => do
      let gs ← cs.mapM MCond.test
      pure (.assume 0 gs)

/-! ### Normal form: the program of a certificate without its annotations -/

/-- Trailing zero coefficients are dropped. -/
def trim : List Int → List Int
  | [] => []
  | a :: l => match trim l with
    | [] => if a = 0 then [] else [a]
    | r => a :: r

def canon (p : PExp) : PExp := ⟨trim p.sv, p.c⟩

/-- The tests of a conjunction of atoms `g ≤ 0` (nothing if one is a disequality). -/
def leGs : List Atom → Option (List PExp)
  | [] => some []
  | .le g :: as => (leGs as).map (g :: ·)
  | .ne _ :: _ => none

/-- An atom with its expression in canonical form. -/
def canonAtom : Atom → Atom
  | .le g => .le (canon g)
  | .ne a => .ne (canon a)

/-- `a ; b` for programs in normal form (right-nested, without `skip`). -/
def app : ACmd → ACmd → ACmd
  | .skip, b => b
  | .seq x _ _ _ rest, b => .seq x [] noSB noSB (app rest b)
  | a, .skip => a
  | a, b => .seq a [] noSB noSB b

/-- The normal form: annotations replaced by fixed values, `weaken` and `dead` removed
    (they do not change the program), sequences flattened, `skip` removed, affine
    expressions without trailing zeros, and a test of weight 0 whose branches have the same
    normal form removed. -/
def nf : ACmd → ACmd
  | .skip => .skip
  | .assign w x a => .assign w x (canon a)
  | .havoc w x => .havoc w x
  | .havocC w x cs => .havocC w x (cs.map canon)
  | .assume w cs => .assume w (cs.map canon)
  | .seq a _ _ _ b => app (nf a) (nf b)
  | .ite w g _ _ a b =>
      -- a test of weight 0 between two copies of the same program is no test (a loop
      -- certified once per case of its entry: `if (g) L₁ else L₂`, `L₁`, `L₂` with
      -- different annotations)
      if w = 0 ∧ nf a = nf b then nf a else .ite w (canon g) noSB noSB (nf a) (nf b)
  | .iteEq w g _ _ _ _ a b => .iteEq w (canon g) none (1, []) noSB noSB (nf a) (nf b)
  | .while w g _ _ _ _ _ _ _ _ b => .while w (canon g) [] ⟨[], 0⟩ 1 0 [] 0 (1, []) noSB (nf b)
  | .whileAnd w gs _ _ _ _ _ _ _ _ b =>
      .whileAnd w (gs.map canon) [] ⟨[], 0⟩ 1 0 [] 0 (1, []) noSB (nf b)
  | .whileP w test _ _ _ _ _ _ _ _ _ _ _ b =>
      -- a conjunction of tests `g ≤ 0`: the loop that mini-C lowers; otherwise the loop with
      -- its test in canonical form. The tree of tests of weight 0 that picks the case is a
      -- conditional of weight 0 (`nf` of `ite`), so copies of the same body are one.
      match test with
      | [A] => match leGs A with
        | some gs => loopOf w (gs.map canon) (nf b)
        | none => .whileP w [A.map canonAtom] [] [] 1 0 [] 0 [] [] [] .leaf noSB (nf b)
      | _ => .whileP w (test.map (·.map canonAtom)) [] [] 1 0 [] 0 [] [] [] .leaf noSB (nf b)
  | .weaken _ _ _ _ _ c => nf c
  | .dead _ c => nf c
  | .call w f inst _ _ _ => .call w f (inst.map canon) [] [] []
  | .frame xs c => .frame xs (nf c)
  | .read w x a e => .read w x a (canon e)

/-- The statements of `p` (a normal form: a right-nested sequence without `skip`) begin
    the sequence `c`: what follows them. -/
def dropPrefix : ACmd → ACmd → Option ACmd
  | .skip, c => some c
  | .seq h _ _ _ p, .seq h' _ _ _ c => if h = h' then dropPrefix p c else none
  | h, .seq h' _ _ _ c => if h = h' then some c else none
  | _, _ => none

/-- **The program of a certificate against the lowering of the source**, both in normal
    form: equal, except that a call `call 0 f` of the source may appear in the certificate
    as the normal form of the body of function `f` (`bs[f]`), **inlined** (a callee
    certified again in its calling context). The tests, weights and statements other than
    calls must be the same. -/
def vmatch (bs : List (Option ACmd)) : ACmd → ACmd → Bool
  | c, .seq x m B₁ B₂ rest =>
      (match c with
       | .seq y _ _ _ c' => vmatch bs y x && vmatch bs c' rest
       | _ => false) ||
      (match x with
       | .call 0 f _ _ _ _ =>
           match bs[f]? with
           | some (some bf) =>
               match dropPrefix (nf bf) c with
               | some c' => vmatch bs c' rest
               | none => false
           | _ => false
       | _ => false) ||
      decide (c = .seq x m B₁ B₂ rest)
  | c, .call w f i p u uc =>
      decide (c = .call w f i p u uc) ||
      (w == 0 && match bs[f]? with
        | some (some bf) => decide (c = nf bf)
        | _ => false)
  | c, .ite w g _ _ a b =>
      match c with
      | .ite w' g' _ _ a' b' => w == w' && decide (g = g') && vmatch bs a' a && vmatch bs b' b
      | _ => false
  | c, .iteEq w g sg sc B₁ B₂ a b =>
      match c with
      | .iteEq w' g' _ _ _ _ a' b' => w == w' && decide (g = g') && vmatch bs a' a && vmatch bs b' b
      | _ => decide (c = .iteEq w g sg sc B₁ B₂ a b)
  | c, .while w g inv pot dd k kl j pc Wb body =>
      match c with
      | .while w' g' _ _ _ _ _ _ _ _ body' => w == w' && decide (g = g') && vmatch bs body' body
      | _ => decide (c = .while w g inv pot dd k kl j pc Wb body)
  | c, .whileAnd w gs inv pot dd k kl j pc Wb body =>
      match c with
      | .whileAnd w' gs' _ _ _ _ _ _ _ _ body' => w == w' && decide (gs = gs') && vmatch bs body' body
      | _ => decide (c = .whileAnd w gs inv pot dd k kl j pc Wb body)
  | c, d => decide (c = d)

/-- The program of the certificate `c` is the lowering of the mini-C statement `s`, up to
    calls inlined from the functions `bs` of the certificate file (`vmatch`). -/
def validate (bs : List (Option ACmd)) (c : ACmd) (s : MStmt) : Bool :=
  match lower s with
  | some d => vmatch bs (nf c) (nf d)
  | none => false

end ImperativeOptimization.MiniC
