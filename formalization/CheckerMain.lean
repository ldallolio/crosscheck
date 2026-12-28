/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.JsonCore
import ImperativeOptimization.CheckerCore
import ImperativeOptimization.PotCheckerCore
import ImperativeOptimization.MiniCCore
import ImperativeOptimization.MiniCJumpCore
import ImperativeOptimization.GraphCore
import ImperativeOptimization.ResponseCore
import ImperativeOptimization.CyclesCore
import ImperativeOptimization.ThumbCore
import ImperativeOptimization.ThumbDataCore
import ImperativeOptimization.ElfCore

/-!
# `crosscheck-check`: the certificate checker as a program

Reads cost certificates in JSON (format: `docs/certificate-format.md`), converts each
into the Lean type `Checker.ACmd`, and runs the verified function `Checker.check` on it.
`Checker.check_sound` (in `ImperativeOptimization.Checker`, which proves properties of the
definitions in `CheckerCore`) states what an accepted certificate guarantees.

What is trusted here, besides Lean's compiler and runtime: only this file's conversion
from JSON to `ACmd`. A wrong conversion can make the checker examine a different
certificate than the one in the file, never accept an invalid one; `--print` shows the
certificate as it was understood.

A function may also carry its source program in mini-C (`"source"`, the fragment
`MiniC.MStmt`); the checker then runs the verified `MiniC.validate`, and prints
`VALIDATED` when the certificate's program is the lowering of the source (theorem
`MiniC.validated_sound`: the bound then holds for the source program), where a call of the
source may appear as the body of the callee's certificate, inlined (`MiniC.vmatch`). The conversion of
the source from JSON is trusted in the same way. A source with early exits or `switch`
(`"jsource"`, the fragment `MiniC.JStmt`, with its return flag) is validated by the
verified `MiniC.validateJ`, which eliminates the jumps itself; the checker also requires
that no function body that the function can call (those before it) reads or writes the
source's ghost variables (`MiniC.quietCmd`), as theorem `MiniC.validatedJ_sound` does (for
contracts this is assumed).

A program may also carry response-time claims (`"responses"`): a function (the task)
preempted by interrupt handlers (functions of the same program) with minimum inter-arrival
times and per-activation overheads, which are assumed. The checker requires the task and
handlers to be accepted with constant bounds and runs the verified `Interrupts.rtaHolds`
(theorem `Interrupts.rtaHolds_sound`).

A file with `"format": "crosscheck-cycles"` holds cycle certificates of binary
control-flow graphs instead (`ImperativeOptimization.Cycles.Graph`, `ImperativeOptimization.Cycles.Cert`; format in
`docs/certificate-format.md`): the checker runs the verified `ImperativeOptimization.Cycles.checkProgram`
(theorem `Cycles.program_sound`: every completed run of each function, whose edge counts
satisfy the function's rows, costs at most its claimed bound). The graphs, weights and rows
are trusted: they are the producer's description of the machine code, its timing and its
loop bounds.

A file with `"format": "crosscheck-binary-cycles"` holds the machine code itself (Cortex-M0,
`Thumb.Code`) with, per function, its entry, the addresses of its instructions, its loop
rows on pairs of addresses and a certificate: the checker builds the graphs from the code
with the verified decoder and runs `Thumb.checkBinary` (theorem `Thumb.binary_sound`: every
run of the machine code, in the semantics of `Thumb`, on which the rows hold, costs at most
the bound). Version 2 of the format may add, per function, loop certificates on the
machine code (`"loops"`, `"kinds"`, `"inv"` with optional further disjuncts `"alt"` and their
targets `"pick"`, `"proofs"`, a precondition on `r0`-`r7` `"pre"` with the proofs of the
obligations of the calls `"call_proofs"`, and `"abi"` for the program): the
checker then also runs `Thumb.checkData` (theorem `ThumbData.data_sound`: the rows of the
certified loops hold on every run of the data semantics, so only the rows left in `"rows"`
are trusted). The rows of the certified loops are generated here by `Thumb.loopRow`, and
the graphs are built with them. `--decode FILE` prints the decoding of the addresses listed in FILE (for
differential tests of the decoder).

`--elf FILE` (with certificates on machine code): the certificate's code is first compared with
the ELF file it was made from (`ImperativeOptimization.Elf.check`: the file read as
`benchmarks/cycles/m0.py` reads it, an executable at its addresses or a relocatable object
linked by the checker; every halfword, and the entry of every function against its symbol); a
difference rejects the certificate. Without it, that the code is the binary's is trusted.

Exit status: 0 if every certificate is accepted, 1 if one is rejected, 2 on a malformed
input.
-/

open ImperativeOptimization.JsonCore ImperativeOptimization.Checker ImperativeOptimization.MiniC ImperativeOptimization.Interrupts

namespace CheckerMain

def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing field '{k}'"

def getNat (j : Json) (k : String) : Except String Nat := do
  let v ← field j k
  match v.getInt? with
  | .ok n => if n < 0 then .error s!"field '{k}' must be a natural number" else .ok n.toNat
  | .error _ => .error s!"field '{k}' must be an integer"

def getInt (j : Json) (k : String) : Except String Int := do
  let v ← field j k
  match v.getInt? with
  | .ok n => .ok n
  | .error _ => .error s!"field '{k}' must be an integer"

def intList (j : Json) (what : String) : Except String (List Int) := do
  let arr ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw s!"{what} must be an array of integers"
  arr.toList.mapM fun x => match x.getInt? with
    | .ok n => pure n
    | .error _ => throw s!"{what} must be an array of integers"

def natList (j : Json) (what : String) : Except String (List Nat) := do
  let l ← intList j what
  l.mapM fun n => if n < 0 then throw s!"{what} must contain natural numbers" else pure n.toNat

def optIntList (j : Json) (k : String) : Except String (List Int) :=
  match j.getObjVal? k with
  | .ok v => intList v k
  | .error _ => .ok []

def parsePExp (j : Json) : Except String PExp := do
  pure ⟨← optIntList j "sv", ← getInt j "c"⟩

def parseLin (j : Json) : Except String Lin := do
  pure ⟨← optIntList j "sv", ← optIntList j "lv", ← getInt j "c"⟩

def parseArr {α : Type} (j : Json) (k : String) (f : Json → Except String α) :
    Except String (List α) := do
  let v ← field j k
  let arr ← match v.getArr? with
    | .ok a => pure a
    | .error _ => throw s!"field '{k}' must be an array"
  arr.toList.mapM f

def parseFarkas (j : Json) : Except String (Nat × List Nat) := do
  pure (← getNat j "mu", ← natList (← field j "lam") "lam")

/-- A bound: a natural number (constant) or `{c, co}` (symbolic). -/
def parseSBv (v : Json) (what : String) : Except String SB := do
  match v.getInt? with
  | .ok n => if n < 0 then throw s!"{what} must be non-negative" else pure (SB.const n.toNat)
  | .error _ =>
    let c ← getNat v "c"
    let co ← match v.getObjVal? "co" with
      | .ok a => natList a "co"
      | .error _ => pure []
    -- quadratic terms `[a, i, j]`: a * max(0, γi) * max(0, γj) (optional)
    let q ← match v.getObjVal? "q" with
      | .ok a => do
          let ts ← match a.getArr? with
            | .ok ts => pure ts
            | .error _ => throw "field 'q' must be an array"
          ts.toList.mapM fun t => do
            match ← natList t "q" with
            | [x, i, k] => pure (x, i, k)
            | _ => throw "each quadratic term must be [a, i, j]"
      | .error _ => pure []
    pure ⟨c, co, q⟩

def getSB (j : Json) (k : String) : Except String SB := do parseSBv (← field j k) k

def optNatList (j : Json) (k : String) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .ok v => natList v k
  | .error _ => .ok []

/-- An optional field: a `PExp`, a Boolean (default `true`), a Farkas certificate (default
    none: `(1, [])`, which proves nothing). -/
def optPExp (j : Json) (k : String) : Except String (Option PExp) :=
  match j.getObjVal? k with
  | .ok v => do pure (some (← parsePExp v))
  | .error _ => .ok none

def optBool (j : Json) (k : String) : Except String Bool :=
  match j.getObjVal? k with
  | .ok v => v.getBool?
  | .error _ => .ok true

/-- An optional sign (`iteEq`): absent is `none`. -/
def optSign (j : Json) (k : String) : Except String (Option Bool) :=
  match j.getObjVal? k with
  | .ok v => some <$> v.getBool?
  | .error _ => .ok none

def optFarkas (j : Json) (k : String) : Except String (Nat × List Nat) :=
  match j.getObjVal? k with
  | .ok v => parseFarkas v
  | .error _ => .ok (1, [])

/-- A JSON array, each element read by `f`. -/
def arrOf {α : Type} (v : Json) (what : String) (f : Json → Except String α) :
    Except String (List α) := do
  let arr ← match v.getArr? with
    | .ok a => pure a
    | .error _ => throw s!"{what} must be an array"
  arr.toList.mapM f

/-- An atom of a loop test: `{"le": e}` (`e ≤ 0`) or `{"ne": e}` (`e ≠ 0`). -/
def parseAtom (j : Json) : Except String Atom :=
  match j.getObjVal? "le", j.getObjVal? "ne" with
  | .ok g, .error _ => do pure (.le (← parsePExp g))
  | .error _, .ok a => do pure (.ne (← parsePExp a))
  | _, _ => .error "an atom is {\"le\": e} or {\"ne\": e}"

/-- The shape of the tree of tests of a loop with cases: `"leaf"` or `{"split": [t, f]}`. -/
partial def parseShape (j : Json) : Except String Shape :=
  match j.getStr? with
  | .ok "leaf" => .ok .leaf
  | .ok _ => .error "a shape is \"leaf\" or {\"split\": [t, f]}"
  | .error _ => do
      let ts ← arrOf (← field j "split") "field 'split'" parseShape
      match ts with
      | [t, f] => pure (.split t f)
      | _ => throw "field 'split' must have two shapes"

/-- The annotations of one case of a loop with cases. -/
def parsePCase (j : Json) : Except String PCase := do
  pure ⟨← parsePExp (← field j "pot"), ← parseArr j "F" parseLin,
    ← parseArr j "fCerts" (fun v => arrOf v "a list of certificates" parseFarkas),
    ← parseFarkas (← field j "posCert"), ← parseFarkas (← field j "entry")⟩

partial def parseCmd (j : Json) : Except String ACmd := do
  let node ← match (← field j "node").getStr? with
    | .ok s => pure s
    | .error _ => throw "field 'node' must be a string"
  match node with
  | "skip" => pure .skip
  | "assign" => pure (.assign (← getNat j "w") (← getNat j "x") (← parsePExp (← field j "a")))
  | "havoc" => pure (.havoc (← getNat j "w") (← getNat j "x"))
  | "read" => pure (.read (← getNat j "w") (← getNat j "x") (← getNat j "a") (← parsePExp (← field j "e")))
  | "havocC" => pure (.havocC (← getNat j "w") (← getNat j "x") (← parseArr j "cs" parsePExp))
  | "assume" => pure (.assume (← getNat j "w") (← parseArr j "cs" parsePExp))
  | "seq" =>
      pure (.seq (← parseCmd (← field j "c1")) (← parseArr j "mid" parseLin)
        (← getSB j "B1") (← getSB j "B2") (← parseCmd (← field j "c2")))
  | "ite" =>
      pure (.ite (← getNat j "w") (← parsePExp (← field j "g")) (← getSB j "B1")
        (← getSB j "B2") (← parseCmd (← field j "c1")) (← parseCmd (← field j "c2")))
  | "iteEq" =>
      pure (.iteEq (← getNat j "w") (← parsePExp (← field j "g")) (← optSign j "sgn")
        (← optFarkas j "sgnCert") (← getSB j "B1") (← getSB j "B2")
        (← parseCmd (← field j "c1")) (← parseCmd (← field j "c2")))
  | "while" =>
      pure (.while (← getNat j "w") (← parsePExp (← field j "g")) (← parseArr j "inv" parseLin)
        (← parsePExp (← field j "pot")) (← getNat j "d") (← getInt j "k") (← optNatList j "kl")
        (← getNat j "j") (← parseFarkas (← field j "posCert")) (← getSB j "Wb")
        (← parseCmd (← field j "body")))
  | "whileAnd" =>
      pure (.whileAnd (← getNat j "w") (← parseArr j "gs" parsePExp) (← parseArr j "inv" parseLin)
        (← parsePExp (← field j "pot")) (← getNat j "d") (← getInt j "k") (← optNatList j "kl")
        (← getNat j "j") (← parseFarkas (← field j "posCert")) (← getSB j "Wb")
        (← parseCmd (← field j "body")))
  | "whileGeo" =>
      pure (.whileGeo (← (← field j "up").getBool?) (← getNat j "w") (← parseArr j "gs" parsePExp)
        (← parseArr j "inv" parseLin) (← parsePExp (← field j "pot")) (← getNat j "a")
        (← getNat j "c") (← getInt j "k") (← getNat j "j") (← parseFarkas (← field j "cert"))
        (← getSB j "Wb") (← parseCmd (← field j "body")))
  | "whileUp" =>
      pure (.whileUp (← getNat j "w") (← parseArr j "gs" parsePExp) (← parseArr j "inv" parseLin)
        (← parsePExp (← field j "pot")) (← getNat j "d") (← getInt j "k")
        (← getNat j "j") (← parseFarkas (← field j "posCert")) (← getSB j "Wb")
        (← parseCmd (← field j "body")))
  | "whileP" =>
      pure (.whileP (← getNat j "w")
        (← parseArr j "test" (fun v => arrOf v "a conjunction of atoms" parseAtom))
        (← parseArr j "inv" parseLin) (← parseArr j "cases" parsePCase) (← getNat j "d")
        (← getInt j "k") (← optNatList j "kl") (← getNat j "j")
        (← parseArr j "entryInv" parseFarkas) (← parseArr j "E" parseLin)
        (← parseArr j "exitCerts" (fun v => arrOf v "a list of certificates" parseFarkas))
        (← parseShape (← field j "shape")) (← getSB j "Wb") (← parseCmd (← field j "body")))
  | "weaken" =>
      pure (.weaken (← parseArr j "P" parseLin) (← parseArr j "preCerts" parseFarkas)
        (← getSB j "B") (← parseArr j "Q" parseLin) (← parseArr j "postCerts" parseFarkas)
        (← parseCmd (← field j "c")))
  | "dead" => pure (.dead (← parseFarkas (← field j "cert")) (← parseCmd (← field j "c")))
  | "call" =>
      pure (.call (← getNat j "w") (← getNat j "f") (← parseArr j "inst" parsePExp)
        (← parseArr j "preCerts" parseFarkas) (← parseArr j "ubs" (fun v => parseSBv v "ubs"))
        (← parseArr j "ubCerts" parseFarkas))
  | other => throw s!"unknown node '{other}'"

/-! ### Mini-C sources -/

def strField (j : Json) (k : String) : Except String String := do
  match (← field j k).getStr? with
  | .ok s => pure s
  | .error _ => throw s!"field '{k}' must be a string"

partial def parseMExp (j : Json) : Except String MExp := do
  match ← strField j "e" with
  | "var" => pure (.var (← getNat j "x"))
  | "lit" => pure (.lit (← getInt j "k"))
  | "add" => pure (.add (← parseMExp (← field j "a")) (← parseMExp (← field j "b")))
  | "sub" => pure (.sub (← parseMExp (← field j "a")) (← parseMExp (← field j "b")))
  | "mul" => pure (.mul (← parseMExp (← field j "a")) (← parseMExp (← field j "b")))
  | "neg" => pure (.neg (← parseMExp (← field j "a")))
  | "other" => pure .other
  | o => throw s!"unknown expression '{o}'"

partial def parseMCond (j : Json) : Except String MCond := do
  match ← strField j "c" with
  | "cmp" =>
    let op ← match ← strField j "op" with
      | "<" => pure Cmp.lt
      | "<=" => pure Cmp.le
      | ">" => pure Cmp.gt
      | ">=" => pure Cmp.ge
      | o => throw s!"unknown comparison '{o}'"
    pure (.cmp op (← parseMExp (← field j "a")) (← parseMExp (← field j "b")))
  | "not" => pure (.not (← parseMCond (← field j "a")))
  | "and" => pure (.and (← parseMCond (← field j "a")) (← parseMCond (← field j "b")))
  | "or" => pure (.or (← parseMCond (← field j "a")) (← parseMCond (← field j "b")))
  | "other" => pure .other
  | o => throw s!"unknown test '{o}'"

/-- Statements; `"seq"` takes a list `ss` (nested to the right). -/
partial def parseMStmt (j : Json) : Except String MStmt := do
  match ← strField j "s" with
  | "skip" => pure .skip
  | "assign" => pure (.assign (← getNat j "w") (← getNat j "x") (← parseMExp (← field j "e")))
  | "cost" => pure (.cost (← getNat j "w"))
  | "call" =>
    let args ← parseArr j "args" (fun a => do
      let hi ← match a.getObjVal? "hi" with
        | .ok v => match v.getInt? with
          | .ok n => pure (some n)
          | .error e => throw e
        | .error _ => pure none
      pure ((← getNat a "x"), hi, (← parseMExp (← field a "e"))))
    pure (.call (← getNat j "f") args)
  | "frame" => pure (.frame (← natList (← field j "xs") "xs") (← parseMStmt (← field j "body")))
  | "read" => pure (.read (← getNat j "w") (← getNat j "x") (← getNat j "a") (← parseMExp (← field j "e")))
  | "assume" => pure (.assume (← parseArr j "cs" parseMCond))
  | "assignU" =>
    pure (.assignU (← getNat j "w") (← getNat j "x") (← getInt j "hi") (← parseMExp (← field j "e")))
  | "div" =>
    let op ← match ← strField j "op" with
      | "div" => pure DivOp.div
      | "rem" => pure DivOp.rem
      | "and" => pure DivOp.and
      | o => throw s!"unknown operation '{o}'"
    let old ← match j.getObjVal? "old" with
      | .ok v => match v.getNat? with
        | .ok n => pure (some n)
        | .error e => throw e
      | .error _ => pure none
    pure (.divStore (← getNat j "w") (← getNat j "x") op (← parseMExp (← field j "y"))
      (← getInt j "c") old)
  | "seq" =>
    let ss ← parseArr j "ss" parseMStmt
    pure (ss.foldr (fun a b => match b with
      | .skip => a
      | _ => .seq a b) .skip)
  | "if" =>
    pure (.ite (← getNat j "w") (← parseMCond (← field j "c")) (← parseMStmt (← field j "a"))
      (← parseMStmt (← field j "b")))
  | "while" =>
    pure (.while (← getNat j "w") (← parseArr j "cs" parseMCond) (← parseMStmt (← field j "body")))
  | "for" =>
    pure (.for_ (← parseMStmt (← field j "init")) (← getNat j "w") (← parseArr j "cs" parseMCond)
      (← parseMStmt (← field j "inc")) (← parseMStmt (← field j "body")))
  | o => throw s!"unknown statement '{o}'"


def optNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok v => match v.getNat? with
    | .ok n => pure (some n)
    | .error e => throw e
  | .error _ => pure none

/-- Statements with jumps (`MiniC.JStmt`); `"seq"` takes a list `js`. -/
partial def parseJStmt (j : Json) : Except String JStmt := do
  match ← strField j "j" with
  | "basic" => pure (.basic (← parseMStmt (← field j "s")))
  | "seq" =>
    let ss ← parseArr j "js" parseJStmt
    match ss.reverse with
    | [] => pure (.basic .skip)
    | last :: rest => pure (rest.foldl (fun acc a => .seq a acc) last)
  | "if" =>
    pure (.ite (← getNat j "w") (← parseMCond (← field j "c")) (← parseJStmt (← field j "a"))
      (← parseJStmt (← field j "b")))
  | "loop" =>
    let inc ← match j.getObjVal? "inc" with
      | .ok v => some <$> parseMStmt v
      | .error _ => pure none
    pure (.loop (← getNat j "w") (← parseArr j "cs" parseMCond) (← parseJStmt (← field j "body"))
      inc (← optNat j "fb") (← optNat j "fc"))
  | "break" => pure (.brk (← getNat j "w"))
  | "continue" => pure (.cont (← getNat j "w"))
  | "return" => pure (.ret (← parseMStmt (← field j "s")))
  | "switch" => pure (.switch (← getNat j "w") (← getNat j "sc") (← parseArr j "groups" parseJStmt))
  | "do" =>
    pure (.doLoop (← getNat j "w") (← parseArr j "cs" parseMCond) (← parseJStmt (← field j "body"))
      (← optNat j "fb") (← optNat j "fc"))
  | o => throw s!"unknown statement '{o}'"

/-- A source: plain mini-C, or mini-C with jumps and its return flag. -/
inductive Source where
  | plain (s : MStmt)
  | jumps (r : Nat) (j : JStmt)

/-! The conditions a source assumes (`CROSSCHECK_ASSUME`), printed as `ASSUMED`: the bounds hold
for the executions in which they hold. -/

partial def assumesM : MStmt → List (List MCond)
  | .assume cs => [cs]
  | .seq a b | .ite _ _ a b => assumesM a ++ assumesM b
  | .while _ _ b | .frame _ b => assumesM b
  | .for_ a _ _ c b => assumesM a ++ assumesM b ++ assumesM c
  | _ => []

partial def assumesJ : JStmt → List (List MCond)
  | .basic s | .ret s => assumesM s
  | .seq a b | .ite _ _ a b => assumesJ a ++ assumesJ b
  | .loop _ _ b inc _ _ => assumesJ b ++ (inc.map assumesM).getD []
  | .switch _ _ gs | .fall gs => (gs.map assumesJ).flatten
  | .doLoop _ _ b _ _ => assumesJ b
  | .brk _ | .cont _ => []

/-- The same of a program certificate's body. -/
partial def assumesA : ACmd → List (List PExp)
  | .assume _ cs => [cs]
  | .seq a _ _ _ b | .ite _ _ _ _ a b | .iteEq _ _ _ _ _ _ a b => assumesA a ++ assumesA b
  | .while _ _ _ _ _ _ _ _ _ _ b | .whileAnd _ _ _ _ _ _ _ _ _ _ b | .whileGeo _ _ _ _ _ _ _ _ _ _ _ b
  | .whileUp _ _ _ _ _ _ _ _ _ b
  | .whileP _ _ _ _ _ _ _ _ _ _ _ _ _ b | .weaken _ _ _ _ _ b | .dead _ b | .frame _ b => assumesA b
  | _ => []

partial def showMExp (vars : List String) : MExp → String
  | .var x => vars.getD x s!"x{x}"
  | .lit k => toString k
  | .add a b => s!"({showMExp vars a} + {showMExp vars b})"
  | .sub a b => s!"({showMExp vars a} - {showMExp vars b})"
  | .mul a b => s!"({showMExp vars a} * {showMExp vars b})"
  | .neg a => s!"-{showMExp vars a}"
  | .other => "?"

partial def showMCond (vars : List String) : MCond → String
  | .cmp op a b =>
    let o := match op with | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
    s!"{showMExp vars a} {o} {showMExp vars b}"
  | .not c => s!"!({showMCond vars c})"
  | .and a b => s!"({showMCond vars a} && {showMCond vars b})"
  | .or a b => s!"({showMCond vars a} || {showMCond vars b})"
  | .other => "?"

def showConds (vars : List String) (cs : List MCond) : String :=
  if cs.isEmpty then "true" else " && ".intercalate (cs.map (showMCond vars))

def printAssumes (fn : String) (cs : List String) : IO Unit := do
  for c in cs do IO.println s!"ASSUMED  condition in {fn} (CROSSCHECK_ASSUME): {c}"

/-- What a bound is relative to, for the messages. -/
def relTo (contracts conds : Bool) : Option String :=
  match contracts, conds with
  | true, true => some "relative to the assumed contracts and conditions"
  | true, false => some "relative to the assumed contracts"
  | false, true => some "relative to the assumed conditions"
  | false, false => none

/-- A program certificate as read from a file: the functions (with their names, for
    the messages) and the names of the variables (for `--print`). -/
structure Program where
  name : String
  vars : List String
  funs : List (String × FunCert)
  /-- The mini-C source of each function, if given (same order as `funs`). -/
  sources : List (Option Source)
  /-- Response-time claims: name, task, handlers (function, min inter-arrival, overhead), R. -/
  responses : List (String × String × List (String × Nat × Nat) × Nat) := []

def strList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok v => match v.getArr? with
    | .ok a => a.toList.filterMap fun x => match x.getStr? with
      | .ok s => some s
      | .error _ => none
    | .error _ => []
  | .error _ => []

def nameOf (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => "(unnamed)"

/-- Version 2: a function of a program certificate; `"contract": true` and no body for an
    assumed contract. -/
def parseSource (j : Json) : Except String (Option Source) :=
  match j.getObjVal? "source" with
  | .ok v => (some ∘ Source.plain) <$> parseMStmt v
  | .error _ => match j.getObjVal? "jsource" with
    | .ok v => do pure (some (.jumps (← getNat v "ret") (← parseJStmt (← field v "body"))))
    | .error _ => pure none

def parseFun (j : Json) : Except String (String × FunCert) := do
  let contract := match j.getObjValAs? Bool "contract" with
    | .ok b => b
    | .error _ => false
  let body ← if contract then pure none else some <$> parseCmd (← field j "body")
  pure (nameOf j "name", ⟨← parseArr j "pre" parseLin, ← getSB j "bound",
    ← parseArr j "post" parseLin, ← natList (← field j "mods") "mods", body, [], []⟩)

def parseFile (j : Json) : Except String (List Program) := do
  let fmt := match j.getObjValAs? String "format" with
    | .ok s => s
    | .error _ => ""
  if fmt != "crosscheck-certificates" then
    throw "not a certificate file (field 'format' must be \"crosscheck-certificates\")"
  let ver ← getNat j "version"
  if ver == 2 then
    parseArr j "programs" fun p => do
      let responses ← match p.getObjVal? "responses" with
        | .ok _ => parseArr p "responses" fun r => do
            let hs ← parseArr r "handlers" fun h => do
              let fn ← match h.getObjValAs? String "function" with
                | .ok s => pure s
                | .error _ => throw "a handler needs a 'function'"
              pure (fn, ← getNat h "min_interarrival", (match h.getObjValAs? Nat "overhead" with
                | .ok n => n
                | .error _ => 0))
            let task ← match r.getObjValAs? String "task" with
              | .ok s => pure s
              | .error _ => throw "a response claim needs a 'task'"
            pure (nameOf r "name", task, hs, ← getNat r "R")
        | .error _ => pure []
      pure ⟨nameOf p "name", strList p "variables", ← parseArr p "functions" parseFun,
        ← parseArr p "functions" parseSource, responses⟩
  else throw s!"unsupported version {ver} (this checker reads version 2)"

/-! ### Cycle certificates (`Cycles`) -/

def parseRow (j : Json) : Except String ImperativeOptimization.Cycles.Row := do
  let coef ← parseArr j "coef" fun p => do
    match ← intList p "a row coefficient [edge, a]" with
    | [e, a] => if e < 0 then throw "a row's edge must be a natural number" else pure (e.toNat, a)
    | _ => throw "a row coefficient must be [edge, a]"
  pure ⟨coef, ← getInt j "rhs"⟩

/-- A cycle program: its name and its functions (name, graph, certificate); calls are by
    function name, converted to the function's position. -/
def parseCyclesProgram (p : Json) : Except String (String × List (String × ImperativeOptimization.Cycles.Graph × ImperativeOptimization.Cycles.Cert)) := do
  let fns ← parseArr p "functions" pure
  let names := fns.map (nameOf · "name")
  let funs ← fns.mapM fun f => do
    let edges ← parseArr f "edges" fun e => do
      let calls ← match e.getObjVal? "calls" with
        | .ok v => match v.getArr? with
          | .ok a => a.toList.mapM fun c => match c.getStr? with
            | .ok n => match names.idxOf? n with
              | some i => pure i
              | none => throw s!"call of '{n}', which is not a function of the program"
            | .error _ => throw "'calls' must be an array of function names"
          | .error _ => throw "'calls' must be an array of function names"
        | .error _ => pure []
      pure (⟨← getNat e "src", ← getNat e "dst", ← getNat e "w", calls⟩ : ImperativeOptimization.Cycles.Edge)
    let c ← field f "certificate"
    let G : ImperativeOptimization.Cycles.Graph := ⟨← getNat f "entry", ← getNat f "exit", edges, ← parseArr f "rows" parseRow⟩
    let C : ImperativeOptimization.Cycles.Cert := ⟨← getNat c "scale", ← intList (← field c "pot") "pot",
      ← natList (← field c "mult") "mult", ← getNat c "bound"⟩
    pure (nameOf f "name", G, C)
  pure (nameOf p "name", funs)

def parseCyclesFile (j : Json) : Except String (List (String × List (String × ImperativeOptimization.Cycles.Graph × ImperativeOptimization.Cycles.Cert))) := do
  let ver ← getNat j "version"
  if ver != 1 then throw s!"unsupported version {ver} of crosscheck-cycles (this checker reads version 1)"
  parseArr j "programs" parseCyclesProgram

/-- Check a cycle file; the exit status. -/
def runCycles (progs : List (String × List (String × ImperativeOptimization.Cycles.Graph × ImperativeOptimization.Cycles.Cert))) : IO UInt32 := do
  let mut status : UInt32 := 0
  for (pname, funs) in progs do
    let bounds := funs.map (·.2.2.bound)
    for (name, G, C) in funs do
      let ok := ImperativeOptimization.Cycles.checkFn bounds G C
      IO.println s!"{if ok then "ACCEPTED" else "REJECTED"} {name}: at most {C.bound} cycles ({G.edges.length} edges, {G.rows.length} rows)"
    -- the decision of the verified `checkProgram` (theorem `Cycles.program_sound`)
    let okP := ImperativeOptimization.Cycles.checkProgram (funs.map (·.2.1)) (funs.map (·.2.2))
    IO.println s!"PROGRAM  {pname}: {if okP then "ACCEPTED" else "REJECTED"} (cycle bounds; the graphs, weights and rows are trusted)"
    if !okP then status := 1
  return status

/-! ### Cycle certificates on machine code (`Thumb`) -/

def parseCode (j : Json) : Except String ImperativeOptimization.Thumb.Code := do
  let c ← field j "code"
  pure ⟨← getNat c "base", (← natList (← field c "halfwords") "halfwords").toArray⟩

def parseMRow (j : Json) : Except String ImperativeOptimization.Thumb.MRow := do
  let coef ← parseArr j "coef" fun p => do
    match ← intList p "a row coefficient [src, dst, a]" with
    | [s, t, a] =>
      if s < 0 || t < 0 then throw "row addresses must be natural numbers" else pure (s.toNat, t.toNat, a)
    | _ => throw "a row coefficient must be [src, dst, a]"
  pure ⟨coef, ← getInt j "rhs"⟩

/-- A sparse vector `[[variable, coefficient], ...]` as a dense one (repetitions add up). -/
def denseOf (l : List (Nat × Int)) : List Int :=
  let n := (l.map (·.1 + 1)).foldl max 0
  (List.range n).map fun v => (l.filter (·.1 == v)).foldl (fun s p => s + p.2) 0

def parseSparse (j : Json) (what : String) : Except String (List (Nat × Int)) := do
  let ps ← match j.getArr? with
    | .ok a => pure a.toList
    | .error _ => throw s!"{what} must be an array of [index, value]"
  ps.mapM fun p => do
    match ← intList p what with
    | [v, k] => if v < 0 then throw s!"{what}: negative index" else pure (v.toNat, k)
    | _ => throw s!"{what}: [index, value] expected"

/-- A constraint `Σ k·x_v + c ≤ 0` (`{"sv": [[v, k], ...], "c": c}`). -/
def parseDLin (j : Json) : Except String Lin := do
  pure ⟨denseOf (← parseSparse (← field j "sv") "sv"), [], ← getInt j "c"⟩

def parseDPExp (j : Json) : Except String PExp := do
  pure ⟨denseOf (← parseSparse (← field j "sv") "sv"), ← getInt j "c"⟩

def parseKind (j : Json) : Except String ImperativeOptimization.Thumb.FKind :=
  match j.getStr? with
  | .ok "none" => pure .none
  | .ok "add" => pure .add
  | .ok "sub" => pure .sub
  | .ok "nz" => pure .nz
  | _ => throw "a kind must be \"none\", \"add\", \"sub\" or \"nz\""

/-- A Farkas certificate `[mu, [[premise, multiplier], ...]]`. -/
def parseProof (j : Json) : Except String (Nat × List Nat) := do
  let a ← match j.getArr? with
    | .ok a => pure a.toList
    | .error _ => throw "a proof must be [mu, [[premise, multiplier], ...]]"
  match a with
  | [mu, lam] =>
    let mu ← match mu.getNat? with
      | .ok n => pure n
      | .error _ => throw "a proof's mu must be a natural number"
    let l ← parseSparse lam "multipliers"
    if l.any (·.2 < 0) then throw "multipliers must be natural numbers"
    pure (mu, (denseOf l).map Int.toNat)
  | _ => throw "a proof must be [mu, [[premise, multiplier], ...]]"

def optArr {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (List α) :=
  match j.getObjVal? k with
  | .ok _ => parseArr j k f
  | .error _ => pure []

def parseLoop (j : Json) : Except String ImperativeOptimization.Thumb.LoopCert := do
  pure ⟨← getNat j "header", ← natList (← field j "body") "body", ← getNat j "scale", ← getNat j "bound",
    ← parseArr j "pot" parseDPExp, match j.getObjValAs? Bool "log" with
      | .ok b => b
      | .error _ => false,
    ← match j.getObjVal? "outer" with
      | .ok o => do pure (some (← getNat o "header", ← natList (← field o "body") "body"))
      | .error _ => pure none,
    ← optArr j "pot_alt" (fun l => match l.getArr? with
        | .ok a => a.toList.mapM parseDPExp
        | .error _ => throw "pot_alt must be an array of arrays of potentials")⟩

/-- A jump through a table: the address of its `CMP`, of the jump, its targets. -/
def parseJT (j : Json) : Except String ImperativeOptimization.Thumb.JT := do
  let ix ← match j.getObjVal? "index" with
    | .ok (.null) => pure none
    | .ok v => match v.getNat? with
      | .ok n => pure (some n)
      | .error _ => throw "index: a natural number"
    | .error _ => pure none
  -- `"bound": [d, lo, hi]`: register `d` lies in `lo..hi` at the index, by the invariant there
  let vr ← match j.getObjVal? "bound" with
    | .ok (.null) => pure none
    | .ok v => match (← natList v "bound") with
      | [d, lo, hi] => pure (some (d, lo, hi))
      | _ => throw "bound: [register, lower bound, upper bound]"
    | .error _ => pure none
  -- `"far": true`: the `BL` at `pos` is a branch inside the function, not a call
  let far := match j.getObjValAs? Bool "far" with
    | .ok b => b
    | .error _ => false
  pure ⟨← getNat j "start", ← getNat j "pos", ← natList (← field j "targets") "targets", ix, vr, far⟩

/-- A function: entry, instruction addresses, trusted rows, certificate (potentials per
    address in the order of `nodes`, then the exit), and its loop certificate (empty if
    absent). The rows of the certified loops are added after the trusted ones. -/
def parseBFun (f : Json) : Except String
    (String × ImperativeOptimization.Thumb.BFun × ImperativeOptimization.Cycles.Cert × ImperativeOptimization.Thumb.DFun) := do
  let c ← field f "certificate"
  let trusted ← parseArr f "rows" parseMRow
  let loops ← optArr f "loops" parseLoop
  let F0 : ImperativeOptimization.Thumb.BFun :=
    ⟨← getNat f "entry", ← natList (← field f "nodes") "nodes", trusted, ← optArr f "jumps" parseJT⟩
  let F : ImperativeOptimization.Thumb.BFun :=
    { F0 with rows := trusted ++ loops.map (ImperativeOptimization.Thumb.loopRow F0) }
  let C : ImperativeOptimization.Cycles.Cert := ⟨← getNat c "scale", ← intList (← field c "pot") "pot",
    ← natList (← field c "mult") "mult", ← getNat c "bound"⟩
  let D : ImperativeOptimization.Thumb.DFun :=
    ⟨← optArr f "kinds" parseKind, ← optArr f "inv" (fun l => match l.getArr? with
        | .ok a => a.toList.mapM parseDLin
        | .error _ => throw "an invariant must be an array of constraints"),
     loops, trusted, ← optArr f "proofs" parseProof,
     ← optArr f "sp" (fun o => match o with
        | .null => pure none
        | _ => match o.getInt? with
          | .ok d => pure (some d)
          | .error _ => throw "a stack offset must be an integer or null"),
     ← match f.getObjVal? "slots" with
        | .ok v => natList v "slots"
        | .error _ => pure [],
     match f.getObjValAs? Bool "frame" with
        | .ok b => b
        | .error _ => false,
     ← optArr f "cong" (fun l => match l.getArr? with
        | .ok a => a.toList.mapM fun x => do
            match ← natList x "a congruence" with
            | [v, e, r] => pure (v, e, r)
            | _ => throw "a congruence must be [variable, exponent, residue]"
        | .error _ => throw "the congruences of an instruction must be an array"),
     ← optArr f "alt" (fun l => match l.getArr? with
        | .ok a => a.toList.mapM fun I => match I.getArr? with
            | .ok b => b.toList.mapM parseDLin
            | .error _ => throw "a disjunct of an invariant must be an array of constraints"
        | .error _ => throw "the alternatives of an instruction must be an array"),
     ← optArr f "pick" (fun l => match l.getArr? with
        | .ok a => a.toList.mapM fun x => do
            match ← intList x "a target" with
            | [j, m, d, s, t] =>
              if j < 0 ∨ d < 0 ∨ s < 0 ∨ t < 0 then throw "a target must be [j, m, d, s, t], j, d, s, t >= 0"
              else pure (j.toNat, m, d.toNat, s.toNat, t.toNat)
            | _ => throw "a target must be [transition, wrap, fact, source disjunct, target disjunct]"
        | .error _ => throw "the targets of an instruction must be an array"),
     ← optArr f "pre" parseDLin,
     ← optArr f "call_proofs" parseProof⟩
  pure (nameOf f "name", F, C, D)

def parseBinaryFile (j : Json) :
    Except String (Nat × Bool × ImperativeOptimization.Thumb.Code ×
      List (String × List (String × ImperativeOptimization.Thumb.BFun × ImperativeOptimization.Cycles.Cert ×
        ImperativeOptimization.Thumb.DFun))) := do
  let ver ← getNat j "version"
  if ver != 1 && ver != 2 then
    throw s!"unsupported version {ver} of crosscheck-binary-cycles (this checker reads versions 1 and 2)"
  let progs ← parseArr j "programs" fun p => do
    pure (nameOf p "name", ← parseArr p "functions" parseBFun)
  let abi := match j.getObjValAs? Bool "abi" with
    | .ok b => b
    | .error _ => false
  pure (← getNat j "mul_cycles", abi, ← parseCode j, progs)

def runBinary (codeNote : String) (mul : Nat) (abi : Bool) (code : ImperativeOptimization.Thumb.Code)
    (progs : List (String × List (String × ImperativeOptimization.Thumb.BFun × ImperativeOptimization.Cycles.Cert ×
      ImperativeOptimization.Thumb.DFun))) :
    IO UInt32 := do
  let mut status : UInt32 := 0
  for (pname, funs) in progs do
    let fs := funs.map (·.2.1)
    let entries := fs.map (·.entry)
    let bounds := funs.map (·.2.2.1.bound)
    let Ls := funs.map (·.2.2.2)
    for (name, F, C, D) in funs do
      match ImperativeOptimization.Thumb.buildFn mul code entries F with
      | none => IO.println s!"REJECTED {name}: the graph cannot be built from the code (an instruction address without code, a stop instruction, a successor or callee missing)"
      | some G =>
        let ok := ImperativeOptimization.Cycles.checkFn bounds G C
        IO.println s!"{if ok then "ACCEPTED" else "REJECTED"} {name}: at most {C.bound} cycles ({F.nodes.length} instructions, {G.edges.length} edges, {G.rows.length} rows)"
      if !D.loops.isEmpty || !D.inv.isEmpty || !D.pre.isEmpty then
        let okD := ImperativeOptimization.Thumb.checkDFun mul abi code F D
        IO.println s!"{if okD then "ACCEPTED" else "REJECTED"} {name}: loop bounds of the machine code, {D.loops.length} rows certified, {D.trusted.length} trusted ({D.proofs.length} obligations, {D.slots.length} words of the frame tracked, {(D.cong.map List.length).foldl (· + ·) 0} congruences{if D.frame then ", frame written only through SP (assumed)" else ""}{if D.pre.isEmpty then "" else s!", a precondition of {D.pre.length} facts on r0-r7, proved at every call: its bounds hold for the calls of the program"})"
    let nCert := (Ls.map (·.loops.length)).foldl (· + ·) 0
    let nTrust := (Ls.map (·.trusted.length)).foldl (· + ·) 0
    let nJump : Nat := (fs.map (fun f => (f.jumps.filter (!·.far)).length)).foldl (· + ·) 0
    -- far branches (`JT.far`): a `BL` inside a function, a branch, not a call
    let nFar : Nat := (fs.map (fun f => (f.jumps.filter (·.far)).length)).foldl (· + ·) 0
    let fars := if nFar > 0 then s!"; {nFar} far branches (a BL inside its function), the link register read only at the entry" else ""
    let nPre := (Ls.filter fun D => !D.pre.isEmpty).length
    if Ls.any (fun D => !D.loops.isEmpty || !D.inv.isEmpty || !D.pre.isEmpty) || nJump > 0 then
      -- the decision of the verified `checkBinary`, jumps through tables allowed (theorem
      -- `ThumbData.data_sound`: the data semantics follows their targets)
      let okP := ImperativeOptimization.Thumb.checkBinary mul code fs (funs.map (·.2.2.1)) true
      -- the decision of the verified `checkData` (theorem `ThumbData.data_sound`)
      let okD := ImperativeOptimization.Thumb.checkData mul abi code fs Ls
      -- with `abi`: the calling convention, checked on the code of every function
      -- (`convAll`, theorem `ThumbConv.data_sound_conv`), else assumed
      let conv := abi && ImperativeOptimization.Thumb.convAll mul code fs Ls
      let noConv := (funs.filter fun (_, F, _, D) => !ImperativeOptimization.Thumb.convOk mul code F D).map (·.1)
      let callees := if !abi then "no assumption on callees"
        else if conv then "callees' preservation of r4-r11 and SP checked on the code of every function (assumed: the words where a function saves registers are written by no store through another register than SP and by no callee)"
        else s!"callees assumed to preserve r4-r11 and SP (the calling convention is not established on the code of {noConv.length} function(s): {", ".intercalate noConv})"
      let jumps := (if nJump > 0 then s!"; {nJump} jumps through tables, their targets checked on the code" else "") ++ fars
      let pres := if nPre > 0 then s!"; {nPre} function(s) with a precondition on their arguments, proved at every call (their bounds hold for runs that start in it)" else ""
      IO.println s!"PROGRAM  {pname}: {if okP && okD then "ACCEPTED" else "REJECTED"} (cycle bounds of the machine code; MULS {mul} cycles; {nCert} loop rows certified on the machine code, {nTrust} trusted{jumps}{pres}; {callees}{if Ls.any (·.frame) then s!", {(Ls.filter (·.frame)).length} frames assumed written only through SP" else ""}; the decoder, the timing table and the effects of the instructions are trusted; {codeNote})"
      if !(okP && okD) then status := 1
    else
      -- the decision of the verified `checkBinary` (theorem `Thumb.binary_sound`)
      let okP := ImperativeOptimization.Thumb.checkBinary mul code fs (funs.map (·.2.2.1))
      IO.println s!"PROGRAM  {pname}: {if okP then "ACCEPTED" else "REJECTED"} (cycle bounds of the machine code; MULS {mul} cycles{fars}; the decoder, the timing table and the loop rows are trusted; {codeNote})"
      if !okP then status := 1
  return status

def showKind : ImperativeOptimization.Thumb.Kind → String
  | .seq => "seq -"
  | .cond t => s!"cond {t}"
  | .jump t => s!"jump {t}"
  | .call t => s!"call {t}"
  | .ret => "ret -"
  | .stop => "stop -"

/-- `--decode`: one line per address: `addr size kind target cycles cycles-not-taken`. -/
def runDecode (j : Json) : Except String (List String) := do
  let mul ← getNat j "mul_cycles"
  let code ← parseCode j
  let addrs ← natList (← field j "addresses") "addresses"
  pure <| addrs.map fun a => match ImperativeOptimization.Thumb.decode mul code a with
    | some i => s!"{a} {i.size} {showKind i.kind} {i.cyc} {i.cycNot}"
    | none => s!"{a} none"

/-- `--effect`: for each case (an address, the registers r0-r12, the flags N Z C V), the
    registers after the instruction as `Thumb.effect` and `Thumb.valOf` give them (`k`:
    kept, `=v`: that value, `?`: any), the flags after it (`keep`, `any` or four bits) and
    the fourteen conditions on the flags given (`Thumb.condHolds`), for differential tests. -/
def runEffect (j : Json) : Except String (List String) := do
  let code ← parseCode j
  let abi := match j.getObjValAs? Bool "abi" with
    | .ok b => b
    | .error _ => false
  let cases ← parseArr j "cases" fun c => do
    pure (← getNat c "a", ← natList (← field c "r") "r", ← natList (← field c "f") "f")
  let bit (b : Bool) : String := if b then "1" else "0"
  let showF (f : ImperativeOptimization.Thumb.Flags) : String := bit f.n ++ bit f.z ++ bit f.c ++ bit f.v
  pure <| cases.map fun (a, r, fl) =>
    let e := ImperativeOptimization.Thumb.effect abi code a
    let rf : Nat → Nat := fun i => r.getD i 0
    let regs := (List.range 13).map fun i => match e.dst.find? (fun p => p.1 == i) with
      | none => "k"
      | some (_, v) => match ImperativeOptimization.Thumb.valOf rf v with
        | some x => s!"={x}"
        | none => "?"
    let fs := match e.fl with
      | .keep => "keep"
      | .any => "any"
      | .add x y => showF (ImperativeOptimization.Thumb.flagsAdd (ImperativeOptimization.Thumb.srcVal rf x)
          (ImperativeOptimization.Thumb.srcVal rf y))
      | .sub x y => showF (ImperativeOptimization.Thumb.flagsSub (ImperativeOptimization.Thumb.srcVal rf x)
          (ImperativeOptimization.Thumb.srcVal rf y))
      -- N and Z of the value written, C and V any
      | .nz => match ImperativeOptimization.Thumb.opOf e with
        | some p => match ImperativeOptimization.Thumb.valOf rf p.2 with
          | some x => bit (decide (2147483648 ≤ x)) ++ bit (decide (x = 0)) ++ "??"
          | none => "any"
        | none => "any"
    let f0 : ImperativeOptimization.Thumb.Flags :=
      ⟨fl.getD 0 0 == 1, fl.getD 1 0 == 1, fl.getD 2 0 == 1, fl.getD 3 0 == 1⟩
    let conds := String.join ((List.range 14).map fun cc => bit (ImperativeOptimization.Thumb.condHolds cc f0))
    let st := ImperativeOptimization.Thumb.stackEffect abi code a
    let sps := match st.sp with
      | .keep => "k"
      | .add k => s!"{k}"
      | .any => "?"
    let mems := match st.mem with
      | .keep => "k"
      | .storeSP imm rt => s!"s{imm},{rt}"
      | .push n => s!"p{n}"
      | .other => "o"
    let lds := match st.load with
      | some (rt, imm) => s!"l{rt},{imm}"
      | none => "-"
    -- the exact values of `xop` (`XOk`) and the address of `ADD PC, rm`/`MOV PC, rm` (`DOkM`)
    let xs := match ImperativeOptimization.Thumb.xop code a with
      | some op => match ImperativeOptimization.Thumb.xres code a (fun i => some (rf i)) op with
        | some v => s!"x{op.dst},{v}"
        | none => s!"x{op.dst},?"
      | none => "-"
    let pcs := match ImperativeOptimization.Thumb.pcWrite code a with
      | some (add, m) => s!"j{ImperativeOptimization.Thumb.pcDestV a add (rf m)}"
      | none => "-"
    -- the bounds of `rngOps` (`XOk`): register `d` at most the value given
    let rs := match ImperativeOptimization.Thumb.rngOps code a with
      | [] => "-"
      | l => ";".intercalate (l.map fun (q : Nat × ImperativeOptimization.Thumb.Src) => s!"b{q.1},{ImperativeOptimization.Thumb.srcVal rf q.2}")
    s!"{a} {" ".intercalate regs} {fs} {conds} {sps} {mems} {lds} {if st.escapes then 1 else 0} {xs} {pcs} {rs}"

/-! ### Printing what was checked -/

def showSB (b : SB) : String :=
  let terms := (b.co.zipIdx.filter (·.1 != 0)).map (fun (k, i) =>
    (if k == 1 then "" else s!"{k}*") ++ s!"max(0,γ{i})") ++
    (b.q.filter (·.1 != 0)).map (fun (k, i, j) =>
      (if k == 1 then "" else s!"{k}*") ++ s!"max(0,γ{i})*max(0,γ{j})")
  " + ".intercalate (if b.c != 0 || terms.isEmpty then toString b.c :: terms else terms)

/-- A summary's bound with its logarithmic terms (`FunCert.lgb`). -/
def showFB (F : FunCert) : String :=
  showSB F.bound ++ String.join (F.lgb.map fun (a, j) =>
    " + " ++ (if a == 1 then "" else s!"{a}*") ++ s!"log2(max(1,γ{j}))")

def varName (vars : List String) (i : Nat) : String := vars.getD i s!"x{i}"

def showAffine (vars : List String) (sv lv : List Int) (c : Int) : String :=
  let term (k : Int) (v : String) : String :=
    if k == 1 then v else if k == -1 then s!"-{v}" else s!"{k}*{v}"
  let terms := (sv.zipIdx.filter (·.1 != 0)).map (fun (k, i) => term k (varName vars i)) ++
    (lv.zipIdx.filter (·.1 != 0)).map (fun (k, i) => term k s!"γ{i}")
  let terms := if c != 0 || terms.isEmpty then terms ++ [toString c] else terms
  " + ".intercalate terms

def showLin (vars : List String) (e : Lin) : String := showAffine vars e.sv e.lv e.c ++ " <= 0"

def showAssn (vars : List String) (A : List Lin) : String :=
  if A.isEmpty then "true" else " && ".intercalate (A.map (showLin vars))

partial def showCmd (vars : List String) (ind : String) : ACmd → String
  | .skip => s!"{ind}skip\n"
  | .assign w x a => s!"{ind}{varName vars x} := {showAffine vars a.sv [] a.c}    [cost {w}]\n"
  | .havoc w x => s!"{ind}{varName vars x} := ?    [cost {w}]\n"
  | .havocC w x cs =>
      s!"{ind}{varName vars x} := ? such that {" && ".intercalate (cs.map fun g => showAffine vars g.sv [] g.c ++ " <= 0")}    [cost {w}]\n"
  | .assume w cs =>
      s!"{ind}assume {" && ".intercalate (cs.map fun g => showAffine vars g.sv [] g.c ++ " <= 0")}    [cost {w}]\n"
  | .seq c₁ mid _ _ c₂ =>
      showCmd vars ind c₁ ++ s!"{ind}// {showAssn vars mid}\n" ++ showCmd vars ind c₂
  | .ite w g _ _ c₁ c₂ =>
      s!"{ind}if ({showAffine vars g.sv [] g.c} <= 0) \{    [test cost {w}]\n" ++
      showCmd vars (ind ++ "  ") c₁ ++ s!"{ind}} else \{\n" ++ showCmd vars (ind ++ "  ") c₂ ++
      s!"{ind}}\n"
  | .iteEq w g sgn _ _ _ c₁ c₂ =>
      let sign := match sgn with
        | none => ""
        | some true => s!"; else {showAffine vars g.sv [] g.c} >= 1"
        | some false => s!"; else {showAffine vars g.sv [] g.c} <= -1"
      s!"{ind}if ({showAffine vars g.sv [] g.c} == 0) \{    [test cost {w}{sign}]\n" ++
      showCmd vars (ind ++ "  ") c₁ ++ s!"{ind}} else \{\n" ++ showCmd vars (ind ++ "  ") c₂ ++
      s!"{ind}}\n"
  | .while w g inv pot d k kl j _ Wb body =>
      s!"{ind}while ({showAffine vars g.sv [] g.c} <= 0) \{    [test cost {w}; invariant " ++
      s!"{showAssn vars inv}; potential ({showAffine vars pot.sv [] pot.c})/{d} <= ({showAffine [] [] (kl.map Int.ofNat) k})/{d}; " ++
      s!"γ{j}; body bound {showSB Wb}]\n" ++ showCmd vars (ind ++ "  ") body ++ s!"{ind}}\n"
  | .whileAnd w gs inv pot d k kl j _ Wb body =>
      s!"{ind}while ({" && ".intercalate (gs.map fun g => showAffine vars g.sv [] g.c ++ " <= 0")}) \{" ++
      s!"    [test cost {w}; invariant {showAssn vars inv}; potential " ++
      s!"({showAffine vars pot.sv [] pot.c})/{d} <= ({showAffine [] [] (kl.map Int.ofNat) k})/{d}; γ{j}; body bound {showSB Wb}]\n" ++
      showCmd vars (ind ++ "  ") body ++ s!"{ind}}\n"
  | .whileGeo up w gs inv pot a c k j _ Wb body =>
      s!"{ind}while ({" && ".intercalate (gs.map fun g => showAffine vars g.sv [] g.c ++ " <= 0")}) \{" ++
      s!"    [test cost {w}; invariant {showAssn vars inv}; " ++
      (if up then
        s!"growing potential 1 <= {showAffine vars pot.sv [] pot.c} <= {k} under the test, at least {a}*p + {c} after an iteration ({upIters a c k} iterations)"
      else
        s!"shrinking potential {showAffine vars pot.sv [] pot.c} <= {k}, a*p' + c <= p with a = {a}, c = {c} ({downIters a c k} iterations)") ++
      s!"; γ{j}; body bound {showSB Wb}]\n" ++
      showCmd vars (ind ++ "  ") body ++ s!"{ind}}\n"
  | .whileUp w gs inv pot d k j _ Wb body =>
      s!"{ind}while ({" && ".intercalate (gs.map fun g => showAffine vars g.sv [] g.c ++ " <= 0")}) \{" ++
      s!"    [test cost {w}; invariant {showAssn vars inv}; potential " ++
      s!"({showAffine vars pot.sv [] pot.c})/{d} <= {k}/{d}; γ{j} = {k} - ({showAffine vars pot.sv [] pot.c}); body bound {showSB Wb}]\n" ++
      showCmd vars (ind ++ "  ") body ++ s!"{ind}}\n"
  | .whileP w test inv cases d k kl j _ _ _ _ Wb body =>
      let atom := fun (a : Atom) => match a with
        | .le g => showAffine vars g.sv [] g.c ++ " <= 0"
        | .ne e => showAffine vars e.sv [] e.c ++ " != 0"
      let conj := fun (A : List Atom) => "(" ++ " && ".intercalate (A.map atom) ++ ")"
      s!"{ind}while ({" || ".intercalate (test.map conj)}) \{" ++
      s!"    [test cost {w}; invariant {showAssn vars inv}; potential per case: " ++
      ", ".intercalate (cases.map fun cs => s!"({showAffine vars cs.pot.sv [] cs.pot.c})/{d}") ++
      s!"; on entry <= ({showAffine [] [] (kl.map Int.ofNat) k})/{d}; γ{j}; body bound {showSB Wb}]\n" ++
      showCmd vars (ind ++ "  ") body ++ s!"{ind}}\n"
  | .weaken _ _ _ _ _ c => showCmd vars ind c
  | .dead _ c => s!"{ind}// unreachable\n" ++ showCmd vars ind c
  | .call w f inst _ _ _ =>
      s!"{ind}call #{f}({", ".intercalate (inst.map fun a => showAffine vars a.sv [] a.c)})    [cost {w}]\n"
  | .frame xs c =>
      s!"{ind}frame (then put back {", ".intercalate (xs.map (varName vars))}) \{\n" ++
      showCmd vars (ind ++ "  ") c ++ s!"{ind}}\n"
  | .read w x a e =>
      s!"{ind}{varName vars x} := array#{a}[{showAffine vars e.sv [] e.c}]    [cost {w}]\n"

/-! ### Certificates with potentials (`PotCheckerCore`, theorem `checkPot_sound`) -/

/-- A certificate of nonnegativity: `{"n": scale, "r": slack (optional), "cs": [{"c": weight, "f": [fact indices]}]}`. -/
def parseHandelman (j : Json) : Except String (Nat × Nat × List (Nat × List Nat)) := do
  let r ← match j.getObjVal? "r" with
    | .ok _ => getNat j "r"
    | .error _ => pure 0
  pure (← getNat j "n", r, ← parseArr j "cs" fun c => do pure (← getNat c "c", ← natList (← field c "f") "f"))

/-- A comparison of polynomial potentials (`CaseTree`): `{"split": {"e", "pos", "neg"}}`,
    `{"fix": {"e", "s": 1 or 0, "c": cert, "t"}}`, `{"leaf": cert}` or `{"dead": cert}`. -/
partial def parseCaseTree (j : Json) : Except String CaseTree := do
  match j.getObjVal? "split" with
  | .ok sp => pure (.split (← parseLin (← field sp "e")) (← parseCaseTree (← field sp "pos"))
      (← parseCaseTree (← field sp "neg")))
  | .error _ =>
  match j.getObjVal? "fix" with
  | .ok fx =>
    let (n, r, cs) ← parseHandelman (← field fx "c")
    pure (.fix (← parseLin (← field fx "e")) ((← getNat fx "s") == 1) n r cs (← parseCaseTree (← field fx "t")))
  | .error _ =>
    match j.getObjVal? "leaf" with
    | .ok l => let (n, r, cs) ← parseHandelman l; pure (.leaf n r cs)
    | .error _ => let (n, r, cs) ← parseHandelman (← field j "dead"); pure (.dead n r cs)

/-- The comparison of one exponential term (`ExCert`):
    `{"cmp": {"step": bool, "e": Farkas, "one": Farkas, "p": tree of cases}}` or
    `{"split": {"a": bool, "b": null or {"E": n, "f": Farkas}}}`. -/
def parseExCert (j : Json) : Except String ExCert := do
  match j.getObjVal? "cmp" with
  | .ok c =>
      pure (.cmp (← (← field c "step").getBool?) (← parseFarkas (← field c "e"))
        (← parseFarkas (← field c "one")) (← parseCaseTree (← field c "p")))
  | .error _ => do
      let sp ← field j "split"
      let b ← field sp "b"
      let relB ← match b with
        | .null => pure none
        | _ => pure (some (← getNat b "E", ← parseFarkas (← field b "f")))
      pure (.split (← (← field sp "a").getBool?) relB)

/-- The logarithmic terms of a summary's bound, `"lgb": [[a, j], ...]` (optional):
    `a · ⌊log₂ max(1, γⱼ)⌋` (Lean `FunCert.lgb`). -/
def parseLgb (k : Json) : Except String (List (Nat × Nat)) := do
  match k.getObjVal? "lgb" with
  | .error _ => pure []
  | .ok v =>
    let rows ← match v.getArr? with
      | .ok a => pure a.toList
      | .error _ => throw "lgb must be an array"
    rows.mapM fun r => do
      match ← natList r "lgb" with
      | [a, g] => pure (a, g)
      | _ => throw "a logarithmic term of a bound is [coefficient, variable]"

/-- A comparison of logarithmic terms (Lean `LgCert`): `{"up": farkas, "k": k}` (optional `"d"`:
    farkas, the denominators), `{"down": [farkas, farkas], "k": k}` (optional `"b"`: the
    denominator's shift, `"d"`: [farkas, farkas], `"y"`: farkas) or `{"bound": farkas, "m": m}`,
    with `k`, `m`, `b` at most `maxLgShift` (the checker computes the base to the power `k`). -/
def maxLgShift : Nat := 256

def parseLgCert (j : Json) : Except String LgCert := do
  let small (n : Nat) : Except String Nat :=
    if n ≤ maxLgShift then pure n else throw s!"a logarithmic shift above {maxLgShift}"
  match j.getObjVal? "up", j.getObjVal? "down", j.getObjVal? "bound" with
  | .ok c, _, _ =>
    let cd ← match j.getObjVal? "d" with
      | .ok d => pure (some (← parseFarkas d))
      | .error _ => pure none
    pure (.up (← small (← getNat j "k")) (← parseFarkas c) cd)
  | _, .ok (.arr #[c₁, c₂]), _ =>
    let b ← match j.getObjVal? "b" with
      | .ok _ => small (← getNat j "b")
      | .error _ => pure 0
    let cd ← match j.getObjVal? "d" with
      | .ok (.arr #[d₁, d₂]) => pure (some (← parseFarkas d₁, ← parseFarkas d₂))
      | .ok _ => throw "the denominators of a comparison down are [farkas, farkas]"
      | .error _ => pure none
    let cy ← match j.getObjVal? "y" with
      | .ok y => pure (some (← parseFarkas y))
      | .error _ => pure none
    pure (.down (← small (← getNat j "k")) (← parseFarkas c₁) (← parseFarkas c₂) b cd cy)
  | _, _, .ok c => pure (.bound (← small (← getNat j "m")) (← parseFarkas c))
  | _, _, _ => throw "a comparison of logarithmic terms is up, down or bound"

/-- The certificate of a comparison: `{"poly": tree}` (the potentials compared as polynomials,
    by a tree of cases) or `{"base": tree, "ex": [...]}` (with exponential terms: one comparison
    per exponential term, and the linear parts by a tree of cases). -/
def parsePotCert (j : Json) : Except String QCert := do
  let lg ← match j.getObjVal? "lg" with
    | .ok _ => parseArr j "lg" parseLgCert
    | .error _ => pure []
  match j.getObjVal? "poly" with
  | .ok t => pure { qc (← parseCaseTree t) with lg := lg }
  | .error _ => pure ⟨← parseCaseTree (← field j "base"), ← parseArr j "ex" parseExCert, none, lg⟩

def parsePot1 (j : Json) : Except String Pot := do
  pure ⟨← getNat j "k", ← parseArr j "es" parseLin⟩

/-- An exponential term `{"b", "e", "p"}`: `b ^ max(0, e) · p`. -/
def parseExpTerm (j : Json) : Except String ExpTerm := do
  pure ⟨← getNat j "b", ← parseLin (← field j "e"), ← parsePot1 (← field j "p")⟩

/-- A potential: `{"k", "es"}`, `"ex"` (optional): its exponential terms, and `"po"`
    (optional): its polynomial terms `{"q", "fs"}`, `q · Π max(0, f)`. -/
def parsePot (j : Json) : Except String QPot := do
  let ex ← match j.getObjVal? "ex" with
    | .ok _ => parseArr j "ex" parseExpTerm
    | .error _ => pure []
  let po ← match j.getObjVal? "po" with
    | .ok _ => parseArr j "po" fun t => do pure (← getNat t "q", ← parseArr t "fs" parseLin)
    | .error _ => pure []
  -- logarithmic terms `{"q", "e"}` (optional `"d"`, default 1, and `"base"`, default 2):
  -- `q · ⌊log_base ⌊max(0, e) / max(1, d)⌋⌋`
  let lg ← match j.getObjVal? "lg" with
    | .ok _ => parseArr j "lg" fun t => do
        let d ← match t.getObjVal? "d" with
          | .ok d => parseLin d
          | .error _ => pure (Lin.const 1)
        let base ← match t.getObjVal? "base" with
          | .ok _ => getNat t "base"
          | .error _ => pure 2
        if base < 2 then throw "the base of a logarithmic term is at least 2"
        pure (⟨← getNat t "q", ← parseLin (← field t "e"), d, base⟩ : LgTerm)
    | .error _ => pure []
  pure ⟨← parsePot1 j, ex, po, lg⟩

/-- A fact about quotients: `{"rule": "nonneg" | "le" | "ub" | "mul", ...}`. -/
def parseQuotRule (j : Json) : Except String QuotRule := do
  match (← strField j "rule") with
  | "nonneg" => pure (.nonneg (← getNat j "q"))
  | "le" => do
      match (← parseArr j "certs" parseFarkas) with
      | [c₁, c₂, c₃, c₄] => pure (.le (← getNat j "q") (← getNat j "q2") (← getNat j "a") (← getNat j "k") c₁ c₂ c₃ c₄)
      | _ => throw "quotFact le: four certificates expected"
  | "ub" => do
      match (← parseArr j "certs" parseFarkas) with
      | [c₁] => pure (.ub (← getNat j "q") (← getNat j "k") c₁)
      | _ => throw "quotFact ub: one certificate expected"
  | "mul" => do
      match (← parseArr j "certs" parseFarkas) with
      | [c₁, c₂] => pure (.mul (← getNat j "q") (← getNat j "a") c₁ c₂)
      | _ => throw "quotFact mul: two certificates expected"
  | r => throw s!"unknown rule {r}"


partial def parsePCmd (j : Json) : Except String PCmd := do
  let node ← match (← field j "node").getStr? with
    | .ok s => pure s
    | .error _ => throw "field 'node' must be a string"
  match node with
  | "skip" => pure (.skip (← parsePotCert (← field j "cert")))
  | "assign" => pure (.assign (← getNat j "w") (← getNat j "x") (← parsePExp (← field j "a"))
      (← parsePotCert (← field j "cert")))
  | "havoc" => pure (.havoc (← getNat j "w") (← getNat j "x") (← parsePotCert (← field j "cert")))
  | "seq" => pure (.seq (← parsePCmd (← field j "c1")) (← parseArr j "mid" parseLin)
      (← parsePot (← field j "midPot")) (← parsePCmd (← field j "c2")))
  | "ite" => pure (.ite (← getNat j "w") (← parsePExp (← field j "g"))
      (← parsePot (← field j "A1")) (← parsePot (← field j "A2"))
      (← parsePotCert (← field j "cert1")) (← parsePotCert (← field j "cert2"))
      (← parsePCmd (← field j "c1")) (← parsePCmd (← field j "c2")))
  | "while" => pure (.while (← getNat j "w") (← parsePExp (← field j "g"))
      (← parsePot (← field j "Ab")) (← parsePotCert (← field j "certTest"))
      (← parsePotCert (← field j "certExit")) (← parsePCmd (← field j "body")))
  | "havocC" => pure (.havocC (← getNat j "w") (← getNat j "x") (← parseArr j "cs" parsePExp)
      (← parsePotCert (← field j "cert")))
  | "assume" => pure (.assume (← getNat j "w") (← parseArr j "cs" parsePExp)
      (← parsePotCert (← field j "cert")))
  | "whileAnd" => pure (.whileAnd (← getNat j "w") (← parseArr j "gs" parsePExp)
      (← parsePot (← field j "Ab")) (← parsePotCert (← field j "certTest"))
      (← parseArr j "certsExit" parsePotCert) (← parsePCmd (← field j "body")))
  | "iteEq" => pure (.iteEq (← getNat j "w") (← parsePExp (← field j "g")) (← optSign j "sgn")
      (← optFarkas j "sgnCert") (← parsePot (← field j "A1")) (← parsePot (← field j "A2"))
      (← parsePotCert (← field j "cert1")) (← parsePotCert (← field j "cert2"))
      (← parsePCmd (← field j "c1")) (← parsePCmd (← field j "c2")))
  | "call" =>
      pure (.call (← getNat j "w") (← getNat j "f")
        (← match j.getObjVal? "inst" with
          | .ok _ => parseArr j "inst" parsePExp
          | .error _ => pure [])
        (← match j.getObjVal? "preCerts" with
          | .ok _ => parseArr j "preCerts" parseFarkas
          | .error _ => pure [])
        (← parsePotCert (← field j "cert")))
  | "dead" => pure (.dead (← parseFarkas (← field j "cert")) (← parsePCmd (← field j "c")))
  | "read" => pure (.read (← getNat j "w") (← getNat j "x") (← getNat j "a")
      (← parsePExp (← field j "e")) (← parsePotCert (← field j "cert")))
  | "arrFact" => pure (.arrFact (← getNat j "i") (← parsePExp (← field j "t"))
      (← natList (← field j "cells") "cells") (← parseArr j "certs" parseFarkas)
      (← parsePotCert (← field j "cert")))
  | "quotFact" => pure (.quotFact (← parseArr j "rules" parseQuotRule) (← parsePotCert (← field j "cert")))
  | "frame" => pure (.frame (← natList (← field j "xs") "xs") (← parseArr j "post" parseLin)
      (← parsePot (← field j "pot")) (← parsePot (← field j "potAfter")) (← parsePot (← field j "kept"))
      (← parsePotCert (← field j "cert")) (← parsePCmd (← field j "c")))
  | "weaken" => pure (.weaken (← parseArr j "pre" parseLin) (← parsePot (← field j "pot"))
      (← parseArr j "post" parseLin) (← parsePot (← field j "potAfter"))
      (← parseArr j "certsPre" parseFarkas) (← parsePotCert (← field j "certPot"))
      (← parseArr j "certsPost" parseFarkas) (← parsePotCert (← field j "certPotAfter"))
      (← parsePCmd (← field j "c")))
  | other => throw s!"unknown node '{other}' in a certificate with potentials"

/-- A certificate with potentials of one function: `{P; A} c {Q; B}`. -/
structure PotCertificate where
  name : String
  vars : List String
  pre : List Lin
  pot : QPot
  post : List Lin
  potAfter : QPot
  body : PCmd
  source : Option Source
  /-- The functions it may call: name and assumed summary (precondition, bound in the callee's
      logical variables, modified variables), or none. -/
  contracts : List (Option (String × FunCert))
  /-- A number: the potential at the entry is at most it under `pre` (theorem
      `checkPot_num_le`). -/
  numeric : Option (Nat × QCert)
  /-- A divisor `d ≥ 1`: the certificate is checked on the program with every cost multiplied by
      `d`, and the contracts' bounds too, and proves `cost ≤ potential / d` (theorem
      `MiniC.scaledValidated_sound`). -/
  scale : Nat
  /-- A function of a recursive group (theorem `MiniC.recValidated_sound`): the group (indices in
      `contracts` with their ranks), its own index, its rank, the certificate that the potential
      at the entry is at most its summary's bound, and those of its summary's postcondition. -/
  recur : Option (List (Nat × Lin) × Nat × Lin × QCert × List (Nat × List Nat))
  /-- The arrays the function reads (theorem `checkPotA_sound`): its cells and the properties it
      assumes of its arrays, with the arrays' names. -/
  arrays : ACtx
  arrayNames : List String

/-- `{"code": v, "arr": a, "idx": expression}`, or, for a quotient, `{"code": v, "idx": expression,
    "den": expression}`. -/
def parseCell (j : Json) : Except String Cell := do
  match j.getObjVal? "den" with
  | .ok d => do pure ⟨← getNat j "code", 0, ← parsePExp (← field j "idx"), some (← parsePExp d)⟩
  | .error _ => pure ⟨← getNat j "code", ← getNat j "arr", ← parsePExp (← field j "idx"), none⟩

/-- `{"elems": [[array, offset], ...], "guards": [...], "fact": ...}`. -/
def parseArrPre (j : Json) : Except String ArrPre := do
  pure ⟨← parseArr j "elems" (fun e => do
      match ← intList e "elems" with
      | [a, o] => if a < 0 then throw "an array number is a natural number" else pure (a.toNat, o)
      | _ => throw "an element of an array property is [array, offset]"),
    ← parseArr j "guards" parseLin, ← parseLin (← field j "fact")⟩

/-- `{"recursive": {"group": [...], "index": i, "rank": r, "bound_cert": c, "post_certs": [...]}}`,
    or none. -/
def parseRecur (c : Json) :
    Except String (Option (List (Nat × Lin) × Nat × Lin × QCert × List (Nat × List Nat))) :=
  match c.getObjVal? "recursive" with
  | .error _ => pure none
  | .ok k => do
    let grp ← parseArr k "group" fun g => do pure (← getNat g "index", ← parseLin (← field g "rank"))
    pure (some (grp, ← getNat k "index", ← parseLin (← field k "rank"),
      ← parsePotCert (← field k "bound_cert"), ← parseArr k "post_certs" parseFarkas))

/-- `{"arrays": {"cells": [...], "properties": [...], "names": [...]}}`, or no arrays. -/
def parseArrays (c : Json) : Except String ACtx :=
  match c.getObjVal? "arrays" with
  | .error _ => pure ACtx.empty
  | .ok k => do pure ⟨← parseArr k "cells" parseCell, ← parseArr k "properties" parseArrPre⟩

/-- The arrays' names, for the messages. -/
def arrayNamesOf (c : Json) : List String :=
  match c.getObjVal? "arrays" with
  | .error _ => []
  | .ok k => strList k "names"

/-- The functions a certificate may call: name and assumed summary, or none. -/
def parseContracts (c : Json) : Except String (List (Option (String × FunCert))) :=
  match c.getObjVal? "contracts" with
  | .error _ => pure []
  | .ok _ => parseArr c "contracts" fun k => match k with
    | .null => pure none
    | k => do
      let pre ← match k.getObjVal? "pre" with
        | .ok _ => parseArr k "pre" parseLin
        | .error _ => pure []
      let mods ← match k.getObjVal? "mods" with
        | .ok v => natList v "mods"
        | .error _ => pure []
      pure (some (nameOf k "name", ⟨pre, ← getSB k "bound", [], mods, none, ← match k.getObjVal? "defs" with
        | .ok _ => parseArr k "defs" parseLin
        | .error _ => pure [], ← parseLgb k⟩))

def parsePotFile (j : Json) : Except String (List PotCertificate) := do
  let ver ← getNat j "version"
  if ver != 2 then throw s!"unsupported version {ver} (certificates with potentials: version 2)"
  parseArr j "certificates" fun c => do
    pure ⟨nameOf c "function", strList c "variables", ← parseArr c "pre" parseLin,
      ← parsePot (← field c "potential"), ← parseArr c "post" parseLin,
      ← parsePot (← field c "potential_after"), ← parsePCmd (← field c "program"),
      ← parseSource c,
      ← parseContracts c,
      ← match c.getObjVal? "numeric" with
        | .error _ => pure none
        | .ok k => do pure (some (← getNat k "bound", ← parsePotCert (← field k "cert"))),
      ← match c.getObjVal? "scale" with
        | .error _ => pure 1
        | .ok _ => getNat c "scale",
      ← parseRecur c,
      ← parseArrays c, arrayNamesOf c⟩

/-- The same summaries (precondition, bound, postcondition, variables modified). -/
def sameContracts (a b : List (Option FunCert)) : Bool :=
  a.length == b.length && (a.zip b).all fun
    | (some F, some G) => decide (F.pre = G.pre) && decide (F.bound = G.bound) &&
        decide (F.post = G.post) && decide (F.mods = G.mods)
    | (none, none) => true
    | _ => false

/-- The properties assumed of the arrays: for every index `j`, if the guards hold, the fact does
    (the hypothesis of theorems `checkPotA_sound` and `MiniC.graphValidated_sound`). -/
def showArrayPres (fn : String) (vars : List String) (ac : ACtx) (names : List String) : IO Unit := do
  for pr in ac.pres do
    let arrName (a : Nat) : String := names.getD a s!"array#{a}"
    let slots := "j" :: pr.elems.map fun (a, o) =>
      s!"{arrName a}[j{if o = 0 then "" else if o > 0 then s!" + {o}" else s!" - {-o}"}]"
    let showL (e : Lin) : String := showAffine (slots ++ vars) e.sv e.lv e.c ++ " <= 0"
    let gs := if pr.guards.isEmpty then "" else s!"if {" and ".intercalate (pr.guards.map showL)} then "
    IO.println s!"ASSUMED  array property of {fn}: for every j, {gs}{showL pr.fact}"

/-- A potential, for the messages. -/
def showQPot (vars : List String) (P : QPot) : String :=
  let show1 (p : Pot) : String :=
    let terms := p.es.map fun e => s!"max(0, {showAffine vars e.sv e.lv e.c})"
    " + ".intercalate (if p.k = 0 && !terms.isEmpty then terms else toString p.k :: terms)
  let exs := P.ex.filterMap fun t =>
    if t.p.k = 0 && t.p.es.isEmpty then none
    else some s!"{t.b}^max(0, {showAffine vars t.e.sv t.e.lv t.e.c}) * ({show1 t.p})"
  let pos := P.po.map fun t =>
    " * ".intercalate ((if t.1 = 1 then [] else [toString t.1]) ++
      t.2.map fun e => s!"max(0, {showAffine vars e.sv e.lv e.c})")
  let lgs := P.lg.map fun t =>
    (if t.q = 1 then "" else s!"{t.q} * ") ++
      (if t.d = Lin.const 1 then s!"log{t.base}(max(1, {showAffine vars t.e.sv t.e.lv t.e.c}))"
       else s!"log{t.base}(max(1, {showAffine vars t.e.sv t.e.lv t.e.c}) / max(1, {showAffine vars t.d.sv t.d.lv t.d.c}))")
  " + ".intercalate (show1 P.base :: exs ++ pos ++ lgs)

/-- Each certificate is checked by the verified `checkPot` (theorem `checkPot_sound`): every
    execution from `pre` costs at most `max(0, potential)`. -/
def runPot (certs : List PotCertificate) : IO UInt32 := do
  let mut status : UInt32 := 0
  for c in certs do
    let Γ := c.contracts.map (·.map (·.2))
    -- the summaries of a recursive group are checked, not assumed
    let grpIdx : List Nat := match c.recur with
      | some (grp, _, _, _, _) => grp.map (·.1)
      | none => []
    for (k, i) in c.contracts.zip (List.range c.contracts.length) do
      if let some (name, F) := k then
        if grpIdx.contains i then IO.println s!"SUMMARY  {name} (recursive group): bound {showFB F}"
        else IO.println s!"ASSUMED  contract {name}: bound {showFB F}"
    showArrayPres c.name c.vars c.arrays c.arrayNames
    let conds := match c.source with
      | some (.plain s) => assumesM s
      | some (.jumps _ j) => assumesJ j
      | none => []
    printAssumes c.name (conds.map (showConds c.vars))
    -- with a divisor (theorem `MiniC.scaledValidated_sound`): the program with every cost
    -- multiplied by it, the contracts' bounds too
    let d := c.scale
    -- a function of a recursive group (theorem `MiniC.recValidated_sound`): the group checked
    -- with the certificates in the file of the same group and the same contracts (any such
    -- set is sound: `recGroupOk` asks a certificate for every function of the group)
    let ok := match c.recur with
      | some (grp, _, _, _, _) =>
        let members := certs.filter (fun m => (match m.recur with
          | some (g', _, _, _, _) => g' == grp | none => false) &&
          sameContracts (m.contracts.map (·.map (·.2))) Γ)
        let rcs := members.filterMap (fun m => m.recur.map fun (_, i, rk, bc, pcs) =>
          (⟨i, rk, m.pot, m.post, m.potAfter, m.body, bc, pcs⟩ : RecCert))
        d = 1 && recGroupOk Γ grp rcs
      | none =>
        -- with arrays, theorem `checkPotA_sound` (no divisor)
        if c.arrays != ACtx.empty then d = 1 && checkPotA c.arrays Γ c.pre c.pot c.body c.post c.potAfter
        else if d = 1 then checkPot Γ c.pre c.pot c.body c.post c.potAfter
        else decide (0 < d) &&
          checkPot (Γ.map (Option.map (FunCert.scaleB d))) c.pre c.pot (c.body.scaleW d) c.post c.potAfter
    let A := showQPot c.vars c.pot
    let A := if d = 1 then A else s!"({A}) / {d}"
    -- the verified `validateJ` (theorem `MiniC.potValidated_sound`; the
    -- contracts are assumed not to touch the source's flags): a bound for a
    -- program that nothing ties to the C function is not a result, so it is refused
    let okV := match c.source with
      | some (.jumps r j) => validateJ [] Γ.length c.body.erase r j
      | _ => false
    let rel := match c.recur with
      | some (grp, _, _, _, _) =>
        let others := (List.range c.contracts.length).filter (fun k =>
          (c.contracts.getD k none).isSome && (grp.lookup k).isNone)
        s!" (recursive group of {grp.length} function(s){((relTo (!others.isEmpty) (!conds.isEmpty)).map (", " ++ ·)).getD ""})"
      | none => ((relTo (c.contracts.any (·.isSome)) (!conds.isEmpty)).map (s!" ({·})")).getD ""
    -- theorem `checkPot_num_le` (with a divisor `d`, `scaled_num_le`: the potential at most
    -- `d · N`): a number, when the precondition bounds the potential
    -- for a function of a recursive group, the number bounds its summary's bound (the cost is
    -- at most the bound, theorem `MiniC.recValidated_sound`)
    let numPot := match c.recur with
      | some (_, i, _, _, _) => match Γ[i]? with
        | some (some F) => some (funPot F)
        | _ => none
      | none => some c.pot
    let (okN, num) := match c.numeric, numPot with
      | some (N, cN), some A => (qLe c.pre 0 A (kq (d * N)) cN, s!", at most {N}")
      | some _, none => (false, "")
      | none, _ => (true, "")
    let ok := ok && okN
    IO.println s!"{if ok && okV then "ACCEPTED" else "REJECTED"} {c.name}: potential {A}{num}{rel}"
    IO.println (if okV then s!"VALIDATED {c.name}: the certificate's program is the lowering of its source"
      else if c.source.isNone then
        s!"NOT VALIDATED {c.name}: no source to compare the certificate's program with"
      else s!"NOT VALIDATED {c.name}: the certificate's program is not the lowering of its source")
    if !(ok && okV) then status := 1
  return status

/-! ### Certificates on the graph (format `crosscheck-graph-certificates`, theorem
`MiniC.graphValidated_sound`) -/

/-- `{"leaf": v, "cert": c}`, `{"dead": c}` or `{"split": g, "then": t, "else": f}`. -/
partial def parseGTree (j : Json) : Except String GTree :=
  match j.getObjVal? "leaf" with
  | .ok _ => do pure (.leaf (← getNat j "leaf") (← parsePCmd (← field j "cert")))
  | .error _ => match j.getObjVal? "dead" with
    | .ok v => do pure (.dead (← parsePCmd v))
    | .error _ => do
      pure (.split (← parsePExp (← field j "split")) (← parseGTree (← field j "then"))
        (← parseGTree (← field j "else")))

structure GraphCertificate where
  name : String
  vars : List String
  arrayNames : List String
  /-- A function of a recursive group (theorem `MiniC.recGraph_sound`): the group, its own
      index, its rank, the certificates of its bound and postcondition against its summary. -/
  recur : Option (List (Nat × Lin) × Nat × Lin × QCert × List (Nat × List Nat))
  cert : GraphCert
  source : JStmt
  contracts : List (Option (String × FunCert))
  numeric : Option (Nat × QCert)

def parseGraphFile (j : Json) : Except String (List GraphCertificate) := do
  let ver ← getNat j "version"
  if ver != 1 then throw s!"unsupported version {ver} (graph certificates: version 1)"
  parseArr j "certificates" fun c => do
    let nodes ← parseArr c "nodes" fun n => do
      pure (⟨← getNat n "src", ← parseArr n "inv" parseLin, ← parsePot (← field n "pot")⟩ : GNode)
    let copies ← parseArr c "copies" fun k => do
      pure (⟨← getNat k "node", ← getNat k "edge", ← parseGTree (← field k "tree")⟩ : GCopy)
    let exits ← parseArr c "exits" fun k => do pure (← getNat k "node", ← parsePCmd (← field k "cert"))
    let src ← field c "jsource"
    let scale ← match c.getObjVal? "scale" with
      | .error _ => pure 1
      | .ok _ => getNat c "scale"
    pure ⟨nameOf c "function", strList c "variables", arrayNamesOf c, ← parseRecur c,
      ⟨← parseArr c "pre" parseLin, ← parsePot (← field c "bound"), scale, ← parseArr c "post" parseLin, nodes,
        ← parseGTree (← field c "entry"), copies, exits, ← parseArrays c⟩,
      ← parseJStmt (← field src "body"), ← parseContracts c,
      ← match c.getObjVal? "numeric" with
        | .error _ => pure none
        | .ok k => do pure (some (← getNat k "bound", ← parsePotCert (← field k "cert")))⟩

/-- Each certificate is checked by the verified `checkGraph` against the graph of its mini-C
    source (theorem `MiniC.graphValidated_sound`): every execution of the source from `pre`,
    terminated or not, costs at most the bound divided by the divisor `scale`; a number `N` is
    checked by `qLe` against `scale * N` (theorem `qLe_sound`). -/
def runGraph (certs : List GraphCertificate) (leanIt : Bool := false) : IO UInt32 := do
  let mut status : UInt32 := 0
  for c in certs do
    let Γ := c.contracts.map (·.map (·.2))
    for k in c.contracts do
      if let some (name, F) := k then IO.println s!"ASSUMED  contract {name}: bound {showFB F}"
    showArrayPres c.name c.vars c.cert.arrays c.arrayNames
    let conds := assumesJ c.source
    printAssumes c.name (conds.map (showConds c.vars))
    -- a function of a recursive group (theorem `MiniC.recGraph_sound`): the group checked with
    -- the certificates in the file of the same group and the same contracts; its number bounds
    -- its summary's bound
    let ok := match c.recur with
      | some (grp, _, _, _, _) =>
        let members := certs.filter (fun m => (match m.recur with
          | some (g', _, _, _, _) => g' == grp | none => false) &&
          sameContracts (m.contracts.map (·.map (·.2))) Γ)
        let rgs := members.filterMap (fun m => m.recur.map fun (_, i, rk, bc, pcs) =>
          (⟨i, rk, m.cert, m.source, bc, pcs⟩ : RecGraph))
        recGraphGroupOk Γ grp rgs
      | none => checkGraph Γ c.cert c.source
    let numPot := match c.recur with
      | some (_, i, _, _, _) => match Γ[i]? with
        | some (some F) => some (funPot F, 1)
        | _ => none
      | none => some (c.cert.bound, c.cert.scale)
    let (okN, num) := match c.numeric, numPot with
      | some (N, cN), some (A, d) => (qLe c.cert.pre 0 A (kq (d * N)) cN, s!", at most {N}")
      | some _, none => (false, "")
      | none, _ => (true, "")
    let rel := match c.recur with
      | some (grp, _, _, _, _) =>
        let others := (List.range c.contracts.length).filter (fun k =>
          (c.contracts.getD k none).isSome && (grp.lookup k).isNone)
        s!" (recursive group of {grp.length} function(s){((relTo (!others.isEmpty) (!conds.isEmpty)).map (", " ++ ·)).getD ""})"
      | none => ((relTo (c.contracts.any (·.isSome)) (!conds.isEmpty)).map (s!" ({·})")).getD ""
    let ok := ok && okN
    -- `--lean`: the certificate and its source as Lean terms (for examples checked by `decide`)
    if leanIt then
      IO.println s!"-- {c.name}"
      IO.println s!"def gCert : GraphCert := {(repr c.cert).pretty 100000000}"
      IO.println s!"def gSrc : JStmt := {(repr c.source).pretty 100000000}"
    IO.println s!"{if ok then "ACCEPTED" else "REJECTED"} {c.name}: graph certificate of {c.cert.nodes.length} node copies, bound {showQPot c.vars c.cert.bound}{if c.cert.scale == 1 then "" else s!" / {c.cert.scale}"}{num}{rel}"
    if !ok then status := 1
  return status

end CheckerMain

open CheckerMain in
def main (args : List String) : IO UInt32 := do
  let printIt := args.contains "--print"
  let decodeIt := args.contains "--decode"
  let effectIt := args.contains "--effect"
  -- `--elf FILE`: the ELF file the certificates on machine code were made from
  let rec elfOf : List String → Option String × List String
    | "--elf" :: f :: rest => let (_, r) := elfOf rest; (some f, r)
    | a :: rest => let (e, r) := elfOf rest; (e, a :: r)
    | [] => (none, [])
  let (elfPath, args) := elfOf args
  let files := args.filter (fun a => a != "--print" && a != "--decode" && a != "--effect" && a != "--lean")
  if files.isEmpty || args.contains "--elf" then
    IO.eprintln "usage: crosscheck-check [--print | --decode | --effect] [--elf BINARY] FILE.json..."
    return 2
  let elf ← match elfPath with
    | none => pure none
    | some f => do
      match ← (IO.FS.readBinFile f).toBaseIO with
      | .error e =>
        IO.eprintln s!"{f}: {e}"
        return 2
      | .ok d =>
        match ImperativeOptimization.Elf.load d with
        | .error e =>
          IO.eprintln s!"{f}: {e}"
          return 2
        | .ok im => pure (some (f, im))
  let mut status : UInt32 := 0
  for path in files do
    let read ← (IO.FS.readFile path).toBaseIO
    let text ← match read with
      | .ok t => pure t
      | .error e => do
        IO.eprintln s!"{path}: {e}"
        return 2
    if effectIt then
      match Json.parse text >>= runEffect with
      | .error e =>
        IO.eprintln s!"{path}: malformed effect request: {e}"
        return 2
      | .ok ls => ls.forM IO.println
      continue
    if decodeIt then
      match Json.parse text >>= runDecode with
      | .error e =>
        IO.eprintln s!"{path}: malformed decode request: {e}"
        return 2
      | .ok ls => ls.forM IO.println
      continue
    if (Json.parse text).toOption.bind (fun j => (j.getObjValAs? String "format").toOption) == some "crosscheck-binary-cycles" then
      match Json.parse text >>= parseBinaryFile with
      | .error e =>
        IO.eprintln s!"{path}: malformed binary cycle certificate file: {e}"
        return 2
      | .ok (mul, abi, code, progs) =>
        match elf with
        | none =>
          status := max status (← runBinary "that the code is the binary's is trusted (no --elf)" mul abi code progs)
        | some (f, im) =>
          let fns := progs.flatMap fun (_, funs) => funs.map fun (n, F, _) => (n, F.entry)
          match ImperativeOptimization.Elf.check im code.base code.hw fns with
          | some e =>
            IO.println s!"REJECTED {path}: the certificate's code is not the code of {f}: {e}"
            status := max status 1
          | none =>
            status := max status (← runBinary s!"the code and the function entries checked against {f}" mul abi code progs)
      continue
    if (Json.parse text).toOption.bind (fun j => (j.getObjValAs? String "format").toOption) == some "crosscheck-potential-certificates" then
      match Json.parse text >>= parsePotFile with
      | .error e =>
        IO.eprintln s!"{path}: malformed certificate file with potentials: {e}"
        return 2
      | .ok certs =>
        status := max status (← runPot certs)
      continue
    if (Json.parse text).toOption.bind (fun j => (j.getObjValAs? String "format").toOption) == some "crosscheck-graph-certificates" then
      match Json.parse text >>= parseGraphFile with
      | .error e =>
        IO.eprintln s!"{path}: malformed graph certificate file: {e}"
        return 2
      | .ok certs =>
        status := max status (← runGraph certs (args.contains "--lean"))
      continue
    if (Json.parse text).toOption.bind (fun j => (j.getObjValAs? String "format").toOption) == some "crosscheck-cycles" then
      match Json.parse text >>= parseCyclesFile with
      | .error e =>
        IO.eprintln s!"{path}: malformed cycle certificate file: {e}"
        return 2
      | .ok progs =>
        status := max status (← runCycles progs)
      continue
    match Json.parse text >>= parseFile with
    | .error e =>
      IO.eprintln s!"{path}: malformed certificate file: {e}"
      return 2
    | .ok progs =>
      for p in progs do
        let fs := p.funs.map (·.2)
        for ((name, F), i) in p.funs.zip (List.range p.funs.length) do
          match F.body with
          | none =>
            IO.println s!"ASSUMED  {name} (contract): bound {showFB F}"
          | some b =>
            let ok := checkFun (fs.take i) F
            let conds := assumesA b
            printAssumes name (conds.map (fun cs => showAssn p.vars (cs.map PExp.toLin)))
            let rel := if conds.isEmpty then "" else " (relative to the assumed conditions)"
            IO.println s!"{if ok then "ACCEPTED" else "REJECTED"} {name}: bound {showFB F}{rel}"
            if printIt then
              IO.println s!"  pre:  {showAssn p.vars F.pre}"
              IO.print (showCmd p.vars "    " b)
              IO.println s!"  post: {showAssn p.vars F.post}"
            if !ok then status := max status 1
            -- the verified `validate` (theorem `MiniC.validated_sound`)
            match p.sources.getD i none with
            | none => pure ()
            | some src =>
              -- plain mini-C: `validate`; with jumps: `validateJ`, and no body of the
              -- program touches the ghost variables (`quietCmd`)
              -- the bodies of the file's functions, which a call of the source may appear
              -- as, inlined (`vmatch`)
              let bs := fs.map (·.body)
              let (okV, lowered, note) := match src with
                | .plain s => (validate bs b s, lower s,
                    if validate [] b s then "" else " (with calls inlined)")
                | .jumps r j =>
                  let G := ghostSet r j
                  let callable := fs.take i
                  let quiet := callable.all fun F' => match F'.body with
                    | some b' => quietCmd i (costVar :: G) G b'
                    | none => true
                  (validateJ bs i b r j && quiet, (elim r i j).bind lower,
                    (if j.ghosts.isEmpty then ""
                     else if callable.any (·.body.isNone) then
                       " (with jumps; the contracts it may call are assumed not to touch its flags)"
                     else " (with jumps)") ++
                    (if validateJ [] i b r j then "" else " (with calls inlined)"))
              if okV then
                IO.println s!"VALIDATED {name}: the certificate's program is the lowering of its source{note}"
              else
                IO.println s!"NOT VALIDATED {name}: the certificate's program is not the lowering of its source"
                if printIt then
                  IO.println "  certificate's program (normal form):"
                  IO.print (showCmd p.vars "    " (nf b))
                  match lowered with
                  | some d =>
                    IO.println "  source, lowered (normal form):"
                    IO.print (showCmd p.vars "    " (nf d))

                  | none => IO.println "  source: not in the fragment (a loop test that is not a conjunction of comparisons, or jumps that cannot be eliminated)"
                status := max status 1
        -- the decision of the verified `checkProgram` (theorem `program_sound`)
        let okP := checkProgram fs
        if p.funs.length > 1 || p.funs.any (·.2.body.isNone) then
          let rel := ((relTo (p.funs.any (·.2.body.isNone))
            (p.funs.any fun f => match f.2.body with | some b => !(assumesA b).isEmpty | none => false)).map
              (s!" ({·})")).getD ""
          IO.println (s!"PROGRAM  {p.name}: {if okP then "ACCEPTED" else "REJECTED"}" ++ rel)
        if !okP then status := max status 1
        -- response-time claims (theorem `Interrupts.rtaHolds_sound`)
        for (rname, task, hs, R) in p.responses do
          let costOf (fname : String) : Option Nat :=
            match p.funs.find? (·.1 == fname) with
            | some (_, F) =>
              if F.body.isSome && okP && F.bound.co.all (· == 0) then some F.bound.c else none
            | none => none
          match costOf task, hs.mapM (fun (h, T, o) => (costOf h).map (fun c => (c + o, T))) with
          | some C, some hl =>
            if rtaHolds C hl R then
              IO.println s!"RESPONSE {rname}: {task} completes within {R} (cost {C}; handlers {hl}; minimum inter-arrival times and overheads assumed)"
            else
              IO.println s!"RESPONSE {rname}: REJECTED (C + interference > {R}, or a period is 0)"
              status := max status 1
          | _, _ =>
            IO.println s!"RESPONSE {rname}: REJECTED (the task or a handler has no accepted constant bound)"
            status := max status 1
  return status
