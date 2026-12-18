module

public import Mettapedia.Validation.GSLT.FormationActionInputs
meta import Mettapedia.Validation.GSLT.FormationActionInputs

/-!
# A transported proof and an unrelated proof of the same target claim
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationActions.Identification

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Patterns.Closed
open Transport

open Judgments.Meaning (declIndex)

def middle : Vocabulary := {receiving with values := ["X","Y","U"]}

def renameFirst : Plan :=
  {identify with symbols := {identify.symbols with
    constructors := [("A","X"),("B","Y"),("C","U"),("Pair","Both"),
      ("Here","There"),("Hot","On")]}}

def mergeNext : Plan :=
  {symbols := {constructors := [("X","Z"),("Y","Z"),("U","W")]}}

variable {P Q : Stage}

def conflict (f : Arrow P Q) (q : P.goal) (c : P.receipt) (d : Q.receipt) : Bool :=
  P.replay c q && !f.enabled c && Q.replay d (f.goal q)

/-- A different proof exists at the target, but the specified one
cannot be sent at any operational test bound. -/
theorem separates {f : Arrow P Q} {q : P.goal} {c : P.receipt} {d : Q.receipt}
    (computed : conflict f q c d) :
    Answer P.model P.heads P.rules q ∧
    Answer Q.model Q.heads Q.rules (f.goal q) ∧
    ∀ n, ¬ Q.replay (f.forward n c) (f.goal q) := by
  obtain ⟨paired,accepted⟩ := Bool.and_eq_true_iff.mp computed
  obtain ⟨source,failed⟩ := Bool.and_eq_true_iff.mp paired
  refine ⟨Replay.sound _ _ source,Replay.sound _ _ accepted,?_⟩
  intro n moved
  rw [f.necessary source moved] at failed
  contradiction

def comparison (P Q : Stage) (f : Arrow P Q) (i : Fin P.heads.length)
    (y : Pattern) : Except String (P.goal × P.receipt × Q.receipt) := do
  let x := lit "A"
  let plan := proof original P.program x y "Apart"
  let output := proof receiving Q.program (f.term x) (f.term y) "Grant"
  let some c := Patterns.Closed.issue P.program .empty 1 [] plan | throw "missing input"
  let some d := Patterns.Closed.issue Q.program .empty 1 [] output | throw "missing alternate"
  return (⟨(0:Nat),[],(i,args original x y)⟩,c,d)

def controls : Except String Unit := do
  let P ← stage original false false
  let Q ← stage receiving true false
  let M ← stage middle true false
  let R ← stage receiving true true
  let some f := identify.read P Q | throw "identification failed"
  let some h := renameFirst.read P M | throw "intermediate renaming failed"
  let some g := mergeNext.read M Q | throw "second leg failed"
  let some i := declIndex P.heads "conv" | throw "unknown comparison"
  unless f.term (lit "A") == f.term (lit "B") && f.term (lit "A") != f.term (lit "C") do
    throw "unexpected constructor fibres"
  let (q,c,d) ← comparison P Q f i (lit "B")
  unless conflict f q c d && h.check q c 1 && !(h.comp g).enabled c &&
      !(g.enabled (h.forward 1 c)) do throw "an actual apartness test was lost"
  let (ok,s,_) ← comparison P Q f i (lit "C")
  unless f.check ok s 1 && h.check ok s 1 && (h.comp g).check ok s 1 &&
      g.check (h.goal ok) (h.forward 1 s) 1 do throw "an unused identification blocked a proof"
  unless identify.symbols.verify P.base.family.signature R.base.family.signature &&
      !(decide (identify.Legal P R)) && (identify.read P R).isNone do
    throw "an index transposition escaped the judgment check"

#print axioms separates
#guard controls.isOk

end Mettapedia.Validation.GSLT.FormationActions.Identification
