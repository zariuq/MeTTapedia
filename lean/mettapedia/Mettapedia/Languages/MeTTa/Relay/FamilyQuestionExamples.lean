module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.FamilyQuestions
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.QuestionFold

/-!
# Receiving a type-valued fold on a declared counting family

Interpret the generated equations in the number model. Selecting the
base arm reveals a function type, not a result of that type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.FamilyQuestions.Counting

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid)
open InductionClient (Request)
open InductionEquations (Arguments Equation law)
open ConstructorFiring
open ConstructorLayer (EquationAt)
open SignatureFormation (sortAt)
open ConstantSubstitution
open ProductRecursion (send)
open TypedEquality TypedEquality.Normalization QuestionTelescope
open TowerNumbersModel (num zero succ numRec u)
open QuestionFold (theory levels system)

def request : Request :=
  ⟨⟨`Count, 0, .head 0, [⟨`start, .const `Count, []⟩,
    ⟨`tick, .pi (.const `Count) (.const `Count), [.child]⟩]⟩, 1⟩

theorem valid : Valid request.family :=
  (InductionArticle.verify_iff _).mp (by decide +kernel)

def names : Values Tower.Head 0 := fun c =>
  if c = request.key then .const numRec else
  if c = `Count then .const num else
  if c = `start then .const zero else
  if c = `tick then .const succ else .const c

def read (t : Term 0) := send sortAt names ids t

def base : Equation 0 := (law request 0).get (by decide +kernel)
def tick : Equation 0 := (law request 1).get (by decide +kernel)

open NumbersWithIdentity

private theorem equation {e : Equation 0}
    (h : ExecutableChecking.acceptsEquality system.R (ExecutableNumbersWithIdentity.choices levels)
      (ExecutableNumbersWithIdentity.reducer levels) 64 .nil
      (read e.left) (read e.right) (read e.type)) : EquationAt theory .nil names ids e :=
  ExecutableChecking.acceptsEquality_sound (S := system)
    (facts levels) (roots levels) (heads levels) (algebra levels) (formed levels)
    (ExecutableNumbersWithIdentity.choices levels) (ExecutableNumbersWithIdentity.reducer levels) h

theorem base_checked : EquationAt theory .nil names ids (base.change (n := 0) Fin.elim0) :=
  equation (by decide +kernel)

theorem tick_checked : EquationAt theory .nil names ids (tick.change (n := 0) Fin.elim0) :=
  equation (by decide +kernel)

private theorem checked {t T : Target 0}
    (h : ExecutableChecking.accepts system.R (ExecutableNumbersWithIdentity.choices levels)
      (ExecutableNumbersWithIdentity.reducer levels) 64 .nil t T) : Typed theory .nil t T :=
  ExecutableChecking.accepts_sound (S := system)
    (facts levels) (roots levels) (heads levels) (algebra levels) (formed levels)
    (ExecutableNumbersWithIdentity.choices levels) (ExecutableNumbersWithIdentity.reducer levels) h

def product : Term 0 := .pi (.const `Count) (.const `Count)
def addQuestion : Term 0 :=
  .lam (.lam (.pi (.id (.const `Count) (.var 1) (.var 1)) (.var 1)))
def header : List (Term 0) := [.lam (.head 0), product, addQuestion]
def op := applyArgs (.const request.key) header
def query : Term 0 := .app op (.const `start)

def usingRows (rows : List (Fin request.family.constructors.length)) :=
  dispatch (fun x y => decide (x = y)) ids op (.const `start) (compile request rows header)

theorem row_matters :
    usingRows [⟨1,by decide⟩,⟨0,by decide⟩] = some product ∧
    usingRows [⟨1,by decide⟩] = none := by
  decide +kernel

private def motiveAt : Tm Tower.Head 1 := .app (.lam (.head u)) (.var 0)

private theorem operator_typed : Typed theory .nil (read op) (.pi (.const num) motiveAt) := by
  apply checked
  decide +kernel

private theorem inputs :
    Arguments theory .nil (read (base.change (n := 0) Fin.elim0).type)
      (header.map read) (header.map read) (inst0 (.const zero) motiveAt) := by
  refine .cons (.refl ?_) (.cons (.refl ?_) (.cons (.refl ?_) .nil))
  all_goals apply checked; decide +kernel

theorem asks : Use theory .nil names ids query product (.head u) := by
  have raw : Use theory .nil names ids query product (inst0 (.const zero) motiveAt) :=
    .row (q := request) (i := ⟨0, by decide⟩) (eq := base) (op := op) (major := .const `start)
      (B := motiveAt) (xs := header) (indices := []) (supplied := []) (W := .app (.lam (.head 0)) (.const `start))
      valid rfl base_checked rfl operator_typed .nil (QuestionFold.numeral_typed 0).erase inputs
  exact .computeType raw (Relation.ReflTransGen.single (.betaPi (.head u) (.const zero)))

def idCount : Term 0 := .lam (.var 0)

theorem read_id : Holds theory .nil names ids idCount query := by
  apply checked
  decide +kernel

theorem received :
    Observe (Holds theory .nil names ids) (fun T A B => Opens theory .nil names ids T (.pi A B))
      (Holds theory .nil names ids) (.app idCount (.const `start)) 1 idCount product := by
  refine ⟨[.const `start],query,[.const `Count],.const `Count,.collect (.here _ _),read_id,?_,rfl⟩
  exact .ask (.rule asks (by decide +kernel)) (QuestionFold.numeral_typed 0).erase .done

theorem cannot_hide_dependency :
    unpack 1 (.pi (.head 0) (.var 0) : Term 0) = none ∧
    unpack 1 product = some ([.const `Count],.const `Count) ∧
    unpack 0 product = some ([],product) := by
  decide +kernel

def one : Term 0 := .app (.const `tick) (.const `start)
def nextQuery : Term 0 := .app op one
def expand : Term 0 := .app (.app addQuestion (.const `start)) query
def need : Term 0 := .id (.const `Count) (.const `start) (.const `start)

private theorem moreInputs :
    let args := (header ++ [Tm.const `start]).map read
    Arguments theory .nil (read (tick.change (n := 0) Fin.elim0).type)
      args args (inst0 (read one) motiveAt) := by
  refine .cons (.refl ?_) (.cons (.refl ?_) (.cons (.refl ?_) (.cons (.refl ?_) .nil)))
  all_goals apply checked; decide +kernel

theorem tick_opens :
    Opens theory .nil names ids nextQuery (.pi need (rename wk query)) := by
  have major : Typed theory .nil (read one) (.const num) := (QuestionFold.numeral_typed 1).erase
  have raw : Use theory .nil names ids nextQuery expand (inst0 (read one) motiveAt) :=
    .row (q := request) (i := ⟨1,by decide⟩) (eq := tick) (op := op) (major := one)
      (B := motiveAt) (xs := header ++ [Tm.const `start]) (indices := []) (supplied := [])
      (W := .app (.lam (.head 0)) one) valid rfl tick_checked rfl operator_typed .nil major moreInputs
  have step : Use theory .nil names ids nextQuery expand (.head u) :=
    .computeType raw (Relation.ReflTransGen.single (.betaPi (.head u) (read one)))
  refine .more (.rule step (by decide +kernel)) (.basic ?_)
  let b : Tm Tower.Head 1 := .lam (.pi (.id (.const num) (.var 1) (.var 1)) (.var 1))
  let t : Tm Tower.Head 1 := .pi (.id (.const num) (.const zero) (.const zero)) (.var 1)
  exact (Relation.ReflTransGen.single (.congAppFun (.betaPi b (.const zero)))).trans
    (Relation.ReflTransGen.single (.betaPi t (read query)))

def program : Term 0 := .lam (.lam (.var 0))
def call : Term 0 := .app (.app program (.refl (.const `start))) (.const `start)

theorem received_two :
    Observe (Holds theory .nil names ids) (fun T A B => Opens theory .nil names ids T (.pi A B))
      (Holds theory .nil names ids) call 2 program (pack [need,.const `Count] (.const `Count)) := by
  refine ⟨[.refl (.const `start),.const `start],nextQuery,[need,.const `Count],.const `Count,
    .collect (.collect (.here _ _)),?_,.ask tick_opens ?_ ?_,rfl⟩
  · apply checked
    decide +kernel
  · apply checked
    decide +kernel
  · rw [inst0_rename_wk]
    exact .ask (.rule asks (by decide +kernel)) (QuestionFold.numeral_typed 0).erase .done

theorem wrong_evidence : ¬ Holds theory .nil names ids (.refl one) need := by
  intro typed
  have formed := Typed.isType (S := system) typed .nil
  obtain ⟨A,_,below⟩ := Typed.generation (show Typed theory .nil (.refl (read one)) (read need) from typed)
  have eq := TypeLe.id_eq (S := system) (facts levels) below formed .nil
  have sides := TypeEq.id_injective (facts levels)
    (A := .const num) (a := (.const zero : Target 0)) (b := .const zero) eq.symm .nil
  have impossible := QuestionFold.positions (j := 0) (k := 1) sides.2.1
  cases impossible

end Mettapedia.Languages.MeTTa.Relay.FamilyQuestions.Counting
