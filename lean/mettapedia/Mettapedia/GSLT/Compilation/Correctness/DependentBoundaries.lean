module

public import Mettapedia.GSLT.Compilation.Correctness.DependentReplay
public import Mettapedia.GSLT.Compilation.Correctness.DependentNominal
public import Mettapedia.GSLT.Compilation.Correctness.PathConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking

/-!
# Movement in a dependent sequent

A request can ask for a declared judgment, an equation, a step, a
finite path, freshness or a structural inequality. A point of a computation
includes its ambient telescope, the hypotheses in effect there and
the dependent type of the current object. The types of successive
objects are allowed to differ. Two adjacent edges must nevertheless
agree on their entire shared point.

A movement contributes no new symbol to the object signature.
Substitution acts simultaneously on the terms and on their types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

structure Endpoint (n : Nat) where
  type : Term n
  value : Term n
  deriving DecidableEq

def Endpoint.atSub (σ : Assignment n m) (x : Endpoint n) : Endpoint m :=
  ⟨subst σ x.type,subst σ x.value⟩

def Endpoint.requirements (Γ : Context n) (x : Endpoint n) : List Check :=
  [.scope (.snoc Γ x.type),.field Γ x.value x.type]

theorem Endpoint.checked (e : Entry) (Γ : Context n) (x : Endpoint n) :
    (∃ h, replay e (x.requirements Γ) h) ↔
      FormationSensitive.ContextFormation (rules e) (.snoc Γ x.type) ∧
      FormationSensitive.ContextFormation (rules e) Γ ∧
      FormationSensitive.Typing (rules e) Γ x.value x.type := by
  rw [replay_iff]
  simp only [Valid,requirements,List.forall_mem_cons,List.not_mem_nil,false_implies,
    Check.answer,DependentFormation.answers_iff]
  exact ⟨fun h => ⟨h.1,h.2.1.context,h.2.1.typing⟩,fun h => ⟨h.1,⟨h.2.1,h.2.2⟩,fun _ => trivial⟩⟩

inductive Goal (ds : Signature) (n : Nat) where
  | judgment (q : Call ds n)
  | step (left right : Endpoint n)
  | path (left right : Endpoint n)
  | absent (name value : Endpoint n)
  | equation (type left right : Term n)
  | apart (type left right : Term n)
  deriving DecidableEq

def Goal.atSub (σ : Assignment n m) : Goal ds n → Goal ds m
  | .judgment q => .judgment (q.atSub σ)
  | .step x y => .step (x.atSub σ) (y.atSub σ)
  | .path x y => .path (x.atSub σ) (y.atSub σ)
  | .absent x y => .absent (x.atSub σ) (y.atSub σ)
  | .equation a x y => .equation (subst σ a) (subst σ x) (subst σ y)
  | .apart a x y => .apart (subst σ a) (subst σ x) (subst σ y)

def Goal.requirements (Γ : Context n) : Goal ds n → List Check
  | .judgment q => q.requirements Γ
  | .step x y | .path x y | .absent x y => x.requirements Γ ++ y.requirements Γ
  | .equation a x y | .apart a x y =>
    [.scope (.snoc Γ a),.field Γ x a,.field Γ y a]

structure Sequent (ds : Signature) where
  depth : Nat
  context : Context depth
  assumptions : List (Call ds depth)
  goal : Goal ds depth
  deriving DecidableEq

def Sequent.requirements (q : Sequent ds) : List Check :=
  q.assumptions.flatMap (Call.requirements q.context) ++ q.goal.requirements q.context

def ask (q : Request ds) : Sequent ds :=
  ⟨_,q.context,q.assumptions,.judgment q.goal⟩

theorem ask_iff (e : Entry) (q : Request ds) :
    (∃ h, replay e (ask q).requirements h) ↔ Valid e q.guards :=
  replay_iff _ _

theorem ask_injective : Function.Injective (ask (ds := ds)) := by
  rintro ⟨n,Γ,hs,x⟩ ⟨m,Δ,ks,y⟩ eq
  cases eq
  rfl

structure Point (ds : Signature) where
  depth : Nat
  context : Context depth
  assumptions : List (Call ds depth)
  endpoint : Endpoint depth
  deriving DecidableEq

def observe : Sequent ds → Shape (Point ds)
  | ⟨_,Γ,hs,.step x y⟩ => .step ⟨_,Γ,hs,x⟩ ⟨_,Γ,hs,y⟩
  | ⟨_,Γ,hs,.path x y⟩ => .path ⟨_,Γ,hs,x⟩ ⟨_,Γ,hs,y⟩
  | ⟨_,Γ,hs,.equation a x y⟩ => .equation ⟨_,Γ,hs,⟨a,x⟩⟩ ⟨_,Γ,hs,⟨a,y⟩⟩
  | _ => .ordinary

theorem equation_fiber {q : Sequent ds} {x y : Point ds} (arrow : observe q = .equation x y) :
    x.depth = y.depth ∧ HEq x.context y.context ∧ HEq x.assumptions y.assumptions ∧
      HEq x.endpoint.type y.endpoint.type := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases g with
  | equation =>
    obtain ⟨rfl,rfl⟩ := Shape.equation.inj arrow
    exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  | _ => cases arrow

theorem connection {q : Sequent ds} {x y : Point ds} (arrow : observe q = .step x y) :
    x.depth = y.depth ∧ HEq x.context y.context ∧ HEq x.assumptions y.assumptions := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases g with
  | step =>
    obtain ⟨rfl,rfl⟩ := Shape.step.inj arrow
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  | _ => cases arrow

/-- Mark this one ambient name and compare the two renamed terms.
Bound variables below a lambda are unchanged by both renamings. -/
def absent (i : Fin n) (x : Term n) : Bool :=
  decide (rename (fun _ => (0 : Fin 2)) x =
    rename (fun j => if j = i then (1 : Fin 2) else 0) x)

theorem absent_iff (i : Fin n) (x : Term n) : absent i x ↔ i ∉ x.freeVariables := by
  rw [absent,decide_eq_true_iff,rename_eq_iff_agree_freeVariables]
  constructor
  · intro agree inside
    have impossible := agree i inside
    simp at impossible
  · intro missing j inside
    exact (ite_eq_right (show j ≠ i by rintro rfl; exact missing inside)).symm

/-- A structural inequality compares distinct terms at the same
type after substitution. A change of type cannot establish it. -/
def separated (q : Sequent ds) : Bool :=
  match q.goal with
  | .apart _ a b => decide (a ≠ b)
  | .absent ⟨_,.var i⟩ t => absent i t.value
  | .absent ⟨_,.const (.str .anonymous name)⟩ t =>
    (nominalName? name).any (fun x => ! (words t.value).contains x)
  | _ => false

theorem nominal_absent_iff (Γ : Context n) (hs : List (Call ds n)) (a : Term n)
    (sort x : String) (t : Endpoint n) :
    separated ⟨n,Γ,hs,.absent ⟨a,.const (Lean.Name.mkSimple (nominalHead sort x))⟩ t⟩ ↔
      x ∉ words t.value := by
  simp [separated]

theorem same_name {Γ : Context n} {hs : List (Call ds n)} (a b : Term n)
    (s t x : String) :
    ¬separated ⟨n,Γ,hs,.absent ⟨a,.const (Lean.Name.mkSimple (nominalHead s x))⟩
      ⟨b,.const (Lean.Name.mkSimple (nominalHead t x))⟩⟩ := by
  simp only [nominal_absent_iff,free_word,List.mem_singleton,not_true_eq_false,not_false_eq_true]


theorem separated_iff (Γ : Context n) (hs : List (Call ds n)) (a x y : Term n) :
    separated ⟨n,Γ,hs,.apart a x y⟩ ↔ x ≠ y :=
  decide_eq_true_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Endpoint.checked
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.connection
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.absent_iff
