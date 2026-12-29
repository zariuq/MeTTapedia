module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveTelescope
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Local facts of a recursor

The new names, the motives and the minor premises used to construct a
recursor must be present in its scope. Their absence cannot be repaired
by a different search strategy or a longer derivation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursorFacts

open Elimination (under family)
open UnseenValues (head)
open InductiveAdmission (abstractHead)
open Introductions (Clear)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)}

/-- This judgment is supplied locally. There are no introductions
for it in the entire logic, including the imported modules. -/
abbrev Supplied (j : Fin LogicRange.judgmentCount) :=
  Focus.Covers j [] [] (fun _ => false)

theorem new_local : Supplied (judgment% "new") := ⟨by kernel_reflexivity,by simp⟩
theorem motive_local : Supplied (judgment% "motive") := ⟨by kernel_reflexivity,by simp⟩
theorem method_local : Supplied (judgment% "method") := ⟨by kernel_reflexivity,by simp⟩

noncomputable section

def newAt (τ : Parameter [] → Ty H V) (d : T B Γ head) : J B Γ :=
  ⟨⟨.inl (judgment% "new"),τ⟩,.cons d .nil⟩

def motiveAt (τ : Parameter [] → Ty H V) (d : T B Γ head) (t : T B Γ expr)
    (f : T B (head :: Γ) expr) (s p : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "motive"),τ⟩,.cons d (.cons t (.cons (abstractHead f) (.cons s (.cons p .nil))))⟩

def methodAt (τ : Parameter [] → Ty H V) (c : T B Γ head) (f : T B (head :: Γ) expr)
    (d b z : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "method"),τ⟩,.cons c (.cons (abstractHead f) (.cons d (.cons b (.cons z .nil))))⟩

abbrev fresh (d : T B Γ head) := newAt noSorts d
abbrev motive (d : T B Γ head) (t : T B Γ expr)
    (f : T B (head :: Γ) expr) (s p : T B Γ expr) := motiveAt noSorts d t f s p
abbrev method (c : T B Γ head) (f : T B (head :: Γ) expr) (d b z : T B Γ expr) :=
  methodAt noSorts c f d b z

end

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- No part of a library that talks only about declarations can
introduce a local binder on behalf of the containing declaration. -/
theorem local_iff {n : Fin LogicRange.judgmentCount} (localOnly : Supplied n)
    (lines : ∀ a, A a → Clear n a) {j : J B Γ} (kind : j.head.index = .inl n) :
    From A ⟨Γ,hs,j⟩ ↔ j ∈ hs := by
  obtain ⟨C⟩ := exists_interpretation B
  let P (q : Query Judged B) : Prop := q.conclusion.head.index = .inl n → q.conclusion ∈ q.hypotheses
  have closed := localOnly.closed C (D := From A) (E := P) (pageOf logicText).derivesBy_closed
    (fun mem _ => mem) (fun _ apart same => (apart same).elim) (by simp)
    (fun _ none => by cases none)
  refine ⟨fun h => (h _ closed ?_).2 kind,(pageOf logicText).derivesBy_closed.hypothesis⟩
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1),?_⟩
  intro same
  rcases rule with law | line
  · cases law
    cases same
  · cases line with
    | line _ hit => exact (lines _ hit same).elim

theorem fresh_iff (lines : ∀ a, A a → Clear (judgment% "new") a) (d : T B Γ head) :
    From A ⟨Γ,hs,fresh d⟩ ↔ fresh d ∈ hs := local_iff new_local lines rfl

theorem motive_iff (lines : ∀ a, A a → Clear (judgment% "motive") a)
    (d : T B Γ head) (t : T B Γ expr) (f : T B (head :: Γ) expr) (s p : T B Γ expr) :
    From A ⟨Γ,hs,motive d t f s p⟩ ↔ motive d t f s p ∈ hs := local_iff motive_local lines rfl

theorem method_iff (lines : ∀ a, A a → Clear (judgment% "method") a)
    (c : T B Γ head) (f : T B (head :: Γ) expr) (d b z : T B Γ expr) :
    From A ⟨Γ,hs,method c f d b z⟩ ↔ method c f d b z ∈ hs := local_iff method_local lines rfl


section
omit [DecidableEq V]

/-- A local expression variable has at most one role, including across
the transition from motives to methods. Duplicating a fact is harmless. -/
abbrev Roles (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) :=
  Var Γ expr → Option (J B Γ)

inductive Accounted (roles : Roles B Γ) : J B Γ → Prop
  | other {j} : Clear (judgment% "motive") j → Clear (judgment% "method") j → Accounted roles j
  | motiveSlot {x d t f s} : roles x = some (motive d t f s (.var x)) →
      Accounted roles (motive d t f s (.var x))
  | methodSlot {x c f d b} : roles x = some (method c f d b (.var x)) →
      Accounted roles (method c f d b (.var x))

def Scoped (hs : Facts Judged B Γ) : Prop :=
  ∃ roles : Roles B Γ, ∀ j ∈ hs, Accounted roles j

noncomputable def raiseFact (j : J B Γ) : J B (expr :: Γ) :=
  show HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged V) B
    ([expr] ++ Γ) from j.weaken [expr]

noncomputable def extend (roles : Roles B Γ) (new : Option (J B (expr :: Γ))) : Roles B (expr :: Γ)
  | .zero => new
  | .succ x => (roles x).map (fun j => raiseFact j)

theorem Accounted.weaken {roles : Roles B Γ} {j : J B Γ} (ok : Accounted roles j)
    (new : Option (J B (expr :: Γ))) :
    Accounted (extend roles new) (raiseFact j) := by
  cases ok with
  | other a b => exact .other a b
  | @motiveSlot x d t f s h =>
    refine Accounted.motiveSlot (x := .succ x) (d := under d) (t := under t)
      (f := reopenUnder expr f) (s := under s) ?_
    change (roles x).map raiseFact = _
    rw [h]
    rfl
  | @methodSlot x c f d b h =>
    refine Accounted.methodSlot (x := .succ x) (c := under c) (d := under d)
      (f := reopenUnder expr f) (b := under b) ?_
    change (roles x).map raiseFact = _
    rw [h]
    rfl

theorem Scoped.weaken (ok : Scoped hs) : Scoped (FamilyFormation.below expr hs) := by
  obtain ⟨roles,known⟩ := ok
  refine ⟨extend roles none,?_⟩
  intro _ mem
  obtain ⟨prior,here,rfl⟩ := List.mem_map.mp mem
  exact (known prior here).weaken _

theorem Scoped.insert (ok : Scoped hs) {j : J B (expr :: Γ)}
    (slot : ∀ roles : Roles B Γ, Accounted (extend roles (some j)) j) :
    Scoped (j :: FamilyFormation.below expr hs) := by
  obtain ⟨roles,known⟩ := ok
  refine ⟨extend roles (some j),?_⟩
  intro _ mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact slot roles
  obtain ⟨prior,here,rfl⟩ := List.mem_map.mp earlier
  exact (known prior here).weaken _

theorem Scoped.introduce (ok : Scoped hs) (d : T B Γ head) :
    Scoped (fresh d :: hs) := by
  obtain ⟨roles,known⟩ := ok
  refine ⟨roles,?_⟩
  intro _ mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact .other (by nofun) (by nofun)
  exact known _ earlier

theorem Scoped.bind_motive (ok : Scoped hs) (d : T B Γ head) (t : T B Γ expr)
    (f : T B (head :: Γ) expr) (s : T B Γ expr) :
    Scoped (motive (under d) (under t) (reopenUnder expr f) (under s) (.var .zero) ::
      FamilyFormation.below expr hs) :=
  ok.insert fun _ => .motiveSlot rfl

theorem Scoped.bind_method (ok : Scoped hs) (c : T B Γ head) (f : T B (head :: Γ) expr)
    (d b : T B Γ expr) :
    Scoped (method (under c) (reopenUnder expr f) (under d) (under b) (.var .zero) ::
      FamilyFormation.below expr hs) :=
  ok.insert fun _ => .methodSlot rfl

theorem Scoped.opening (N : Type) (n : Nat) :
    Scoped (FamilyFormation.below head (Ordinary.context N n)) := by
  have clear : ∀ a ∈ Ordinary.context N n,
      Clear (judgment% "motive") a ∧ Clear (judgment% "method") a := by
    induction n with
    | zero => exact fun _ none => (List.not_mem_nil none).elim
    | succ n ih =>
      intro j mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact ⟨by nofun,by nofun⟩
      obtain ⟨prior,here,rfl⟩ := List.mem_map.mp earlier
      exact ⟨(ih prior here).1,(ih prior here).2⟩
  refine ⟨fun _ => none,?_⟩
  intro j mem
  obtain ⟨prior,here,rfl⟩ := List.mem_map.mp mem
  exact .other (clear prior here).1 (clear prior here).2

end


section
omit [DecidableEq V]
variable {roles : Roles B Γ} {d c : T B Γ head} {t s p u b z : T B Γ expr}
  {f g : T B (head :: Γ) expr}

theorem Accounted.motive_role (recorded : Accounted roles (motive d t f s p)) :
    ∃ x : Var Γ expr, p = .var x ∧ roles x = some (motive d t f s p) := by
  cases recorded with
  | other no _ => exact (no rfl).elim
  | motiveSlot hit => exact ⟨_,rfl,hit⟩

theorem Accounted.method_role (recorded : Accounted roles (method c g u b z)) :
    ∃ x : Var Γ expr, z = .var x ∧ roles x = some (method c g u b z) := by
  cases recorded with
  | other _ no => exact (no rfl).elim
  | methodSlot hit => exact ⟨_,rfl,hit⟩

theorem Scoped.different (ok : Scoped hs) (m : motive d t f s p ∈ hs) (n : method c g u b z ∈ hs) :
    p ≠ z := by
  obtain ⟨roles,known⟩ := ok
  obtain ⟨x,rfl,one⟩ := (known _ m).motive_role
  obtain ⟨y,rfl,two⟩ := (known _ n).method_role
  intro same
  cases same
  cases one.symm.trans two

theorem Scoped.unique_motive (ok : Scoped hs) (left : motive d t f s p ∈ hs)
    (right : motive c u g b p ∈ hs) : d = c ∧ t = u ∧ f = g ∧ s = b := by
  obtain ⟨roles,known⟩ := ok
  obtain ⟨x,rfl,one⟩ := (known _ left).motive_role
  obtain ⟨y,same,two⟩ := (known _ right).motive_role
  cases same
  cases one.symm.trans two
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Scoped.unique_method (ok : Scoped hs) (left : method d f t s p ∈ hs)
    (right : method c g u b p ∈ hs) : d = c ∧ f = g ∧ t = u ∧ s = b := by
  obtain ⟨roles,known⟩ := ok
  obtain ⟨x,rfl,one⟩ := (known _ left).method_role
  obtain ⟨y,same,two⟩ := (known _ right).method_role
  cases same
  cases one.symm.trans two
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A fixed sort in place of the local motive would give the wrong
recursor type even for a proposition without constructors. -/
theorem Scoped.no_sort (ok : Scoped hs) (u : T B Γ level) :
    motive d t f s (UnseenValues.sortAt noSorts u) ∉ hs := by
  obtain ⟨roles,known⟩ := ok
  intro mem
  obtain ⟨_,eq,_⟩ := (known _ mem).motive_role
  cases eq
end

end RecursorFacts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
