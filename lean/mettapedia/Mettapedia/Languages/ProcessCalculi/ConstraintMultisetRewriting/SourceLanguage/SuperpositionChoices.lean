module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.StoreSupport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualObservationAction
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionHigherOrder

/-!
# Branching on a higher-order source equation

The equation F(a) = a has no principal solution. Retain the identity
of every other name and classify the solutions at F. This gives
a minimal complete pair for the contextual action and two different
readings of the later source call F(b).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.SuperpositionChoices

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit StoreSupport Superposition

abbrev F := ho [] [32] 0
abbrev A := ContextualObservationAction.action (fam mkeys)
abbrev Env := Assignment (fam mkeys) (fam mkeys)
abbrev Unary := Term (signature MSig (fam mkeys)) [()] ()

def call (n : String) : MData := hoD [] [32] 0 (sym n)

def equations := [(observe (call "a"),observe (sym "a"))]

theorem same_question (θ : Env) : A.Models θ equations ↔ Models θ hoStore := by
  simp only [SubstitutionAction.Models,equations,List.forall_mem_singleton,
    A,ContextualObservationAction.solves_observed_iff,Models,hoStore,call]

variable {X : Type} {target : X → MetaArity MSig}

theorem shape {θ : Assignment (fam mkeys) target} (solves : Models θ hoStore) :
    θ F = bv ∨ θ F = symAt "a" := by
  have eq : instantiate θ (hoD [] [32] 0 (sym "a")) = instantiate θ (sym "a") :=
    solves _ List.mem_cons_self
  rw [instantiate_hoD] at eq
  unfold F
  generalize θ (ho [] [32] 0) = t at eq ⊢
  rcases t with v | ⟨o,args⟩
  · cases v with
    | zero => exact Or.inl rfl
    | succ i => cases i
  rcases o with o | ⟨x⟩
  · cases o with
    | sym => cases args; cases eq; exact Or.inr rfl
    | num | tup | lam | hold | run => cases eq
  cases eq

/-- Unlike a closed example valuation, this does not decide the other names. -/
def setF (body : Unary) : Env :=
  Function.update (generator (fam mkeys)) F body

theorem atF (body : Unary) : setF body F = body := Function.update_self _ _ _

theorem unary_instance (σ : Env) (n : String) :
    instantiate σ (call n) =
    Mettapedia.OSLF.Binding.bind (argsToSub (S := signature MSig (fam mkeys))
      (bs := [()]) (Γ := []) (.cons (sym n) .nil)) (σ F) := rfl

def Shape {X : Type} {target : X → MetaArity MSig}
    (θ : Assignment (fam mkeys) target) : Prop :=
  θ F = bv ∨ θ F = symAt "a"

theorem classifies (σ : Env) : A.Models σ equations ↔ Shape σ := by
  rw [same_question]
  refine ⟨shape,?_⟩
  intro h e mem
  rw [hoStore,List.mem_singleton] at mem
  subst e
  change instantiate σ (call "a") = sym "a"
  rw [unary_instance]
  rcases h with left|right
  · rw [left]; rfl
  rw [right]; rfl

theorem unchanged (σ : Env) (solved : A.Models σ equations) :
    Assignment.compose σ (setF (σ F)) = σ := by
  funext i
  by_cases h : i = F
  · subst i
    change instantiate σ (setF (σ F) F) = σ F
    rw [atF]
    rcases (classifies σ).mp solved with left|right
    · rw [left]; rfl
    rw [right]; rfl
  change instantiate σ (setF (σ F) i) = σ i
  unfold setF
  rw [Function.update_of_ne h,instantiate_generator]

theorem determine {σ τ : Env}
    (h : ∀ t, A.E (A.apply σ t) (A.apply τ t)) : σ F = τ F := by
  have eq := h (observe (hoD [] [32] 0 (bv (target := fam mkeys))))
  have same : instantiate σ (hoD [] [32] 0 (bv (target := fam mkeys))) =
      instantiate τ (hoD [] [32] 0 (bv (target := fam mkeys))) :=
    observe_injective (S := MSig) (source := fam mkeys) eq
  rwa [instantiate_hoD_bv,instantiate_hoD_bv] at same

theorem rigid {σ τ : Env} (solves : A.Models τ equations) (below : Factors A σ τ) :
    σ F = τ F := by
  obtain ⟨ν,h⟩ := below
  have eq := determine (τ := Assignment.compose ν τ) h
  change σ F = instantiate ν (τ F) at eq
  rcases (classifies τ).mp solves with left|right
  · rw [left] at eq ⊢; exact eq
  rw [right] at eq ⊢
  exact eq

def pair : Set Env := {σ | ∃ b : Unary, (b = bv ∨ b = symAt "a") ∧ σ = setF b}

theorem factor (σ : Env) (solved : A.Models σ equations) : Factors A σ (setF (σ F)) := by
  refine ⟨σ,fun t => ?_⟩
  change A.apply σ t = A.apply (Assignment.compose σ (setF (σ F))) t
  rw [unchanged σ solved]

theorem basis : MinimalComplete A equations pair where
  sound := by
    rintro u ⟨b,h,rfl⟩
    rw [classifies,Shape,atF]
    exact h
  complete σ solved := ⟨setF (σ F),⟨σ F,(classifies σ).mp solved,rfl⟩,factor σ solved⟩
  minimal := by
    rintro u ⟨b,_,rfl⟩ τ solved below
    have eq := rigid solved below
    rw [atF] at eq
    rw [eq]
    exact factor τ solved

/-- This second question is unasked when the first is solved. -/
theorem later {σ : Env} (solves : A.Models σ equations) :
    (σ F = bv ∧ instantiate σ (call "b") = sym "b") ∨
    (σ F = symAt "a" ∧ instantiate σ (call "b") = sym "a") := by
  rw [unary_instance]
  rcases (classifies σ).mp solves with left|right
  · rw [left]
    exact Or.inl ⟨rfl,rfl⟩
  rw [right]
  exact Or.inr ⟨rfl,rfl⟩

/-- A negative syntactic test, not a proof of semantic disequality. -/
def apart (θ : Env) := instantiate θ (call "b") ≠ sym "a"

theorem respects : Respects A apart := by
  intro σ τ h
  have eq : instantiate σ (call "b") = instantiate τ (call "b") :=
    observe_injective (S := MSig) (source := fam mkeys) (h (observe (call "b")))
  rw [apart,apart,eq]

theorem costable : CoStable A apart := by
  intro ν σ keep bad
  apply keep
  change instantiate (Assignment.compose ν σ) (call "b") = sym "a"
  rw [← instantiate_comp,show instantiate σ (call "b") = sym "a" from bad]
  rfl

def pin (b : Unary) :=
  equations ++ [(observe (hoD [] [32] 0 (bv (target := fam mkeys))), observe b)]

theorem rigid_body {b : Unary} (h : b = bv ∨ b = symAt "a") (σ : Env) :
    instantiate σ b = b := by
  rcases h with rfl|rfl <;> rfl

theorem pinned {b : Unary} (h : b = bv ∨ b = symAt "a") :
    A.Principal (pin b) (setF b) := by
  have test (σ : Env) : A.Models σ (pin b) ↔ A.Models σ equations ∧ σ F = b := by
    rw [pin,SubstitutionAction.models_append]
    simp only [A,SubstitutionAction.Models,List.forall_mem_singleton,
      ContextualObservationAction.solves_observed_iff,instantiate_hoD_bv,rigid_body h,F]
  refine ⟨(test _).mpr ⟨basis.sound _ ⟨b,h,rfl⟩,atF b⟩,?_⟩
  intro σ solved
  obtain ⟨yes,e⟩ := (test σ).mp solved
  rw [←e]
  exact factor σ yes

theorem projection_ok : apart (setF bv) := by
  rw [apart,unary_instance,atF]
  change sym "b" ≠ sym "a"
  decide +kernel

theorem constant_fails : ¬ apart (setF (symAt "a")) := by
  rw [apart,unary_instance,atF]
  exact fun ne => ne rfl

/-- Asking once for a guard true on every solution suppresses
the identity branch. Committing to the constant first suppresses
it as well. Keeping the two alternatives does not. -/
theorem split_readings :
    (∃ θ, A.Models θ equations ∧ apart θ) ∧
    ¬ A.Entails equations (Closure A equations apart) ∧
    A.Entails (pin bv) (Closure A (pin bv) apart) ∧
    ¬ A.Entails (pin (symAt "a")) (Closure A (pin (symAt "a")) apart) := by
  obtain ⟨single,committed,somewhere⟩ := readings_complete basis respects costable
  have one : setF bv ∈ pair := ⟨_,Or.inl rfl,rfl⟩
  have two : setF (symAt "a") ∈ pair := ⟨_,Or.inr rfl,rfl⟩
  exact ⟨somewhere.mpr ⟨_,one,projection_ok⟩,
    fun h => constant_fails (single.mp h _ two),
    (committed _ one _ (pinned (Or.inl rfl))).mpr projection_ok,
    fun h => constant_fails ((committed _ two _ (pinned (Or.inr rfl))).mp h)⟩

/-- The order is controlled by the consumer. These are solutions
of this equation only, not a general higher-order solver. -/
def branches (projectionFirst : Bool) : List Env :=
  if projectionFirst then [setF bv,setF (symAt "a")]
  else [setF (symAt "a"),setF bv]

theorem covers (order : Bool) (σ : Env) : σ ∈ branches order ↔ σ ∈ pair := by
  constructor
  · intro h
    have choices : σ = setF bv ∨ σ = setF (symAt "a") := by
      cases order <;> simp [branches] at h <;> tauto
    rcases choices with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,h⟩
  rintro ⟨b,h,rfl⟩
  rcases h with rfl|rfl <;> cases order <;> simp [branches]

def enumeration (order : Bool) : UnifierEnumeration A equations where
  report n := ⟨(branches order).take n,if 2 ≤ n then .finished else .cutOff⟩
  sound n u hu := by
    have mem : u ∈ (branches order).take n := Multiset.mem_coe.mp hu
    exact basis.sound u ((covers _ _).mp (List.mem_of_mem_take mem))
  complete n done σ solves := by
    obtain ⟨u,mem,below⟩ := basis.complete σ solves
    have bound : 2 ≤ n := by
      by_contra h
      simp [h] at done
    have len : (branches order).length ≤ n := by
      cases order <;> simpa [branches] using bound
    exact ⟨u,Multiset.mem_coe.mpr (by rw [List.take_of_length_le len]; exact (covers _ _).mpr mem),below⟩

theorem finish (order : Bool) :
    CompleteSet A equations {u | u ∈ ((enumeration order).report 2).answers} :=
  (enumeration order).completeSet (n := 2) rfl

theorem prefix_incomplete (order : Bool) :
    ¬ CompleteSet A equations {u | u ∈ ((enumeration order).report 1).answers} := by
  intro complete
  have one := complete.complete _ (basis.sound (setF bv) ⟨_,Or.inl rfl,rfl⟩)
  have two := complete.complete _ (basis.sound (setF (symAt "a")) ⟨_,Or.inr rfl,rfl⟩)
  obtain ⟨u,h,f⟩ := one
  obtain ⟨v,k,g⟩ := two
  have e : u = v := by
    cases order <;> simp [enumeration,branches] at h k <;> exact h.trans k.symm
  subst v
  have bad := (rigid (complete.sound _ h) f).trans (rigid (complete.sound _ h) g).symm
  rw [atF,atF] at bad
  contradiction

def replies (order : Bool) (budget : ℕ) :=
  ((branches order).take budget).map fun θ => instantiate θ (call "b")

theorem first_changes :
    replies true 1 = [sym "b"] ∧ replies false 1 = [sym "a"] := by
  simp only [replies,branches,↓reduceIte,Bool.false_eq_true,List.take_succ_cons,List.take_zero,
    List.map_cons,List.map_nil,unary_instance,atF]
  exact ⟨rfl,rfl⟩

theorem completed :
    replies true 2 = [sym "b",sym "a"] ∧ replies false 2 = [sym "a",sym "b"] :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem bag_agrees : (replies true 2).Perm (replies false 2) := by
  rw [completed.1,completed.2]
  exact List.Perm.swap ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.SuperpositionChoices
