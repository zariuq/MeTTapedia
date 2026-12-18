module

public import Mettapedia.GSLT.Dynamics.CorrelationMemory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedMotiveReview

/-!
# When the residual may forget its selection

A query sees the support of observed pairs after an intervention,
not multiplicities, receipt identities or work. Read the actual machine
answers and compare them to the two columns of the review table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.MotiveReviewObservers

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId
open Mettapedia.GSLT.Dynamics CorrelationMemory
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation FormationSensitiveContextual
open ScopedActionTrace (Reading)
open PolarizedNeedInferenceService
open ReviewImplementation (World authority)
open ScopedMotiveReview
open DependentMotiveDemand (Input first second)

variable {A : Type} {m : ℕ}

def observe (read : Tower.Tm m → A) : Option (Reading Tower.Head Operation m) → Option (A × A)
  | some ⟨.pair x y,_⟩ => some (read x,read y)
  | _ => none

def side (u v : A) (flag : Bool) := if flag then v else u

def chart (u v u' v' : A) : Policy → Set (A × A)
  | .cache => joint (side u v) (once (side u v)) ()
  | .revisit => joint (side u v) (once (side u' v')) ()
  | .renew => reconstructed (side u v) (once (side u' v')) (fun _ => ()) ()

theorem cache_iff (u v u' v' : A) :
    chart u v u' v' .cache = chart u v u' v' .revisit ↔ u = u' ∧ v = v' := by
  constructor
  · intro eq
    have same (i : Bool) : side u v i = side u' v' i := by
      have mem : (side u v i,side u' v' i) ∈ chart u v u' v' .revisit := ⟨i,rfl⟩
      rw [← eq] at mem
      obtain ⟨j,h⟩ := mem
      exact (Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2
    exact ⟨same false,same true⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem renew_iff (u v u' v' : A) :
    chart u v u' v' .revisit = chart u v u' v' .renew ↔ u = v ∨ u' = v' := by
  have cmp := @binary_iff A Unit (fun _ => A) (side u v) (once (side u' v'))
  exact ⟨fun h => (cmp.mp fun _ => h.symm).imp id (· ()),
    fun h => (cmp.mpr (h.imp id fun eq _ => eq) ()).symm⟩

def decode (read : Tower.Tm m → A)
    (out : Bool × Option (Reading Tower.Head Operation m)) :=
  if out.1 then observe read out.2 else none

def signals (read : Tower.Tm m → A) (states : List (State m)) : Set (A × A) :=
  {z | some z ∈ (states.map view).map (decode read)}

theorem computed (read : Tower.Tm m → A) (x y u v : Tower.Tm m) (p : Policy) :
    {z | some z ∈ ((predict x y u v p).map (fun r => (true,some r))).map (decode read)} =
    chart (read x) (read y) (read u) (read v) p := by
  ext z
  cases p <;> simp [chart, joint,reconstructed,predict,decode,observe,outcome,once,
    side,Bool.exists_bool,eq_comm]
  tauto

variable {Γ Δ : DependentMotiveDemand.Context} (i : Input Γ) (c d : Reply)
    (ρ : Δ ⟶ i.basedContext) (old now : World) (read : Tower.Tm Δ.arity → A)

def observed (p : Policy) := signals read (runBoth i c d p ρ old now)

def inspect (x : Tower.Tm m) (r : Reply) (w : World) (see : Tower.Tm m → A) :=
  see (bundle x (decision (valid w r)))

theorem observed_eq (p : Policy) :
    observed i c d ρ old now read p =
      chart (inspect (first i ρ) c old read) (inspect (second i ρ) d old read)
        (inspect (first i ρ) c now read) (inspect (second i ρ) d now read) p := by
  unfold observed signals
  rw [exact_replay]
  exact computed ..

theorem share_iff :
    observed i c d ρ old now read .cache = observed i c d ρ old now read .revisit ↔
      inspect (first i ρ) c old read = inspect (first i ρ) c now read ∧
      inspect (second i ρ) d old read = inspect (second i ρ) d now read := by
  rw [observed_eq,observed_eq,cache_iff]

def collapse (w : World) (see : Tower.Tm Δ.arity → A) :=
  inspect (first i ρ) c w see = inspect (second i ρ) d w see

theorem forget_iff :
    observed i c d ρ old now read .revisit = observed i c d ρ old now read .renew ↔
      collapse i c d ρ old read ∨ collapse i c d ρ now read := by
  rw [observed_eq,observed_eq,renew_iff]
  rfl

theorem quote :
    observed i c d ρ old now id .revisit ≠ observed i c d ρ old now id .renew := by
  have neq (w : World) : ¬ collapse i c d ρ w id := by
    intro eq
    exact DependentMotiveDemand.quote_distinct i ρ (Tm.pair.inj eq).1
  exact fun eq => ((forget_iff ..).mp eq).elim (neq old) (neq now)

open DependentMotiveDemand (classify left right classify_typed classes_iff Same
  Indistinguishable support support_iff)

/-- Keep the verdict as the actual returned data, but identify equal
native terms at the specialized type. -/
noncomputable def evidence (t : Tower.Tm Δ.arity) : Option (QTerm Δ × Tower.Tm Δ.arity) :=
  match t with
  | .pair x (.pair answer (.refl _)) => (classify (i.motiveType.reindex ρ) x).map (·,answer)
  | _ => none

theorem at_left (w : World) :
    inspect (first i ρ) c w (evidence i ρ) =
      some (QTerm.mk (left i ρ), decision (valid w c)) := by
  change (classify (i.motiveType.reindex ρ) (left i ρ).code).map _ = _
  rw [classify_typed]
  rfl

theorem at_right (w : World) :
    inspect (second i ρ) d w (evidence i ρ) =
      some (QTerm.mk (right i ρ), decision (valid w d)) := by
  change (classify (i.motiveType.reindex ρ) (right i ρ).code).map _ = _
  rw [classify_typed]
  rfl

theorem collapse_iff (w : World) :
    collapse i c d ρ w (evidence i ρ) ↔
      Same (first i ρ) (second i ρ) ∧ valid w c = valid w d := by
  rw [collapse,at_left,at_right, Option.some.injEq,Prod.mk.injEq,classes_iff,
    decision_injective.eq_iff]

noncomputable def reports := observed i c d ρ old now (evidence i ρ)

theorem revalidation :
    reports i c d ρ old now .cache = reports i c d ρ old now .revisit ↔
      valid old c = valid now c ∧ valid old d = valid now d := by
  rw [reports,share_iff]
  simp only [at_left,at_right,Option.some.injEq,Prod.mk.injEq,decision_injective.eq_iff,true_and]

theorem reselection :
    reports i c d ρ old now .revisit = reports i c d ρ old now .renew ↔
      Same (first i ρ) (second i ρ) ∧ (valid old c = valid old d ∨ valid now c = valid now d) := by
  rw [reports,forget_iff,collapse_iff,collapse_iff,and_or_left]

theorem policies :
    reports i c d ρ old now .revisit = reports i c d ρ old now .renew ↔
      (NativeEliminatorSpines.Recoverable (subst (DependentMotiveDemand.parameters i ρ) i.motive)
        ∨ DependentMotiveDemand.Reflects i ρ) ∧
      (valid old c = valid old d ∨ valid now c = valid now d) := by
  rw [reselection, ← support_iff, DependentMotiveDemand.the_two_cases]

theorem cannot_freeze :
    reports i good bad ρ authority revised .cache ≠ reports i good bad ρ authority revised .revisit := by
  intro eq
  have wrong := ((revalidation ..).mp eq).1
  rw [accepts,revoked] at wrong
  cases wrong

theorem cannot_renew_before :
    reports i good bad ρ authority authority .revisit ≠
      reports i good bad ρ authority authority .renew := by
  intro eq
  have wrong := ((reselection ..).mp eq).2
  simp [accepts,refuses] at wrong

theorem may_renew_after :
    reports i good bad ρ authority revised .revisit =
      reports i good bad ρ authority revised .renew ↔
      Indistinguishable i support ρ := by
  rw [reselection,support_iff,revoked,revoked]
  simp

/-- All the changes below concern one native program family. Only
the substitution, policy, authority or observer changes. -/
theorem reversed :
    let r := i.reflSection
    let before := reports i good bad r authority authority
    let after := reports i good bad r authority revised
    (before .cache = before .revisit ∧ before .revisit ≠ before .renew) ∧
    (after .cache ≠ after .revisit ∧ after .revisit = after .renew) ∧
    observed i good bad r authority revised id .revisit ≠
      observed i good bad r authority revised id .renew := by
  exact ⟨⟨(revalidation ..).mpr ⟨rfl,rfl⟩,cannot_renew_before i _⟩,
    ⟨cannot_freeze i _,(may_renew_after ..).mpr (DependentMotiveDemand.at_reflexivity i).1⟩,
    quote i _ _ _ _ _⟩

theorem cache_implies {u v u' v' : A}
    (h : chart u v u' v' .cache = chart u v u' v' .renew) :
    chart u v u' v' .cache = chart u v u' v' .revisit := by
  have same (i : Bool) : side u v i = side u' v' i := by
    have mem : (side u v i,side u' v' i) ∈ chart u v u' v' .renew := ⟨i,i,rfl,rfl⟩
    rw [← h] at mem
    obtain ⟨j,e⟩ := mem
    exact (Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2
  exact (cache_iff ..).mpr ⟨same false,same true⟩

theorem cache_implies_revisit
    (e : reports i c d ρ old now .cache = reports i c d ρ old now .renew) :
    reports i c d ρ old now .cache = reports i c d ρ old now .revisit := by
  rw [reports,observed_eq,observed_eq] at e ⊢
  exact cache_implies e

theorem three_distinct :
    let j := DependentMotiveDemand.openMotive
    let r := reports j good bad (𝟙 _) authority revised
    r .cache ≠ r .revisit ∧ r .revisit ≠ r .renew ∧ r .cache ≠ r .renew := by
  dsimp only
  let j := DependentMotiveDemand.openMotive
  refine ⟨cannot_freeze j _,fun h => DependentMotiveDemand.open_separates
    ((may_renew_after ..).mp h),?_⟩
  intro eq
  refine cannot_freeze j (𝟙 _) ?_
  exact cache_implies_revisit j _ _ _ _ _ eq

section Futures

variable (allowed : Set World)

def column (w : World) := side
  (inspect (first i ρ) c w read) (inspect (second i ρ) d w read)

/-- This is a key for a replacement policy on the two occurrences.
It is not a representation of the whole machine state. -/
def Sufficient {K : Type*} (k : Bool → K) :=
  Exact (column i c d ρ read old)
    (fun w : allowed => column i c d ρ read w.val) k

theorem sufficient_iff {K : Type*} (k : Bool → K) :
    Sufficient i c d ρ old read allowed k ↔
      Function.Injective k ∨ ∀ w ∈ allowed,
      observed i c d ρ old w read .revisit = observed i c d ρ old w read .renew := by
  by_cases inj : Function.Injective k
  · exact iff_of_true (exact_of_injective inj) (.inl inj)
  have both : k false = k true := by
    by_contra h
    apply inj
    rintro (_|_) (_|_) eq <;> first | rfl | exact absurd eq h | exact absurd eq.symm h
  have blind : Sufficient i c d ρ old read allowed k ↔
      Exact (column i c d ρ read old) (fun w : allowed => column i c d ρ read w.val)
        (fun _ => ()) := by
    rw [Sufficient,exact_iff,exact_iff]
    refine ⟨fun h x y _ => h x y ?_,fun h x y _ => h x y rfl⟩
    cases x <;> cases y <;> simp [both]
  rw [blind,binary_iff,or_iff_right inj]
  simp only [forget_iff]
  change (collapse i c d ρ old read ∨ ∀ w : allowed, collapse i c d ρ w.val read) ↔ _
  constructor
  · rintro (h|h) w mem
    · exact .inl h
    · exact .inr (h ⟨w,mem⟩)
  intro h
  by_cases early : collapse i c d ρ old read
  · exact .inl early
  · exact .inr fun w => (h w w.property).resolve_left early

end Futures

theorem blind_after :
    Sufficient i good bad i.reflSection authority (evidence i i.reflSection)
      {w | PolarizedNeedProviderWorkload.scope ≠ w.2} (fun _ => ()) := by
  apply (sufficient_iff ..).mpr
  right
  intro w wrong
  apply (reselection ..).mpr
  refine ⟨(support_iff ..).mp (DependentMotiveDemand.at_reflexivity i).1,.inr ?_⟩
  rw [changed_scope wrong,changed_scope wrong]

theorem must_retain {allowed : Set World} (restorable : authority ∈ allowed)
    {K : Type*} (k : Bool → K) :
    Sufficient i good bad ρ authority (evidence i ρ) allowed k ↔ Function.Injective k := by
  rw [sufficient_iff]
  exact ⟨fun h => h.resolve_right fun badCase => cannot_renew_before i ρ
    (badCase authority restorable), Or.inl⟩

theorem quote_retains {allowed : Set World} (nonempty : allowed.Nonempty)
    {K : Type*} (k : Bool → K) :
    Sufficient i c d ρ old id allowed k ↔ Function.Injective k := by
  rw [sufficient_iff]
  obtain ⟨w,mem⟩ := nonempty
  exact ⟨fun h => h.resolve_right fun badCase => quote i c d ρ old w (badCase w mem),Or.inl⟩

theorem loss_on_restore :
    let read := evidence i i.reflSection
    Sufficient i good bad i.reflSection authority read {revised} (fun _ => ()) ∧
    ¬ Sufficient i good bad i.reflSection authority read {revised, authority} (fun _ => ()) := by
  refine ⟨(sufficient_iff ..).mpr (.inr ?_),fun h => ?_⟩
  · intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact (reversed i).2.1.2
  · have inj := (must_retain i i.reflSection (allowed := {revised, authority})
      (by simp) _).mp h
    exact Bool.false_ne_true (inj (a₁ := false) (a₂ := true) rfl)

end Mettapedia.Languages.MeTTa.PrimeComparisons.MotiveReviewObservers
