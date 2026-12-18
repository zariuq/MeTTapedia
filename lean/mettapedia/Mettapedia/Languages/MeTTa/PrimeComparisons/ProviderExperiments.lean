module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderReplay

/-!
# Which choices survive every future request?

A client chooses a request, may refuse it, sees the ordered replies and
can adapt the next proof requests to each event word. A server keeps
its delivery discipline, but not a selected provider across submissions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderExperiments
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Presentation PolarizedNeed PolarizedNeedMachine
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open ProviderDeclaration
open ProviderSemantics
open _root_.CategoryTheory Mettapedia.Computability ComputationalTrinity
open ContextualExperiments

abbrev Server := Policy × Nat
abbrev servers : Face (Type) := yoneda.obj Server

abbrev entry {a : (Type)ᵒᵖ} (s : servers.obj a) (i : a.unop) : Server :=
  (show a.unop ⟶ Server from s) i

structure Play (a b : (Type)ᵒᵖ) where
  here : a.unop
  version : Nat
  ask : Candidate
  update : Answer × List Event → b.unop → Nat

def deliver {a b : (Type)ᵒᵖ} (r : Play a b) (p : Policy) (n : Nat) :
    Option (List ((Answer × List Event) × servers.obj b)) :=
  if n = r.version then
    some ((report p r.ask).map fun out =>
      (out, TypeCat.ofHom (fun t => (p, r.update out t))))
  else none

abbrev protocol : Interface servers where
  Request := Play
  Label := Answer × List Event
  act r s := deliver r (entry s r.here).1 (entry s r.here).2

def versionTests : Tests servers := fun a t =>
  ∃ (i : a.unop) (n : Nat), t = fun x => (entry x i).2 = n

abbrev reduced : Face (Type) := yoneda.obj (List (List Event) × Nat)

def summary : servers ⟶ reduced :=
  yoneda.map (TypeCat.ofHom fun s => (histories s.1, s.2))

theorem same {a : (Type)ᵒᵖ} {s t : servers.obj a} (eq : summary.app a s = summary.app a t)
    (i : a.unop) : histories (entry s i).1 = histories (entry t i).1 ∧
      (entry s i).2 = (entry t i).2 :=
  Prod.mk.inj (congrArg (fun f : a.unop ⟶ List (List Event) × Nat => f i) eq)

variable {a b : (Type)ᵒᵖ}

theorem menu_as_report (r : Play a b) (s : servers.obj a) :
    menu protocol r s = if (entry s r.here).2 = r.version then
      some (report (entry s r.here).1 r.ask) else none := by
  change (deliver r _ _).map (List.map Prod.fst) = _
  unfold deliver
  split <;> simp [Function.comp_def]

theorem supported : Supports protocol versionTests summary where
  now _ _ t x y eq := by
    obtain ⟨i, n, rfl⟩ := t
    simp only [(same eq i).2]
  offer := by
    intro a b r x y eq
    change Play a b at r
    rw [menu_as_report, menu_as_report, (same eq r.here).2,
      (effects_iff r.ask _ _).mpr (same eq r.here).1]
  next := by
    intro a b r i x y eq
    change Play a b at r
    have e := same eq r.here
    unfold child
    dsimp only [protocol]
    change Option.map (summary.app b) ((deliver r (entry x r.here).1 (entry x r.here).2).bind _) =
      Option.map (summary.app b) ((deliver r (entry y r.here).1 (entry y r.here).2).bind _)
    unfold deliver
    rw [e.2, (effects_iff r.ask _ _).mpr e.1]
    generalize report (entry y r.here).1 r.ask = word
    split
    · simp only [Option.bind, List.getElem?_map, Option.map_map]
      cases word[i]? with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        apply congrArg Option.some
        apply ConcreteCategory.hom_ext
        intro j
        exact Prod.ext e.1 rfl
    · rfl

theorem experiment_iff (s t : servers.obj a) :
    kernel protocol versionTests a s t ↔ summary.app a s = summary.app a t := by
  refine ⟨fun h => ?_, greatest protocol versionTests supported⟩
  apply ConcreteCategory.hom_ext
  intro i
  have v : (entry s i).2 = (entry t i).2 :=
    (h _ (.now ⟨i, (entry t i).2, rfl⟩)).mpr rfl
  let r : Play a a := ⟨i, (entry t i).2, acceptedCandidate, fun _ _ => 0⟩
  have obs := menu_eq h r
  rw [menu_as_report, menu_as_report, ite_eq_left v, ite_eq_left rfl] at obs
  exact Prod.ext ((effects_iff r.ask _ _).mp (Option.some.inj obs)) v

def instanceAt (p : Policy) (n : Nat) : servers.obj (Opposite.op Bool) :=
  TypeCat.ofHom (fun _ => (p,n))

theorem protocol_exact (p q : Policy) (n m : Nat) :
    kernel protocol versionTests _ (instanceAt p n) (instanceAt q m) ↔
      histories p = histories q ∧ n = m := by
  rw [experiment_iff]
  refine ⟨fun h => same h true, fun h => ?_⟩
  apply ConcreteCategory.hom_ext
  exact fun _ => Prod.ext h.1 h.2

theorem adaptive_separation (n : Nat) (c : Candidate) :
    kernel protocol versionTests _ (instanceAt .eager n) (instanceAt .need n) ∧
    kernel protocol versionTests _ (instanceAt .name n) (instanceAt .delayed n) ∧
    ¬ kernel protocol versionTests _ (instanceAt .eager n) (instanceAt .name n) ∧
    ¬ kernel protocol versionTests _ (instanceAt .need n) (instanceAt .need (n+1)) ∧
    clock .eager c ≠ clock .need c := by
  simp only [protocol_exact, ne_eq, clock_iff]
  simp [histories]

/-- A family with one proof branch per call occurrence cannot be moved
through a view that keeps the value set alone. -/
theorem multiplicity_obstruction :
    ¬ Mettapedia.GSLT.Core.NonFactorization.Factors support
      (fun q => (report q.1 q.2).length) := by
  let c := acceptedCandidate
  refine Mettapedia.GSLT.Core.NonFactorization.NonTrivialFiber.not_factors
    ⟨(.eager, c), (.name, c), ?_, ?_⟩
  · rw [support_exact, support_exact]
  · change (report .eager c).length ≠ (report .name c).length
    rw [report_exact, report_exact, List.length_map, List.length_map]
    decide +kernel

open Mettapedia.TypeTheory.DependentFamilyObserverFactorization

/-- A continuation may select *which occurrence* to inspect. This is
a dependent result type, not just a Boolean observed of each reply. -/
abbrev Positions (q : ProviderSemantics.Request) := Fin (report q.1 q.2).length

def retainPositions :
    FamilyFactorization (fun q : ProviderSemantics.Request => histories q.1) Positions where
  targetFamily rows := Fin rows.length
  identify q := finCongr (by rw [report_exact, List.length_map])

theorem positions_lost : ¬ Nonempty (FamilyFactorization support Positions) := by
  let c := acceptedCandidate
  have eq : support (.need,c) = support (.name,c) := by rw [support_exact, support_exact]
  apply FamilyFactorization.not_nonempty_of_nonEquivalent_fibres eq
  rintro ⟨e⟩
  have impossible := Fintype.card_congr (show Fin (report .need c).length ≃
      Fin (report .name c).length from e)
  rw [Fintype.card_fin, Fintype.card_fin, report_exact, report_exact, List.length_map,
    List.length_map] at impossible
  contradiction

def inspectionTests : Tests servers := fun a t =>
  ∃ (i : a.unop) (v : Option Policy), t = fun x => inspect (body (entry x i).1) = v

/-- With code inspection the two indistinguishable pairs split. The
new test examines constructors without executing the term. -/
theorem inspection_iff (s t : servers.obj a) :
    kernel protocol (fun a p => versionTests a p ∨ inspectionTests a p) a s t ↔ s = t := by
  refine ⟨fun h => ?_, by rintro rfl _ _; exact Iff.rfl⟩
  apply ConcreteCategory.hom_ext
  intro i
  have code := (h _ (.now (.inr ⟨i, some (entry t i).1, rfl⟩))).mpr (read_back _ acceptedCandidate).1
  rw [(read_back _ acceptedCandidate).1] at code
  exact Prod.ext (Option.some.inj code)
    ((h _ (.now (.inl ⟨i, (entry t i).2, rfl⟩))).mpr rfl)

/-- No version primitive is necessary for this client. Trying the
version and observing refusal suffices, even if an accepted run
were to have no successful answers. -/
theorem version_observable (s t : servers.obj a) :
    kernel protocol (fun _ _ => False) a s t ↔ kernel protocol versionTests a s t := by
  constructor
  · apply (refine_iff protocol _ versionTests).mpr
    rintro a _ ⟨i, n, rfl⟩ x y eq
    let r : Play a a := ⟨i, n, acceptedCandidate, fun _ _ => 0⟩
    have same := congrArg Option.isSome (menu_eq eq r)
    rw [menu_as_report, menu_as_report] at same
    change (entry x i).2 = n ↔ (entry y i).2 = n
    simpa [r, apply_ite Option.isSome] using same
  · apply (refine_iff protocol versionTests _).mpr
    exact fun _ _ absurd => absurd.elim

open ContextualExperiments.PositionContext

def word (q : ProviderSemantics.Request) := report q.1 q.2
def answerAt (rows : ProviderReplay.Word) (n : Nat) := rows[n]?.map Prod.fst

theorem position_vs_value :
    PreservesSelection word (fun _ n => n) ∧ ¬ PreservesSelection word answerAt := by
  rw [selection_iff, selection_iff]
  refine ⟨fun _ _ _ e => Fin.ext e, fun all => ?_⟩
  have unique := all (.need,acceptedCandidate)
  unfold word at unique
  simp only [report_exact, histories, List.map_cons, List.map_nil] at unique
  have e := unique (a₁ := ⟨0,by decide⟩) (a₂ := ⟨1,by decide⟩) rfl
  exact Nat.zero_ne_one (congrArg Fin.val e)

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderExperiments
