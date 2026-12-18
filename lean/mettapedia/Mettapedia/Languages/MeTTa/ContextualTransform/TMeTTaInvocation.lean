module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.NativeMatchKernel

/-!
# Invocation by reading a definition

A single contextual rule takes an application, reads a definition and
enters its body. The second local is supplied entirely by the read. The
caller need not guess a result or know the body in advance. The frame
and result sort of both sides can be arbitrary.

A head lookup supplies an opened view. Entries are indexed by their
original occurrence, including when two entries have identical terms.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Invocation

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Contextual Hosting
open SourceLanguage.NativeQuery.MatchKernel (observedStore observed_models)
open Interface (Frames)
open Interface.Frames (Frame)

variable {S : Signature} {Γ : Ctx S} {s : S.Srt} {ι : Type} [DecidableEq ι]

inductive Port (ι : Type) where
  | request
  | definition (id : ι)
  | body
  deriving DecidableEq

open Port

abbrev Subject (Γ : Ctx S) (s : S.Srt) (F : Frame S) :=
  Term (signature S F.arity) Γ s

abbrev parameters (Γ : Ctx S) (s : S.Srt) : Frame S :=
  ⟨Fin 2, fun _ => (Γ, s)⟩

def param (Γ : Ctx S) (s : S.Srt) (i : Fin 2) : Subject Γ s (parameters Γ s) :=
  generator (parameters Γ s).arity i

variable (N : Nodes S Γ s)
local notation "action" => Frames.contextual S
local notation "L" => parameters Γ s
local notation "Entry" => SourceLanguage.NativeQuery.MatchKernel.Hosted.fact N

def invoke : Rule (Terms S) :=
  ⟨L, ⟨[observe (applyN N (param Γ s 0))], [observe (Entry (param Γ s 0) (param Γ s 1))],
    [], [], [observe (evalN N (param Γ s 1))]⟩, []⟩

def program : RuleSyntax.Program (Terms S) := {invoke N}

variable {F : Frame S} (K : EquationStore (Terms S F)) (a : Subject Γ s F)
  (ids : Finset ι) (lhs rhs : ι → Subject Γ s F) (i : ι)

def initial : State (Terms S) (Port ι) :=
  ⟨F, K, insert request (ids.image definition), fun
    | request => observe (applyN N a)
    | definition j => observe (Entry (lhs j) (rhs j))
    | body => observe (evalN N a)⟩

def useAt (i : ι) : Firing (Port ι) (declarations S) (program N) F :=
  canonical (S := S) (invoke N) (Program.singletonOccurrence _) ⟨[request], [definition i], [body]⟩ []

local notation "before" => initial N K a ids lhs rhs
local notation "fire" => useAt N (F := F) i
local notation "after" => Firing.result action before (fire)

theorem shapes : (fire).Shapes action before :=
  ⟨canonical_fresh before _ _ _ _, List.nodup_singleton _, List.nodup_singleton _,
    rfl, rfl, rfl, rfl⟩

theorem present : (after).present = insert body (ids.image definition) := by
  ext j
  cases j <;> simp [useAt, initial, canonical, Firing.result, Selection.commit,
    Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire]

private theorem enabled :
    Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Enabled
      (fun _ : Port ι => ()) (before).present ((fire).selection.commit (T := Unit)) ↔ i ∈ ids := by
  simp only [initial, useAt, canonical, Selection.commit]
  constructor
  · intro h
    simpa using h.kept_subset (show definition i ∈ ([definition i] : List (Port ι)).toFinset by simp)
  · intro h
    constructor <;> simp [h]

variable {B : Frame S} (σ : Assignment F.arity B.arity)
  (τ : Assignment (parameters Γ s).arity B.arity)

private theorem restrict :
    Assignment.compose (copair S (F := F) (N := L) (B := B) σ τ) (weakenNames S F L) = σ := by
  funext n
  exact instantiate_generator (copair S σ τ) (.inl n)

private theorem equations :
    (action).Models (copair S (F := F) (N := L) (B := B) σ τ) (after).knowledge ↔
      (action).Models σ K ∧ τ 0 = instantiate σ a ∧
        τ 0 = instantiate σ (lhs i) ∧ τ 1 = instantiate σ (rhs i) := by
  let u := copair S (F := F) (N := L) (B := B) σ τ
  let old := weakenNames S F L
  let fresh := canonicalOpening S F L
  let eq₁ := (instantiateObservation fresh (observe (applyN N (param Γ s 0))),
    instantiateObservation old (observe (applyN N a)))
  let eq₂ := (instantiateObservation fresh (observe (Entry (param Γ s 0) (param Γ s 1))),
    instantiateObservation old (observe (Entry (lhs i) (rhs i))))
  change (action).Models u ((action).applyStore old K ++ [eq₁] ++ [eq₂] ++ ([] : EquationStore (Terms S (Contextual.extend S F L)))) ↔ _
  have sub : (action).comp u old = σ := restrict σ τ
  rw [List.append_nil, Frames.models_append, Frames.models_append, Frames.models_applyStore, sub]
  change ((action).Models σ K ∧ (∀ e ∈ [eq₁], instantiateObservation u e.1 = instantiateObservation u e.2)) ∧
    (∀ e ∈ [eq₂], instantiateObservation u e.1 = instantiateObservation u e.2) ↔ _
  simp only [List.mem_singleton, forall_eq, and_assoc, u, eq₁, eq₂, fresh, old,
    copair_opening (F := F) (N := L) (B := B), copair_weaken (F := F) (N := L) (B := B)]
  change ((action).Models σ K ∧
    observe (instantiate τ (applyN N (param Γ s 0))) = observe (instantiate σ (applyN N a)) ∧
    observe (instantiate τ (Entry (param Γ s 0) (param Γ s 1))) =
      observe (instantiate σ (Entry (lhs i) (rhs i)))) ↔ _
  rw [instantiate_applyN, instantiate_applyN,
    SourceLanguage.NativeQuery.MatchKernel.Hosted.instantiate_fact N (B := B),
    SourceLanguage.NativeQuery.MatchKernel.Hosted.instantiate_fact N (B := B)]
  simp only [param, instantiate_generator]
  constructor
  · rintro ⟨known, call, fact⟩
    exact ⟨known, vec1_inj (N.args_eq (observe_injective call)),
      vec2_inj (N.args_eq (observe_injective fact))⟩
  · rintro ⟨known, call, head, result⟩
    exact ⟨known, congrArg observe (congrArg (applyN N) call),
      congrArg observe (congrArg₂ (Entry) head result)⟩

private theorem output :
    instantiateObservation (copair S (F := F) (N := L) (B := B) σ τ) ((after).label body) =
      observe (evalN N (τ 1)) := by
  have made := Firing.result_label_made (X := action) (s := before) (f := fire) (shapes N K a ids lhs rhs i)
    (show (body, instantiateObservation (canonicalOpening S F L) (observe (evalN N (param Γ s 1)))) ∈
      (fire).selection.made.zip ((fire).opened action).produce from List.mem_singleton_self _)
  rw [made, copair_opening]
  change observe (instantiate τ (evalN N (param Γ s 1))) = _
  rw [instantiate_evalN]
  simp only [param, instantiate_generator]

/-- At each solution of the caller's constraints the produced computation
is precisely the body with that solution applied. The freshly introduced
rule parameters do not escape into the caller. -/
theorem models (value : Terms S B) :
    ((action).Models σ K ∧ instantiate σ (lhs i) = instantiate σ a ∧
      observe (evalN N (instantiate σ (rhs i))) = value) ↔
    ∃ point : Assignment (Contextual.extend S F L).arity B.arity,
      Assignment.compose point (weakenNames S F L) = σ ∧
      (action).Models point (after).knowledge ∧
      instantiateObservation point ((after).label body) = value := by
  constructor
  · rintro ⟨known, fits, rfl⟩
    let h : Assignment (parameters Γ s).arity B.arity :=
      fun n => if n = 0 then instantiate σ (lhs i) else instantiate σ (rhs i)
    exact ⟨copair S σ h, restrict σ h,
      (equations N K a ids lhs rhs i σ h).mpr ⟨known, fits, rfl, rfl⟩,
      output N K a ids lhs rhs i σ h⟩
  · rintro ⟨point, projection, known, made⟩
    let h : Assignment (parameters Γ s).arity B.arity := fun n => point (.inr n)
    have same : copair S (F := F) (N := L) (B := B) σ h = point := by
      funext name
      cases name with
      | inr name => rfl
      | inl name =>
        change σ name = point (.inl name)
        rw [← projection]
        exact instantiate_generator point (.inl name)
    rw [← same] at known made
    obtain ⟨old, call, head, result⟩ := (equations N K a ids lhs rhs i σ h).mp known
    rw [output N K a ids lhs rhs i σ h, result] at made
    exact ⟨old, head.symm.trans call, made⟩

/-- Visibility and contextual unification are necessary and sufficient.
The identity of a retired definition cannot be used even if its old
label would still unify. -/
theorem admitted_iff :
    (fire).Admits action before ↔ i ∈ ids ∧
      ∃ (B : Frame S) (σ : Assignment F.arity B.arity),
        (action).Models σ K ∧ instantiate σ (lhs i) = instantiate σ a := by
  constructor
  · rintro ⟨_, available, ⟨B, point, known⟩, _⟩
    let σ := Assignment.compose point (weakenNames S F L)
    obtain ⟨old, fits, _⟩ := (models N K a ids lhs rhs i (B := B) σ
      (instantiateObservation point ((after).label body))).mpr ⟨point, rfl, known, rfl⟩
    exact ⟨(enabled N K a ids lhs rhs i).mp available, B, σ, old, fits⟩
  · rintro ⟨live, B, σ, old, fits⟩
    obtain ⟨point, _, known, _⟩ := (models N K a ids lhs rhs i (B := B) σ
      (observe (evalN N (instantiate σ (rhs i))))).mp ⟨old, fits, rfl⟩
    refine ⟨shapes N K a ids lhs rhs i, (enabled N K a ids lhs rhs i).mpr live,
      ⟨B, point, known⟩, ?_⟩
    intro _ _ _
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

section Source
open SourceLanguage
variable {κ : Keys S} (known : List (Constraint κ Γ s)) (argument : Data κ Γ s)
  (labels bodies : ι → Data κ Γ s)

abbrev family (κ : Keys S) : Frame S := ⟨Name κ, fam κ⟩

def Admitted :=
  (useAt N (F := family κ) i).Admits action
    (initial N (F := family κ) (observedStore known) argument ids labels bodies)

theorem read_iff :
    Admitted N ids i known argument labels bodies ↔
      i ∈ ids ∧ Solvable (known ++ [(labels i, argument)]) := by
  unfold Admitted
  rw [admitted_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨target, point, old, fits⟩
    exact ⟨target.Names, target.arity, point, (models_append ..).mpr
      ⟨(observed_models (future := target) point known).mp old,
        (models_singleton ..).mpr fits⟩⟩
  · rintro ⟨V, d, point, live⟩
    obtain ⟨old, fits⟩ := (models_append ..).mp live
    exact ⟨⟨V, d⟩, point, (observed_models (future := ⟨V,d⟩) point known).mpr old,
      (models_singleton ..).mp fits⟩

end Source
end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Invocation
