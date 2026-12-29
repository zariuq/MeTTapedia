module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryFiles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparing declared heads at lists of universe arguments

A declaration may be instantiated only at a particular list of universe
levels. This file inverts the introductions of head identity in the full
file logic. The levels of a member, a constructor or a recursor cannot be
substituted for the head of an ordinary declaration.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false


namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level value assumed defined proved hidden saying forLevels convert sameLevel
  sayingAt assumedAt definedAt provedAt hiddenAt forLevelsAt convertAt sameLevelAt sortAt zeroAt prop
  operationOf firstOf secondOf saysOperation levelsOperation)
open scoped UnseenValues


open UnseenValues (head declared atLevel sameHead declaredAt atLevelAt sameHeadAt sameStartReading sameStart_use)
open Ordinary (From from_iff)
open Lean4Lean (VLevel)

namespace HeadLevels

def positions : List Nat := evaluated% (["SameStart", "SameLevel"].map names.idxOf)
def others : List Nat := evaluated%
  (["SameMember", "SameConstructor", "SameRecursor", "SameInduction"].map names.idxOf)

def roots : List Nat := evaluated% (["Declared", "AtLevel"].map operationNames.idxOf)

def outside : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ (.node (.inl (.operation i _)) _) _) => !roots.contains i
  | _ => false

def other (n : Nat) := Focus.testAt outside others n
kernel_checks different : other below 4

theorem covers : Focus.Covers (judgment% "same") positions others outside where
  all := by kernel_reflexivity
  other := different

def ordinary (t : Tree) : Bool := ((firstOf t).bind operationOf).any roots.contains

theorem misses (t : SchemeTree) (h : outside t = true) (ss : List SortCode) (vs : List Tree) :
    ordinary (instanceOf ss vs 0 t) = false := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n (.node (.inl (.operation i ls)) fs) rest), h =>
    have root : (firstOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n (.node (.inl (.operation i ls)) fs) rest)))).bind operationOf = some i :=
      by kernel_rfl
    unfold ordinary
    rw [root, Option.any_some]
    change (!roots.contains i) = true at h
    rw [Bool.not_eq_true'] at h
    exact h

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules positions

def levelReading : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("h", head), ("k", head), ("l", level), ("m", level)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let k : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 4))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 4))) .nil
  let m : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (sameHead h k), premise [] (sameLevel l m)], sameHead (atLevel h l) (atLevel k m))

abbrev both : List (Reading (withRules logicText sourceRules)) :=
  [sameStartReading.within sourceRules, levelReading]

theorem read : readings (withRules logicText sourceRules) = .ok both := by kernel_reflexivity

theorem present : both = (part (found logicText) positions).map (·.within sourceRules) := by
  have inside : ∀ i ∈ positions, i < logicText.rules.length := by
    have result : positions.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

theorem level_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns levelReading.scope)).arity
      B.arity Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 4)
    let k : T B Ω head := kernel! θ (1 : Fin 4)
    let l : T B Ω level := kernel! θ (2 : Fin 4)
    let m : T B Ω level := kernel! θ (3 : Fin 4)
    ((∀ p ∈ levelReading.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ levelReading.body.2)⟩) ↔
      (D ⟨Ω, hs, sameHead h k⟩ ∧ D ⟨Ω, hs, sameLevel l m⟩ →
        D ⟨Ω, hs, sameHead (atLevel h l) (atLevel k m)⟩) := by
  intro h k l m
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameHeadAt (image σ) (written h) (written k)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written l) (written m)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := sameHeadAt (image σ) (atLevelAt (image σ) (written h) (written l))
        (atLevelAt (image σ) (written k) (written m))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq, written_eq])

omit [DecidableEq V] in
inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Ω) :
    T B Ω head → T B Ω head → Prop
  | start {c S} : D ⟨Ω, hs, issued c S⟩ → Requires D hs (declared c) (declared c)
  | step {h k l m} : D ⟨Ω, hs, sameHead h k⟩ → D ⟨Ω, hs, sameLevel l m⟩ →
      Requires D hs (atLevel h l) (atLevel k m)

omit [DecidableEq V] in
def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {h k}, Requires D hs h k → D ⟨Γ, hs, sameHead h k⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔
      (∀ r ∈ both, r.Holds B C D) := by
    rw [present, List.forall_mem_map]
    rfl
  rw [within]
  simp only [both, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨s, l⟩ Γ hs h k need
    cases need with
    | @start c S fact => exact (sameStart_use hs noSorts (two (kernel! c) (kernel! S))).mp (s _ _ _ hs) fact
    | @step h k u v same eq =>
      exact (level_use hs noSorts (four (kernel! h) (kernel! k) (kernel! u) (kernel! v))).mp
        (l _ _ _ hs) ⟨same, eq⟩
  · intro step
    exact ⟨fun _ σ θ hs => (sameStart_use hs σ θ).mpr (fun h => step (.start h)),
      fun _ σ θ hs => (level_use hs σ θ).mpr (fun h => step (.step h.1 h.2))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Γ hs₀ h k need
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem)) need

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "same")

omit [DecidableEq V] in
def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ordinary (shape LogicRange.numbers (plain q.conclusion)) = true →
    ∀ h k, q.conclusion = sameHead h k → Requires D q.hypotheses h k

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) ?_ ((intro_iff C).mpr ?_)
  · intro t h ss vs q shap _ yes
    rw [shap, misses t h ss vs] at yes
    contradiction
  · intro Γ hs h k need
    have facts : Requires D hs h k := by
      cases need with
      | start a => exact .start a.1
      | step a b => exact .step a.1 b.1
    refine ⟨introduces d facts, fun _ _ h' k' same => ?_⟩
    cases same
    exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω} {h k : T B Ω head}

theorem recovers (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (form : ordinary (shape LogicRange.numbers (plain (sameHead h k))) = true)
    (derived : From A ⟨Ω, hs, sameHead h k⟩) : Requires (From A) hs h k := by
  refine (derived _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2
    localFacts form h k rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

theorem sufficient (need : Requires (From A) hs h k) : From A ⟨Ω, hs, sameHead h k⟩ :=
  introduces (pageOf logicText).derivesBy_closed need

variable (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
include clean localFacts

theorem at_iff {l m : T B Ω level} :
    From A ⟨Ω, hs, sameHead (atLevel h l) (atLevel k m)⟩ ↔
    From A ⟨Ω, hs, sameHead h k⟩ ∧ From A ⟨Ω, hs, sameLevel l m⟩ := by
  refine ⟨fun d => ?_, fun ⟨a, b⟩ => sufficient (.step a b)⟩
  cases recovers clean localFacts (by kernel_rfl) d with
  | step a b => exact ⟨a, b⟩

theorem start_iff {c d : T B Ω name} :
    From A ⟨Ω, hs, sameHead (declared c) (declared d)⟩ ↔
      c = d ∧ ∃ S, From A ⟨Ω, hs, issued c S⟩ := by
  constructor
  · intro der
    cases recovers clean localFacts (by kernel_rfl) der with
    | @start _ S hit => exact ⟨rfl, S, hit⟩
  · rintro ⟨rfl, _, hit⟩
    exact sufficient (.start hit)

omit clean localFacts

/-- Only the hypotheses and the library can contain an issued line. -/
theorem none_issued :
    Focus.Covers (judgment% "issued") [] [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by intro i h; exact (Nat.not_lt_zero i h).elim

omit [DecidableEq V] in
def Unissued (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "issued")

omit [DecidableEq V] in
def Source (A : ClosedJudgment Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Unissued a) → ¬ Unissued q.conclusion →
    ∃ j, A j ∧ everywhere q.context j = q.conclusion

theorem issued_from {j : J B Ω} (quiet : ∀ a ∈ hs, Unissued a) (hit : ¬ Unissued j)
    (derived : From A ⟨Ω, hs, j⟩) : ∃ line, A line ∧ everywhere Ω line = j := by
  obtain ⟨I⟩ := exists_interpretation B
  have cl : (pageOf logicText).Closed B fun q => From A q ∧ Source A q := by
    refine none_issued.closed I (pageOf logicText).derivesBy_closed
      (fun mem hs no => False.elim (no (hs _ mem))) (fun _ other _ no => False.elim (no other)) ?_ ?_
    · intro t h
      contradiction
    · intro r hr
      exact False.elim (List.not_mem_nil hr)
  refine (derived _ cl ?_).2 quiet hit
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), ?_⟩
  rcases rule with law | line
  · intro _ no
    exfalso
    apply no
    cases law
    nofun
  · cases line with
    | @line _ _ a entry => exact fun _ _ => ⟨a, entry, rfl⟩

omit [DecidableEq V] in
theorem line {j : ClosedJudgment Judged B} (given : A j) :
    From A ⟨Ω, hs, everywhere Ω j⟩ :=
  (pageOf logicText).derivesBy_holds _ _ (.inr (.line hs given)) (fun _ none => nomatch none)

section
variable {N : Type} {Γ : List (Ty H Empty)} {facts : Facts Judged (Files.Names N) Γ}
  {lib : List (N × Files.Says N)}

omit [DecidableEq V] in
theorem clean_lib : ∀ j, Files.Issued lib j → Clear j := by
  rintro _ ⟨_, _, rfl⟩
  nofun

theorem declared_iff {a b : N}
    (separate : ∀ j ∈ facts, Clear j) (quiet : ∀ j ∈ facts, Unissued j) :
    From (Files.Issued lib) ⟨Γ, facts, sameHead (declared (constant a)) (declared (constant b))⟩ ↔
      a = b ∧ a ∈ lib.map (·.1) := by
  rw [start_iff clean_lib separate]
  constructor
  · rintro ⟨same, S, issued⟩
    obtain rfl : a = b := by cases same; rfl
    obtain ⟨_, ⟨⟨c, body⟩, mem, rfl⟩, eq⟩ := issued_from quiet (fun no => no rfl) issued
    have same : c = a := by cases eq; rfl
    subst c
    exact ⟨rfl, List.mem_map_of_mem mem⟩
  · rintro ⟨rfl, present⟩
    obtain ⟨⟨c, body⟩, mem, rfl⟩ := List.mem_map.mp present
    have given : Files.Issued lib (issued (constant c) body) := ⟨(c, body), mem, rfl⟩
    refine ⟨rfl, _, line (hs := facts) given⟩
end

section Families

variable {N : Type} {Γ : List (Ty H Empty)} {facts : Facts Judged (Files.Names N) Γ}
  {lib : List (N × Files.Says N)}

open Mettapedia.Languages.Lean.Spec

/-- The outermost level is the last one applied. -/
def fromOutside (f : VLevel → T (Files.Names N) Γ level) (c : N) :
    List VLevel → T (Files.Names N) Γ head
  | [] => declared (constant c)
  | u :: us => atLevel (fromOutside f c us) (f u)

def spine (f : VLevel → T (Files.Names N) Γ level) (c : N) (us : List VLevel) :
    T (Files.Names N) Γ head := fromOutside f c us.reverse

theorem spine_cons (f : VLevel → T (Files.Names N) Γ level) (c : N) (us : List VLevel) (u : VLevel) :
    spine f c (us ++ [u]) = atLevel (spine f c us) (f u) := by
  rw [spine, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rfl

theorem fromOutside_iff (separate : ∀ j ∈ facts, Clear j) (quiet : ∀ j ∈ facts, Unissued j)
    (f : VLevel → T (Files.Names N) Γ level) {U : Nat}
    (levels : ∀ {l m : VLevel}, l.WF U → m.WF U →
      (From (Files.Issued lib) ⟨Γ, facts, sameLevel (f l) (f m)⟩ ↔ l ≈ m))
    {a b : N} {ls ms : List VLevel} (left : ∀ u ∈ ls, u.WF U) (right : ∀ u ∈ ms, u.WF U) :
    From (Files.Issued lib) ⟨Γ, facts, sameHead (fromOutside f a ls) (fromOutside f b ms)⟩ ↔
      a = b ∧ a ∈ lib.map (·.1) ∧ List.Forall₂ (· ≈ ·) ls ms := by
  induction ls generalizing ms with
  | nil =>
    cases ms with
    | nil =>
      exact (declared_iff separate quiet).trans
        (and_congr_right fun _ => (and_iff_left List.Forall₂.nil).symm)
    | cons m ms =>
      constructor
      · intro hit
        cases recovers clean_lib separate (by kernel_rfl) hit
      · rintro ⟨_, _, h⟩
        cases h
  | cons l ls ih =>
    cases ms with
    | nil =>
      constructor
      · intro hit
        cases recovers clean_lib separate (by kernel_rfl) hit
      · rintro ⟨_, _, h⟩
        cases h
    | cons m ms =>
      change From _ ⟨Γ, facts, sameHead (atLevel (fromOutside f a ls) (f l))
        (atLevel (fromOutside f b ms) (f m))⟩ ↔ _
      rw [at_iff clean_lib separate,
        ih (fun _ h => left _ (List.mem_cons_of_mem _ h)) (fun _ h => right _ (List.mem_cons_of_mem _ h)),
        levels (left _ (List.mem_cons_self ..)) (right _ (List.mem_cons_self ..))]
      constructor
      · rintro ⟨⟨same, hit, rest⟩, uv⟩
        exact ⟨same, hit, .cons uv rest⟩
      · rintro ⟨same, hit, rel⟩
        cases rel with
        | cons uv rest => exact ⟨⟨same, hit, rest⟩, uv⟩

end Families

section Specification

open Files (Names Issued)
open Mettapedia.Languages.Lean.Spec

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
  (Δ : List (Ty H Empty)) {U : Nat}
  {lib : List (N × Files.Says N)} {a b : N} {ls ms : List VLevel}
  {hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)}

noncomputable abbrev origin (U : Nat) (l : VLevel) :
    T (Names N) (LevelAgreement.context Δ U) level :=
  LevelAgreement.encode (LevelAgreement.parameters (B := Names N) noParameters M Δ U) l

noncomputable abbrev localContext (hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)) :
    Facts Judged (Names N) (LevelAgreement.context Δ U) :=
  LevelAgreement.hypotheses (B := Names N) noParameters M Δ U ++ hs

noncomputable def instanceAt (U : Nat) (c : N) (us : List VLevel) :
    T (Names N) (LevelAgreement.context Δ U) head :=
  spine (origin M Δ U) c us

noncomputable def comparison (U : Nat) (a b : N) (ls ms : List VLevel) :
    J (Names N) (LevelAgreement.context Δ U) :=
  sameHead (instanceAt M Δ U a ls) (instanceAt M Δ U b ms)

theorem quiet (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j) :
    ∀ j ∈ localContext M Δ hs, Clear j ∧ Unissued j := by
  intro j h
  rcases List.mem_append.mp h with param | other
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp param
    exact ⟨by nofun, by nofun⟩
  · exact ⟨(ambient _ other).1, (ambient _ other).2.1⟩

include I in
theorem levels (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    {l m : VLevel} (hl : l.WF U) (hm : m.WF U) :
    From (Issued lib) ⟨LevelAgreement.context Δ U, localContext M Δ hs,
      sameLevel (origin M Δ U l) (origin M Δ U m)⟩ ↔ l ≈ m := by
  refine (from_iff I (A := Issued lib) _).trans ?_
  exact LevelAgreement.derives_iff (B := Names N) noParameters M I (A := Issued lib)
    (fun _ line => (Execution.issued_separate line).1) Δ (hs := hs)
    (fun _ mem => (ambient _ mem).2.2) hl hm

/-- A declaration head carries both the issuing name and the ordered
universe arguments. This is the comparison premise of constant congruence.
It does not assert that the declaration consumes this many levels. -/
theorem compares_iff
    (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    (left : ∀ u ∈ ls, u.WF U) (right : ∀ u ∈ ms, u.WF U) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs, comparison M Δ U a b ls ms⟩ ↔
      a = b ∧ a ∈ lib.map (·.1) ∧ List.Forall₂ (· ≈ ·) ls ms := by
  refine (from_iff I (A := Issued lib) _).symm.trans ?_
  have valid := quiet M Δ ambient
  have eq := fromOutside_iff (N := N) (Γ := LevelAgreement.context Δ U) (lib := lib)
    (facts := localContext M Δ hs) (a := a) (b := b) (ls := ls.reverse) (ms := ms.reverse) (U := U)
    (fun _ m => (valid _ m).1) (fun _ m => (valid _ m).2) (origin M Δ U)
    (fun hl hm => levels M I Δ ambient hl hm)
    (fun _ m => left _ (List.mem_reverse.mp m)) (fun _ m => right _ (List.mem_reverse.mp m))
  exact eq.trans (and_congr_right fun _ => and_congr_right fun _ => List.forall₂_reverse_iff)

include I in
/-- At the boundary with the generated program any successful selection
of its clauses has to respect the name and every input level. -/
theorem returned
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    {known : Files.Closed (Names N) → Prop} {places : List Nat}
    (ordered : (lib.map (·.1)).Nodup) (subset : ∀ j, known j → Issued lib j)
    (inside : ∀ i ∈ places, i < firstFact)
    (left : ∀ u ∈ ls, u.WF 0) (right : ∀ u ∈ ms, u.WF 0)
    (ran : Execution.Returns F places known (comparison M [] 0 a b ls ms)) :
    a = b ∧ a ∈ lib.map (·.1) ∧ List.Forall₂ (· ≈ ·) ls ms := by
  have d := Execution.derives F M I (Files.declaresOnce M ordered) subset inside
    (j := comparison M [] 0 a b ls ms)
    (show aboutArticles sameNumber = false by decide +kernel)
    (show aboutClaims sameNumber = false by decide +kernel) ran
  exact (compares_iff M I [] (hs := []) (fun _ no => nomatch no) left right).mp d

/-- A new local declaration cannot make two distinct old names equal.
Two well-scoped lists must still have equal lengths. -/
theorem rigid
    (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    (left : ∀ u ∈ ls, u.WF U) (right : ∀ u ∈ ms, u.WF U)
    (hit : DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs, comparison M Δ U a b ls ms⟩) :
    a = b ∧ ls.length = ms.length := by
  obtain ⟨same, _, levels⟩ := (compares_iff M I Δ ambient left right).mp hit
  exact ⟨same, levels.length_eq⟩

/-- Two occurrences with different presentations of zero agree.
Exchanging two independent arguments and inventing a name fail. -/
theorem controls (known : a ∈ lib.map (·.1)) (absent : b ∉ lib.map (·.1)) :
    let same (c d : N) (us vs : List VLevel) :=
      DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
        ⟨LevelAgreement.context Δ 2, localContext M Δ (U := 2) [], comparison M Δ 2 c d us vs⟩
    same a a [.imax (.param 0) .zero] [.zero] ∧
    ¬ same a a [.param 0, .param 1] [.param 1, .param 0] ∧
    ¬ same b b [] [] ∧ ¬ same a a [] [.zero] := by
  intro same
  have law (c d : N) (us vs : List VLevel)
      (left : ∀ u ∈ us, u.WF 2) (right : ∀ u ∈ vs, u.WF 2) :
      same c d us vs ↔ c = d ∧ c ∈ lib.map (·.1) ∧ List.Forall₂ (· ≈ ·) us vs :=
    compares_iff M I Δ (hs := []) (fun _ nope => nomatch nope) left right
  refine ⟨(law _ _ _ _ (by simp; decide) (by simp; decide)).mpr ⟨rfl, known, .cons ?_ .nil⟩,
    fun bad => ?_, fun bad => ?_, fun bad => ?_⟩
  · exact (LevelInferences.equal_iff.mp LevelInferences.controls.2.1).2.2
  · have eq := ((law _ _ _ _ (by simp; decide) (by simp; decide)).mp bad).2.2
    cases eq with
    | cons h =>
      have ne : ¬ (VLevel.param 0).eval [0, 1] = (VLevel.param 1).eval [0, 1] := by decide
      exact ne (VLevel.equiv_def.mp h [0, 1])
  · exact absent ((law _ _ _ _ (by simp) (by simp)).mp bad).2.1
  · have eq := ((law _ _ _ _ (by simp) (by simp; decide)).mp bad).2.2
    cases eq

end Specification

end HeadLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
