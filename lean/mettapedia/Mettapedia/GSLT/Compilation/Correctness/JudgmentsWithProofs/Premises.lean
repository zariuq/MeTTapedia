module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.FurtherUnknowns

/-!
# A premise with proofs

A premise asks for a judgment under hypotheses, below fresh variables. With proofs, every hypothesis gets a
variable for its proof, and the judgment gets a proof that may use these variables.

`lift_premise` turns a derivation of a premise into one of the premise with proofs, and `lower_premise` goes
back. Both are stated for an arbitrary set of sequents, so they can be used in an induction over derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change atContext atContext_strict under)
open GuardedPremises (Local Facts Query supply request unit empty liftCaller)
open ParametricSource (ParameterTerms)
open SuppliedJudgments

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)} {Ω Δ : List (Ty H V)}

/-! ## The conclusion -/

section Conclusion
variable {rs : Schemes H Relation} (σ : U → Ty H V)

theorem renamed_across_zero (P : ProofSort H) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω)) :
    renamed (across P σ 0 bs) j = j :=
  congrArg (JudgmentAt.mk j.head) (renameArgs_id j.arguments)

/-- The conclusion is read like a premise without binders. -/
theorem answer_read (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω)
    (j : JudgmentAt (arities cs rs U) A []) : answer σ θ j = read σ θ [] j := by
  unfold answer
  rw [atContext_strict]
  refine (supply_agree σ θ (unit B) (mapVar (Ty.subst σ)) (image σ []) (empty B) (unit B)
    (fun _ v => nomatch v) j).trans ?_
  exact congrArg (fun ρ => supply θ ρ (unit B) (mapped σ (image σ []) j)) (weakenSub_nil _).symm

/-- A conclusion that uses no new unknown is read as before. -/
theorem answer_lifted (P : ProofSort H) {N : Type} (new : N → MetaArity (Constructor.signature cs U))
    (θ : OpenAssignment ((change cs rs σ).frame (extended A new)).arity B.arity Ω)
    (j : JudgmentAt (arities cs rs U) A []) :
    answer σ θ (lifted new P 0 (bs := []) j) = answer σ (olds new σ θ) j := by
  refine (answer_read σ θ _).trans (Eq.trans ?_ (answer_read σ (olds new σ θ) j).symm)
  exact (read_lifted new σ θ P 0 [] j).trans (renamed_across_zero σ P [] _)
end Conclusion

/-! ## The hypotheses of a premise -/

section Hypotheses
variable (P : ProofSort H) {N : Type} (new : N → MetaArity (Constructor.signature cs U)) (σ : U → Ty H V)
  {bs : List (Ty H U)} (hyps : List (JudgmentAt (arities cs (table decl tests) U) A (bs ++ [])))

/-- The hypotheses of a premise, each with a variable for its proof. -/
def decorated : List (JudgmentAt (arities cs (table (withProofs P decl) tests) U) (extended A new)
    (guarded P hyps.length bs ++ [])) :=
  List.ofFn fun i : Fin hyps.length =>
    decorate (.var (proofVar P hyps.length bs i)) (lifted new P hyps.length (hyps.get i))

/-- The same hypotheses, once sorts and values are supplied. -/
def facts (θ : OpenAssignment ((change cs (table decl tests) σ).frame A).arity B.arity Ω) :
    Facts (table (withProofs P decl) tests) B ((guarded P hyps.length bs).map (Ty.subst σ) ++ Ω) :=
  List.ofFn fun i : Fin hyps.length =>
    decorate (.var (image σ (guarded P hyps.length bs) _ (proofVar P hyps.length bs i)))
      (renamed (across P σ hyps.length bs) (read (rs := table decl tests) σ θ bs (hyps.get i)))

theorem read_decorated
    (θ : OpenAssignment ((change cs (table decl tests) σ).frame (extended A new)).arity B.arity Ω) :
    (decorated P new hyps).map (read (rs := table (withProofs P decl) tests) σ θ (guarded P hyps.length bs)) =
      facts P σ hyps (olds new σ θ) := by
  refine List.map_ofFn.trans (congrArg List.ofFn (funext fun i => ?_))
  refine (read_decorate σ θ (guarded P hyps.length bs) _ _).trans ?_
  exact congrArg _ (read_lifted new σ θ P hyps.length bs (hyps.get i))
end Hypotheses

/-! ## Hypotheses that forget to given ones -/

/-- Every hypothesis has a counterpart with a proof, after a substitution. -/
def Covered {P : ProofSort H} (δ : Local B Ω Δ) (hs : Facts (table decl tests) B Ω)
    (hs' : Facts (table (withProofs P decl) tests) B Δ) : Prop :=
  ∀ h ∈ hs, ∃ h' ∈ hs', forget h' = moved δ h

/-- Every hypothesis with a proof is given without it, after a substitution. -/
def Granted {P : ProofSort H} (ρ : Local B Ω Δ) (hs' : Facts (table (withProofs P decl) tests) B Ω)
    (hs : Facts (table decl tests) B Δ) : Prop :=
  ∀ h' ∈ hs', moved ρ (forget h') ∈ hs

section Weakening
variable {P : ProofSort H}

theorem Covered.weaken {δ : Local B Ω Δ} {hs : Facts (table decl tests) B Ω}
    {hs' : Facts (table (withProofs P decl) tests) B Δ} (covered : Covered δ hs hs') (bs : List (Ty H V)) :
    Covered (liftSub δ bs) (hs.map (·.weaken bs)) (hs'.map (·.weaken bs)) := by
  intro h mem
  obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp mem
  obtain ⟨h', mem', same⟩ := covered h₀ mem₀
  exact ⟨h'.weaken bs, List.mem_map_of_mem mem', by rw [forget_weaken, same, moved_weaken]⟩

theorem Granted.weaken {ρ : Local B Ω Δ} {hs' : Facts (table (withProofs P decl) tests) B Ω}
    {hs : Facts (table decl tests) B Δ} (granted : Granted ρ hs' hs) (bs : List (Ty H V)) :
    Granted (liftSub ρ bs) (hs'.map (·.weaken bs)) (hs.map (·.weaken bs)) := by
  intro h mem
  obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp mem
  rw [forget_weaken, moved_weaken]
  exact List.mem_map_of_mem (granted h₀ mem₀)

/-- Weakening past the variables for proofs. -/
theorem renamed_across_weaken {rs : Schemes H Relation} (σ : U → Ty H V) (m : Nat) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs V) B Δ) :
    renamed (across P σ m bs) (j.weaken (bs.map (Ty.subst σ))) =
      j.weaken ((guarded P m bs).map (Ty.subst σ)) := by
  rw [weaken_eq, weaken_eq]
  refine congrArg (JudgmentAt.mk j.head) ?_
  refine (renameArgs_comp _ _ _).trans ?_
  refine congrArg (fun r => renameArgs (S := ParameterTerms cs B) r j.arguments) ?_
  funext s v
  refine (congrArg (across P σ m bs s) (DerivedSigMor.weakenVar_signature
    (U := Constructor.signature cs V) B.arity (bs.map (Ty.subst σ)) v)).trans ?_
  exact (across_weaken P σ m bs s v).trans (DerivedSigMor.weakenVar_signature
    (U := Constructor.signature cs V) B.arity ((guarded P m bs).map (Ty.subst σ)) v).symm
end Weakening

/-! ## What a premise asks -/

section Asking
variable {rs : Schemes H Relation} (σ : U → Ty H V) {bs : List (Ty H U)}

/-- What a premise asks, once sorts and values are supplied. -/
def premise (hyps : List (JudgmentAt (arities cs rs U) A (bs ++ []))) (j : JudgmentAt (arities cs rs U) A (bs ++ []))
    (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω) (hs : Facts rs B Ω) : Query rs B :=
  ⟨bs.map (Ty.subst σ) ++ Ω, hyps.map (read σ θ bs) ++ hs.map (·.weaken (bs.map (Ty.subst σ))),
    read σ θ bs j⟩

end Asking

theorem requires_claim [DecidableEq V] {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (C : GuardedPremises.Interpretation B)
    (σ : U → Ty H V) (θ : OpenAssignment ((change (CollectionSplices.extend cs) rs σ).frame A).arity B.arity Ω)
    (D : Query rs B → Prop) (hs : Facts rs B Ω)
    (q : HypotheticalPremise (arities (CollectionSplices.extend cs) rs U) A []) :
    GuardedPremises.Requires C σ θ D (.claim q) (unit B) (empty B) hs ↔
      D (premise σ q.hypotheses q.judgment θ hs) :=
  iff_of_eq (congrArg D (request_read σ θ hs q))

/-! ## The two directions for one premise -/

section Directions
variable {P : ProofSort H} (σ : U → Ty H V) {bs : List (Ty H U)}
  (hyps : List (JudgmentAt (arities cs (table decl tests) U) A (bs ++ [])))
  (j : JudgmentAt (arities cs (table decl tests) U) A (bs ++ []))
  (θ : OpenAssignment ((change cs (table decl tests) σ).frame A).arity B.arity Ω)

/-- The hypotheses under which a premise with proofs is asked. -/
def provedFacts (hs' : Facts (table (withProofs P decl) tests) B Ω) :
    Facts (table (withProofs P decl) tests) B ((guarded P hyps.length bs).map (Ty.subst σ) ++ Ω) :=
  facts P σ hyps θ ++ hs'.map (·.weaken ((guarded P hyps.length bs).map (Ty.subst σ)))

/-- The substitution under which a premise is used, behind the variables for proofs. -/
def past (P : ProofSort H) (m : Nat) (bs : List (Ty H U)) (δ : Local B Ω Δ) :
    Local B (bs.map (Ty.subst σ) ++ Ω) ((guarded P m bs).map (Ty.subst σ) ++ Δ) :=
  fun s v => rename (S := ParameterTerms cs B) (across P σ m bs) (liftSub δ (bs.map (Ty.subst σ)) s v)

theorem moved_past {rs : Schemes H Relation} (m : Nat) (δ : Local B Ω Δ)
    (i : JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω)) :
    moved (past σ P m bs δ) i = renamed (across P σ m bs) (moved (liftSub δ (bs.map (Ty.subst σ))) i) :=
  (renamed_moved _ _ i).symm

/-- The hypotheses of a premise have counterparts among those of the premise with proofs. -/
theorem covered_premise (δ : Local B Ω Δ) {hs : Facts (table decl tests) B Ω}
    {hs' : Facts (table (withProofs P decl) tests) B Δ} (covered : Covered δ hs hs') :
    Covered (past σ P hyps.length bs δ) (premise σ hyps j θ hs).hypotheses
      (provedFacts σ hyps (push δ θ) hs') := by
  intro h mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem₀
    refine ⟨_, List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
    rw [forget_decorate, moved_past, read_push]
  · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp mem
    obtain ⟨h', mem', same⟩ := covered h₀ mem₀
    refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem mem'), ?_⟩
    rw [forget_weaken, same, moved_past, moved_weaken, renamed_across_weaken]

/-- The hypotheses of a premise with proofs are given without them, when the variables for proofs have
values. -/
theorem granted_premise (ρ : Local B Ω Δ) {hs' : Facts (table (withProofs P decl) tests) B Ω}
    {hs : Facts (table decl tests) B Δ} (granted : Granted ρ hs' hs)
    (τ : Local B ((guarded P hyps.length bs).map (Ty.subst σ) ++ Ω) (bs.map (Ty.subst σ) ++ Δ))
    (agree : ∀ s v, τ s (across P σ hyps.length bs s v) = liftSub ρ (bs.map (Ty.subst σ)) s v) :
    Granted τ (provedFacts σ hyps θ hs') (premise σ hyps j (push ρ θ) hs).hypotheses := by
  have through (i : JudgmentAt (arities cs (table decl tests) V) B (bs.map (Ty.subst σ) ++ Ω)) :
      moved τ (renamed (across P σ hyps.length bs) i) = moved (liftSub ρ (bs.map (Ty.subst σ))) i := by
    rw [moved_renamed]
    exact congrArg (fun κ => moved κ i) (funext fun s => funext fun v => agree s v)
  intro h mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    refine List.mem_append_left _ (List.mem_map.mpr ⟨hyps.get i, List.get_mem _ _, ?_⟩)
    rw [forget_decorate, through, read_push]
  · obtain ⟨h₀, mem₀, rfl⟩ := List.mem_map.mp mem
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_, granted h₀ mem₀, ?_⟩)
    rw [forget_weaken, ← renamed_across_weaken, through, moved_weaken]
end Directions

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
