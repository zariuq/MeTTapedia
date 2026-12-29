module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSpelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
import all Init.Data.Repr
import all Lean.Level

/-!
# The universe expressions licensed by the authored equations

A solution for an unknown universe must be built from the four
level operations and the declared parameters. This holds even when
the ambient frame contains further unknowns and operators.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open LogicRange (Terms Judged)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace LevelBoundary

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open CodedDerivations
open LogicRange (numbers)
open LevelAgreement (context tree positions hypotheses)
open Ordinary (From from_iff)
open Lean4Lean (VLevel)

def Carries (Ξ : List SortCode) (d : Tree → Prop) (t : Tree) :=
  statedBy t = some equalAt → Formed Ξ d t

/-- Only hypotheses that are equations of levels can supply new
universe variables. The permitted positions need not be consecutive. -/
def Respects (q : SequentCode) :=
  ∀ Ξ d, (∀ h ∈ q.hypotheses, Carries Ξ d h) → Carries Ξ d q.conclusion

theorem included : ∀ c ∈ equations, c ∈ aboutLevelsAlone := by decide +kernel

theorem premises : ∀ c ∈ equations, ∀ p ∈ c.premises, judgmentOf p.judgment = some equalAt := by
  decide +kernel

theorem maintained : ∀ r ∈ equations, r.Keeps Respects := by
  intro r mem sorts vs Γ hs prior Ξ d known _
  refine (keeps_aboutLevels r (included r mem)).formed sorts vs Ξ d ?_
  intro p asked empty no
  have move : (p.sequent sorts vs Γ hs).hypotheses = hs := by
    simp only [PremiseCode.sequent, empty, no, List.map_nil, List.nil_append, List.length_nil]
    exact (List.map_congr_left fun h _ => SignatureIndexedABT.Scheme.lift_nothing h).trans (List.map_id _)
  have ih := prior p asked Ξ d (move.symm ▸ known)
  change Formed Ξ d (instanceOf sorts vs 0 p.judgment)
  simpa only [PremiseCode.sequent, empty, List.length_nil] using
    ih (by simp only [PremiseCode.sequent, empty, List.length_nil]
           exact statedBy_instanceOf sorts vs 0 (premises r mem p asked))

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names)

theorem closed :
    (pageOf logicText).Closed B fun q => Respects (codeSequent X M numbers (allProved q)) := by
  refine LevelAgreement.cover.closed X M ?_ (fun _ _ t mem _ _ known => known t mem)
    (fun q i tag outside _ _ _ hit => ?_) maintained
  · rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel
  · cases Option.some.inj (tag.symm.trans hit)
    exact Bool.noConfusion (show true = false from outside)

/-- The hypotheses of a universe telescope, even below term binders. -/
def Parameters (k U : Nat) (t : Tree) : Prop :=
  ∃ i < U, t = equal (.idx (k+i)) (.idx (k+i))

theorem good {k U i : Nat} :
    Good (List.replicate (k+U) levelSort) (Parameters k U) i ↔ ∃ j < U, i = k + j := by
  constructor
  · rintro ⟨_, j, lt, h⟩
    unfold equal at h
    cases h
    exact ⟨_, lt, rfl⟩
  · rintro ⟨j, lt, rfl⟩
    exact ⟨by simp [lt], j, lt, rfl⟩

abbrev InScope (k U : Nat) := Good (List.replicate (k + U) levelSort) (Parameters k U)

theorem local_eq {k U i : Nat} (small : i < U) :
    Carries (List.replicate (k + U) levelSort) (Parameters k U)
      (equal (positions k U i) (positions k U i)) := by
  have yes : InScope k U (k+i) := good.mpr ⟨i, small, rfl⟩
  rw [positions, ite_eq_left small]
  exact fun _ _ => ⟨yes, yes, trivial⟩


variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop}
    (clean : ∀ a, A a → LevelAgreement.separate a)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (context Δ U)}
    (quiet : ∀ a ∈ locals, LevelAgreement.separate a)

include clean quiet in
theorem sides {l m : T B (context Δ U) level}
    (proof : From A ⟨context Δ U, hypotheses X M Δ U ++ locals, UnseenValues.sameLevel l m⟩) :
    IsLevel (InScope Δ.length U) (tree X M l) ∧ IsLevel (InScope Δ.length U) (tree X M m) := by
  have respect : Respects (codeSequent X M numbers (allProved (rs := Judged) (B := B)
      ⟨context Δ U, hypotheses X M Δ U ++ locals, UnseenValues.sameLevel l m⟩)) := by
    obtain ⟨C⟩ := exists_interpretation B
    refine ((from_iff C _).mp proof)
      (fun q => Respects (codeSequent X M numbers (allProved q))) ?_ ?_
    · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
        (((pageOf logicText).closed_logic B C _).mpr (closed X M))
    intro ps q rule _ Ξ d _ tag
    have away := LevelAgreement.separate_lines clean ps q rule
    have atHead := statedBy_code numbers X M (plain q.conclusion)
    exact (away (Option.some.inj (atHead.symm.trans tag))).elim
  have known : ∀ h ∈ LevelAgreement.written X M (hypotheses X M Δ U ++ locals),
      Carries (List.replicate (Δ.length + U) levelSort) (Parameters Δ.length U) h := by
    have parts : LevelAgreement.written X M (hypotheses X M Δ U ++ locals) =
        LevelAgreement.written X M (hypotheses X M Δ U) ++ LevelAgreement.written X M locals := by simp only [LevelAgreement.written, List.map_append]
    rw [parts, LevelAgreement.code_hypotheses, List.forall_mem_append]
    constructor
    · intro h mem
      obtain ⟨i, hit, rfl⟩ := List.mem_map.mp mem
      exact local_eq (List.mem_range.mp hit)
    · intro h mem
      obtain ⟨_, given, rfl⟩ := List.mem_map.mp mem
      obtain ⟨a, found, rfl⟩ := List.mem_map.mp given
      intro tag
      exact (quiet a found (Option.some.inj ((statedBy_code numbers X M (plain a)).symm.trans tag))).elim
  have formed : Formed (List.replicate (Δ.length + U) levelSort) (Parameters Δ.length U)
      (equal (tree X M l) (tree X M m)) := respect _ _ known rfl
  have both := formed (by decide +kernel)
  exact ⟨both.1, both.2.1⟩


set_option smartUnfolding true

theorem choices {h : HeadCode} {n : Nat} (valid : makesLevel h n) :
    (h = .operation 0 [] ∧ n = 0) ∨ (h = .operation 1 [] ∧ n = 1) ∨
    (h = .operation 2 [] ∧ n = 2) ∨ (h = .operation 3 [] ∧ n = 2) := by
  unfold makesLevel at valid
  split at valid <;> first | contradiction | simp [valid]

/-- Every variable is one of the specified parameters, and every
constructor is one of the four level operations. -/
theorem reify {k U : Nat} : ∀ t : Tree, IsLevel (InScope k U) t →
    ∃ l : VLevel, l.WF U ∧ write (positions k U) l = t
  | .idx i, yes => by
    obtain ⟨j, small, rfl⟩ := good.mp yes
    exact ⟨.param j, small, ite_eq_left small⟩
  | .node o .nil, yes => by
    have eq := choices yes.1
    simp only [count, Nat.zero_ne_one, reduceCtorEq, and_false, or_false] at eq
    obtain ⟨rfl, _⟩ := eq
    exact ⟨.zero, trivial, rfl⟩
  | .node o (.cons 0 a .nil), yes => by
    have eq := choices yes.1
    simp [count] at eq
    subst o
    obtain ⟨l, scope, rfl⟩ := reify a yes.2.1
    exact ⟨.succ l, scope, rfl⟩
  | .node o (.cons 0 a (.cons 0 b .nil)), yes => by
    have eq := choices yes.1
    simp [count] at eq
    obtain ⟨l, left, rfl⟩ := reify a yes.2.1
    obtain ⟨m, right, rfl⟩ := reify b yes.2.2.1
    rcases eq with rfl | rfl
    · exact ⟨.max l m, ⟨left, right⟩, rfl⟩
    · exact ⟨.imax l m, ⟨left, right⟩, rfl⟩
  | .node _ (.cons (_+1) _ _), yes => (show False from yes.2).elim
  | .node _ (.cons 0 _ (.cons (_+1) _ _)), yes => (show False from yes.2.2).elim
  | .node _ (.cons 0 _ (.cons 0 _ (.cons _ _ _))), yes => by
    have eq := choices yes.1
    simp [count] at eq
termination_by structural t => t

omit [DecidableEq V] in
theorem recover {l : T B (context Δ U) level}
    (ok : IsLevel (InScope Δ.length U) (tree X M l)) :
    ∃ u : VLevel, u.WF U ∧ l = LevelAgreement.encode (LevelAgreement.parameters X M Δ U) u := by
  obtain ⟨u, scope, same⟩ := reify _ ok
  refine ⟨u, scope, (coding numbers X M).tree_injective ?_⟩
  change tree X M l = tree X M (LevelAgreement.encode (LevelAgreement.parameters X M Δ U) u)
  rw [LevelAgreement.tree_encode]
  simp only [LevelAgreement.code_parameter]
  exact same.symm


set_option smartUnfolding false

/-- The representation of a universe in this telescope. -/
noncomputable abbrev origin (U : Nat) (l : VLevel) : T B (context Δ U) level :=
  LevelAgreement.encode (LevelAgreement.parameters X M Δ U) l

include clean quiet

theorem at_levels {l m : VLevel} (left : l.WF U) (right : m.WF U) :
    From A ⟨context Δ U, hypotheses X M Δ U ++ locals,
      UnseenValues.sameLevel (origin X M Δ U l) (origin X M Δ U m)⟩ ↔ l ≈ m := by
  obtain ⟨C⟩ := exists_interpretation B
  exact (from_iff C _).trans (LevelAgreement.derives_iff X M C clean Δ quiet left right)

/-- Both sides of a derived level equation have scoped representatives,
even when neither operand was supplied in advance. -/
theorem equation_iff {l m : T B (context Δ U) level} :
    From A ⟨context Δ U, hypotheses X M Δ U ++ locals, UnseenValues.sameLevel l m⟩ ↔
      ∃ s t : VLevel, s.WF U ∧ t.WF U ∧ l = origin X M Δ U s ∧ m = origin X M Δ U t ∧ s ≈ t := by
  constructor
  · intro step
    obtain ⟨left, right⟩ := sides X M clean Δ quiet step
    obtain ⟨s, hs, rfl⟩ := recover X M Δ left
    obtain ⟨t, ht, rfl⟩ := recover X M Δ right
    exact ⟨s, t, hs, ht, rfl, rfl, (at_levels X M clean Δ quiet hs ht).mp step⟩
  · rintro ⟨s, t, hs, ht, rfl, rfl, eq⟩
    exact (at_levels X M clean Δ quiet hs ht).mpr eq

/-- A guard answering for an unknown field level must in fact have
used a well-scoped level. No premise asserts this in advance. -/
theorem projection_iff {s : VLevel} (receiver : s.WF U) {m : T B (context Δ U) level} :
    From A ⟨context Δ U, hypotheses X M Δ U ++ locals,
      ProjectionInputs.guard m (origin X M Δ U s)⟩ ↔
      ∃ f : VLevel, f.WF U ∧ m = origin X M Δ U f ∧ Spec.FieldGuard.Pointwise s f := by
  have known {f : VLevel} (wf : f.WF U) :
      From A ⟨context Δ U, hypotheses X M Δ U ++ locals,
        ProjectionInputs.guard (origin X M Δ U f) (origin X M Δ U s)⟩ ↔
        Spec.FieldGuard.Pointwise s f :=
    (at_levels X M clean Δ quiet (l := .imax f s) (m := .max f s)
      ⟨wf, receiver⟩ ⟨wf, receiver⟩).trans Spec.FieldGuard.pointwise_iff.symm
  constructor
  · intro q
    have left := (sides X M clean Δ quiet q).1
    have part : IsLevel (InScope Δ.length U) (tree X M m) := left.2.1
    obtain ⟨f, scope, rfl⟩ := recover X M Δ part
    exact ⟨f, scope, rfl, (known scope).mp q⟩
  · rintro ⟨f, scope, rfl, ok⟩
    exact (known scope).mpr ok

theorem conditional_iff {s : VLevel} (receiver : s.WF U)
    {a : T B (context Δ U) expr} :
    ProjectionTrace.Permits (From A) (hypotheses X M Δ U ++ locals)
      (some (origin X M Δ U s)) a ↔
      ∃ f : VLevel, f.WF U ∧ Spec.ProjectionSupport.allowed s f = true ∧
        From A ⟨context Δ U, hypotheses X M Δ U ++ locals,
          ProjectionInputs.domain a (origin X M Δ U f)⟩ := by
  constructor
  · intro permit
    cases permit with
    | checked m typed guard =>
      obtain ⟨f, scope, rfl, valid⟩ := (projection_iff X M clean Δ quiet receiver).mp guard
      exact ⟨f, scope, (Spec.ProjectionSupport.allowed_iff _ _).mpr valid, typed⟩
  · rintro ⟨f, scope, valid, typed⟩
    exact .checked _ typed ((projection_iff X M clean Δ quiet receiver).mpr
      ⟨f, scope, rfl, (Spec.ProjectionSupport.allowed_iff _ _).mp valid⟩)

end LevelBoundary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
