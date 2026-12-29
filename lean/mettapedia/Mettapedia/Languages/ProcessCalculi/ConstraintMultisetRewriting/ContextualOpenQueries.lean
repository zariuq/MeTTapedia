module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualQueryAnswers

/-!
# Exact conditional observations of a contextual join

A finite scan need not have certified completion. Each selected tuple
has its own returned frame, possibly with residuals. A client can tell
new equations on the original query and caller names, but not on private
row names or helpers. An ordered observation of the resumed frames has
exactly the instances obtained directly from the source patterns, with
one query assignment per tuple and fresh schema locals per read port.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualOpenQueries

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Logic.LP (ScopedVar)
open ContextualGuardMatching ContextualConjunctiveQueries ContextualConjunctiveModels
open ContextualResidual ContextualAnswerRefinement ContextualQueryAnswers

universe u

variable {S : Signature} {Query Local Shared Next : Type} {O : Type u}
  (queries : Query → MetaArity S) (locals : Local → MetaArity S) (captures : Shared → MetaArity S)
  {next : Next → MetaArity S} {Γ : Ctx S} {sort : S.Srt}
  (prior : EquationStore (Term (signature S captures) Γ sort))
  (patterns : List (Term (signature S (queryFamily queries captures)) Γ sort))
  (rows : O → ContextualStoredRows.Row locals captures Γ sort)
  (chosen : Fin patterns.length → O)

/-- Source reading. One shared query; independent instantiation of a
stored schema at each port, even when two ports read the same row. -/
def Ports (candidate : Assignment captures next) (holes : Assignment queries next)
    (uses : Assignment (rowLocals locals) next) : Prop :=
  ∀ port : Fin patterns.length,
    instantiate (instanceAssignment locals
        (fun name => uses (ScopedVar.at (rowScope port) name)) (generator next) candidate)
        (ContextualStoredRows.asTemplate locals captures (rows (chosen port))) =
      instantiate (instanceAssignment queries holes (generator next) candidate) (patterns.get port)

theorem combined_iff (candidate : Assignment captures next) (holes : Assignment queries next)
    (uses : Assignment (rowLocals locals) next) :
    Models (combinedAssignment queries locals captures holes uses (generator next) candidate)
      (problemAt queries locals captures prior patterns rows chosen) ↔
    ContextualFrameUnifier.Models candidate prior ∧
      Ports queries locals captures patterns rows chosen candidate holes uses := by
  rw [problemAt, models_observeProblem, joint, ContextualFrameUnifier.models_append]
  apply and_congr
  · constructor
    · intro solved e member
      have at_e := solved _ (List.mem_map.mpr ⟨e, member, rfl⟩)
      simpa only [instantiated_captured_value, instantiate_identity] using at_e
    · intro solved e member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      simpa only [instantiated_captured_value, instantiate_identity] using solved original present
  · constructor
    · intro solved port
      have h := solved _ (List.mem_ofFn.mpr ⟨port, rfl⟩)
      simpa only [instantiated_row_view, instantiated_query_view] using h
    · intro solved e member
      obtain ⟨port, rfl⟩ := List.mem_ofFn.mp member
      simpa only [instantiated_row_view, instantiated_query_view] using solved port

variable (extra : Problem (queryFamily queries captures))
  (columns : List (Observation S (queryFamily queries captures)))
  (values : List (Observation S next))

/-- A direct semantic test of a row in a fixed future family. No appeal
to solver output or to a search-completion flag. -/
def Source : Prop :=
  ∃ (candidate : Assignment captures next) (holes : Assignment queries next)
      (uses : Assignment (rowLocals locals) next),
    ContextualFrameUnifier.Models candidate prior ∧
    Ports queries locals captures patterns rows chosen candidate holes uses ∧
    Models (instanceAssignment queries holes (generator next) candidate) extra ∧
    columns.map (instantiateObservation (instanceAssignment queries holes (generator next) candidate)) = values

variable [DecidableEq S.Srt] [∀ sort, DecidableEq (S.Op sort)]

theorem resume_exact
    (saved : ContextualFrameWorklist.Result (problemAt queries locals captures prior patterns rows chosen))
    (fuel : Nat) :
    Displays (saved.resume fuel (mapProblem (queryEmbedding queries locals captures) extra))
      (columns.map (instantiateObservation (queryEmbedding queries locals captures))) values ↔
    Source queries locals captures prior patterns rows chosen extra columns values := by
  rw [displays_iff]
  simp only [models_append, models_mapProblem, List.map_map,
    Function.comp_def, instantiateObservation_comp, and_assoc]
  constructor
  · rintro ⟨image, solved, told, printed⟩
    let c := caller queries locals captures image
    let h := queryBodies queries locals captures image
    let r := rowBodies queries locals captures image
    have parts := combined_iff queries locals captures prior patterns rows chosen c h r
    have names := query_assignment queries locals captures h r (generator next) c
    have same : combinedAssignment queries locals captures h r (generator next) c = image :=
      reassemble queries locals captures image
    rw [same] at names parts
    rw [names] at told printed
    exact ⟨c, h, r, (parts.mp solved).1, (parts.mp solved).2, told, printed⟩
  · rintro ⟨c, h, r, solved, agrees, told, printed⟩
    refine ⟨combinedAssignment queries locals captures h r (generator next) c,
      (combined_iff queries locals captures prior patterns rows chosen c h r).mpr ⟨solved, agrees⟩, ?_⟩
    rw [query_assignment]
    exact ⟨told, printed⟩

variable [DecidableEq Query] [DecidableEq Local] [DecidableEq Shared]

open Classical in
/-- Observable subsequence of a chosen enumeration. A repeated tuple is
counted repeatedly, not once per distinct output or once per proof.
Filtering here is mathematical; it is not an executable absence test. -/
noncomputable def visible {ι : Type u} (order : List ι) (accept : ι → Prop) :=
  order.filter fun tuple => decide (accept tuple)

theorem ordered_scan (initial more : (Fin patterns.length → O) → Nat)
    (order : List (Fin patterns.length → O)) :
    visible order (fun tuple =>
      Displays ((scan queries locals captures prior patterns rows initial tuple).resume (more tuple)
        (mapProblem (queryEmbedding queries locals captures) extra))
        (columns.map (instantiateObservation (queryEmbedding queries locals captures))) values) =
    visible order (fun tuple =>
      Source queries locals captures prior patterns rows tuple extra columns values) := by
  apply congrArg (visible order)
  funext tuple
  exact propext (resume_exact queries locals captures prior patterns rows tuple extra columns values _ _)

/-- A lens on a conditional scan: the occurrences that can still show
the requested columns after one more packet. -/
noncomputable def page (initial more : (Fin patterns.length → O) → Nat)
    (order : List (Fin patterns.length → O)) :=
  visible order (fun tuple =>
    Displays ((scan queries locals captures prior patterns rows initial tuple).resume (more tuple)
      (mapProblem (queryEmbedding queries locals captures) extra))
      (columns.map (instantiateObservation (queryEmbedding queries locals captures))) values)

theorem visible_filter_iff {ι : Type u} (order : List ι) (old : ι → Bool) (accept : ι → Prop) :
    visible (order.filter old) accept = visible order accept ↔
      ∀ i ∈ order, accept i → old i = true := by
  classical
  unfold visible
  constructor
  · intro eq i mem yes
    have present : i ∈ order.filter (fun j => decide (accept j)) :=
      List.mem_filter.mpr ⟨mem, decide_eq_true yes⟩
    rw [← eq] at present
    exact (List.mem_filter.mp (List.mem_filter.mp present).1).2
  · intro all
    rw [List.filter_filter]
    apply List.filter_congr
    intro i mem
    by_cases h : accept i
    · simp [all i mem h, h]
    · simp [h]

/-- Growth may interleave new tuples with earlier ones. The old enumeration
is their stable subsequence. It suffices to check only the *current*
possibility of an added tuple, even if future clients issue arbitrary
equations. Conversely one new possible tuple already distinguishes the
two enumerations with the empty packet. -/
theorem reuse_iff (target : Next → MetaArity S)
    (order : List (Fin patterns.length → O)) (old : (Fin patterns.length → O) → Bool)
    (i j k l : (Fin patterns.length → O) → Nat) :
    (∀ packet (out : List (Observation S target)),
      page queries locals captures prior patterns rows packet columns out i j (order.filter old) =
      page queries locals captures prior patterns rows packet columns out k l order) ↔
    ∀ tuple ∈ order, ∀ (c : Assignment captures target) (h : Assignment queries target)
        (r : Assignment (rowLocals locals) target), ContextualFrameUnifier.Models c prior →
      Ports queries locals captures patterns rows tuple c h r → old tuple = true := by
  simp only [page, ordered_scan, visible_filter_iff]
  constructor
  · intro eq tuple mem c h r solved matched
    exact eq [] _ tuple mem ⟨c, h, r, solved, matched, by simp [Models], rfl⟩
  · rintro permitted packet out tuple mem ⟨c,h,r,solved,matched,_,_⟩
    exact permitted tuple mem c h r solved matched

/-- The operator of a rigid node cannot be changed by opening its fields.
No such promise is available for a contextual application at the root. -/
def HeadClash : Prop :=
  ∃ (port : Fin patterns.length) (a b : S.Op sort)
    (xs : Args (signature S (queryFamily queries captures)) (S.arity a) Γ)
    (ys : Args (signature S (ContextualSelectionViews.source locals captures)) (S.arity b) Γ),
    patterns.get port = .op (.inl a) xs ∧
    ContextualStoredRows.asTemplate locals captures (rows (chosen port)) = .op (.inl b) ys ∧ a ≠ b

omit [DecidableEq S.Srt] [∀ sort, DecidableEq (S.Op sort)]
    [DecidableEq Query] [DecidableEq Local] [DecidableEq Shared] in
theorem head_clash_excludes (candidate : Assignment captures next) (holes : Assignment queries next)
    (uses : Assignment (rowLocals locals) next)
    (clash : HeadClash queries locals captures patterns rows chosen) :
    ¬ Ports queries locals captures patterns rows chosen candidate holes uses := by
  obtain ⟨port,a,b,xs,ys,pattern,row,different⟩ := clash
  intro agrees
  have hit := agrees port
  rw [row, pattern, instantiate, instantiate] at hit
  exact different (Sum.inl.inj (Term.op.inj hit.symm).1)

theorem reuse_of_head_clash (order : List (Fin patterns.length → O))
    (old : (Fin patterns.length → O) → Bool)
    (i j k l : (Fin patterns.length → O) → Nat)
    (blocked : ∀ t ∈ order, old t = false → HeadClash queries locals captures patterns rows t) :
    page queries locals captures prior patterns rows extra columns values i j (order.filter old) =
    page queries locals captures prior patterns rows extra columns values k l order := by
  apply (reuse_iff queries locals captures prior patterns rows columns next order old i j k l).mpr
  intro t mem c h r _ matched
  cases status : old t with
  | true => rfl
  | false => exact (head_clash_excludes queries locals captures patterns rows t c h r
      (blocked t mem status) matched).elim

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualOpenQueries
