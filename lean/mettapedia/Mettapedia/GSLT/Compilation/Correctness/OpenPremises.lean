module

public import Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching

/-!
# Relating supplied subderivations to the premises of an open rule

A partial application can learn from the sequents of supplied children.
The whole sequent is compared, including the context under the premise's
binders and the ordered hypotheses. Each pair of sequents contributes
equations to the *same* solver state. The conclusion and all children
therefore agree on a single caller and a single rule assignment.

A match only identifies the questions answered by the children. Evidence
that the children answer those questions is a separate input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)
open ContextualResidual (Problem Models)
open ContextualRigidSolver (ModelsResult)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open RuleSyntax.Contextual (weakenNames canonicalOpening)

section Sequents

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
  {B E : Frame S} [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

/-- A packet joins the equations left in the worklist. -/
def continueWith (job : Attempt B) (fuel : Nat) (packet : Option (Problem B.arity)) :
    Attempt B :=
  match job, packet with
  | some ⟨p,r⟩, some eqs => some ⟨p ++ eqs, r.resume fuel eqs⟩
  | _, _ => none

theorem continue_iff (job : Attempt B) (fuel : Nat) (packet : Option (Problem B.arity))
    (w : Assignment B.arity E.arity) :
    represents (continueWith job fuel packet) w ↔ represents job w ∧ ModelsResult w packet := by
  cases job with
  | none => simp [continueWith, represents]
  | some qr =>
    obtain ⟨p,r⟩ := qr
    cases packet <;>
      simp [continueWith, represents, ModelsResult, ContextualAnswerRefinement.resume_iff]

variable [DecidableEq Head]

def compareAt (p q : Judgment arity B) : Option (Problem B.arity) :=
  if h : p.context = q.context then
    compareFields (⟨p.head,p.arguments⟩ : JudgmentAt arity B p.context)
      (h.symm ▸ (⟨q.head,q.arguments⟩ : JudgmentAt arity B q.context))
  else none

theorem compareAt_iff (p q : Judgment arity B) (w : Assignment B.arity E.arity) :
    ModelsResult w (compareAt p q) ↔ p.instantiate w = q.instantiate w := by
  obtain ⟨i,Γ,x⟩ := p
  obtain ⟨j,Δ,y⟩ := q
  by_cases eq : Γ = Δ
  · subst Δ
    simp [compareAt, compare_iff, JudgmentAt.instantiate, Judgment.instantiate]
  · simp [compareAt, eq, ModelsResult, Judgment.instantiate]

theorem sequent_iff (p q : Sequent arity B) (w : Assignment B.arity E.arity) :
    ModelsResult w (compareAt p.encode q.encode) ↔ p.instantiate w = q.instantiate w := by
  rw [compareAt_iff, Sequent.encode_instantiate, Sequent.encode_instantiate]
  exact (Function.LeftInverse.injective (f := Sequent.encode) (g := Sequent.decode)
    Sequent.decode_encode).eq_iff

/-- The extra or missing child case is different from an unsolved equation. -/
def align (job : Attempt B) (fuel : Nat) :
    List (Sequent arity B) → List (Sequent arity B) → Attempt B
  | [], [] => job
  | p :: ps, q :: qs =>
    align (continueWith job fuel (compareAt p.encode q.encode)) fuel ps qs
  | _, _ => none

theorem align_iff (fuel : Nat) (ps qs : List (Sequent arity B)) (w : Assignment B.arity E.arity)
    (job : Attempt B) :
    represents (align job fuel ps qs) w ↔
      represents job w ∧ ps.map (·.instantiate w) = qs.map (·.instantiate w) := by
  induction ps generalizing qs job with
  | nil => cases qs <;> simp [align, represents]
  | cons p ps ih =>
    cases qs with
    | nil => simp [align, represents]
    | cons q qs =>
      rw [align, ih, continue_iff, sequent_iff]
      simp only [List.map_cons, List.cons.injEq, and_assoc]

end Sequents

#print axioms align_iff


section Children

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Query Facts)
open SortInstantiation (arities atContext change)
open JudgmentsWithProofs (premise instantiate_premise valuesRead)

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}
  {A : Frame (Constructor.signature cs U)}
  {B E : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}
  (σ : U → Ty H V)


abbrev children (ps : List (HypotheticalPremise (arities cs rs U) A []))
    (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω) (hs : Facts rs B Ω) :=
  ps.map fun p => premise σ p.hypotheses p.judgment θ hs

theorem read_children (ps : List (HypotheticalPremise (arities cs rs U) A []))
    (hs : Facts rs B Ω) (a : Assignment B.arity E.arity) (θ : OpenAssignment ((change cs rs σ).frame A).arity E.arity Ω) :
    (children σ ps (canonicalOpening _ B (raised ((change cs rs σ).frame A) Ω))
      (hs.map (·.instantiate (weakenNames _ B (raised ((change cs rs σ).frame A) Ω))))).map (·.instantiate (together a θ)) =
    children σ ps θ (hs.map (·.instantiate a)) := by
  have own : valuesRead (A := A) (together a θ) (canonicalOpening _ B (raised ((change cs rs σ).frame A) Ω)) = θ :=
    HypotheticalJudgments.copair_opening (N := raised ((change cs rs σ).frame A) Ω) a θ
  have caller : (hs.map (·.instantiate (weakenNames _ B (raised ((change cs rs σ).frame A) Ω)))).map
      (·.instantiate (together a θ)) = hs.map (·.instantiate a) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => read_goal a θ j
  unfold children
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  exact (instantiate_premise (together a θ) σ _ p.hypotheses p.judgment _).trans
    (congrArg₂ (premise σ p.hypotheses p.judgment) own caller)

theorem read_supplied (qs : List (Query rs B)) (a : Assignment B.arity E.arity)
    (θ : OpenAssignment ((change cs rs σ).frame A).arity E.arity Ω) :
    (qs.map (·.instantiate (weakenNames _ B (raised ((change cs rs σ).frame A) Ω)))).map (·.instantiate (together a θ)) =
      qs.map (·.instantiate a) := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨Γ,hs,j⟩ _
  have each (g : JudgmentAt (arities cs rs V) B Γ) :
      (g.instantiate (weakenNames _ B (raised ((change cs rs σ).frame A) Ω))).instantiate (together a θ) =
        g.instantiate a := by
    rw [JudgmentAt.instantiate_instantiate, together, HypotheticalJudgments.copair_own]
  exact congrArg₂ (Sequent.mk Γ) (List.map_map.trans (List.map_congr_left fun g _ => each g)) (each j)

variable [DecidableEq V] [DecidableEq B.Names] [DecidableEq A.Names] [DecidableEq (Occurrence rs V)]
  [∀ s, DecidableEq ((Constructor.signature cs V).Op s)]
  (conclusion : JudgmentAt (arities cs rs U) A [])
  (goal : JudgmentAt (arities cs rs V) B Ω)
  (ps : List (HypotheticalPremise (arities cs rs U) A []))
  (hs : Facts rs B Ω) (qs : List (Query rs B)) (first later : Nat)

/-- Neither the caller's answers nor the rule instance are inputs. -/
def withChildren : Attempt (joint ((change cs rs σ).frame A) B Ω) :=
  align (search (atContext σ conclusion) goal first 0 []) later
    (children σ ps (canonicalOpening _ B (raised ((change cs rs σ).frame A) Ω))
      (hs.map (·.instantiate (weakenNames _ B (raised ((change cs rs σ).frame A) Ω)))))
    (qs.map (·.instantiate (weakenNames _ B (raised ((change cs rs σ).frame A) Ω))))

theorem children_iff (a : Assignment B.arity E.arity) (θ : OpenAssignment ((change cs rs σ).frame A).arity E.arity Ω) :
    represents (withChildren σ conclusion goal ps hs qs first later) (together a θ) ↔
      applyRule θ (atContext σ conclusion) = goal.instantiate a ∧
        children σ ps θ (hs.map (·.instantiate a)) = qs.map (·.instantiate a) := by
  rw [withChildren, align_iff, solutions, read_children, read_supplied]
  simp [Models]

end Children

#print axioms children_iff


section Application

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Query Facts supply unit empty)
open FamilyFormation
open JudgmentContinuations (Run)
open JudgmentsWithProofs (requires_claim)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}
  (F : ElaboratedFamily cs rs)
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
  [DecidableEq V] [DecidableEq B.Names] [DecidableEq (Occurrence rs V)]
  [∀ s, DecidableEq ((Constructor.signature (CollectionSplices.extend cs) V).Op s)]
  (C : GuardedPremises.Interpretation B) (s : F.Site) [DecidableEq (F.frame s).Names]
  (Ω : List (Ty H V)) (σ : ArgumentsOf F (V := V) s)
  (θ : AssignmentOf F B Ω s σ) (hs : Facts rs B Ω)

omit [DecidableEq B.Names] [DecidableEq (Occurrence rs V)]
    [∀ s, DecidableEq ((Constructor.signature (CollectionSplices.extend cs) V).Op s)]
    [DecidableEq (F.frame s).Names] in
private theorem at_goal (j : ExplicitContexts.Fact rs B Ω) {X : Type} (x : X) :
    (∃ rest, Run (JudgmentContinuations.Answers.layout (ExplicitContexts.program F B C))
      (.goal (.reply (.ask hs j) ()) (.answer x))
      (some (.rule s Ω σ θ) :: rest) (.answer x)) ↔
    supply θ (unit B) (empty B) (SortInstantiation.atContext σ (F.conclusion s)) = j ∧
      ∀ p ∈ F.premises s,
        GuardedPremises.Requires C σ θ (DerivesOf F B C) p (unit B) (empty B) hs := by
  rw [← ExplicitContexts.first_rule_iff F B C s Ω σ θ hs x]
  constructor
  · intro run
    have fired := (JudgmentContinuations.Answers.first_iff _ rfl _ _ _ _).mp run
    obtain ⟨_,entry,_⟩ := fired
    cases entry
    exact ⟨rfl,run⟩
  · rintro ⟨rfl,run⟩
    exact run

/-- At a claim-only rule, choosing ordered children and completing the
worklist with their sequents permits exactly the public firings at this
site and assignment. Each child still needs its own derivation. -/
theorem application_iff
    (ps : List (HypotheticalPremise
      (SortInstantiation.arities (CollectionSplices.extend cs) rs (F.Parameters s)) (F.frame s) []))
    (shape : F.premises s = ps.map ParametricSource.Condition.claim)
    (j : ExplicitContexts.Fact rs B Ω) (first later : Nat) {X : Type} (x : X) :
    (∃ (qs : List (Query rs B)) (c : Completion
        (withChildren σ (F.conclusion s) j ps hs qs first later) B),
      c.caller = generator B.arity ∧ c.localValues = θ ∧ ∀ u ∈ qs, DerivesOf F B C u) ↔
    ∃ rest, Run (JudgmentContinuations.Answers.layout (ExplicitContexts.program F B C))
      (.goal (.reply (.ask hs j) ()) (.answer x))
      (some (.rule s Ω σ θ) :: rest) (.answer x) := by
  rw [at_goal, shape]
  have ok (qs : List (Query rs B)) :
      (∃ c : Completion (withChildren σ (F.conclusion s) j ps hs qs first later) B,
        c.caller = generator B.arity ∧ c.localValues = θ) ↔
      supply θ (unit B) (empty B) (SortInstantiation.atContext σ (F.conclusion s)) = j ∧
      children σ ps θ hs = qs := by
    rw [Completion.pair_iff, children_iff]
    have id {Δ} (k : ExplicitContexts.Fact rs B Δ) : k.instantiate (generator B.arity) = k :=
      congrArg (JudgmentAt.mk k.head) (instantiateArgs_identity k.arguments)
    have facts {Δ} (xs : Facts rs B Δ) : xs.map (·.instantiate (generator B.arity)) = xs :=
      (List.map_congr_left (g := _root_.id) fun k _ => id k).trans (List.map_id xs)
    have goals : qs.map (·.instantiate (generator B.arity)) = qs := by
      refine (List.map_congr_left (g := _root_.id) ?_).trans (List.map_id qs)
      rintro ⟨Δ,xs,k⟩ _
      exact congrArg₂ (Sequent.mk Δ) (facts xs) (id k)
    rw [facts, goals, id]
    have noVars : vacant B Ω = empty B := funext fun _ => funext fun v => nomatch v
    unfold applyRule
    rw [noVars]
    rfl
  constructor
  · rintro ⟨qs,c,keep,values,valid⟩
    obtain ⟨target,list⟩ := (ok qs).mp ⟨c,keep,values⟩
    refine ⟨target,?_⟩
    intro _ mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    rw [requires_claim]
    apply valid
    rw [← list]
    exact List.mem_map_of_mem hp
  · rintro ⟨target,valid⟩
    obtain ⟨c,keep,values⟩ := (ok _).mpr ⟨target,rfl⟩
    refine ⟨_,c,keep,values,?_⟩
    intro u mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact (requires_claim C σ θ _ hs p).mp (valid _ (List.mem_map_of_mem hp))

end Application

#print axioms application_iff

end Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching
