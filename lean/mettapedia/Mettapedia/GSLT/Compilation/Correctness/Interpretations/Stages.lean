module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Movements
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Composition

/-!
# Interpretations between stages

A stage has declared rules, positions where a step is allowed, providers
of facts, and the displays and fields of its constructors. A map of
signatures interprets one stage in another when it answers for each of
these. A family of statements closed under the target rules then pulls
back to a family closed under the source rules. All other results here
follow from that, including the rule images which a declared arrow of a
diagram has to supply.

These interpretations send one step to one step. The image of a rule may
be any proof of that one step from the images of its premises.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Relation (EqvGen ReflTransGen)

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Motion (Query observe InstanceAt Advance)

/-- Closure under every rule of a stage, including its contexts,
conversions and providers. -/
def Saturated (P : Program) (D : Query P.root → Prop) : Prop :=
  P.root.Saturated D ∧
    ∀ x use, P.grants x use → (∀ y ∈ P.premises use, D y.val) → D x.val

variable {A B : Program}

/-- What a map of signatures has to supply in order to interpret one stage
in another. Chains, conversions, assumptions and the reading of an equation
as a path hold for every typed map and are not listed. -/
structure Interprets (f : Templates A.root.judgments B.root.judgments) : Prop where
  typed : Typed (L := A.root.signature) (K := B.root.signature) f
  /-- Inequalities and absent names stay so in the image. -/
  apart : ∀ q : Query A.root, Motion.Typed A.root q →
    Motion.separated q → Motion.separated (f.sequent q)
  /-- Each open instance of a rule has a proof from the images of its premises. -/
  declared : ∀ D, B.Saturated D → ∀ q : Query A.root, Motion.Typed A.root q →
    InstanceAt A.root (fun r => D (f.sequent r)) q → Advance B.root D (f.sequent q)
  /-- So has each use of a context, a provider, a display or a constructor field. -/
  contextual : ∀ D, B.Saturated D → ∀ (x : A.Claim) use, A.grants x use →
    (∀ law, use ≠ .inr (.inl (.inl law))) →
    (∀ y ∈ A.premises use, D (f.sequent y.val)) → D (f.sequent x.val)

/-- For a rule whose image is again an instance of a rule, that instance
is the whole obligation. -/
theorem instance_image {f : Templates A.root.judgments B.root.judgments}
    {D : Query B.root → Prop} {q : Query A.root} (image : InstanceAt B.root D (f.sequent q))
    (other : ∀ x y, observe q ≠ .path x y) : Advance B.root D (f.sequent q) := by
  unfold Advance
  rw [f.observe_sequent]
  cases seen : observe q with
  | path x y => exact absurd seen (other x y)
  | step x y =>
    exact ⟨_,_,.refl _,⟨f.sequent q,Motion.observed_step.mpr (by
      rw [f.observe_sequent,seen]; rfl),image⟩,.refl _⟩
  | _ => exact .source image

theorem Interprets.identity (A : Program) :
    Interprets (A := A) (B := A) (Templates.identity A.root.judgments) where
  typed := Typed.identity _
  apart q _ ok := by rwa [Templates.identity_sequent]
  declared D _ q _ inst := by
    simp only [Templates.identity_sequent] at inst
    exact instance_image (by rwa [Templates.identity_sequent])
      (Motion.concludes_no_path A.root inst)
  contextual D closed x use granted _ available := by
    rw [Templates.identity_sequent]
    refine closed.2 x use granted fun y mem => ?_
    have := available y mem
    rwa [Templates.identity_sequent] at this

/-- A position whose image is a position carries every use of it, with the
equations around the step. -/
theorem position_image {f : Templates A.root.judgments B.root.judgments}
    (typed : Typed (L := A.root.signature) (K := B.root.signature) f)
    {D : Query B.root → Prop} (closed : B.Saturated D) {x center inner : A.Claim}
    {before after : List A.Claim} {k k' : Key}
    (granted : A.permits x (k,center,before,inner,after))
    (child : B.child k' (f.sequent center.val) = some (f.sequent inner.val))
    (available : ∀ y ∈ before ++ inner :: after, D (f.sequent y.val)) :
    D (f.sequent x.val) := by
  let claim : A.Claim → B.Claim := fun q => ⟨f.sequent q.val,typed.sequent q.property⟩
  refine closed.2 (claim x)
    (.inl (k',claim center,before.map claim,claim inner,after.map claim)) ?_ ?_
  · change B.permits (claim x)
      (k',claim center,before.map claim,claim inner,after.map claim) = true
    unfold permits at granted ⊢
    obtain ⟨_,shape⟩ := Bool.and_eq_true_iff.mp granted
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true child,?_⟩
    simp only [List.isEmpty_map]
    split at shape
    · rename_i empty
      rw [ite_eq_left empty]
      obtain rfl := of_decide_eq_true shape
      exact decide_eq_true rfl
    · rename_i full
      rw [ite_eq_right full]
      have := Motion.aligned_image f shape
      simpa [List.map_map,Function.comp_def,claim] using this
  · intro y mem
    have mem : y ∈ (before ++ inner :: after).map claim := by simpa [premises] using mem
    obtain ⟨z,inside,rfl⟩ := List.mem_map.mp mem
    exact available z inside

namespace Interprets

variable {f : Templates A.root.judgments B.root.judgments} (h : Interprets f)

include h

def claim (q : A.Claim) : B.Claim := ⟨f.sequent q.val,h.typed.sequent q.property⟩

/-- Statements whose images are provable are closed under the source rules. -/
theorem saturated {D : Query B.root → Prop} (closed : B.Saturated D) :
    A.Saturated fun q => D (f.sequent q) := by
  refine ⟨fun q ok go => closed.1 _ (h.typed.sequent ok)
    (Motion.advance_image f D h.typed h.apart (h.declared D closed) ok go),?_⟩
  intro x use granted available
  by_cases law : ∃ l, use = .inr (.inl (.inl l))
  · obtain ⟨l,rfl⟩ := law
    obtain ⟨_,a,b,seen,equal⟩ := (A.conversion_iff .modulo x l).mp granted
    refine closed.2 (h.claim x) (.inr (.inl (.inl (h.claim l)))) ?_ ?_
    · refine (B.conversion_iff .modulo _ _).mpr ⟨rfl,f.point a,f.point b,?_,?_⟩
      · change observe (f.sequent x.val) = _
        rw [f.observe_sequent,seen]; rfl
      · change observe (f.sequent l.val) = _
        rw [f.observe_sequent,equal]; rfl
    · intro y mem
      obtain rfl := List.mem_singleton.mp mem
      exact available l List.mem_cons_self
  · exact h.contextual D closed x use granted (fun l eq => law ⟨l,eq⟩) available

/-- An interpretation sends each proof from assumptions to a proof from
their images. -/
theorem consequence {P : A.Claim → Prop} {x : Query A.root} (proof : A.consequence P x) :
    B.consequence (fun q => ∃ p, P p ∧ h.claim p = q) (f.sequent x) := by
  intro D available close permit
  have closed := h.saturated (D := D) ⟨close,permit⟩
  exact proof _ (fun p mem => available _ ⟨p,mem,rfl⟩) closed.1 closed.2

theorem formed_point {x : Motion.Point A.root.judgments} (ok : Motion.AtPoint A.root x) :
    Motion.AtPoint B.root (f.point x) := by
  obtain ⟨before,here⟩ := List.forall_mem_append.mp ok
  exact List.forall_mem_append.mpr ⟨h.typed.assumptions before,Valid.mapConst h.typed.constants here⟩

/-- Interpretations compose, with no image to be found again. -/
theorem compose {C : Program} {g : Templates B.root.judgments C.root.judgments}
    (k : Interprets g) : Interprets (f.thenMap g) where
  typed := h.typed.compose k.typed
  apart q typed ok := by
    rw [f.composite_sequent]
    exact k.apart _ (h.typed.sequent typed) (h.apart q typed ok)
  declared D closed q ok inst := by
    rw [f.composite_sequent]
    simp only [f.composite_sequent] at inst
    exact Motion.advance_image g D k.typed k.apart (k.declared D closed) (h.typed.sequent ok)
      (h.declared _ (k.saturated closed) q ok inst)
  contextual D closed x use granted other available := by
    rw [f.composite_sequent]
    refine h.contextual _ (k.saturated closed) x use granted other fun y mem => ?_
    have := available y mem
    rwa [f.composite_sequent] at this

end Interprets
end IndCompiler.Contextual.Program

namespace IndCompiler.Contextual

open DependentJudgments
open Mettapedia.GSLT.FamilyInterpretation (RuleObligations)

variable {A B : Submission}
  {f : Templates A.program.root.judgments B.program.root.judgments}

/-- The rule images required of an arrow between two installed stages. -/
theorem Program.Interprets.obligations (h : Program.Interprets f) :
    RuleObligations A B h.claim := by
  apply RuleObligations.ofImages
  intro x l ps read
  apply (RuleExecution.accepts_iff _ _ B.program.presents _ _).mpr
  apply (B.program.derives_iff _ _).mpr
  have rule := (A.program.presents x ps).mpr ⟨l,read⟩
  have proof := h.consequence ((A.program.derives_iff (· ∈ ps) x).mp
    (.infer rule fun p mem => .hyp mem))
  intro D available
  exact proof D fun q ⟨p,mem,same⟩ => available q (same ▸ List.mem_map_of_mem mem)

/-- The action of an interpretation on questions and on states. -/
def Program.Interprets.projection (h : Program.Interprets f) : Projection A B where
  claim := h.claim
  images := h.obligations.toImages
  point x := ⟨f.point x.val,h.formed_point x.property⟩
  law q x y seen := by
    change Motion.observe (f.sequent q.val) = _
    rw [f.observe_sequent,seen]
    rfl

/-- One step goes to one step. -/
theorem Program.Interprets.preservesSteps (h : Program.Interprets f) :
    h.projection.preservesSteps := by
  intro q x y seen
  change Motion.observe (f.sequent q.val) = _
  rw [f.observe_sequent,seen]
  rfl

end IndCompiler.Contextual
end Mettapedia.GSLT.Compilation.Correctness
