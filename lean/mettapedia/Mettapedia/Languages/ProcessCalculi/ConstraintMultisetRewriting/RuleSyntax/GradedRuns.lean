module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedGuards

/-!
# Execution across frames with a changing observer

An execution supplies the admitted effects. A separate law says when an
assessment made at the end can be pulled back along a run. The same run
construction works both for ordinary interface steps and for matches whose
residual information has no exact model. A policy is consulted at each
source state. Reassessing an old equation with a new kernel can raise its
degree, so refinement over an entire run needs an additional hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface (Frames)
universe uO uT uH uS uF uOcc uQ uE uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {S : Type uS} {F : S → Type uF}

/-- The public effect of an admitted occurrence, independent of how its
knowledge was tested. The selection refers to actual resource identities. -/
structure Interface.Execution (X : Frames Tm Hom) (O : Type uOcc) [DecidableEq O]
    (S : Type uS) (F : S → Type uF) where
  frame : S → Obj
  knowledge : (s : S) → EquationStore (Tm (frame s))
  present : S → Finset O
  select : {s : S} → F s → Selection O
  allows : {s : S} → F s → Prop
  enabled : ∀ {s : S} (f : F s), allows f →
    Enabled (fun _ : O => ()) (present s) ((select f).commit (T := Unit))
  result : {s : S} → (f : F s) → allows f → S
  effect : ∀ {s : S} (f : F s) (h : allows f),
    present (result f h) = fire (present s) ((select f).commit (T := Unit))
  along : {s : S} → (f : F s) → (h : allows f) → Hom (frame s) (frame (result f h))

namespace Interface

def Step.execution (P : Step X O S F) : Execution X O S F where
  frame := P.frame
  knowledge := P.knowledge
  present := P.present
  select := P.selection
  allows := P.Admits
  enabled _ h := (P.prepares h).2.1
  result := P.result
  effect := P.present_result
  along := P.along

namespace Execution

variable (A : Execution X O S F)

/-- Both endpoints are indexed so a composite cannot omit an intermediate state. -/
inductive Path : S → S → Type (max uS uF)
  | nil (s : S) : Path s s
  | cons {s t : S} (f : F s) (h : A.allows f) (rest : Path (A.result f h) t) : Path s t

def Moves (s t : S) := ∃ (f : F s) (h : A.allows f), A.result f h = t

/-- An observation at an instantiation of the current frame. -/
abbrev Reading (V : Type uQ) := (s : S) → {b : Obj} → Hom (A.frame s) b → V

/-- A local condition on a *particular* observer. -/
def Refines {V : Type uQ} [Preorder V] (read : A.Reading V) :=
  ∀ {s : S} (f : F s) (h : A.allows f) {b : Obj} (σ : Hom (A.frame (A.result f h)) b),
    read (A.result f h) σ ≤ read s (X.comp σ (A.along f h))

variable {A} {s t u : S}
namespace Path

def append : {s t : S} → A.Path s t → A.Path t u → A.Path s u
  | _, _, .nil _, tail => tail
  | _, _, .cons f h rest, tail => .cons f h (append rest tail)

def word : {s t : S} → A.Path s t → List ((x : S) × F x)
  | _, _, .nil _ => []
  | _, _, .cons f _ rest => ⟨_, f⟩ :: word rest

theorem word_append (p : A.Path s t) (q : A.Path t u) :
    (p.append q).word = p.word ++ q.word := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp only [append, word, ih, List.cons_append]

/-- Pull a terminal solution back, with exactly the bracketing of the
path. Frames only require associativity of the action on terms. -/
def pull {b : Obj} : {s t : S} → A.Path s t → Hom (A.frame t) b → Hom (A.frame s) b
  | _, _, .nil _, σ => σ
  | _, _, .cons f h rest, σ => X.comp (pull rest σ) (A.along f h)

theorem pull_append (p : A.Path s t) (q : A.Path t u) {b : Obj} (σ : Hom (A.frame u) b) :
    (p.append q).pull σ = p.pull (q.pull σ) := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp only [append, pull, ih]

theorem read_le {V : Type uQ} [Preorder V] {read : A.Reading V} (stable : A.Refines read)
    (p : A.Path s t) {b : Obj} (σ : Hom (A.frame t) b) : read t σ ≤ read s (p.pull σ) := by
  induction p with
  | nil => exact le_rfl
  | cons f h rest ih => exact le_trans (ih σ) (stable f h (rest.pull σ))

theorem reaches (p : A.Path s t) : Relation.ReflTransGen A.Moves s t := by
  induction p with
  | nil => exact .refl
  | cons f h _ ih => exact .head ⟨f,h,rfl⟩ ih

end Path

theorem path_iff : Nonempty (A.Path s t) ↔ Relation.ReflTransGen A.Moves s t := by
  constructor
  · exact fun ⟨p⟩ => p.reaches
  · intro run
    induction run with
    | refl => exact ⟨.nil _⟩
    | tail _ move ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨f,h,rfl⟩ := move
      exact ⟨p.append (.cons f h (.nil _))⟩

end Execution

variable (P : Step X O S F)

theorem Step.models_refine : P.execution.Refines
    (V := Prop) (fun s {_} σ => X.Models σ (P.knowledge s)) :=
  by
    intro s f h b σ
    exact P.models_along h σ

def Step.Run.path {s : S} : (r : P.Run s) → P.execution.Path s r.last
  | .nil _ => .nil _
  | .cons f h r => .cons f h (Step.Run.path r)

theorem Step.Run.path_word {s : S} (r : P.Run s) : (Step.Run.path P r).word = r.word := by
  induction r with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

end Interface

namespace RuleSyntax.GradedAdmission

variable (X : Frames Tm Hom) {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO, uT, uSite} Tm} {Q : Type uQ} [CommMonoid Q] [CompleteLattice Q]

/-- The state determines the instrument used *at this firing*. This includes
a fixed policy and also policies driven by previously installed evidence. -/
def execution (atCut : State Tm O → Grading O E P Q) :
    Interface.Execution X O (State Tm O) (fun s => Firing O E P s.frame) where
  frame s := s.frame
  knowledge s := s.knowledge
  present s := s.present
  select f := f.selection
  allows {s} f := (atCut s).Admits X s f
  enabled _ h := h.2.1
  result {s} f _ := f.result X s
  effect _ _ := rfl
  along f _ := E.weaken f.ext

variable (G : State Tm O → Grading O E P Q)

theorem moves_iff (s t : State Tm O) :
    (execution X G).Moves s t ↔ (G s).Transition X s t := by
  constructor
  · exact fun ⟨f,h,r⟩ => ⟨f,h,r⟩
  · exact fun ⟨f,h,r⟩ => ⟨f,h,r⟩

def assessment : (execution X G).Reading Q :=
  fun s {_} σ => storeDegree X (G s).same σ s.knowledge

/-- Revising the observer is safe for backwards knowledge bounds if its
reassessment of the resulting store cannot raise the degree. -/
def Reassessment :=
  ∀ (s : State Tm O) (f : Firing O E P s.frame), (G s).Admits X s f →
    ∀ {b : Obj} (σ : Hom (E.target f.ext) b),
      storeDegree X (G (f.result X s)).same σ (f.information X s) ≤
        storeDegree X (G s).same σ (f.information X s)

variable [IsQuantale Q]

theorem refines_of_reassessment (integral : (1 : Q) = ⊤) (safe : Reassessment X G) :
    (execution X G).Refines (assessment X G) := by
  intro s f h b σ
  exact (safe s f h σ).trans (storeDegree_result_le X (G s).same s f integral σ)

theorem fixed_refines (integral : (1 : Q) = ⊤) (g : Grading O E P Q) :
    (execution X (fun _ => g)).Refines (assessment X fun _ => g) :=
  refines_of_reassessment X _ integral (fun _ _ _ _ _ => le_rfl)

theorem paths_crisp {θ : Q} (positive : ¬ θ ≤ ⊥) (bounded : θ ≤ 1) (s t : State Tm O) :
    Nonempty ((execution X (fun _ => twoValued (O := O) (E := E) (P := P) X
      fun _ => threshold θ)).Path s t) ↔ Relation.ReflTransGen (Transition X O E P) s t := by
  rw [Interface.Execution.path_iff]
  have equal : (execution X (fun _ => twoValued (O := O) (E := E) (P := P) X
      fun _ => threshold θ)).Moves = Transition X O E P :=
    funext fun a => funext fun b => propext ((moves_iff X _ a b).trans
      (transition_crisp X positive bounded a b))
  rw [equal]

end RuleSyntax.GradedAdmission
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
