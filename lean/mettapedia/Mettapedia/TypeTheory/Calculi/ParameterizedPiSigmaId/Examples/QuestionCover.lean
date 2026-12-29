module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionCover
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ObservedRevision

/-!
# A ticket and the evidence attached to it

A ticket at n consumes reflexivity at n. Filling a hole with zero reuses
a saved judgment, with one merges two new requests, and with two does
neither. In each case all three occurrences must be returned.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.TicketCover

open QuestionTelescope Group Cover
open NumbersWithIdentity (Levels rules)
open TowerNumbersModel (u)
open ReadingExample (N Z numbers next origin advance)

variable {n : Nat} {Γ : Ctx Tower.Head n}
variable (lv : Levels)
local notation "R" => rules lv

def witness : Tm Tower.Head (n+1) := .id N (.var 0) (.var 0)
def ticket : Tm Tower.Head n := .lam (.lam (.var 1))

def ask (x : Tm Tower.Head n) : Reading Tower.Head n :=
  ⟨ticket,[x,.refl x],[N,.id N x x],N,rfl⟩

theorem valid {x : Tm Tower.Head n} (arg : Typed R Γ x N) :
    (ask x).Valid (Typed R Γ) (ProductAt R Γ) (Typed R Γ) := by
  have fibre : Typed R (.snoc Γ N) witness (.head u) :=
    .idForm (numbers lv) (.sort _) (.var 0) (.var 0)
  have tail : Typed R (.snoc Γ N) (.pi witness N)
      (.head (.sort (.max (.const 0) (.const 0)))) :=
    .piForm fibre (.sort _) (numbers lv) (.sort _) (.sorts _ _)
  have all : Typed R Γ (.pi N (.pi witness N))
      (.head (.sort (.max (.const 0) (.max (.const 0) (.const 0))))) :=
    .piForm (numbers lv) (.sort _) tail (.sort _) (.sorts _ _)
  have actual : Typed R Γ (.pi (.id N x x) N)
      (.head (.sort (.max (.const 0) (.const 0)))) :=
    Typed.substitute tail (SubstMor.single arg)
  refine ⟨_,show Typed R Γ ticket (.pi N (.pi witness N)) from
    .lamIntro all (.sort _) (.lamIntro tail (.sort _) (.var 1)),?_⟩
  exact .ask (B := .pi witness N) ⟨_,.sort _,.refl all⟩ arg
    (.ask (B := N) ⟨_,.sort _,.refl actual⟩ (.reflIntro arg) .done)

def prior : List (Grouped Tower.Head 1) := [.one (ask Z)]
def queue : Grouped Tower.Head 1 :=
  .both (.one (ask Z)) (.both (.one (ask (.var 0))) (.one (ask (next Z))))

def count (x : Tm Tower.Head 0) :=
  (remaining (prior.map (move (subst0 x))) (move (subst0 x) queue)).length

theorem costs :
    (remaining prior queue).length = 2 ∧ count Z = 1 ∧
    count (next Z) = 1 ∧ count (next (next Z)) = 2 := by
  simp [remaining, prior, queue, count, move, Grouped.entries, inst,
    ask, next, ticket, subst, subst0]


def desk : Ctx Tower.Head 1 := .snoc .nil N

theorem issued :
    Observations (Typed R desk) (ProductAt R desk) (Typed R desk)
      queue.source queue.shape queue.heads queue.report := by
  apply submit
  intro c e
  simp only [queue, Grouped.entries, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with rfl | rfl | rfl
  · exact valid lv (origin lv)
  · exact valid lv (.var 0)
  · exact valid lv (advance lv (origin lv))


theorem replace {x : Tm Tower.Head 0} (arg : Typed R .nil x N) :
    let b := move (subst0 x) queue
    Observations (Typed R .nil) (ProductAt R .nil) (Typed R .nil)
      b.source b.shape b.heads b.report ∧ b.entries.length = 3 := by
  refine ⟨transport (typed (SubstMor.single arg)) (issued lv),?_⟩
  rw [move_entries,List.length_map]
  rfl

/-- A convertible numeral can still be a new written obligation. -/
def alsoZero : Tm Tower.Head 0 := .app (.lam (.var 0)) Z

theorem same_value :
    Equal R .nil alsoZero Z N ∧ count alsoZero = 2 := by
  constructor
  · exact .betaPi (ReadingExample.curve lv) (.sort _) (.var 0) (origin lv)
  · simp [remaining, prior, queue, count, move, Grouped.entries, inst,
      ask, next, ticket, subst, subst0, alsoZero]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.TicketCover
