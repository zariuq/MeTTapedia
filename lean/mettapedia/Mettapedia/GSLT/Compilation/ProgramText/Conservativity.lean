module

public import Mettapedia.GSLT.Compilation.ProgramText.Acting

/-!
# Programs with no acting atoms

We can rule out every potential self-firing at once by exhibiting one
prior solution in which the occupied rows have no executable head. For
initial states written in the older syntax we construct that solution.
This works for open terms, even variables applied to bound parameters.
The program beside the space is arbitrary.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Reflection.Acting
open RuleSyntax.Contextual (Terms declarations)
open Interface.Frames (Frame)

namespace Legacy

def reserved (h : String) : Bool := receiver h || h == "~>"

/-- A necessary condition for reading a description. This conservative
test looks through binders and even through a pair of inverse forms
before considering the head of the first list. -/
def candidate : Form → Bool
  | .sym h => reserved h
  | .lam x | .quote x | .drop x | .list (x :: _) => candidate x
  | _ => false

theorem candidate_quote (x : Form) : candidate (quoteForm x) = candidate x := by
  cases x <;> rfl

theorem candidate_drop (x : Form) : candidate (dropForm x) = candidate x := by
  cases x <;> rfl

mutual
  theorem candidate_meaning {Γ : Ctx sig} {s : sig.Srt} :
      ∀ tree : Term sig Γ s, candidate (shape tree) = candidate (meaning tree)
    | .var _ | .op (.symbol _) _ | .op (.literal _) _ => rfl
    | .op .lambda (.cons x _) => candidate_meaning x
    | .op .quote (.cons x _) => by
      change candidate (quoteForm (shape x)) = candidate (quoteForm (meaning x))
      rw [candidate_quote, candidate_quote, candidate_meaning x]
    | .op .drop (.cons x _) => by
      change candidate (dropForm (shape x)) = candidate (dropForm (meaning x))
      rw [candidate_drop, candidate_drop, candidate_meaning x]
    | .op (.tuple _) args => candidate_args args
    | .op (.test op) (.cons _ (.cons _ _)) => by cases op <;> rfl

  theorem candidate_args {Γ : Ctx sig} {arities} :
      ∀ xs : Args sig arities Γ,
        candidate (.list (views (fun op x y => .list [.sym op.text,x,y]) xs)) =
        candidate (.list (views compareValues xs))
    | .nil => rfl
    | .cons x _ => candidate_meaning x
end

theorem no_rewrite (x : Form) (h : candidate x = false) : rewrite x = none := by
  unfold rewrite
  split
  · exact no_rewrite _ h
  · contradiction
  · rfl

theorem no_reading (x : Form) (h : candidate x = false) : reading x = none := by
  unfold reading
  split
  · contradiction
  · contradiction
  · rw [no_rewrite _ h]; rfl

abbrev Space := RuleSyntax.State (Terms sig) Nat

/-- An old observation of the space is enough. An acting description
would have to be established by *all* prior solutions. -/
def Witness (s : Space) : Prop :=
  ∃ σ : Assignment s.frame.arity (frame []).arity, action.Models σ s.knowledge ∧
    ∀ o ∈ s.present, candidate (image (instantiateObservation σ (s.label o))).2 = false

theorem empty {s : Space} (prior : Witness s) : live language s = ∅ := by
  obtain ⟨σ,solves,plain⟩ := prior
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨⟨tree,m,r,_,accepted,rfl⟩,o,present,known⟩
  have eq : action.E (HigherOrder.atom tree (frame [])) (instantiateObservation σ (s.label o)) :=
    known (frame []) σ solves
  have same := eq (generator (frame []).arity)
  erw [instantiateObservation_identity,instantiateObservation_identity,image_rigid] at same
  have old := plain o present
  rw [← same] at old
  change reading (shape tree) = some (m,r) at accepted
  rw [no_reading _ ((candidate_meaning tree).trans old)] at accepted
  contradiction

theorem conservative {s s' : Space} (prior : Witness s) (p : RuleSyntax.Program (Terms sig)) :
    Step p s s' ↔ RuleSyntax.Transition action Nat (declarations sig) p s s' :=
  no_acting_atom _ _ _ (empty prior)

def ordinary : Head → Bool
  | .symbol h => !(reserved h)
  | .quote | .drop => false
  | _ => true

mutual
  /-- All the old tuple and binding constructors, including arbitrary
  contextual applications, with no executable symbol or inverse form. -/
  def older (a : Frame sig) {Γ : Ctx sig} {s : sig.Srt} :
      Term (signature sig a.arity) Γ s → Bool
    | .var _ => true
    | .op (.inl h) args => ordinary h && olderArgs a args
    | .op (.inr _) args => olderArgs a args

  def olderArgs (a : Frame sig) {Γ : Ctx sig} {arities} :
      Args (signature sig a.arity) arities Γ → Bool
    | .nil => true
    | .cons x rest => older a x && olderArgs a rest
end

mutual
  theorem older_point (a : Frame sig) {Γ : Ctx sig} {s : sig.Srt} :
      ∀ tree : Term (signature sig a.arity) Γ s, older a tree = true →
        candidate (meaning (project (instantiate (point a) tree))) = false
    | .var _, _ => rfl
    | .op (.inr (.mk _)) _, _ => rfl
    | .op (.inl (.symbol h)) _, ok => by
      change reserved h = false
      simpa [ordinary] using (Bool.and_eq_true _ _ |>.mp ok).1
    | .op (.inl (.literal _)) _, _ => rfl
    | .op (.inl (.test _)) (.cons _ (.cons _ _)), _ => rfl
    | .op (.inl .quote) _, ok | .op (.inl .drop) _, ok => by contradiction
    | .op (.inl .lambda) (.cons x _), ok =>
      older_point a x (Bool.and_eq_true _ _ |>.mp ok).1
    | .op (.inl (.tuple _)) args, ok =>
      older_args_point a args ok

  theorem older_args_point (a : Frame sig) {Γ : Ctx sig} {arities} :
      ∀ args : Args (signature sig a.arity) arities Γ, olderArgs a args = true →
        candidate (.list (views compareValues (projectArgs (instantiateArgs (point a) args)))) = false
    | .nil, _ => rfl
    | .cons x _, ok => older_point a x (Bool.and_eq_true _ _ |>.mp ok).1
end

/-- A purely syntactic criterion suffices at the start. In particular
there is no premise that the step already has a fixed-rule origin. -/
theorem old_step {s s' : Space} (p : RuleSyntax.Program (Terms sig))
    (start : s.knowledge = []) (plain : ∀ o ∈ s.present, older s.frame (s.label o).2.2 = true) :
    Step p s s' ↔ RuleSyntax.Transition action Nat (declarations sig) p s s' := by
  apply conservative _ p
  refine ⟨point s.frame,?_,fun o mem => older_point _ _ (plain o mem)⟩
  rw [start]
  exact Interface.Frames.models_nil _

end Legacy

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
