module

public import Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers

/-!
# Determination of open operands

A completed helper call can leave a parameter unconstrained. Whether
a value is fully determined depends on the resulting substitution.
For the structural term language a groundness check is exact, with
two concrete instances witnessing the negative direction. A particular
consumer can need less, for example just the outer constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst isGroundAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open UnifyingConstraintPresentation (environment read_environment read_expression
  environment_models_presentation absorbs_of_solves successful_models_iff)

def assign (tag : String) : Env := fun _ => .const (.inl tag)

theorem read_ground (σ : Env) : ∀ a : Atom, isGroundAtom a = true → Destination.read σ a = a
  | .symbol _, _ | .grounded _, _ => by
    simp [Destination.read,Destination.encode,Destination.decode]
  | .var _, h => by cases h
  | .expression xs, h => by
    rw [read_expression,list xs h]
where
  list : ∀ xs : List Atom, isGroundAtom.isGroundList xs = true →
      xs.map (Destination.read σ) = xs
    | [],_ => rfl
    | x::xs,h => by
      rw [isGroundAtom.isGroundList,Bool.and_eq_true] at h
      rw [List.map_cons,read_ground σ x h.1,list xs h.2]

theorem two_tags {s t : String} (diff : s ≠ t) :
    ∀ a : Atom, Destination.read (assign s) a = Destination.read (assign t) a →
      isGroundAtom a = true
  | .symbol _, _ | .grounded _, _ => rfl
  | .var x,h => by
    simp [Destination.read,Destination.encode,Destination.decode,assign] at h
    exact (diff h).elim
  | .expression xs, h => by
    rw [read_expression,read_expression,Atom.expression.injEq] at h
    exact list xs h
where
  list : ∀ xs : List Atom,
      xs.map (Destination.read (assign s)) = xs.map (Destination.read (assign t)) →
      isGroundAtom.isGroundList xs = true
    | [],_ => rfl
    | x::xs,h => by
      rw [List.map_cons,List.map_cons,List.cons.injEq] at h
      rw [isGroundAtom.isGroundList,Bool.and_eq_true]
      exact ⟨two_tags diff x h.1,list xs h.2⟩

/-- All models compatible with the branch agree about this operand. -/
def Determined (b : Subst) (a : Atom) : Prop :=
  ∀ σ τ, Satisfies σ b → Satisfies τ b → Destination.read σ a = Destination.read τ a

theorem determined_iff {b : Subst} (valid : Unifying.Idempotent b) (a : Atom) :
    Determined b a ↔ isGroundAtom (Unifying.resolve b a) = true := by
  constructor
  · intro same
    have base : Satisfies (environment b) b := environment_models_presentation b valid
    have eq := same _ _ (base.after (assign "left")) (base.after (assign "right"))
    rw [read_after,read_after,read_environment] at eq
    exact two_tags (by decide : "left" ≠ "right") _ eq
  · intro fixed σ τ l r
    rw [← absorbs_of_solves σ b l a,← absorbs_of_solves τ b r a,
      read_ground σ _ fixed,read_ground τ _ fixed]

theorem determined_after {b b' : Subst} {a l r : Atom}
    (valid : Unifying.Idempotent b) (refined : Unifying.unify b l r = .ok b')
    (fixed : Determined b a) : Determined b' a := by
  intro σ τ s t
  exact fixed σ τ ((successful_models_iff _ b b' l r valid refined σ).mp s).1
    ((successful_models_iff _ b b' l r valid refined τ).mp t).1

/-- The order of quantifiers is essential. Every completed alternative
has its own substitution. It can determine a different value. -/
theorem per_answer {Q : Type} {F : Q → Reading Q} {D : Definition (Q × Subst) Subst}
    (ok : Checked D F) {q : Q} {o : Order} {b : Subst} (valid : Unifying.Idempotent b)
    {answers : Multiset Subst} (done : (compile D).Returns o (q,b) answers) (a : Atom) :
    (∀ z ∈ answers, Determined z a) ↔
      ∀ z ∈ answers, isGroundAtom (Unifying.resolve z a) = true :=
  forall_congr' fun _ => forall_congr' fun mem => determined_iff (answer_valid ok valid done mem) a

/-- A formal unified with an open actual is still open, even though
unification succeeded and the formal itself has a binding. -/
theorem alias_is_open :
    ∃ b, Unifying.unify [] (.var "formal") (.var "actual") = .ok b ∧
      b.lookup "formal" = some (.var "actual") ∧ ¬ Determined b (.var "formal") := by
  have step : Unifying.unify [] (.var "formal") (.var "actual") =
      .ok [("formal",.var "actual")] := rfl
  have valid : Unifying.Idempotent [] := by intro n a h;cases h
  refine ⟨_,step,rfl,?_⟩
  rw [determined_iff (Unifying.unifyTerms_sound _ _ _ _ _ valid step).1]
  decide +kernel

theorem closed_by_next_equation :
    ∃ b c, Unifying.unify [] (.var "formal") (.var "actual") = .ok b ∧
      Unifying.unify b (.var "actual") (.symbol "target") = .ok c ∧
      Determined c (.var "formal") := by
  have one : Unifying.unify [] (.var "formal") (.var "actual") =
      .ok [("formal",.var "actual")] := rfl
  have two : Unifying.unify [("formal",.var "actual")] (.var "actual") (.symbol "target") =
      .ok [("actual",.symbol "target"),("formal",.symbol "target")] := rfl
  have valid : Unifying.Idempotent [] := by intro n a h;cases h
  have first := (Unifying.unifyTerms_sound _ _ _ _ _ valid one).1
  refine ⟨_,_,one,two,?_⟩
  rw [determined_iff (Unifying.unifyTerms_sound _ _ _ _ _ first two).1]
  rfl

end Mettapedia.GSLT.Compilation.AnswerSearch.OpenAnswers
