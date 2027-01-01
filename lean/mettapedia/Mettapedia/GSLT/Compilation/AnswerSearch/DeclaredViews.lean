module

public import Mettapedia.GSLT.Compilation.AnswerSearch.RecursiveObservations

/-!
# Installing only the observation sites a module uses

The abstract observation language allows every function on answers.
Actual programs ask only for a specified family of views. A site may
carry parameters, such as a lexical context and the value of a formal.
The closed program below requires no equation for any other function.
Several sites may even denote the same view.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w
variable {Q : Type u} {V : Type v} {I : Type w}

theorem Equations.subgraph {P : Equations I V} {R : Equations Q V}
    (f : I → Q) (closed : ∀ i, R (f i) = (P i).subst (fun j => .call (f j)))
    (o : Order) (q : I) : P.runs o q = R.runs o (f q) := by
  have within : P.runs o ≤ R.runs o ∘ f := by
    refine P.least o (fun _ => .stop _) ?_
    intro i
    change (P i).eval o (R.runs o ∘ f) ≤ R.runs o (f i)
    rw [← Code.rename_eval,R.unfold_at o (f i),closed]
  let pred : Replies Q V := fun x r => ∀ i, f i = x → P.runs o i r
  have outside : R.runs o ≤ pred := by
    refine R.least o (fun _ i _ => .stop i) ?_
    intro x r step i eq
    subst x
    change (R (f i)).eval o pred r at step
    rw [closed,Code.rename_eval] at step
    rw [P.unfold_at]
    exact Code.eval_mono o (P i) (fun j _ h => h j rfl) _ step
  exact le_antisymm (within q) (fun _ h => outside _ _ h q rfl)

def Clause.rename (f : I → Q) : Clause I V → Clause Q V
  | .fail => .fail
  | .give x => .give x
  | .alt a b => .alt (rename f a) (rename f b)
  | .use q k => .use (f q) fun x => rename f (k x)
  | .absent q k => .absent (f q) (rename f k)
  | .one q k => .one (f q) fun x => rename f (k x)
  | .collect q k => .collect (f q) fun b => rename f (k b)

theorem Clause.translate_rename (f : I → Q) (e : Clause I V) :
    translate (e.rename f) = (translate e).subst (fun i => .call (f i)) := by
  induction e with
  | fail | give => rfl
  | alt _ _ a b => simp only [rename,translate,Code.subst,a,b]
  | use _ _ h | one _ _ h | collect _ _ h => simp only [rename,translate,Code.subst,h]
  | absent _ _ h =>
    simp only [rename,translate,Code.subst,h]
    congr 1
    funext b
    split <;> rfl

namespace RecursiveObservations

structure Sites (Q : Type u) (V : Type v) (I : Type w) where
  view : I → Projection Q V
  rule : Q → Clause (Q ⊕ I) V

namespace Sites

variable (S : Sites Q V I)

def declared : Definition (Q ⊕ I) V
  | .inl q => S.rule q
  | .inr i => .use (.inl (S.view i).question) fun v =>
      match (S.view i).select v with
      | none => .fail
      | some a => .give a

def forget : Q ⊕ I → Query Q V := Sum.map id S.view

def full : Rules Q V := fun q => (S.rule q).rename S.forget

theorem closed (i : Q ⊕ I) :
    compile (close S.full) (S.forget i) =
      (compile S.declared i).subst (fun j => .call (S.forget j)) := by
  cases i with
  | inl q => exact Clause.translate_rename S.forget (S.rule q)
  | inr i =>
    simp only [compile,forget,Sum.map_inr,close,declared,translate,Code.subst]
    congr 1
    funext v
    cases (S.view i).select v <;> rfl

theorem reports (o : Order) (i : Q ⊕ I) :
    (compile S.declared).runs o i = replies S.full o (S.forget i) := by
  rw [Equations.subgraph S.forget S.closed,compile_reports]

theorem answers (o : Order) (i : Q ⊕ I) (b : Multiset V) :
    S.declared.Ends o i b ↔ (close S.full).Ends o (S.forget i) b := by
  rw [← compile_iff,Equations.Returns,reports]
  rfl

end Sites
end RecursiveObservations
end Mettapedia.GSLT.Compilation.AnswerSearch
