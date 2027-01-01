module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.GuardReadings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual

/-!
# Common targets for higher-order terms

A new block of declarations can be added without identifying two
different observations. There need not be a map back assigning a term
of the appropriate sort to each new variable. Reflection follows from
injectivity on the actual syntax, including the argument trees of
metavariables under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

theorem oneFrame {T U : Type*} (A : SubstitutionAction T U) :
    Common (OneFrame.frames A) := by
  intro b c
  exact ⟨b,A.identity,fun s t same => by
    change A.E (A.apply A.identity s) (A.apply A.identity t) at same
    change A.E s t
    simpa only [A.apply_identity] using same, ⟨A.identity⟩⟩

namespace Declaration

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Contextual (extend weakenNames canonicalOpening)

variable {S : Signature} (F N : Frames.Frame S)

def includeOp : {a : S.Srt} → (signature S F.arity).Op a → (signature S (extend S F N).arity).Op a
  | _, .inl op => .inl op
  | _, .inr (.mk i) => .inr (Operator.mk (declaration := (extend S F N).arity) (Sum.inl i))

theorem op_inj {a : S.Srt} :
    Function.Injective (includeOp F N (a := a)) := by
  rintro (left|m) (right|n) eq
  · exact congrArg Sum.inl (Sum.inl.inj eq)
  · cases n; cases eq
  · cases m; cases eq
  · have key (op : Operator F.arity a) :
        (includeOp F N (.inr op)).map (fun _ => (none : Option Unit)) (fun i => some i.key)
          = .inr (some (.inl op.key)) := by cases op; rfl
    have same := congrArg (Sum.map (fun _ : S.Op a => (none : Option Unit))
      (fun i : Operator (extend S F N).arity a => some i.key)) eq
    rw [key,key] at same
    exact congrArg Sum.inr (Operator.key_injective
      (Sum.inl.inj (Option.some.inj (Sum.inr.inj same))))

theorem node {Γ : Ctx S} {a : S.Srt} (op : (signature S F.arity).Op a)
    (xs : Args (signature S F.arity) ((signature S F.arity).arity op) Γ) :
    ∃ ys, instantiate (weakenNames S F N) (.op op xs) = .op (includeOp F N op) ys ∧
      HEq ys (instantiateArgs (weakenNames S F N) xs) := by
  rcases op with orig | op
  · exact ⟨instantiateArgs (weakenNames S F N) xs,rfl,HEq.rfl⟩
  cases op with | mk i =>
  refine ⟨instantiateArgs (weakenNames S F N) xs,?_,HEq.rfl⟩
  exact congrArg (Term.op (S := signature S (extend S F N).arity)
    (.inr (Operator.mk (declaration := (extend S F N).arity) (Sum.inl i))))
    (bindArgs_selfArgs (T := signature S (extend S F N).arity) (F.arity i).1 (instantiateArgs (weakenNames S F N) xs))

mutual

theorem term_inj : ∀ {Γ : Ctx S} {a : S.Srt}
    (t u : Term (signature S F.arity) Γ a),
    instantiate (weakenNames S F N) t = instantiate (weakenNames S F N) u → t = u
  | _, _, .var _, .var _, eq =>
      congrArg (Term.var (S := signature S F.arity)) (Term.var.inj (S := signature S (extend S F N).arity) eq)
  | _, _, .var _, .op op xs, eq => by
      obtain ⟨ys,e,_⟩ := node F N op xs
      rw [e] at eq
      cases eq
  | _, _, .op op xs, .var _, eq => by
      obtain ⟨ys,e,_⟩ := node F N op xs
      rw [e] at eq
      cases eq
  | _, _, .op op xs, .op arg ys, eq => by
      obtain ⟨us,e,ux⟩ := node F N op xs
      obtain ⟨vs,g,vy⟩ := node F N arg ys
      rw [e,g] at eq
      have operators := op_inj F N (Term.op.inj eq).1
      subst arg
      have hs := ux.symm.trans ((Term.op.inj eq).2.trans vy)
      exact congrArg (Term.op op) (args_inj xs ys (eq_of_heq hs))

theorem args_inj : ∀ {Γ : Ctx S} {arities : List (List S.Srt × S.Srt)}
    (xs ys : Args (signature S F.arity) arities Γ),
    instantiateArgs (weakenNames S F N) xs = instantiateArgs (weakenNames S F N) ys → xs = ys
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons x xs, .cons y ys, eq => by
      simp only [instantiateArgs,Args.cons.injEq] at eq
      exact congrArg₂ Args.cons (term_inj x y eq.1) (args_inj xs ys eq.2)

end

theorem observation_inj :
    Function.Injective (instantiateObservation (weakenNames S F N)) := by
  rintro ⟨Γ,a,t⟩ ⟨Δ,b,u⟩ same
  obtain rfl := (Sigma.mk.inj same).1
  have rest := eq_of_heq (Sigma.mk.inj same).2
  obtain rfl := (Sigma.mk.inj rest).1
  exact congrArg observe (term_inj F N t u (eq_of_heq (Sigma.mk.inj rest).2))

theorem common (S : Signature) : Common (Frames.contextual S) :=
  fun a b => ⟨extend S a b,weakenNames S a b,fun _ _ same => observation_inj a b same,
    ⟨canonicalOpening S a b⟩⟩

end Declaration

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
