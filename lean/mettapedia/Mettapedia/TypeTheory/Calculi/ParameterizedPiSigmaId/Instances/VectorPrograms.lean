module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorRealization

/-!
# Compositional normalization in the vector region

Programs are judgments on the existing scoped syntax with a separate
value interpretation. The branch of a dependent fold is a single open
term, checked schematically at every predecessor. The index position is
static in this fragment; the element, tail and induction hypothesis are
ordinary arguments and may themselves be higher-order computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

abbrev Vars (n : ℕ) := Fin n → Ty

variable {n m : ℕ}

abbrev Env (Γ : Vars n) := (i : Fin n) → Val (Γ i)

def push (A : Ty) (Γ : Vars n) : Vars (n+1) := Fin.cases A Γ

def extend {A : Ty} {Γ : Vars n} (x : Val A) (env : Env Γ) : Env (push A Γ) :=
  Fin.cases (motive := fun i => Val (push A Γ i)) x env

inductive Program : {n : ℕ} → (Γ : Vars n) → (A : Ty) → Term n → (Env Γ → Val A) → Prop where
  | var {n : ℕ} {Γ : Vars n} (i : Fin n) :
      Program Γ (Γ i) (.var i) (fun env => env i)
  | wk {n : ℕ} {Γ : Vars n} (B : Ty) {A : Ty} {t : Term n} {v : Env Γ → Val A} :
      Program Γ A t v →
      Program (push B Γ) A (rename Presentation.wk t) (fun env => v (fun i => env i.succ))
  | literal {n : ℕ} {Γ : Vars n} (k : ℕ) :
      Program Γ .num (lit k) (fun _ => k)
  | successor {n : ℕ} {Γ : Vars n} {t : Term n} {v : Env Γ → ℕ} :
      Program Γ .num t v →
      Program Γ .num (.app (.const FamilyVectors.succ) t) (fun env => v env + 1)
  | lam {n : ℕ} {Γ : Vars n} {A B : Ty} {t : Term (n+1)} {v : Env (push A Γ) → Val B} :
      Program (push A Γ) B t v →
      Program Γ (.arr A B) (.lam t) (fun env x => v (extend x env))
  | app {n : ℕ} {Γ : Vars n} {A B : Ty} {f x : Term n}
      {g : Env Γ → Val (.arr A B)} {v : Env Γ → Val A} :
      Program Γ (.arr A B) f g → Program Γ A x v →
      Program Γ B (.app f x) (fun env => g env (v env))
  | pair {n : ℕ} {Γ : Vars n} {A B : Ty} {x y : Term n}
      {a : Env Γ → Val A} {b : Env Γ → Val B} :
      Program Γ A x a → Program Γ B y b →
      Program Γ (.prod A B) (.pair x y) (fun env => (a env,b env))
  | fst {n : ℕ} {Γ : Vars n} {A B : Ty} {t : Term n} {v : Env Γ → Val (.prod A B)} :
      Program Γ (.prod A B) t v → Program Γ A (.fst t) (fun env => (v env).1)
  | snd {n : ℕ} {Γ : Vars n} {A B : Ty} {t : Term n} {v : Env Γ → Val (.prod A B)} :
      Program Γ (.prod A B) t v → Program Γ B (.snd t) (fun env => (v env).2)
  | none {n : ℕ} {Γ : Vars n} (A : Ty) :
      Program Γ (.vec A 0) (nilC A) (fun _ => ⟨[],rfl⟩)
  | cons {n : ℕ} {Γ : Vars n} {A : Ty} {k : ℕ} {x xs : Term n}
      {a : Env Γ → Val A} {v : Env Γ → Val (.vec A k)} :
      Program Γ A x a → Program Γ (.vec A k) xs v →
      Program Γ (.vec A (k+1)) (consC A k x xs) (fun env => prepend (a env) (v env))
  | fold {n : ℕ} {Γ : Vars n} {A : Ty} {k : ℕ} (F : Family) {z xs : Term n}
      {body : Term (n+1)} {base : Env Γ → Val (F.fibre 0)}
      {step : ∀ i, Env Γ → Val (branchTy A F i)}
      {v : Env Γ → Val (.vec A k)} :
      Program Γ (F.fibre 0) z base →
      (∀ i, Program Γ (branchTy A F i) (inst0 (lit i) body) (step i)) →
      Program Γ (.vec A k) xs v →
      Program Γ (F.fibre k) (foldC A F z body k xs)
        (fun env => foldV A F (base env) (fun i => step i env) (v env))

def Matches {Γ : Vars n} (σ : Sub Tower.Head n 0) (env : Env Γ) : Prop :=
  ∀ i, Realizes (Γ i) (σ i) (env i)

theorem Matches.cons {Γ : Vars n} {A : Ty} {x : Term 0} {v : Val A}
    {σ : Sub Tower.Head n 0} {env : Env Γ} (matchEnv : Matches σ env)
    (real : Realizes A x v) : Matches (consSub x σ) (extend v env) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact real
  · exact matchEnv j

theorem Program.realize {Γ : Vars n} {A : Ty} {t : Term n} {v : Env Γ → Val A}
    (program : Program Γ A t v) {σ : Sub Tower.Head n 0} {env : Env Γ}
    (aligned : Matches σ env) : Realizes A (subst σ t) (v env) := by
  induction program with
  | var i => exact aligned i
  | wk _ _ ih =>
    rw [subst_rename]
    exact ih (env := fun i => env i.succ) (fun j => aligned j.succ)
  | literal k => rw [subst_lit]; exact Relation.ReflTransGen.refl
  | successor _ ih => exact app_right (ih aligned) (.const FamilyVectors.succ)
  | lam _ ih =>
    refine ⟨⟨_,Relation.ReflTransGen.refl⟩,?_⟩
    intro x a arg
    have body := ih (aligned.cons arg)
    rw [subst_consSub] at body
    exact Realizes.expand _ (.single (.betaPi _ x)) body
  | app _ _ f x => exact (f aligned).apply (x aligned)
  | pair _ _ x y => exact ⟨_,_,.refl,x aligned,y aligned⟩
  | fst _ ih => exact (ih aligned).first
  | snd _ ih => exact (ih aligned).second
  | none A =>
    simp only [nilC,subst,subst_liftClosed]
    exact ⟨[],.refl,List.Forall₂.nil⟩
  | cons _ _ x xs =>
    rw [subst_consC]
    exact (x aligned).cons (xs aligned)
  | @fold n Γ A k F z xs body base step v _ _ _ init methods major =>
    have branch : ∀ i, Realizes (branchTy A F i)
        (inst0 (lit i) (subst (liftSub σ) body)) (step i env) := by
      intro i
      simpa only [subst_inst0,subst_lit] using methods i aligned
    have yes := Realizes.fold F (base env) (fun i => step i env) (init aligned)
      branch (major aligned)
    simpa only [foldC,VectorComputations.call,subst_appSpine,List.map_cons,List.map_nil,
      subst,subst_lit,subst_liftClosed] using yes

def vacant : Vars 0 := Fin.elim0
def empty : Env vacant := fun i => Fin.elim0 i

theorem Program.closed {A : Ty} {t : Term 0} {v : Env vacant → Val A}
    (program : Program vacant A t v) : Realizes A t (v empty) := by
  have matched : Matches (ids : Sub Tower.Head 0 0) empty := fun i => Fin.elim0 i
  simpa only [subst_ids] using program.realize matched

theorem spine_map {xs : List (Term 0)} {ys : List ℕ}
    (inputs : List.Forall₂ (Realizes .num) xs ys) :
    Run (spine .num xs) (spine .num (ys.map lit)) := by
  induction inputs with
  | nil => exact .refl
  | @cons x y xs ys h hs ih =>
    rw [List.map_cons,spine,spine,List.length_map,hs.length_eq]
    exact (app_left (app_right h _) _).trans (app_right ih _)

theorem Program.vector_normal {k : ℕ} {t : Term 0} {v : Env vacant → Val (.vec .num k)}
    (program : Program vacant (.vec .num k) t v) :
    ∃ ys : List ℕ, ys.length = k ∧ ys = (v empty).val ∧
      Run t (spine .num (ys.map lit)) := by
  obtain ⟨xs,reduce,rel⟩ := program.closed
  exact ⟨_,(v empty).property,rfl,reduce.trans (spine_map rel)⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
