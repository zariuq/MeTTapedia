module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Functionality
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.WrittenDomains

/-!
# Closed code over a dependent signature

A literal keeps its entire source, including written domains. It has no
slots in the enclosing context. A code application, in contrast, may
mention local code variables. Its codomain is opened with the **running**
argument. Forgetting the stages gives one reading of this syntax, not the
equality test of the source language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ClosedCode

variable {H : Type} {n m : Nat}

inductive Term (H : Type) : Nat → Type where
  | var {n : Nat} : Fin n → Term H n
  | head {n : Nat} : H → Term H n
  | const {n : Nat} : DeclName → Term H n
  | pi {n : Nat} : Term H n → Term H (n+1) → Term H n
  | sigma {n : Nat} : Term H n → Term H (n+1) → Term H n
  | id {n : Nat} : Term H n → Term H n → Term H n → Term H n
  | lam {n : Nat} : Term H (n+1) → Term H n
  | written {n : Nat} : Term H n → Term H (n+1) → Term H n
  | app {n : Nat} : Term H n → Term H n → Term H n
  | pair {n : Nat} : Term H n → Term H n → Term H n
  | fst {n : Nat} : Term H n → Term H n
  | snd {n : Nat} : Term H n → Term H n
  | refl {n : Nat} : Term H n → Term H n
  | code {n : Nat} : Term H n → Term H n
  | literal {n : Nat} : Term H 0 → Term H n
  | run {n : Nat} : Term H n → Term H n
  | splice {n : Nat} : Term H n → Term H n → Term H n
  deriving DecidableEq

namespace Term

def forget : {n : Nat} → Term H n → Tm H n
  | _, .var i => .var i
  | _, .head h => .head h
  | _, .const k => .const k
  | _, .pi a b => .pi a.forget b.forget
  | _, .sigma a b => .sigma a.forget b.forget
  | _, .id a x y => .id a.forget x.forget y.forget
  | _, .lam t | _, .written _ t => .lam t.forget
  | _, .app f x | _, .splice f x => .app f.forget x.forget
  | _, .pair x y => .pair x.forget y.forget
  | _, .fst t => .fst t.forget
  | _, .snd t => .snd t.forget
  | _, .refl t => .refl t.forget
  | _, .code t | _, .run t => t.forget
  | _, .literal t => liftClosed t.forget

def embed : {n : Nat} → Tm H n → Term H n
  | _, .var i => .var i
  | _, .head h => .head h
  | _, .const k => .const k
  | _, .pi a b => .pi (embed a) (embed b)
  | _, .sigma a b => .sigma (embed a) (embed b)
  | _, .id a x y => .id (embed a) (embed x) (embed y)
  | _, .lam t => .lam (embed t)
  | _, .app f x => .app (embed f) (embed x)
  | _, .pair x y => .pair (embed x) (embed y)
  | _, .fst t => .fst (embed t)
  | _, .snd t => .snd (embed t)
  | _, .refl t => .refl (embed t)

@[simp] theorem forget_embed (t : Tm H n) : (embed t).forget = t := by
  induction t <;> simp_all [embed,forget]

def reindex : {n m : Nat} → Ren n m → Term H n → Term H m
  | _, _, ρ, .var i => .var (ρ i)
  | _, _, _, .head h => .head h
  | _, _, _, .const c => .const c
  | _, _, ρ, .pi A B => .pi (reindex ρ A) (reindex (liftRen ρ) B)
  | _, _, ρ, .sigma A B => .sigma (reindex ρ A) (reindex (liftRen ρ) B)
  | _, _, ρ, .id A a b => .id (reindex ρ A) (reindex ρ a) (reindex ρ b)
  | _, _, ρ, .lam t => .lam (reindex (liftRen ρ) t)
  | _, _, ρ, .written A t => .written (reindex ρ A) (reindex (liftRen ρ) t)
  | _, _, ρ, .app f x => .app (reindex ρ f) (reindex ρ x)
  | _, _, ρ, .pair x y => .pair (reindex ρ x) (reindex ρ y)
  | _, _, ρ, .fst x => .fst (reindex ρ x)
  | _, _, ρ, .snd x => .snd (reindex ρ x)
  | _, _, ρ, .refl x => .refl (reindex ρ x)
  | _, _, ρ, .code t => .code (reindex ρ t)
  | _, _, _, .literal t => .literal t
  | _, _, ρ, .run q => .run (reindex ρ q)
  | _, _, ρ, .splice f x => .splice (reindex ρ f) (reindex ρ x)

@[simp] theorem forget_reindex (ρ : Ren n m) (t : Term H n) :
    (t.reindex ρ).forget = rename ρ t.forget := by
  induction t generalizing m <;> simp_all [reindex,forget,rename]

abbrev Env (H : Type) (n m : Nat) := Fin n → Term H m

def under (σ : Env H n m) : Env H (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => (σ i).reindex wk)

def plug : {n m : Nat} → Env H n m → Term H n → Term H m
  | _, _, σ, .var i => σ i
  | _, _, _, .head h => .head h
  | _, _, _, .const c => .const c
  | _, _, σ, .pi A B => .pi (plug σ A) (plug (under σ) B)
  | _, _, σ, .sigma A B => .sigma (plug σ A) (plug (under σ) B)
  | _, _, σ, .id A a b => .id (plug σ A) (plug σ a) (plug σ b)
  | _, _, σ, .lam t => .lam (plug (under σ) t)
  | _, _, σ, .written A t => .written (plug σ A) (plug (under σ) t)
  | _, _, σ, .app f x => .app (plug σ f) (plug σ x)
  | _, _, σ, .pair x y => .pair (plug σ x) (plug σ y)
  | _, _, σ, .fst x => .fst (plug σ x)
  | _, _, σ, .snd x => .snd (plug σ x)
  | _, _, σ, .refl x => .refl (plug σ x)
  | _, _, σ, .code t => .code (plug σ t)
  | _, _, _, .literal t => .literal t
  | _, _, σ, .run q => .run (plug σ q)
  | _, _, σ, .splice f x => .splice (plug σ f) (plug σ x)

def eraseEnv (σ : Env H n m) : Sub H n m := fun i => (σ i).forget

@[simp] theorem eraseEnv_under (σ : Env H n m) :
    eraseEnv (under σ) = liftSub (eraseEnv σ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact forget_reindex wk (σ i)

@[simp] theorem forget_plug (σ : Env H n m) (t : Term H n) :
    (t.plug σ).forget = subst (eraseEnv σ) t.forget := by
  induction t generalizing m <;> simp_all [plug,forget,subst]
  rfl

def openWith (t : Term H (n+1)) (x : Term H n) := t.plug (Fin.cases x Term.var)

@[simp] theorem forget_openWith (t : Term H (n+1)) (x : Term H n) :
    (t.openWith x).forget = inst0 x.forget t.forget := by
  have e : eraseEnv (Fin.cases x Term.var : Env H (n+1) n) = subst0 x.forget := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [openWith, forget_plug,e, inst0]

def annotated : {n : Nat} → ATm H n → Term H n
  | _, .var i => .var i
  | _, .head h => .head h
  | _, .const k => .const k
  | _, .pi a b => .pi (annotated a) (annotated b)
  | _, .sigma a b => .sigma (annotated a) (annotated b)
  | _, .id a x y => .id (annotated a) (annotated x) (annotated y)
  | _, .lamTyped a b => .written (annotated a) (annotated b)
  | _, .lamBare t => .lam (annotated t)
  | _, .app f x => .app (annotated f) (annotated x)
  | _, .pair x y => .pair (annotated x) (annotated y)
  | _, .fst t => .fst (annotated t)
  | _, .snd t => .snd (annotated t)
  | _, .refl t => .refl (annotated t)

@[simp] theorem forget_annotated (t : ATm H n) : (annotated t).forget = t.erase := by
  induction t <;> simp_all [annotated,forget,ATm.erase]

theorem reindex_embed (ρ : Ren n m) (t : Tm H n) :
    (embed t).reindex ρ = embed (rename ρ t) := by
  induction t generalizing m <;> simp_all [embed,reindex,rename]

theorem embed_under (σ : Sub H n m) :
    under (fun i => embed (σ i)) = fun i => embed (liftSub σ i) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact reindex_embed wk (σ i)

theorem plug_embed (σ : Sub H n m) (t : Tm H n) :
    (embed t).plug (fun i => embed (σ i)) = embed (subst σ t) := by
  induction t generalizing m <;> simp_all [embed,plug,subst,embed_under]

theorem open_embed (x : Tm H n) (B : Tm H (n+1)) :
    (embed B).openWith (embed x) = embed (inst0 x B) := by
  have e : (Fin.cases (embed x) Term.var : Env H (n+1) n) =
      fun i => embed (subst0 x i) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [openWith,e,plug_embed,inst0]

@[simp] theorem reindex_closed (t : Term H 0) : t.reindex (Fin.elim0 : Ren 0 0) = t := by
  have e : (Fin.elim0 : Ren 0 0) = idRen := by funext i; exact i.elim0
  have ident {k : Nat} (s : Term H k) : s.reindex idRen = s := by
    induction s <;> simp_all only [reindex,liftRen_id]
    rfl
  rw [e,ident]

end Term

inductive Context (H : Type) : Nat → Type where
  | nil : Context H 0
  | snoc {n : Nat} : Context H n → Term H n → Context H (n+1)

def Context.forget : {n : Nat} → Context H n → Ctx H n
  | _, .nil => .nil
  | _, .snoc Γ a => .snoc Γ.forget a.forget

def Context.embed : {n : Nat} → Ctx H n → Context H n
  | _, .nil => .nil
  | _, .snoc Γ a => .snoc (embed Γ) (Term.embed a)

@[simp] theorem Context.forget_embed (Γ : Ctx H n) : (embed Γ).forget = Γ := by
  induction Γ <;> simp_all [embed,forget]

def Context.lookup : {n : Nat} → Context H n → Fin n → Term H n
  | _, .nil, i => nomatch i
  | _, .snoc Γ a, i => Fin.cases (a.reindex wk) (fun j => (Γ.lookup j).reindex wk) i

@[simp] theorem Context.lookup_forget (Γ : Context H n) (i : Fin n) :
    (Γ.lookup i).forget = Γ.forget.lookup i := by
  induction Γ with
  | nil => exact i.elim0
  | snoc Γ a ih => cases i using Fin.cases <;> simp [lookup,forget,ih]

inductive Judgment (H : Type) : Type where
  | has {n : Nat} (Γ : Context H n) (t A : Term H n)
  | eqAt {n : Nat} (Γ : Context H n) (x y A : Term H n)
  | below {n : Nat} (Γ : Context H n) (A B : Term H n)

open TypedEquality

def Judgment.forget : Judgment H → Statement H
  | .has Γ t a => .typing Γ.forget t.forget a.forget
  | .eqAt Γ t u a => .equality Γ.forget t.forget u.forget a.forget
  | .below Γ a b => .sub Γ.forget a.forget b.forget

def Judgment.embed : Statement H → Judgment H
  | .typing Γ t a => .has (Context.embed Γ) (Term.embed t) (Term.embed a)
  | .equality Γ t u a => .eqAt (Context.embed Γ) (Term.embed t) (Term.embed u) (Term.embed a)
  | .sub Γ a b => .below (Context.embed Γ) (Term.embed a) (Term.embed b)

@[simp] theorem Judgment.forget_embed (j : Statement H) : (embed j).forget = j := by
  cases j <;> simp [embed,forget]

/-- The extension is generated over *derivations*, not erased
conclusions. A derivation with parameters can be used after supplying
a typed substitution. In particular a signature's existing eliminators
do not each need a duplicate rule for quoted inputs. -/
inductive Proof (R : Rules H) : Judgment H → Prop where
  | base {j : Statement H} : Derivable R j → Proof R (Judgment.embed j)
  | checked {n : Nat} {Γ : Ctx H n} {t : ATm H n} {A : Tm H n} :
      ATyped R Γ t A → Proof R (.has (Context.embed Γ) (Term.annotated t) (Term.embed A))
  | slot {n : Nat} {Γ : Context H n} (i : Fin n) : Proof R (.has Γ (.var i) (Γ.lookup i))
  | plug {n m : Nat} {Γ : Context H n} {Δ : Context H m} {t A : Term H n} {σ : Term.Env H n m} :
      Proof R (.has Γ t A) →
      (∀ i, Proof R (.has Δ (σ i) ((Γ.lookup i).plug σ))) →
      Proof R (.has Δ (t.plug σ) (A.plug σ))
  | plugEq {n m : Nat} {Γ : Context H n} {Δ : Context H m} {a b A : Term H n} {σ : Term.Env H n m} :
      Proof R (.eqAt Γ a b A) →
      (∀ i, Proof R (.has Δ (σ i) ((Γ.lookup i).plug σ))) →
      Proof R (.eqAt Δ (a.plug σ) (b.plug σ) (A.plug σ))
  | pi {n : Nat} {Γ : Context H n} {A : Term H n} {B : Term H (n+1)} {u v w : H} :
      Proof R (.has Γ A (.head u)) → R.isUniverse u →
      Proof R (.has (.snoc Γ A) B (.head v)) → R.isUniverse v →
      R.join u v w → Proof R (.has Γ (.pi A B) (.head w))
  | sigma {n : Nat} {Γ : Context H n} {A : Term H n} {B : Term H (n+1)} {u v w : H} :
      Proof R (.has Γ A (.head u)) → R.isUniverse u →
      Proof R (.has (.snoc Γ A) B (.head v)) → R.isUniverse v →
      R.join u v w → Proof R (.has Γ (.sigma A B) (.head w))
  | id {n : Nat} {Γ : Context H n} {A x y : Term H n} {u : H} :
      Proof R (.has Γ A (.head u)) → R.isUniverse u →
      Proof R (.has Γ x A) → Proof R (.has Γ y A) → Proof R (.has Γ (.id A x y) (.head u))
  | refl {n : Nat} {Γ : Context H n} {x A : Term H n} :
      Proof R (.has Γ x A) → Proof R (.has Γ (.refl x) (.id A x x))
  | lam {n : Nat} {Γ : Context H n} {A : Term H n} {B t : Term H (n+1)} {u : H} :
      Proof R (.has Γ (.pi A B) (.head u)) → R.isUniverse u →
      Proof R (.has (.snoc Γ A) t B) → Proof R (.has Γ (.lam t) (.pi A B))
  | written {n : Nat} {Γ : Context H n} {A : Term H n} {B t : Term H (n+1)} {u : H} :
      Proof R (.has Γ (.pi A B) (.head u)) → R.isUniverse u →
      Proof R (.has (.snoc Γ A) t B) → Proof R (.has Γ (.written A t) (.pi A B))
  | app {n : Nat} {Γ : Context H n} {A f x : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ f (.pi A B)) → Proof R (.has Γ x A) →
      Proof R (.has Γ (.app f x) (B.openWith x))
  | pair {n : Nat} {Γ : Context H n} {A x y : Term H n} {B : Term H (n+1)} {u : H} :
      Proof R (.has Γ (.sigma A B) (.head u)) → R.isUniverse u →
      Proof R (.has Γ x A) → Proof R (.has Γ y (B.openWith x)) →
      Proof R (.has Γ (.pair x y) (.sigma A B))
  | fst {n : Nat} {Γ : Context H n} {A p : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ p (.sigma A B)) → Proof R (.has Γ (.fst p) A)
  | snd {n : Nat} {Γ : Context H n} {A p : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ p (.sigma A B)) → Proof R (.has Γ (.snd p) (B.openWith (.fst p)))
  | use {n : Nat} {Γ : Context H n} {t A B : Term H n} :
      Proof R (.has Γ t A) → Proof R (.below Γ A B) → Proof R (.has Γ t B)
  | convert {n : Nat} {Γ : Context H n} {t A B : Term H n} {u : H} :
      Proof R (.has Γ t A) → Proof R (.eqAt Γ A B (.head u)) → R.isUniverse u →
      Proof R (.has Γ t B)
  | reflexive {n : Nat} {Γ : Context H n} {t A : Term H n} :
      Proof R (.has Γ t A) → Proof R (.eqAt Γ t t A)
  | symm {n : Nat} {Γ : Context H n} {a b A : Term H n} :
      Proof R (.eqAt Γ a b A) → Proof R (.eqAt Γ b a A)
  | trans {n : Nat} {Γ : Context H n} {a b c A : Term H n} :
      Proof R (.eqAt Γ a b A) → Proof R (.eqAt Γ b c A) → Proof R (.eqAt Γ a c A)
  | code {n : Nat} {Γ : Context H n} {A : Term H n} {u : H} :
      Proof R (.has Γ A (.head u)) → R.isUniverse u →
      Proof R (.has Γ (.code A) (.head u))
  | literal {n : Nat} {Γ : Context H n} {t A : Term H 0} :
      Proof R (.has .nil t A) →
      Proof R (.has Γ (.literal t) (.code (A.reindex Fin.elim0)))
  | run {n : Nat} {Γ : Context H n} {q A : Term H n} :
      Proof R (.has Γ q (.code A)) → Proof R (.has Γ (.run q) A)
  | splice {n : Nat} {Γ : Context H n} {A f q : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ f (.code (.pi A B))) → Proof R (.has Γ q (.code A)) →
      Proof R (.has Γ (.splice f q) (.code (B.openWith (.run q))))
  | runLiteral {n : Nat} {Γ : Context H n} {t A : Term H 0} :
      Proof R (.has .nil t A) →
      Proof R (.eqAt Γ (.run (.literal t)) (t.reindex Fin.elim0) (A.reindex Fin.elim0))
  | runSplice {n : Nat} {Γ : Context H n} {A f q : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ f (.code (.pi A B))) → Proof R (.has Γ q (.code A)) →
      Proof R (.eqAt Γ (.run (.splice f q)) (.app (.run f) (.run q)) (B.openWith (.run q)))
  | pack {n : Nat} {Γ : Context H n} {A f a : Term H 0} {B : Term H 1} :
      Proof R (.has .nil f (.pi A B)) → Proof R (.has .nil a A) →
      Proof R (.eqAt Γ (.splice (.literal f) (.literal a)) (.literal (.app f a))
        (.code ((B.openWith a).reindex Fin.elim0)))
  | codeCong {n : Nat} {Γ : Context H n} {A B : Term H n} {u : H} :
      Proof R (.eqAt Γ A B (.head u)) → R.isUniverse u →
      Proof R (.eqAt Γ (.code A) (.code B) (.head u))
  | runCong {n : Nat} {Γ : Context H n} {a b A : Term H n} :
      Proof R (.eqAt Γ a b (.code A)) → Proof R (.eqAt Γ (.run a) (.run b) A)
  | spliceCong {n : Nat} {Γ : Context H n} {A f g a b : Term H n} {B : Term H (n+1)} :
      Proof R (.eqAt Γ f g (.code (.pi A B))) → Proof R (.eqAt Γ a b (.code A)) →
      Proof R (.eqAt Γ (.splice f a) (.splice g b) (.code (B.openWith (.run a))))
  | appCong {n : Nat} {Γ : Context H n} {A f g a b : Term H n} {B : Term H (n+1)} :
      Proof R (.eqAt Γ f g (.pi A B)) → Proof R (.eqAt Γ a b A) →
      Proof R (.eqAt Γ (.app f a) (.app g b) (B.openWith a))
  | idCong {n : Nat} {Γ : Context H n} {A B x y a b : Term H n} {u : H} :
      Proof R (.eqAt Γ A B (.head u)) → R.isUniverse u →
      Proof R (.eqAt Γ x y A) → Proof R (.eqAt Γ a b A) →
      Proof R (.eqAt Γ (.id A x a) (.id B y b) (.head u))
  | eraseDomain {n : Nat} {Γ : Context H n} {A : Term H n} {B t : Term H (n+1)} {u : H} :
      Proof R (.has Γ (.pi A B) (.head u)) → R.isUniverse u →
      Proof R (.has (.snoc Γ A) t B) → Proof R (.eqAt Γ (.written A t) (.lam t) (.pi A B))
  | beta {n : Nat} {Γ : Context H n} {A a : Term H n} {B t : Term H (n+1)} {u : H} :
      Proof R (.has Γ (.pi A B) (.head u)) → R.isUniverse u →
      Proof R (.has (.snoc Γ A) t B) → Proof R (.has Γ a A) →
      Proof R (.eqAt Γ (.app (.lam t) a) (t.openWith a) (B.openWith a))
  | etaPi {n : Nat} {Γ : Context H n} {A f g : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ f (.pi A B)) → Proof R (.has Γ g (.pi A B)) →
      Proof R (.eqAt (.snoc Γ A)
        (.app (f.reindex wk) (.var 0)) (.app (g.reindex wk) (.var 0)) B) →
      Proof R (.eqAt Γ f g (.pi A B))
  | etaSigma {n : Nat} {Γ : Context H n} {A p q : Term H n} {B : Term H (n+1)} :
      Proof R (.has Γ p (.sigma A B)) → Proof R (.has Γ q (.sigma A B)) →
      Proof R (.eqAt Γ (.fst p) (.fst q) A) →
      Proof R (.eqAt Γ (.snd p) (.snd q) (B.openWith (.fst p))) →
      Proof R (.eqAt Γ p q (.sigma A B))
  | checkedEq {n : Nat} {Γ : Ctx H n} {t : ATm H n} {A : Tm H n} :
      ATyped R Γ t A → Proof R (.eqAt (Context.embed Γ) (Term.annotated t)
        (Term.embed t.erase) (Term.embed A))
  | family {n : Nat} {Γ : Context H n} {a b A : Term H n} {B : Term H (n+1)} {u : H} :
      Proof R (.has (.snoc Γ A) B (.head u)) → R.isUniverse u →
      Proof R (.has Γ a A) → Proof R (.eqAt Γ a b A) →
      Proof R (.eqAt Γ (B.openWith a) (B.openWith b) (.head u))
  | convEq {n : Nat} {Γ : Context H n} {a b A B : Term H n} {u : H} :
      Proof R (.eqAt Γ a b A) → Proof R (.eqAt Γ A B (.head u)) → R.isUniverse u →
      Proof R (.eqAt Γ a b B)

variable {R : Rules H} {j : Judgment H}

private theorem closed {Γ : Ctx H n} {a A : Tm H 0} (p : Typed R .nil a A) :
    Typed R Γ (liftClosed a) (liftClosed A) :=
  p.rename (ρ := Fin.elim0) (fun i => i.elim0)

theorem Proof.interpret (p : Proof R j) : Derivable R j.forget := by
  induction p
  case base h => rw [Judgment.forget_embed]; exact h
  all_goals simp only [Judgment.forget,Context.forget,
    Term.forget,Term.forget_reindex,Term.forget_openWith,Term.forget_plug,
    Context.lookup_forget] at *
  case checked h => simpa only [Term.forget_annotated,Term.forget_embed,Context.forget_embed]
      using h.erase
  case checkedEq h =>
    simp only [Term.forget_annotated,Term.forget_embed,Context.forget_embed]
    exact .refl h.erase
  case family _ _ _ _ t a e => exact Typed.instantiateEq t a e
  case convEq _ _ u t e => exact .convEq t e u
  case slot i => exact .var i
  case plug _ _ t entries => exact Typed.substitute t entries
  case plugEq _ _ e entries => exact Equal.substitute e entries
  case pi _ u _ v join a b => exact .piForm a u b v join
  case sigma _ u _ v join a b => exact .sigmaForm a u b v join
  case id _ u _ _ a x y => exact .idForm a u x y
  case refl _ t => exact .reflIntro t
  case lam _ u _ ty b => exact .lamIntro ty u b
  case written _ u _ ty b => exact .lamIntro ty u b
  case app _ _ f x => exact .appElim f x
  case pair _ u _ _ ty x y => exact .pairIntro ty u x y
  case fst _ t => exact .fstElim t
  case snd _ t => exact .sndElim t
  case use _ _ h sub => exact .sub h sub
  case convert _ _ u h e => exact .conv h e u
  case reflexive _ t => exact .refl t
  case symm _ e => exact .symm e
  case trans _ _ e f => exact .trans e f
  case code _ _ t => exact t
  case run _ t => exact t
  case literal _ t => exact closed t
  case splice _ _ f q => exact .appElim f q
  case runLiteral _ t => exact .refl (closed t)
  case runSplice _ _ f q => exact .refl (.appElim f q)
  case pack _ _ f a => exact .refl (closed (.appElim f a))
  case codeCong _ _ e => exact e
  case runCong _ e => exact e
  case appCong _ _ f a => exact .appCong f a
  case spliceCong _ _ f a => exact .appCong f a
  case idCong _ u _ _ h a b => exact .idCong h u a b
  case eraseDomain _ u _ h t => exact .refl (.lamIntro h u t)
  case beta _ u _ _ h t a => exact .betaPi h u t a
  case etaPi _ _ _ a b e => exact .etaPi a b e
  case etaSigma _ _ _ _ a b e f => exact .etaSigma a b e f

theorem conservative (s : Statement H) : Proof R (Judgment.embed s) ↔ Derivable R s := by
  refine ⟨fun h => ?_, Proof.base⟩
  simpa only [Judgment.forget_embed] using h.interpret

theorem inhabited_iff (Γ : Ctx H n) (A : Tm H n) :
    (∃ t, Proof R (.has (Context.embed Γ) t (Term.embed A))) ↔
      ∃ x, Typed R Γ x A := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t.forget,by simpa only [Judgment.forget,Context.forget_embed,
      Term.forget_embed] using h.interpret⟩
  · rintro ⟨x,h⟩
    exact ⟨Term.embed x,Proof.base (j := .typing Γ x A) h⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ClosedCode
