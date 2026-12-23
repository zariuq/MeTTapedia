module

public import Mettapedia.GSLT.Compilation.Correctness.DisplaySearch
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionReadback

/-!
# Sorts under the laws of collections

Members of a bag can be reordered, a singleton can be written as its
member, a unit can be dropped and a nested collection spliced. A display
applies these laws to any term, formed or not. Even a sort is displayed
by the singleton that contains it. Nevertheless a formed type that
displays a sort built from names computes to that sort.

The proof gives each term the finite tokens that can be seen of it. A
collection has the tokens of its members, a carrier with a law those of
its argument, a unit has none, and any other constant shows its name.
All the laws hold for tokens. Conversely, a type that shows the name of
a sort computes to it, unless it computes to a collection or a carrier,
which no formed type does.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule CollectionAlgebra)
open ConversionCoherence (StepStar)
open ConstructorNames (collLit collNil collCons collOf? collNilName collConsName unfoldCollLit
  unfoldCollLit_iff)
open FormationSensitive (Judgment Typing)

/-- What can be seen of a term in finitely many steps. -/
inductive Token where
  | hole (i : Nat)
  | level (u : Tower.Head)
  | name (c : DeclName)
  | applied (f x : Token)
  | arrow (ask : List Token) (give : Token)
  | fst (t : Token)
  | snd (t : Token)

namespace Token

/-- A name with its arguments. -/
def rigid : Token → Bool
  | .hole _ | .level _ | .name _ | .applied .. => true
  | _ => false

def extend {m : Nat} (X : Set Token) (ρ : Fin m → Set Token) : Fin (m+1) → Set Token :=
  Fin.cases (motive := fun _ => Set Token) X ρ

variable {m n k : Nat}

theorem extend_le {X Y : Set Token} {ρ ρ' : Fin m → Set Token} (first : X ⊆ Y)
    (rest : ∀ i, ρ i ⊆ ρ' i) (i : Fin (m+1)) : extend X ρ i ⊆ extend Y ρ' i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact first
  · exact rest j

/-! ### The tokens of a term -/

/-- The tokens of a term, where `I` gives those of the constants. -/
def den (I : DeclName → Set Token) : {m : Nat} → Term m → (Fin m → Set Token) → Set Token
  | _, .var i, ρ => ρ i
  | _, .const c, _ => I c
  | _, .head u, _ => {σ | ∃ v, Tower.rules.headEq u v ∧ σ = .level v}
  | _, .lam b, ρ => {σ | ∃ ask give, σ = .arrow ask give ∧
      give ∈ den I b (extend {τ | τ ∈ ask} ρ)}
  | _, .app f a, ρ => {σ | (∃ ask, .arrow ask σ ∈ den I f ρ ∧ ∀ τ ∈ ask, τ ∈ den I a ρ) ∨
      ∃ u v, σ = .applied u v ∧ u.rigid ∧ u ∈ den I f ρ ∧ v ∈ den I a ρ}
  | _, .pair a b, ρ => {σ | (∃ τ, σ = .fst τ ∧ τ ∈ den I a ρ) ∨ ∃ τ, σ = .snd τ ∧ τ ∈ den I b ρ}
  | _, .fst p, ρ => {σ | .fst σ ∈ den I p ρ}
  | _, .snd p, ρ => {σ | .snd σ ∈ den I p ρ}
  | _, .pi _ _, _ | _, .sigma _ _, _ | _, .id _ _ _, _ | _, .refl _, _ => ∅

variable {I : DeclName → Set Token}

theorem den_mono (t : Term m) : ∀ {ρ ρ' : Fin m → Set Token}, (∀ i, ρ i ⊆ ρ' i) →
    den I t ρ ⊆ den I t ρ' := by
  induction t with
  | var i => exact fun le => le i
  | lam b ih =>
    rintro ρ ρ' le _ ⟨ask,give,rfl,h⟩
    exact ⟨ask,give,rfl,ih (extend_le (fun _ h => h) le) h⟩
  | app f a hf ha =>
    rintro ρ ρ' le σ (⟨ask,h,all⟩ | ⟨u,v,rfl,r,hu,hv⟩)
    · exact .inl ⟨ask,hf le h,fun τ mem => ha le (all τ mem)⟩
    · exact .inr ⟨u,v,rfl,r,hf le hu,ha le hv⟩
  | pair a b ha hb =>
    rintro ρ ρ' le σ (⟨τ,rfl,h⟩ | ⟨τ,rfl,h⟩)
    · exact .inl ⟨τ,rfl,ha le h⟩
    · exact .inr ⟨τ,rfl,hb le h⟩
  | fst p ih => exact fun le σ h => ih le h
  | snd p ih => exact fun le σ h => ih le h
  | _ => exact fun _ _ h => h

theorem den_rename (t : Term m) : ∀ {k : Nat} (r : Ren m k) (ρ : Fin k → Set Token),
    den I (rename r t) ρ = den I t fun i => ρ (r i) := by
  induction t with
  | lam b ih =>
    intro k r ρ
    have same (X : Set Token) :
        (fun i => extend X ρ (liftRen r i)) = extend X fun i => ρ (r i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simp only [rename,den,ih,same]
  | app f a hf ha => intro k r ρ; simp only [rename,den,hf,ha]
  | pair a b ha hb => intro k r ρ; simp only [rename,den,ha,hb]
  | fst p ih => intro k r ρ; simp only [rename,den,ih]
  | snd p ih => intro k r ρ; simp only [rename,den,ih]
  | _ => intro k r ρ; rfl

theorem den_subst (t : Term m) : ∀ {k : Nat} (s : Sub Tower.Head m k) (ρ : Fin k → Set Token),
    den I (subst s t) ρ = den I t fun i => den I (s i) ρ := by
  induction t with
  | lam b ih =>
    intro k s ρ
    have same (X : Set Token) : (fun i => den I (liftSub s i) (extend X ρ)) =
        extend X fun i => den I (s i) ρ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact den_rename (s j) wk (extend X ρ)
    simp only [subst,den,ih,same]
  | app f a hf ha => intro k s ρ; simp only [subst,den,hf,ha]
  | pair a b ha hb => intro k s ρ; simp only [subst,den,ha,hb]
  | fst p ih => intro k s ρ; simp only [subst,den,ih]
  | snd p ih => intro k s ρ; simp only [subst,den,ih]
  | _ => intro k s ρ; rfl

private theorem gather {a : Term m} {ρ : Fin m → Set Token} (ask : List Token)
    (each : ∀ τ ∈ ask, ∃ E : Fin m → List Token, (∀ i, ∀ κ ∈ E i, κ ∈ ρ i) ∧
      τ ∈ den I a fun i => {κ | κ ∈ E i}) :
    ∃ E : Fin m → List Token, (∀ i, ∀ κ ∈ E i, κ ∈ ρ i) ∧
      ∀ τ ∈ ask, τ ∈ den I a fun i => {κ | κ ∈ E i} := by
  induction ask with
  | nil => exact ⟨fun _ => [],by simp,by simp⟩
  | cons σ ask ih =>
    obtain ⟨E,le,found⟩ := each σ List.mem_cons_self
    obtain ⟨F,le',found'⟩ := ih fun τ mem => each τ (List.mem_cons_of_mem _ mem)
    refine ⟨fun i => E i ++ F i,fun i κ mem => ?_,fun τ mem => ?_⟩
    · rcases List.mem_append.mp mem with h | h
      · exact le i κ h
      · exact le' i κ h
    · rcases List.mem_cons.mp mem with rfl | later
      · exact den_mono a (fun i κ h => List.mem_append_left _ h) found
      · exact den_mono a (fun i κ h => List.mem_append_right _ h) (found' τ later)

/-- Each token needs finitely many tokens of the variables. -/
theorem den_finite (t : Term m) : ∀ {ρ : Fin m → Set Token} {σ : Token}, σ ∈ den I t ρ →
    ∃ E : Fin m → List Token, (∀ i, ∀ κ ∈ E i, κ ∈ ρ i) ∧
      σ ∈ den I t fun i => {κ | κ ∈ E i} := by
  induction t with
  | var i =>
    intro ρ σ h
    refine ⟨fun j => if j = i then [σ] else [],fun j κ mem => ?_,?_⟩
    · by_cases e : j = i
      · subst e
        simp only [ite_true,List.mem_singleton] at mem
        exact mem ▸ h
      · simp [e] at mem
    · simp [den]
  | lam b ih =>
    rintro ρ _ ⟨ask,give,rfl,h⟩
    obtain ⟨E,le,found⟩ := ih h
    refine ⟨fun i => E i.succ,fun i => le i.succ,ask,give,rfl,den_mono b (fun i => ?_) found⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun κ mem => le 0 κ mem
    · exact fun κ mem => mem
  | app f a hf ha =>
    rintro ρ σ (⟨ask,h,all⟩ | ⟨u,v,rfl,r,hu,hv⟩)
    · obtain ⟨E,le,found⟩ := hf h
      obtain ⟨F,le',found'⟩ := gather ask fun τ mem => ha (all τ mem)
      refine ⟨fun i => E i ++ F i,fun i κ mem => ?_,.inl ⟨ask,?_,fun τ mem => ?_⟩⟩
      · exact (List.mem_append.mp mem).elim (le i κ) (le' i κ)
      · exact den_mono f (fun i κ h => List.mem_append_left _ h) found
      · exact den_mono a (fun i κ h => List.mem_append_right _ h) (found' τ mem)
    · obtain ⟨E,le,found⟩ := hf hu
      obtain ⟨F,le',found'⟩ := ha hv
      refine ⟨fun i => E i ++ F i,fun i κ mem => ?_,.inr ⟨u,v,rfl,r,?_,?_⟩⟩
      · exact (List.mem_append.mp mem).elim (le i κ) (le' i κ)
      · exact den_mono f (fun i κ h => List.mem_append_left _ h) found
      · exact den_mono a (fun i κ h => List.mem_append_right _ h) found'
  | pair a b ha hb =>
    rintro ρ σ (⟨τ,rfl,h⟩ | ⟨τ,rfl,h⟩)
    · obtain ⟨E,le,found⟩ := ha h
      exact ⟨E,le,.inl ⟨τ,rfl,found⟩⟩
    · obtain ⟨E,le,found⟩ := hb h
      exact ⟨E,le,.inr ⟨τ,rfl,found⟩⟩
  | fst p ih => intro ρ σ h; exact ih h
  | snd p ih => intro ρ σ h; exact ih h
  | _ => intro ρ σ h; exact ⟨fun _ => [],by simp,h⟩

theorem den_beta (b : Term (m+1)) (a : Term m) (ρ : Fin m → Set Token) :
    den I (.app (.lam b) a) ρ = den I (inst0 a b) ρ := by
  have opened : den I (inst0 a b) ρ = den I b (extend (den I a ρ) ρ) := by
    rw [inst0,den_subst]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [opened]
  ext σ
  constructor
  · rintro (⟨ask,⟨_,_,same,h⟩,all⟩ | ⟨u,v,rfl,r,⟨_,_,rfl,_⟩,_⟩)
    · cases same
      exact den_mono b (extend_le (fun τ mem => all τ mem) fun _ _ h => h) h
    · cases r
  · intro h
    obtain ⟨E,le,found⟩ := den_finite b h
    exact .inl ⟨E 0,⟨E 0,σ,rfl,den_mono b (fun i => Fin.cases (fun _ h => h)
      (fun j κ mem => le j.succ κ mem) i) found⟩,fun τ mem => le 0 τ mem⟩

theorem headEq_trans {u v w : Tower.Head} (one : Tower.rules.headEq u v)
    (other : Tower.rules.headEq v w) : Tower.rules.headEq u w := by
  change LevelTower.HeadEq u v at one
  change LevelTower.HeadEq v w at other
  change LevelTower.HeadEq u w
  cases u <;> cases v <;> cases w <;> simp only [LevelTower.HeadEq] at one other ⊢
  exact fun x => (one x).trans (other x)

theorem den_step {x y : Term m} (step : StepCore Tower.rules.computation Tower.rules.headEq x y) :
    ∀ ρ, den I x ρ = den I y ρ := by
  induction step with
  | betaPi b a => exact den_beta b a
  | betaSigmaFst a b => intro ρ; ext σ; simp [den]
  | betaSigmaSnd a b => intro ρ; ext σ; simp [den]
  | head same =>
    intro ρ
    ext σ
    constructor
    · rintro ⟨w,h,rfl⟩
      exact ⟨w,headEq_trans (LevelTower.headEq_symmetric.symm _ _ same) h,rfl⟩
    · rintro ⟨w,h,rfl⟩
      exact ⟨w,headEq_trans same h,rfl⟩
  | root bad => exact bad.elim
  | congLam _ ih => intro ρ; simp only [den,ih]
  | congAppFun _ ih => intro ρ; simp only [den,ih]
  | congAppArg _ ih => intro ρ; simp only [den,ih]
  | congPairFst _ ih => intro ρ; simp only [den,ih]
  | congPairSnd _ ih => intro ρ; simp only [den,ih]
  | congFst _ ih => intro ρ; simp only [den,ih]
  | congSnd _ ih => intro ρ; simp only [den,ih]
  | _ => intro ρ; rfl

theorem den_conv {x y : Term m} (same : Conv Tower.rules.headEq x y Tower.rules.computation)
    (ρ : Fin m → Set Token) : den I x ρ = den I y ρ := by
  induction same with
  | rel _ _ step => exact den_step step ρ
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ one other => exact one.trans other

/-! ### The laws of collections -/

/-- The constant that adds a member shows what the member or the rest shows. -/
def union : Set Token :=
  {σ | ∃ τ, σ = .arrow [] (.arrow [τ] (.arrow [] τ)) ∨ σ = .arrow [] (.arrow [] (.arrow [τ] τ))}

/-- A carrier with a law shows what its argument shows. -/
def through : Set Token := {σ | ∃ τ, σ = .arrow [τ] τ}

theorem den_through {c : DeclName} (h : I c = through) (x : Term m) (ρ : Fin m → Set Token) :
    den I (.app (.const c) x) ρ = den I x ρ := by
  ext σ
  constructor
  · rintro (⟨ask,used,all⟩ | ⟨u,v,rfl,r,used,_⟩)
    · obtain ⟨τ,same⟩ : .arrow ask σ ∈ through := h ▸ used
      cases same
      exact all _ (by simp)
    · obtain ⟨τ,rfl⟩ : u ∈ through := h ▸ used
      cases r
  · intro seen
    refine .inl ⟨[σ],?_,by simpa using seen⟩
    change _ ∈ I c
    rw [h]
    exact ⟨σ,rfl⟩

theorem den_union {c : DeclName} (h : I c = union) (a x xs : Term m) (ρ : Fin m → Set Token) :
    den I (.app (.app (.app (.const c) a) x) xs) ρ = den I x ρ ∪ den I xs ρ := by
  have first {σ : Token} (used : σ ∈ den I (.app (.const c) a) ρ) :
      ∃ τ, σ = .arrow [τ] (.arrow [] τ) ∨ σ = .arrow [] (.arrow [τ] τ) := by
    rcases used with ⟨ask,used,_⟩ | ⟨u,v,rfl,r,used,_⟩
    · obtain ⟨τ,same | same⟩ : .arrow ask σ ∈ union := h ▸ used
      · cases same; exact ⟨τ,.inl rfl⟩
      · cases same; exact ⟨τ,.inr rfl⟩
    · obtain ⟨τ,rfl | rfl⟩ : u ∈ union := h ▸ used <;> cases r
  have second {σ : Token} (used : σ ∈ den I (.app (.app (.const c) a) x) ρ) :
      ∃ τ, (σ = .arrow [] τ ∧ τ ∈ den I x ρ) ∨ σ = .arrow [τ] τ := by
    rcases used with ⟨ask,used,all⟩ | ⟨u,v,rfl,r,used,_⟩
    · obtain ⟨τ,same | same⟩ := first used
      · cases same; exact ⟨τ,.inl ⟨rfl,all τ (by simp)⟩⟩
      · cases same; exact ⟨τ,.inr rfl⟩
    · obtain ⟨τ,rfl | rfl⟩ := first used <;> cases r
  have base (τ : Token) : (.arrow [τ] (.arrow [] τ) ∈ den I (.app (.const c) a) ρ) ∧
      .arrow [] (.arrow [τ] τ) ∈ den I (.app (.const c) a) ρ := by
    constructor <;> refine .inl ⟨[],?_,by simp⟩ <;> change _ ∈ I c <;> rw [h]
    · exact ⟨τ,.inl rfl⟩
    · exact ⟨τ,.inr rfl⟩
  ext σ
  constructor
  · rintro (⟨ask,used,all⟩ | ⟨u,v,rfl,r,used,_⟩)
    · obtain ⟨τ,⟨same,seen⟩ | same⟩ := second used
      · cases same; exact .inl seen
      · cases same; exact .inr (all σ (by simp))
    · obtain ⟨τ,⟨rfl,_⟩ | rfl⟩ := second used <;> cases r
  · rintro (seen | seen)
    · exact .inl ⟨[],.inl ⟨[σ],(base σ).1,by simpa using seen⟩,by simp⟩
    · exact .inl ⟨[σ],.inl ⟨[],(base σ).2,by simp⟩,by simpa using seen⟩

/-- A collection shows what its members show. -/
theorem den_literal {k : CollType} (none : I (collNilName k) = ∅)
    (some : I (collConsName k) = union) (a : Term m) (xs : List (Term m))
    (ρ : Fin m → Set Token) : den I (collLit k a xs) ρ = {σ | ∃ x ∈ xs, σ ∈ den I x ρ} := by
  induction xs with
  | nil =>
    ext σ
    constructor
    · rintro (⟨ask,used,_⟩ | ⟨u,v,_,_,used,_⟩) <;>
        exact absurd (none.subset used) (Set.notMem_empty _)
    · simp
  | cons x xs ih =>
    change den I (.app (.app (.app (.const (collConsName k)) a) x) (collLit k a xs)) ρ = _
    rw [den_union some,ih]
    ext σ
    simp

/-! ### Reading tokens back -/

/-- A constant of the given kind, with anything done to it. -/
inductive Blocked (O : DeclName → Prop) {n : Nat} : Term n → Prop where
  | const {c : DeclName} (h : O c) : Blocked O (.const c)
  | app {f a : Term n} (h : Blocked O f) : Blocked O (.app f a)
  | fst {p : Term n} (h : Blocked O p) : Blocked O (.fst p)
  | snd {p : Term n} (h : Blocked O p) : Blocked O (.snd p)

variable {O : DeclName → Prop}

/-- The term computes to what the token shows, or to a blocked term. -/
def Shown (O : DeclName → Prop) {n : Nat} : Token → Term n → Prop
  | .hole i, t => ∃ w, StepStar Tower.rules t w ∧
      (Blocked O w ∨ ∃ j : Fin n, w = .var j ∧ j.val = i)
  | .level u, t => ∃ w, StepStar Tower.rules t w ∧
      (Blocked O w ∨ ∃ v, w = .head v ∧ Tower.rules.headEq v u)
  | .name c, t => ∃ w, StepStar Tower.rules t w ∧ (Blocked O w ∨ w = .const c)
  | .applied f x, t => ∃ w, StepStar Tower.rules t w ∧
      (Blocked O w ∨ ∃ u v, w = .app u v ∧ Shown O f u ∧ Shown O x v)
  | .arrow ask give, t => ∀ a, (∀ σ ∈ ask, Shown O σ a) → Shown O give (.app t a)
  | .fst σ, t => Shown O σ (.fst t)
  | .snd σ, t => Shown O σ (.snd t)

theorem shown_blocked : ∀ (σ : Token) {t : Term n}, Blocked O t → Shown O σ t
  | .hole _, _, h => by rw [Shown]; exact ⟨_,.refl,.inl h⟩
  | .level _, _, h => by rw [Shown]; exact ⟨_,.refl,.inl h⟩
  | .name _, _, h => by rw [Shown]; exact ⟨_,.refl,.inl h⟩
  | .applied _ _, _, h => by rw [Shown]; exact ⟨_,.refl,.inl h⟩
  | .arrow _ give, _, h => by rw [Shown]; exact fun _ _ => shown_blocked give h.app
  | .fst σ, _, h => by rw [Shown]; exact shown_blocked σ h.fst
  | .snd σ, _, h => by rw [Shown]; exact shown_blocked σ h.snd

theorem steps_map {f : Term n → Term n}
    (step : ∀ {x y : Term n}, StepCore Tower.rules.computation Tower.rules.headEq x y →
      StepCore Tower.rules.computation Tower.rules.headEq (f x) (f y))
    {x y : Term n} (go : StepStar Tower.rules x y) : StepStar Tower.rules (f x) (f y) :=
  go.lift f fun _ _ => step

theorem shown_expand : ∀ (σ : Token) {t t' : Term n}, StepStar Tower.rules t t' →
    Shown O σ t' → Shown O σ t
  | .hole _, _, _, go, h => by
    rw [Shown] at h ⊢; obtain ⟨w,rest,h⟩ := h; exact ⟨w,go.trans rest,h⟩
  | .level _, _, _, go, h => by
    rw [Shown] at h ⊢; obtain ⟨w,rest,h⟩ := h; exact ⟨w,go.trans rest,h⟩
  | .name _, _, _, go, h => by
    rw [Shown] at h ⊢; obtain ⟨w,rest,h⟩ := h; exact ⟨w,go.trans rest,h⟩
  | .applied _ _, _, _, go, h => by
    rw [Shown] at h ⊢; obtain ⟨w,rest,h⟩ := h; exact ⟨w,go.trans rest,h⟩
  | .arrow _ give, _, _, go, h => by
    rw [Shown] at h ⊢
    exact fun a all => shown_expand give (steps_map (f := (.app · a)) .congAppFun go) (h a all)
  | .fst σ, _, _, go, h => by
    rw [Shown] at h ⊢; exact shown_expand σ (steps_map .congFst go) h
  | .snd σ, _, _, go, h => by
    rw [Shown] at h ⊢; exact shown_expand σ (steps_map .congSnd go) h

/-- Each token of a term is shown by it. -/
theorem shown (names : ∀ c, ∀ σ ∈ I c, Shown O σ (.const c : Term n)) (t : Term m) :
    ∀ {ρ : Fin m → Set Token} {s : Sub Tower.Head m n},
      (∀ i, ∀ σ ∈ ρ i, Shown O σ (s i)) → ∀ σ ∈ den I t ρ, Shown O σ (subst s t) := by
  induction t with
  | var i => exact fun h σ mem => h i σ mem
  | const c => exact fun _ σ mem => names c σ mem
  | head u =>
    rintro ρ s h _ ⟨v,same,rfl⟩
    rw [Shown]
    exact ⟨_,.refl,.inr ⟨u,rfl,same⟩⟩
  | lam b ih =>
    rintro ρ s h _ ⟨ask,give,rfl,mem⟩
    rw [Shown]
    intro a all
    have opened : inst0 a (subst (liftSub s) b) =
        subst (Fin.cases (motive := fun _ => Term n) a s) b := by
      rw [inst0,subst_comp]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact inst0_rename_wk a (s j)
    refine shown_expand give (.single (.betaPi _ _)) ?_
    rw [opened]
    refine ih (fun i => ?_) give mem
    refine Fin.cases ?_ (fun j => ?_) i
    · exact all
    · exact h j
  | app f a hf ha =>
    rintro ρ s h σ (⟨ask,mem,all⟩ | ⟨u,v,rfl,_,hu,hv⟩)
    · have go := hf h _ mem
      rw [Shown] at go
      exact go _ fun τ used => ha h τ (all τ used)
    · rw [Shown]
      exact ⟨_,.refl,.inr ⟨_,_,rfl,hf h u hu,ha h v hv⟩⟩
  | pair a b ha hb =>
    rintro ρ s h _ (⟨τ,rfl,mem⟩ | ⟨τ,rfl,mem⟩)
    · rw [Shown]; exact shown_expand τ (.single (.betaSigmaFst _ _)) (ha h τ mem)
    · rw [Shown]; exact shown_expand τ (.single (.betaSigmaSnd _ _)) (hb h τ mem)
  | fst p ih =>
    intro ρ s h σ mem
    have go := ih h _ mem
    rwa [Shown] at go
  | snd p ih =>
    intro ρ s h σ mem
    have go := ih h _ mem
    rwa [Shown] at go
  | _ => intro ρ s h σ mem; exact absurd mem (Set.notMem_empty _)

end Token

/-! ### The end of a type -/

/-- What stands at the end of the products of a type, unless it is a
variable or a redex. -/
inductive Final where
  | level
  | pairs
  | identity
  | constant (c : DeclName)
  deriving DecidableEq

variable {m n k : Nat}

def headName? : {n : Nat} → Term n → Option DeclName
  | _, .const c => some c
  | _, .app f _ => headName? f
  | _, _ => none

def final : {n : Nat} → Term n → Option Final
  | _, .pi _ B => final B
  | _, .head _ => some .level
  | _, .sigma _ _ => some .pairs
  | _, .id _ _ _ => some .identity
  | _, .const c => some (.constant c)
  | _, .app f _ => (headName? f).map .constant
  | _, _ => none

theorem headName_subst (t : Term m) : ∀ {c : DeclName} {n : Nat} (s : Sub Tower.Head m n),
    headName? t = some c → headName? (subst s t) = some c := by
  induction t with
  | const d => exact fun _ h => h
  | app f a ih _ => exact fun s h => ih s h
  | _ => intro c n s h; cases h

theorem final_subst (A : Term m) : ∀ {φ : Final} {n : Nat} (s : Sub Tower.Head m n),
    final A = some φ → final (subst s A) = some φ := by
  induction A with
  | pi D B _ ih => exact fun s h => ih (liftSub s) h
  | app f a _ _ =>
    intro φ n s h
    obtain ⟨c,seen,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨c,headName_subst f s seen,rfl⟩
  | const c => exact fun _ h => h
  | head u => exact fun _ h => h
  | sigma A B => exact fun _ h => h
  | id A a b => exact fun _ h => h
  | _ => intro φ n s h; cases h

theorem headName_step {t u : Term n}
    (step : StepCore Tower.rules.computation Tower.rules.headEq t u) :
    ∀ {c : DeclName}, headName? t = some c → headName? u = some c := by
  induction step with
  | congAppFun _ ih => exact ih
  | congAppArg _ _ => exact fun h => h
  | root bad => exact bad.elim
  | _ => intro c h; cases h

theorem final_step {A B : Term n}
    (step : StepCore Tower.rules.computation Tower.rules.headEq A B) :
    ∀ {φ : Final}, final A = some φ → final B = some φ := by
  induction step with
  | congPiDom _ _ => exact fun h => h
  | congPiCod _ ih => exact ih
  | congAppFun step _ =>
    intro φ h
    obtain ⟨c,seen,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨c,headName_step step seen,rfl⟩
  | congAppArg _ _ => exact fun h => h
  | head _ => exact fun h => h
  | congSigmaDom _ _ => exact fun h => h
  | congSigmaCod _ _ => exact fun h => h
  | congIdTy _ _ => exact fun h => h
  | congIdLeft _ _ => exact fun h => h
  | congIdRight _ _ => exact fun h => h
  | root bad => exact bad.elim
  | _ => intro φ h; cases h

theorem final_steps {A B : Term n} {φ : Final} (go : StepStar Tower.rules A B)
    (h : final A = some φ) : final B = some φ := by
  induction go with
  | refl => exact h
  | tail _ step ih => exact final_step step ih

/-- Computation does not change the end of a type. -/
theorem final_conv {A B : Term n} {φ ψ : Final}
    (same : Conv Tower.rules.headEq A B Tower.rules.computation)
    (one : final A = some φ) (other : final B = some ψ) : φ = ψ := by
  obtain ⟨K,l,r⟩ := LevelTower.churchRosser same
  exact Option.some.inj ((final_steps l one).symm.trans (final_steps r other))

/-- The type computes to one that ends in one of these constants. -/
def EndsIn (cs : List DeclName) (A : Term n) : Prop :=
  ∃ B c, Conv Tower.rules.headEq A B Tower.rules.computation ∧
    final B = some (.constant c) ∧ c ∈ cs

variable {cs : List DeclName}

theorem EndsIn.conv {A B : Term n} (h : EndsIn cs A)
    (same : Conv Tower.rules.headEq A B Tower.rules.computation) : EndsIn cs B := by
  obtain ⟨E,c,eq,fin,mem⟩ := h
  exact ⟨E,c,.trans _ _ _ (.symm _ _ same) eq,fin,mem⟩

theorem EndsIn.result {D : Term n} {C : Term (n+1)} (h : EndsIn cs (.pi D C)) (v : Term n) :
    EndsIn cs (inst0 v C) := by
  obtain ⟨E,c,eq,fin,mem⟩ := h
  obtain ⟨K,l,r⟩ := LevelTower.churchRosser eq
  obtain ⟨D',C',rfl,_,go⟩ := ConversionCoherence.stepStar_pi_decomp
    (EmptyRootConversion.rootPiHeadNeutral Tower.rules rfl) l
  have last : final (.pi D' C' : Term n) = some (.constant c) := final_steps r fin
  exact ⟨inst0 v C',c,(ConversionCoherence.stepStar_implies_conv go).substitute (subst0 v),
    final_subst C' _ last,mem⟩

/-- A type at whose end none of these constants can stand. -/
def apart (cs : List DeclName) (A : Term n) : Bool :=
  match final A with
  | some (.constant c) => !cs.contains c
  | some _ => true
  | none => false

theorem apart_ends {A : Term n} (h : apart cs A) : ¬ EndsIn cs A := by
  rintro ⟨B,c,same,fin,mem⟩
  unfold apart at h
  cases one : final A with
  | none => simp [one] at h
  | some φ =>
    obtain rfl := final_conv same one fin
    simp [one,mem] at h

theorem apart_subst {A : Term m} (h : apart cs A) (s : Sub Tower.Head m n) :
    apart cs (subst s A) := by
  unfold apart at h ⊢
  cases one : final A with
  | none => simp [one] at h
  | some φ =>
    rw [one] at h
    rw [final_subst A s one]
    exact h

theorem EndsIn.adjust {e : Entry} {A B : Term n} (go : TypeAdjustment (rules e) A B) :
    EndsIn cs A → EndsIn cs B := by
  induction go with
  | refl _ => exact id
  | conversion same => exact fun h => h.conv same
  | cumulative _ => exact fun h => absurd h (apart_ends rfl)
  | trans _ _ one other => exact fun h => other (one h)

/-- The first `k` arguments have types at whose end none of these
constants can stand. -/
def takes (cs : List DeclName) : Nat → {n : Nat} → Term n → Bool
  | 0, _, _ => true
  | k+1, _, .pi A B => apart cs A && takes cs k B
  | _+1, _, _ => false

theorem takes_subst : ∀ {k m n : Nat} {A : Term m}, takes cs k A → ∀ s : Sub Tower.Head m n,
    takes cs k (subst s A)
  | 0, _, _, _, _, _ => by simp [takes]
  | k+1, _, _, .pi D B, h, s => by
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨apart_subst one s,takes_subst rest (liftSub s)⟩

private theorem closed_subst (A : Term 0) : (liftClosed A : Term n) = subst Fin.elim0 A := by
  rw [liftClosed,← subst_ids (rename _ A),subst_rename]
  congr 1
  exact funext fun i => i.elim0

theorem takes_closed {A : Term 0} (h : takes cs k A) : takes cs k (liftClosed A : Term n) := by
  rw [closed_subst]
  exact takes_subst h _

/-! ### A blocked term has a type of the collecting constants -/

variable {e : Entry} {O : DeclName → Prop}

private theorem projection {Γ : Context n} {t B : Term n}
    (typing : Typing (rules e) Γ t B) :
    ∀ {p : Term n}, t = .fst p ∨ t = .snd p → ∃ A C, Typing (rules e) Γ p (.sigma A C) := by
  induction typing with
  | fstElim h _ =>
    rintro p (eq | eq) <;> cases eq
    exact ⟨_,_,h⟩
  | sndElim h _ =>
    rintro p (eq | eq) <;> cases eq
    exact ⟨_,_,h⟩
  | cumul _ _ ih => exact ih
  | conv _ _ _ _ ih _ => exact ih
  | _ => rintro p (eq | eq) <;> cases eq

theorem blocked_ends
    (known : ∀ c, O c → ∀ A, (rules e).constantType c = some A → EndsIn cs (liftClosed A : Term n))
    {t : Term n} (h : Token.Blocked O t) : ∀ {Γ : Context n} {B : Term n},
      Typing (rules e) Γ t B → EndsIn cs B := by
  induction h with
  | @const c mem =>
    intro Γ B typing
    obtain ⟨A,found,go⟩ := typing.toRaw.constantGeneration
    exact (known c mem A found).adjust go
  | app _ ih =>
    intro Γ B typing
    obtain ⟨D,C,one,_,go,_⟩ := typing.appGeneration
    exact ((ih one).result _).adjust go
  | fst _ ih =>
    intro Γ B typing
    obtain ⟨A,C,one⟩ := projection typing (.inl rfl)
    exact absurd (ih one) (apart_ends rfl)
  | snd _ ih =>
    intro Γ B typing
    obtain ⟨A,C,one⟩ := projection typing (.inr rfl)
    exact absurd (ih one) (apart_ends rfl)

/-! ### The laws of a theory -/

variable (T : Theory)

/-- The constant of a declared operator. -/
def symbol (f : String) : Option DeclName := (constructor T.entry f).map (·.name)

/-- The operators that stand for a collection by a declared law. -/
def carriers : List DeclName :=
  (declared T).filterMap fun r => r.algebra?.bind fun _ => symbol T r.label

def units : List DeclName :=
  (declared T).filterMap fun r => r.algebra?.bind fun law => law.unit.bind (symbol T)

def nils : List DeclName := [collNilName .hashBag,collNilName .hashSet,collNilName .vec]
def conses : List DeclName := [collConsName .hashBag,collConsName .hashSet,collConsName .vec]

/-- The constants that start a term which a law can rewrite. -/
def collecting : List DeclName := carriers T ++ conses

/-- The constants at the end of their types. -/
def collected : List DeclName :=
  (collecting T).filterMap fun c => match ((rules T.entry).constantType c).bind final with
    | some (.constant d) => some d
    | _ => none

/-- Each law names declared operators, these differ from their units and
from the constants of collections, and the types of all collecting
operators end in constants. -/
def lawful : Bool :=
  (declared T).all (fun r => r.algebra?.all fun law =>
    (symbol T r.label).isSome && law.unit.all fun u => (symbol T u).isSome) &&
  (carriers T).all (fun c => !(units T ++ nils ++ conses).contains c) &&
  (units T).all (fun c => !conses.contains c) &&
  (collecting T).all fun c => ((rules T.entry).constantType c).all fun A => match final A with
    | some (.constant _) => true
    | _ => false

/-- What a constant shows in a theory. -/
def meaning (c : DeclName) : Set Token :=
  if c ∈ carriers T then Token.through
  else if c ∈ units T ++ nils then ∅
  else if c ∈ conses then Token.union
  else {.name c}

/-- A sort made of variables and names, in which each name takes
arguments of types apart from the collections. -/
def namedSort : Nat → {n : Nat} → Term n → Bool
  | k, _, .const c => !(collecting T ++ units T ++ nils).contains c &&
      ((rules T.entry).constantType c).any (takes (collected T) k)
  | k, _, .app f x => namedSort (k+1) f && namedSort 0 x
  | 0, _, .var _ => true
  | 0, _, .head _ => true
  | _, _, _ => false
termination_by structural _ _ A => A

/-- Names and levels, and applications of these. -/
def ground : {n : Nat} → Term n → Bool
  | _, .const _ | _, .head _ => true
  | _, .app f x => ground f && ground x
  | _, _ => false

/-- A sort made of names alone. -/
def fixedSort (A : Term n) : Bool := namedSort T 0 A && ground A

variable {T}

theorem named_instance {A : Term m} : ∀ {k : Nat} (s : Sub Tower.Head m n), namedSort T k A →
    ground A → namedSort T k (subst s A) ∧ ground (subst s A) := by
  induction A with
  | const c => exact fun _ named same => ⟨named,same⟩
  | head u =>
    intro k s named same
    refine ⟨?_,same⟩
    cases k with
    | zero => simp [subst,namedSort]
    | succ k => simp [namedSort] at named
  | app f x hf hx =>
    intro k s named same
    simp only [namedSort,Bool.and_eq_true] at named
    obtain ⟨one,other⟩ := Bool.and_eq_true_iff.mp same
    have l := hf s named.1 one
    have r := hx s named.2 other
    exact ⟨by simpa only [subst,namedSort,Bool.and_eq_true] using ⟨l.1,r.1⟩,
      Bool.and_eq_true_iff.mpr ⟨l.2,r.2⟩⟩
  | _ => intro k s _ same; simp [ground] at same

/-- Such a sort does not depend on the arguments of the rule that mentions it. -/
theorem fixed_instance {A : Term m} (h : fixedSort T A) (s : Sub Tower.Head m n) :
    fixedSort T (subst s A) := by
  obtain ⟨named,same⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr (named_instance s named same)

open Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage (invoke applyAll)

theorem invoke_one (c : DeclName) {p q : Nat} (slots : Fin p ≃ Fin q)
    (σ : Assignment p n) {x : Term n} (same : [x] = forward σ) :
    invoke c slots σ = .app (.const c) x := by
  obtain rfl : 1 = p := by simpa [forward] using congrArg List.length same
  obtain rfl : 1 = q := Fin.equiv_iff_eq.mp ⟨slots⟩
  have here : x = σ 0 := by simpa [forward] using same
  subst here
  have origin : slots.symm 0 = 0 := Subsingleton.elim _ _
  simp [invoke,applyAll,origin]

theorem invoke_none (c : DeclName) {p q : Nat} (slots : Fin p ≃ Fin q)
    (σ : Assignment p n) (same : [] = forward σ) : invoke c slots σ = .const c := by
  obtain rfl : 0 = p := by simpa [forward] using congrArg List.length same
  obtain rfl : 0 = q := Fin.equiv_iff_eq.mp ⟨slots⟩
  rfl

private theorem read_one {f : String} {c : DeclName} (found : symbol T f = some c) {x v : Term n}
    (read : readHead T.entry f [x] = some v) : v = .app (.const c) x := by
  obtain ⟨i,known,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨σ,same,rfl⟩ := (readHead_iff known _ _).mp read
  exact invoke_one _ _ _ same

private theorem read_none {f : String} {c : DeclName} (found : symbol T f = some c) {v : Term n}
    (read : readHead T.entry f [] = some v) : v = .const c := by
  obtain ⟨i,known,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨σ,same,rfl⟩ := (readHead_iff known _ _).mp read
  exact invoke_none _ _ _ same

/-- The members for which one member of a collection stands. -/
def exposed (T : Theory) (r : GrammarRule) (law : CollectionAlgebra) (k : CollType) (a : Term n)
    (x : Term n) : List (Term n) := Id.run do
  unless law.flatten do return [x]
  let .app _ ys := x | return [x]
  unless readHead T.entry r.label [ys] = some x do return [x]
  let some (l,t,zs) := unfoldCollLit ys | return [x]
  unless k = l ∧ a = t do return [x]
  return zs

/-- The end of `reduceCarrier`, once the members and the unit are read. -/
def collapsed (T : Theory) (r : GrammarRule) (law : CollectionAlgebra) (k : CollType) (a : Term n)
    (xs : List (Term n)) (unit : Option (Term n)) : Option (Term n) := do
  let core := (xs.flatMap (exposed T r law k a)).filter fun x => unit != some x
  if let [x] := core then
    if law.flatten then return x
  if core.isEmpty then return ← unit
  guard (core ≠ xs)
  readHead T.entry r.label [collLit k a core]

private theorem nil_not_cons : ∀ c ∈ nils, c ∉ conses := by
  simp [nils,conses,collNilName,collConsName]

private theorem meaning_carrier {c : DeclName} (h : c ∈ carriers T) :
    meaning T c = Token.through := by
  simp [meaning,h]

section Laws

variable (yes : lawful T)
include yes

private theorem named {r : GrammarRule} (source : r ∈ declared T)
    {law} (known : r.algebra? = some law) :
    (∃ c ∈ carriers T, symbol T r.label = some c) ∧
      ∀ u, law.unit = some u → ∃ c ∈ units T, symbol T u = some c := by
  simp only [lawful,Bool.and_eq_true] at yes
  have one := List.all_eq_true.mp yes.1.1.1 r source
  simp only [known,Option.all_some,Bool.and_eq_true] at one
  obtain ⟨c,here⟩ := Option.isSome_iff_exists.mp one.1
  refine ⟨⟨c,List.mem_filterMap.mpr ⟨r,source,by simp [known,here]⟩,here⟩,fun u unit => ?_⟩
  obtain ⟨d,there⟩ := Option.isSome_iff_exists.mp (by simpa [unit] using one.2)
  exact ⟨d,List.mem_filterMap.mpr ⟨r,source,by simp [known,unit,there]⟩,there⟩

private theorem meaning_unit {c : DeclName} (h : c ∈ units T ++ nils) : meaning T c = ∅ := by
  simp only [lawful,Bool.and_eq_true] at yes
  have other : c ∉ carriers T := fun bad => by
    have test := List.all_eq_true.mp yes.1.1.2 c bad
    simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not] at test
    exact test (List.mem_append_left _ h)
  rw [meaning,ite_eq_right other,ite_eq_left h]

private theorem meaning_cons {c : DeclName} (h : c ∈ conses) : meaning T c = Token.union := by
  simp only [lawful,Bool.and_eq_true] at yes
  have other : c ∉ carriers T := fun bad => by
    have test := List.all_eq_true.mp yes.1.1.2 c bad
    simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not] at test
    exact test (List.mem_append_right _ h)
  have none : c ∉ units T ++ nils := fun bad => by
    rcases List.mem_append.mp bad with bad | bad
    · have test := List.all_eq_true.mp yes.1.2 c bad
      simp only [List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not] at test
      exact test h
    · exact nil_not_cons c bad h
  rw [meaning,ite_eq_right other,ite_eq_right none,ite_eq_left h]

private theorem den_members (k : CollType) (a : Term n) (xs : List (Term n))
    (ρ : Fin n → Set Token) :
    Token.den (meaning T) (collLit k a xs) ρ = {σ | ∃ x ∈ xs, σ ∈ Token.den (meaning T) x ρ} :=
  Token.den_literal (meaning_unit yes (List.mem_append_right _ (by cases k <;> simp [nils])))
    (meaning_cons yes (by cases k <;> simp [conses])) a xs ρ

private theorem den_exposed {r : GrammarRule} {c : DeclName} (mem : c ∈ carriers T)
    (found : symbol T r.label = some c) (law : CollectionAlgebra) (k : CollType) (a x : Term n)
    (ρ : Fin n → Set Token) (σ : Token) :
    (∃ y ∈ exposed T r law k a x, σ ∈ Token.den (meaning T) y ρ) ↔
      σ ∈ Token.den (meaning T) x ρ := by
  have alone : (∃ y ∈ [x], σ ∈ Token.den (meaning T) y ρ) ↔ σ ∈ Token.den (meaning T) x ρ := by
    simp
  unfold exposed
  split
  · split
    · rename_i g ys
      split
      · rename_i read
        split
        · rename_i l t zs seen
          split
          · change (∃ y ∈ zs, _) ↔ _
            rw [read_one found read,Token.den_through (meaning_carrier mem),
              ConstructorNames.unfoldCollLit_eq seen,den_members yes]
            rfl
          · exact alone
        · exact alone
      · exact alone
    · exact alone
  · exact alone

private theorem den_collapsed {r : GrammarRule} {c : DeclName} (mem : c ∈ carriers T)
    (found : symbol T r.label = some c) {law : CollectionAlgebra} {k : CollType} {a z : Term n}
    {xs : List (Term n)} {unit : Option (Term n)} (ρ : Fin n → Set Token)
    (silent : ∀ u, unit = some u → Token.den (meaning T) u ρ = ∅)
    (go : collapsed T r law k a xs unit = some z) :
    {σ | ∃ x ∈ xs, σ ∈ Token.den (meaning T) x ρ} = Token.den (meaning T) z ρ := by
  unfold collapsed at go
  generalize form : (xs.flatMap (exposed T r law k a)).filter (fun x => unit != some x) = core at go
  have members : {σ | ∃ x ∈ xs, σ ∈ Token.den (meaning T) x ρ} =
      {σ | ∃ x ∈ core, σ ∈ Token.den (meaning T) x ρ} := by
    ext σ
    constructor
    · rintro ⟨x,here,seen⟩
      obtain ⟨y,part,seen⟩ := (den_exposed yes mem found law k a x ρ σ).mpr seen
      refine ⟨y,?_,seen⟩
      rw [← form]
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,here,part⟩,?_⟩
      refine bne_iff_ne.mpr fun eq => ?_
      exact Set.notMem_empty σ (silent y eq ▸ seen)
    · rintro ⟨y,part,seen⟩
      rw [← form] at part
      obtain ⟨x,here,part⟩ := List.mem_flatMap.mp (List.mem_filter.mp part).1
      exact ⟨x,here,(den_exposed yes mem found law k a x ρ σ).mp ⟨y,part,seen⟩⟩
  rw [members]
  have rest (go : (if core.isEmpty then unit else do
      guard (core ≠ xs)
      readHead T.entry r.label [collLit k a core]) = some z) :
      {σ | ∃ x ∈ core, σ ∈ Token.den (meaning T) x ρ} = Token.den (meaning T) z ρ := by
    split at go
    · rename_i none
      rw [silent z go,List.isEmpty_iff.mp none]
      simp
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp go
      rw [read_one found read,Token.den_through (meaning_carrier mem),den_members yes]
  rcases core with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · exact rest go
  · dsimp only at go
    split at go
    · cases go
      simp
    · exact rest go
  · exact rest go

/-- What a declared law makes of a term shows the same tokens. -/
theorem den_reduce {r : GrammarRule} (source : r ∈ declared T)
    {x z : Term n} (one : reduceCarrier T r x = some z) (ρ : Fin n → Set Token) :
    Token.den (meaning T) x ρ = Token.den (meaning T) z ρ := by
  unfold reduceCarrier at one
  split at one
  · rename_i law known
    obtain ⟨⟨c,mem,found⟩,neutral⟩ := named yes source known
    split at one
    · obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
      split at one
      · obtain ⟨_,whole,one⟩ := Option.bind_eq_some_iff.mp one
        obtain ⟨⟨j,a,xs⟩,seen,one⟩ := Option.bind_eq_some_iff.mp one
        obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
        obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
        obtain ⟨_,_,one⟩ := Option.bind_eq_some_iff.mp one
        have read := read_one found ((Option.guard_eq_some' _).mp whole)
        rw [read,Token.den_through (meaning_carrier mem),ConstructorNames.unfoldCollLit_eq seen,
          den_members yes]
        cases unit : law.unit with
        | none =>
          rw [unit] at one
          obtain ⟨_,same,last⟩ := Option.bind_eq_some_iff.mp one
          cases same
          refine den_collapsed yes mem found ρ (fun _ eq => ?_) last
          cases eq
        | some u =>
          rw [unit] at one
          obtain ⟨v,shown,next⟩ := Option.bind_eq_some_iff.mp one
          obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨_,same,last⟩ := Option.bind_eq_some_iff.mp next
          cases same
          obtain ⟨d,there,named⟩ := neutral u unit
          refine den_collapsed yes mem found ρ (fun s eq => ?_) last
          obtain rfl := Option.some.inj eq
          rw [read_none named shown]
          exact meaning_unit yes (List.mem_append_left _ there)
      · cases one
    · cases one
  · cases one

/-- Terms that display one another show the same tokens. -/
theorem den_related {x y : Term n} (same : Related T x y) :
    ∀ ρ, Token.den (meaning T) x ρ = Token.den (meaning T) y ρ := by
  induction same with
  | computation h => exact Token.den_conv h
  | same => exact fun _ => rfl
  | trans _ _ one other => exact fun ρ => (one ρ).trans (other ρ)
  | symm _ ih => exact fun ρ => (ih ρ).symm
  | app _ _ hf hx => intro ρ; simp only [Token.den,hf,hx]
  | lam _ ih => intro ρ; simp only [Token.den,ih]
  | bag a perm =>
    intro ρ
    rw [den_members yes,den_members yes]
    ext σ
    exact exists_congr fun x => and_congr_left fun _ => perm.mem_iff
  | set a members =>
    intro ρ
    rw [den_members yes,den_members yes]
    ext σ
    exact exists_congr fun x => and_congr_left fun _ => members x
  | collapse source one _ ih => exact fun ρ => (den_reduce yes source one ρ).trans (ih ρ)

end Laws

/-! ### Reading a sort back -/

/-- The token that describes a sort made of names completely. -/
def code : {n : Nat} → Term n → Token
  | _, .var i => .hole i.val
  | _, .head u => .level u
  | _, .const c => .name c
  | _, .app f x => .applied (code f) (code x)
  | _, _ => .hole 0

private theorem of_name {c : DeclName} (ok : namedSort T k (.const c : Term n)) :
    (c ∉ collecting T ∧ c ∉ units T ++ nils) ∧
      ((rules T.entry).constantType c).any (takes (collected T) k) := by
  simp only [namedSort,Bool.and_eq_true,List.contains_eq_mem,Bool.not_eq_true',
    decide_eq_false_iff_not,List.append_assoc,List.mem_append,not_or] at ok ⊢
  tauto

private theorem of_app {f x : Term n} (ok : namedSort T k (.app f x)) :
    namedSort T (k+1) f ∧ namedSort T 0 x := by
  simpa only [namedSort,Bool.and_eq_true] using ok

private theorem code_seen (A : Term n) : ∀ {k : Nat}, namedSort T k A →
    code A ∈ Token.den (meaning T) A (fun i => {Token.hole i.val}) ∧ (code A).rigid := by
  induction A with
  | var i => exact fun _ => ⟨rfl,rfl⟩
  | head u =>
    refine fun _ => ⟨⟨u,?_,rfl⟩,rfl⟩
    change LevelTower.HeadEq u u
    cases u <;> simp [LevelTower.HeadEq]
  | const c =>
    intro k ok
    obtain ⟨⟨one,other⟩,_⟩ := of_name ok
    refine ⟨?_,rfl⟩
    change Token.name c ∈ meaning T c
    rw [meaning,ite_eq_right fun h => one (List.mem_append_left _ h),ite_eq_right other,
      ite_eq_right fun h => one (List.mem_append_right _ h)]
    rfl
  | app f x hf hx =>
    intro k ok
    obtain ⟨one,other⟩ := of_app ok
    exact ⟨.inr ⟨_,_,rfl,(hf one).2,(hf one).1,(hx other).1⟩,rfl⟩
  | _ => intro k ok; cases k <;> simp [namedSort] at ok

private theorem name_shown (c : DeclName) (σ : Token) (mem : σ ∈ meaning T c) :
    Token.Shown (· ∈ collecting T) σ (.const c : Term n) := by
  unfold meaning at mem
  split at mem
  · rename_i h
    exact Token.shown_blocked σ (.const (List.mem_append_left _ h))
  · split at mem
    · exact absurd mem (Set.notMem_empty _)
    · split at mem
      · rename_i h
        exact Token.shown_blocked σ (.const (List.mem_append_right _ h))
      · obtain rfl : σ = .name c := mem
        rw [Token.Shown]
        exact ⟨_,.refl,.inr rfl⟩

section Reading

variable (yes : lawful T)
include yes

private theorem ends_there (c : DeclName) (mem : c ∈ collecting T) (A : Term 0)
    (known : (rules T.entry).constantType c = some A) :
    EndsIn (collected T) (liftClosed A : Term n) := by
  simp only [lawful,Bool.and_eq_true] at yes
  have test := List.all_eq_true.mp yes.2 c mem
  rw [known,Option.all_some] at test
  cases last : final A with
  | none => simp [last] at test
  | some φ =>
    cases φ with
    | constant d =>
      refine ⟨_,d,.refl _,?_,List.mem_filterMap.mpr ⟨c,mem,by simp [known,last]⟩⟩
      rw [closed_subst]
      exact final_subst A _ last
    | _ => simp [last] at test

private theorem stuck {t w B : Term n} {Γ : Context n} (go : StepStar Tower.rules t w)
    (blocked : Token.Blocked (· ∈ collecting T) w) (typed : Judgment (rules T.entry) Γ t B) :
    EndsIn (collected T) B :=
  blocked_ends (ends_there yes) blocked (OperatorSubstitution.preserves typed go).typing

/-- A formed term that shows the description of a sort computes to it. -/
private theorem reads (A : Term n) : ∀ {k : Nat} {t B : Term n} {Γ : Context n},
    namedSort T k A → Token.Shown (· ∈ collecting T) (code A) t →
      Judgment (rules T.entry) Γ t B → ¬ EndsIn (collected T) B →
        Conv Tower.rules.headEq t A Tower.rules.computation ∧
          ∃ D : Term n, takes (collected T) k D ∧ TypeAdjustment (rules T.entry) D B := by
  induction A with
  | var i =>
    intro k t B Γ ok seen typed free
    rw [code,Token.Shown] at seen
    obtain ⟨w,go,blocked | ⟨j,rfl,same⟩⟩ := seen
    · exact absurd (stuck yes go blocked typed) free
    · obtain rfl := Fin.ext same
      refine ⟨ConversionCoherence.stepStar_implies_conv go,B,?_,.refl _⟩
      cases k with
      | zero => rfl
      | succ k => simp [namedSort] at ok
  | head u =>
    intro k t B Γ ok seen typed free
    rw [code,Token.Shown] at seen
    obtain ⟨w,go,blocked | ⟨v,rfl,same⟩⟩ := seen
    · exact absurd (stuck yes go blocked typed) free
    · refine ⟨.trans _ _ _ (ConversionCoherence.stepStar_implies_conv go) (.rel _ _ (.head same)),
        B,?_,.refl _⟩
      cases k with
      | zero => rfl
      | succ k => simp [namedSort] at ok
  | const c =>
    intro k t B Γ ok seen typed free
    rw [code,Token.Shown] at seen
    obtain ⟨w,go,blocked | rfl⟩ := seen
    · exact absurd (stuck yes go blocked typed) free
    · obtain ⟨D,known,adjust⟩ :=
        (OperatorSubstitution.preserves typed go).typing.toRaw.constantGeneration
      have test := (of_name ok).2
      rw [known,Option.any_some] at test
      exact ⟨ConversionCoherence.stepStar_implies_conv go,liftClosed D,takes_closed test,adjust⟩
  | app f x hf hx =>
    intro k t B Γ ok seen typed free
    obtain ⟨one,other⟩ := of_app ok
    rw [code,Token.Shown] at seen
    obtain ⟨w,go,blocked | ⟨u,v,rfl,hu,hv⟩⟩ := seen
    · exact absurd (stuck yes go blocked typed) free
    · have later := OperatorSubstitution.preserves typed go
      obtain ⟨D,C,tu,tv,adjust,_⟩ := later.typing.appGeneration
      obtain ⟨eu,E,takes_,back⟩ := hf one hu ⟨later.context,tu⟩
        fun h => free ((h.result v).adjust adjust)
      cases E with
      | pi A₁ C₁ =>
        obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp takes_
        have boundary : PiConversionBoundary (rules T.entry) :=
          EmptyRootConversion.piConversionBoundary _ rfl LevelTower.headEq_symmetric
        obtain ⟨domain,codomain⟩ := boundary.components (back.toConvOfPiTarget boundary)
        obtain ⟨ev,_⟩ := hx other hv ⟨later.context,tv⟩
          fun h => apart_ends first (h.conv (.symm _ _ domain))
        exact ⟨.trans _ _ _ (ConversionCoherence.stepStar_implies_conv go) (Conv.congApp eu ev),
          inst0 v C₁,takes_subst rest _,
          .trans (.conversion (codomain.substitute (subst0 v))) adjust⟩
      | _ => simp [takes] at takes_
  | _ => intro k t B Γ ok; cases k <;> simp [namedSort] at ok

/-- A formed type that displays a sort made of names computes to it. -/
theorem sort_displays {A U : Term n} (sort : namedSort T 0 A) (same : Related T A U)
    {Γ : Context n} {u : Tower.Head} (formed : Judgment (rules T.entry) Γ U (.head u)) :
    Conv Tower.rules.headEq A U Tower.rules.computation := by
  have here : code A ∈ Token.den (meaning T) U (fun i => {Token.hole i.val}) :=
    den_related yes same _ ▸ (code_seen A sort).1
  have seen := Token.shown (O := (· ∈ collecting T)) name_shown U (s := ids) (fun i σ h => by
    obtain rfl : σ = .hole i.val := h
    rw [Token.Shown]
    exact ⟨_,.refl,.inr ⟨i,rfl,rfl⟩⟩) _ here
  rw [subst_ids] at seen
  exact .symm _ _ (reads yes A sort seen formed (apart_ends rfl)).1

end Reading

#print axioms Token.den_conv
#print axioms Token.den_literal
#print axioms Token.shown
#print axioms den_related
#print axioms sort_displays

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
