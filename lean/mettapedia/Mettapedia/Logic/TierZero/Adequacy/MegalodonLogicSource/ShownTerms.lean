module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.PlainTerms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.WrittenTerms

/-!
# Plain terms are simply typed terms as they are written on the page

`Shown D κ t u` says that in the set `D` of sequents the term `t` equals a simply typed term, written on the page with
the closed terms `κ` for the constants, whose term in the kernel is `u`.

The operations of the page preserve this: those of the core directly, a symbol because it equals its function applied to
its arguments (`function_applied`). So when it holds for the function of every symbol at plain sorts (`ShownSymbols`),
it holds for every plain term (`shown`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx)
open Mettapedia.Logic.HOL.BetaEtaConfluence (varIdx)
open GuardedPremises (Query)
open FamilyFormation (Equality)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment}
  {B : Frame (Constructor.signature (Terms ks) (Params d))} {Γ : List (Srt d)} {a b s : Srt d} {u v : Tm}

/-- **The term equals a simply typed term, as it is written on the page, and `u` is the kernel's term for this.** The
sorts of the context and of the term are those of simple types. -/
def Shown (D : Query Judged B → Prop) (κ : Written B environment) (t : T B Γ s) (u : Tm) : Prop :=
  ∀ Δ : Ctx (Fin d ⊕ Nat), Γ = Δ.map sort → ∃ (α : Simple d) (m : STerm environment Δ α)
    (t' : T B (Δ.map sort) (sort α)), s = sort α ∧ HEq t t' ∧ Codes m u ∧ Same D t' (onPage κ m)

variable {D : Query Judged B → Prop} {κ : Written B environment}

theorem Shown.at {Δ : Ctx (Fin d ⊕ Nat)} {α : Simple d} {t : T B (Δ.map sort) (sort α)} (h : Shown D κ t u) :
    ∃ m : STerm environment Δ α, Codes m u ∧ Same D t (onPage κ m) := by
  obtain ⟨β, m, t', same, eq, codes, equal⟩ := h Δ rfl
  obtain rfl := sort_injective same
  cases eq
  exact ⟨m, codes, equal⟩

/-- A variable of a context of simple types. -/
theorem exists_variable : ∀ {Γ : List (Srt d)} {s : Srt d} (x : Var Γ s) {Δ : Ctx (Fin d ⊕ Nat)}, Γ = Δ.map sort →
    ∃ (α : Simple d) (v : HOL.Var Δ α), s = sort α ∧ HEq x (pvar v) ∧ varIdx v = index x
  | _, _, .zero, Δ, same => by
    cases Δ with
    | nil => cases same
    | cons α Δ => cases same; exact ⟨α, .vz, rfl, .rfl, rfl⟩
  | _, _, .succ x, Δ, same => by
    cases Δ with
    | nil => cases same
    | cons β Δ =>
      injection same with first rest
      subst first
      obtain ⟨α, v, rfl, h, position⟩ := exists_variable x rest
      subst rest
      cases h
      exact ⟨α, .vs v, rfl, .rfl, congrArg (· + 1) position⟩

/-! ## The operations of the core -/

section
variable (equality : Equality (js := judgments) D)
include equality

theorem Shown.var (x : Var Γ s) : Shown D κ (.var x) (.db (index x)) := by
  intro Δ same
  subst same
  obtain ⟨α, v, rfl, h, position⟩ := exists_variable x rfl
  cases h
  exact ⟨α, .var v, .var (pvar v), rfl, .rfl, ⟨trivial, congrArg Tm.db position⟩, .refl equality _⟩

theorem Shown.equal {t t' : T B Γ s} (h : Shown D κ t u) (same : Same D t t') : Shown D κ t' u := by
  intro Δ context
  subst context
  obtain ⟨α, m, r, rfl, eq, codes, equal⟩ := h Δ rfl
  cases eq
  exact ⟨α, m, t', rfl, .rfl, codes, .trans equality (.symm equality same) equal⟩

theorem Shown.ap {f : T B Γ (fn a b)} {x : T B Γ a} (hf : Shown D κ f u) (hx : Shown D κ x v) :
    Shown D κ (Ap f x) (.app u v) := by
  intro Δ context
  subst context
  obtain ⟨τ, m, f', fits, first, codes, equal⟩ := hf Δ rfl
  obtain ⟨α, m', x', rfl, second, codes', equal'⟩ := hx Δ rfl
  obtain ⟨α', β, rfl, argument, rfl⟩ := sort_eq_fn fits.symm
  obtain rfl := sort_injective argument
  cases first
  cases second
  exact ⟨β, .app m m', _, rfl, .rfl, ⟨⟨codes.1, codes'.1⟩, congrArg₂ Tm.app codes.2 codes'.2⟩,
    .ap equality equal equal'⟩

theorem Shown.lam (plain : PlainSort a) {t : T B (a :: Γ) b} (h : Shown D κ t u) :
    Shown D κ (Lam t) (.lam (reify (kind a)) u) := by
  intro Δ context
  subst context
  obtain ⟨α, rfl⟩ := plain
  obtain ⟨β, m, t', rfl, eq, codes, equal⟩ := h (α :: Δ) rfl
  cases eq
  exact ⟨.arr α β, .lam m, _, rfl, .rfl,
    ⟨codes.1, congrArg₂ Tm.lam (congrArg reify (kind_sort α)).symm codes.2⟩, .lam equality equal⟩

theorem Shown.imp {p q : T B Γ prop} (hp : Shown D κ p u) (hq : Shown D κ q v) :
    Shown D κ (Imp p q) (.imp u v) := by
  intro Δ context
  subst context
  obtain ⟨m, codes, equal⟩ := Shown.at (α := .prop) hp
  obtain ⟨m', codes', equal'⟩ := Shown.at (α := .prop) hq
  exact ⟨.prop, .imp m m', Imp p q, rfl, .rfl, ⟨⟨codes.1, codes'.1⟩, congrArg₂ Tm.imp codes.2 codes'.2⟩,
    .imp equality equal equal'⟩

theorem Shown.all (plain : PlainSort a) {p : T B (a :: Γ) prop} (h : Shown D κ p u) :
    Shown D κ (All p) (.all (reify (kind a)) u) := by
  intro Δ context
  subst context
  obtain ⟨α, rfl⟩ := plain
  obtain ⟨m, codes, equal⟩ := Shown.at (Δ := α :: Δ) (α := .prop) h
  exact ⟨.prop, .all m, All p, rfl, .rfl,
    ⟨codes.1, congrArg₂ Tm.all (congrArg reify (kind_sort α)).symm codes.2⟩, .all equality equal⟩

theorem Shown.abstracted : ∀ {bs : List (Srt d)} (_ : ∀ c ∈ bs, PlainSort c) {s : Srt d} {t : T B (bs ++ Γ) s} {u : Tm},
    Shown D κ t u → Shown D κ (LamB bs t) (lambdas bs u)
  | [], _, _, _, _, h => h
  | b :: bs, plain, s, _, _, h =>
    Shown.abstracted (bs := bs) (fun c mem => plain c (.tail _ mem)) (s := fn b s) (h.lam equality (plain b (.head _)))
end

/-! ## Arguments -/

/-- The same for the arguments of an operation. -/
inductive ShownArgs (D : Query Judged B → Prop) (κ : Written B environment) {Γ : List (Srt d)} :
    {places : List (List (Srt d) × Srt d)} → Args (Ops B) places Γ → List Tm → Prop
  | nil : ShownArgs D κ .nil []
  | cons {bs : List (Srt d)} {s : Srt d} {places : List (List (Srt d) × Srt d)} {x : T B (bs ++ Γ) s}
      {xs : Args (Ops B) places Γ} {u : Tm} {us : List Tm} :
      Shown D κ x u → ShownArgs D κ xs us → ShownArgs D κ (.cons x xs) (u :: us)

/-- The functions of the symbols, at plain sorts for their parameters, are functions of plain sorts, and `heads` are the
kernel's terms for them. -/
def ShownSymbols (D : Query Judged B → Prop) (κ : Written B environment) (heads : Heads B) : Prop :=
  ∀ y : Symbol B, (∀ a ∈ y.sorts, PlainSort a) →
    PlainSort (funs id y.arguments y.value) ∧ ∀ Γ : List (Srt d), Shown D κ (inContext Γ (function y)) (heads y)

section
variable (equality : Equality (js := judgments) D)
include equality

theorem Shown.applied : ∀ {places : List (List (Srt d) × Srt d)} {b : Srt d}
    (_ : ∀ p ∈ places, ∀ c ∈ p.1, PlainSort c) {g : T B Γ (funs id places b)} {xs : Args (Ops B) places Γ} {v : Tm}
    {us : List Tm}, Shown D κ g v → ShownArgs D κ xs us → Shown D κ (AppP g (pick xs)) (applications v places us)
  | [], _, _, _, _, _, _, h, .nil => h
  | _ :: places, b, plain, _, _, _, _, h, .cons one rest =>
    Shown.applied (places := places) (b := b) (fun p mem => plain p (.tail _ mem))
      (Shown.ap equality h (Shown.abstracted equality (plain _ (.head _)) one)) rest

namespace ShownArgs
variable {us : List Tm}

theorem ap (τ : Parameter ["A", "B"] → Srt d) {xs : Args (Ops B) [([], fn (τ A₂) (τ B₂)), ([], τ A₂)] Γ}
    (h : ShownArgs D κ xs us) :
    Shown D κ (.op (.inl ⟨.declared ⟨.inl ⟨0, core_lt (by decide)⟩, τ⟩, rfl⟩) xs : T B Γ (τ B₂)) (binary .app us) := by
  obtain _ | ⟨f, _ | ⟨x, _ | _⟩⟩ := h
  exact (congrArg (Shown D κ · _) (ApAt_eq τ _ _)).mpr (Shown.ap equality f x)

theorem lam (τ : Parameter ["A", "B"] → Srt d) (plain : PlainSort (τ A₂))
    {xs : Args (Ops B) [([τ A₂], τ B₂)] Γ} (h : ShownArgs D κ xs us) :
    Shown D κ (.op (.inl ⟨.declared ⟨.inl ⟨1, core_lt (by decide)⟩, τ⟩, rfl⟩) xs : T B Γ (fn (τ A₂) (τ B₂)))
      (unary (.lam (reify (kind (τ A₂)))) us) := by
  obtain _ | ⟨t, _ | _⟩ := h
  exact (congrArg (Shown D κ · _) (LamAt_eq τ _)).mpr (Shown.lam equality plain t)

theorem imp (τ : Parameter [] → Srt d) {xs : Args (Ops B) [([], prop), ([], prop)] Γ} (h : ShownArgs D κ xs us) :
    Shown D κ (.op (.inl ⟨.declared ⟨.inl ⟨2, core_lt (by decide)⟩, τ⟩, rfl⟩) xs : T B Γ prop) (binary .imp us) := by
  obtain _ | ⟨p, _ | ⟨q, _ | _⟩⟩ := h
  exact (congrArg (Shown D κ · _) (ImpAt_eq τ _ _)).mpr (Shown.imp equality p q)

theorem all (τ : Parameter ["A"] → Srt d) (plain : PlainSort (τ A₁)) {xs : Args (Ops B) [([τ A₁], prop)] Γ}
    (h : ShownArgs D κ xs us) :
    Shown D κ (.op (.inl ⟨.declared ⟨.inl ⟨3, core_lt (by decide)⟩, τ⟩, rfl⟩) xs : T B Γ prop)
      (unary (.all (reify (kind (τ A₁)))) us) := by
  obtain _ | ⟨p, _ | _⟩ := h
  exact (congrArg (Shown D κ · _) (AllAt_eq τ _)).mpr (Shown.all equality plain p)

/-- A symbol, when its function equals a simply typed term. -/
theorem use (closed : Closed D) (y : Symbol B) (plain : PlainSort (funs id y.arguments y.value)) {v : Tm}
    (symbol : Shown D κ (inContext Γ (function y)) v) {xs : Args (Ops B) y.arguments Γ} (h : ShownArgs D κ xs us) :
    Shown D κ (y.use xs) (applications v y.arguments us) :=
  Shown.equal equality (Shown.applied equality (fun p mem => (plain_fnB ((plain_funs plain).1 p mem)).1) symbol h)
    fun hs => (function_applied closed equality _ y xs).here hs
end ShownArgs

/-! ## Plain terms -/

variable (closed : Closed D) {heads : Heads B} (symbols : ShownSymbols D κ heads)
include closed symbols

theorem shown_op : {s : Srt d} → (o : (Ops B).Op s) → (∃ as, sortsOf o = some as ∧ ∀ a ∈ as, PlainSort a) →
    {xs : Args (Ops B) ((Ops B).arity o) Γ} → {us : List Tm} → ShownArgs D κ xs us →
      Shown D κ (.op o xs) (form heads o us)
  | _, .inr (.mk n), _, _, _, h =>
    have name := symbols (.name n) fun _ mem => nomatch mem
    ShownArgs.use equality closed (.name n) name.1 (name.2 Γ) h
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, _, xs, us, h =>
    kernel! ShownArgs.ap equality τ (xs := xs) (us := us) h
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, rfl⟩, plain, xs, us, h =>
    kernel! ShownArgs.lam equality τ
      (kernel! plain_sorts (B := B) (i := ⟨1, core_lt (by decide)⟩) (τ := kernel! τ) (kernel! plain) (kernel! A₂))
        (xs := xs) (us := us) h
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, τ⟩, rfl⟩, _, xs, us, h =>
    kernel! ShownArgs.imp equality τ (xs := xs) (us := us) h
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, rfl⟩, plain, xs, us, h =>
    kernel! ShownArgs.all equality τ
      (kernel! plain_sorts (B := B) (i := ⟨3, core_lt (by decide)⟩) (τ := kernel! τ) (kernel! plain) (kernel! A₁))
        (xs := xs) (us := us) h
  | _, .inl ⟨.declared ⟨.inl ⟨k + 4, less⟩, τ⟩, rfl⟩, plain, xs, us, h => by
    let k : Fin ks.length := ⟨k, lt_of_further less⟩
    let y : Symbol B := .operation k (kernel! τ)
    have plain : ∀ a ∈ y.sorts, PlainSort a := plain_chosen.mp
      (kernel! plain_sorts (B := B) (i := ⟨k.val + 4, less⟩) (τ := kernel! τ) (kernel! plain))
    have same : ShownArgs D κ (Γ := Γ) (places := y.arguments) (kernel! xs) us := kernel! h
    exact kernel! ShownArgs.use equality closed y (symbols y plain).1 ((symbols y plain).2 Γ) same
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.lambda _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.multiLambda _ _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.substitute _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.collection _ _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
end

mutual
/-- **Every plain term of the page equals a simply typed term, as it is written, whose term in the kernel is
`write heads t`.** -/
theorem shown (equality : Equality (js := judgments) D) (closed : Closed D) {heads : Heads B}
    (symbols : ShownSymbols D κ heads) : {Γ : List (Srt d)} → {s : Srt d} → (t : T B Γ s) → Plain t →
      Shown D κ t (write heads t)
  | _, _, .var x, _ => .var equality x
  | _, _, .op o xs, plain => shown_op equality closed symbols o (plain_op.mp plain).1
      (shownArgs equality closed symbols xs (plain_op.mp plain).2)

theorem shownArgs (equality : Equality (js := judgments) D) (closed : Closed D) {heads : Heads B}
    (symbols : ShownSymbols D κ heads) : {places : List (List (Srt d) × Srt d)} → {Γ : List (Srt d)} →
      (xs : Args (Ops B) places Γ) → PlainArgs xs → ShownArgs D κ xs (writeArgs heads xs)
  | _, _, .nil, _ => .nil
  | _, _, .cons x xs, plain => .cons (shown equality closed symbols x (plain_cons.mp plain).1)
      (shownArgs equality closed symbols xs (plain_cons.mp plain).2)
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
