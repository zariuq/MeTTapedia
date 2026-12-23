module

public import Lean4Lean.Theory.Typing.Lemmas
public import Lean4Lean.Theory.Inductive

@[expose] public section

/-!
# Typing telescopes and application spines

`TelWF` telescopes type `∀`- and λ-telescopes, and arguments typed against a telescope
(`ArgsWF`) type an application spine at the telescope's body with the arguments substituted.
A term typed at a telescope, lifted over the telescope's own binders and applied to their
variables, has the telescope's body as its type.
-/

namespace Lean4Lean
open VExpr

namespace VExpr

end VExpr

theorem Lookup.lift_mid {A : VExpr} {Γ : List VExpr} : ∀ Θ : List VExpr,
    Lookup (Θ ++ A :: Γ) Θ.length (A.liftN (Θ.length + 1))
  | [] => .zero
  | T :: Θ => by
    have := (Lookup.lift_mid (A := A) (Γ := Γ) Θ).succ (A := T)
    simpa [VExpr.liftN_succ] using this

theorem Lookup.tel : ∀ (Δ : List VExpr) {Γ : List VExpr} (i : Nat) (h : i < Δ.length),
    Lookup (Δ.reverse ++ Γ) (Δ.length - 1 - i) ((Δ[i]).liftN (Δ.length - i))
  | A :: Δ, Γ, 0, _ => by
    simpa using Lookup.lift_mid (A := A) (Γ := Γ) Δ.reverse
  | A :: Δ, Γ, i+1, h => by
    have := Lookup.tel Δ (Γ := A :: Γ) i (by simpa using h)
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.getElem_cons_succ]
    rw [show Δ.length + 1 - 1 - (i + 1) = Δ.length - 1 - i by omega,
      show Δ.length + 1 - (i + 1) = Δ.length - i by omega]
    exact this

theorem Lookup.prefix {Ξ : List VExpr} {n : Nat} {A : VExpr} (h : Lookup Ξ n A) :
    ∀ Θ : List VExpr, Lookup (Θ ++ Ξ) (Θ.length + n) (A.liftN Θ.length)
  | [] => by simpa using h
  | T :: Θ => by
    have := (Lookup.prefix h Θ).succ (A := T)
    simpa [VExpr.liftN_succ, Nat.add_right_comm] using this

theorem Ctx.LiftN.tel {n k : Nat} {Γ Γ' : List VExpr} (W : Ctx.LiftN n k Γ Γ') :
    ∀ Δ : List VExpr, Ctx.LiftN n (k + Δ.length) (Δ.reverse ++ Γ) ((liftTel n k Δ).reverse ++ Γ')
  | [] => by simpa using W
  | A :: Δ => by
    have := Ctx.LiftN.tel (k := k + 1) (W.succ (A := A)) Δ
    simp only [List.length_cons, List.reverse_cons, liftTel_cons, List.append_assoc,
      List.singleton_append]
    rwa [show k + (Δ.length + 1) = k + 1 + Δ.length by omega]

theorem Ctx.InstN.tel {Γ₀ : List VExpr} {e₀ A₀ : VExpr} {k : Nat} {Γ₁ Γ₂ : List VExpr}
    (W : Ctx.InstN Γ₀ e₀ A₀ k Γ₁ Γ₂) :
    ∀ Δ : List VExpr, Ctx.InstN Γ₀ e₀ A₀ (k + Δ.length) (Δ.reverse ++ Γ₁)
      ((instTel e₀ k Δ).reverse ++ Γ₂)
  | [] => by simpa using W
  | A :: Δ => by
    have := Ctx.InstN.tel (k := k + 1) (W.succ (A := A)) Δ
    simp only [List.length_cons, List.reverse_cons, instTel_cons, List.append_assoc,
      List.singleton_append]
    rwa [show k + (Δ.length + 1) = k + 1 + Δ.length by omega]

namespace VEnv

variable {env : VEnv} {U : Nat}

theorem ArgsWF.length_eq : ∀ {Γ as Δ}, env.ArgsWF U Γ as Δ → as.length = Δ.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, h⟩ => by simp [ArgsWF.length_eq h]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem TelWF.isType_forallTel : ∀ {Γ Δ B}, env.TelWF U Γ Δ →
    env.IsType U (Δ.reverse ++ Γ) B → env.IsType U Γ (forallTel Δ B)
  | _, [], _, _, hB => hB
  | _, _ :: _, _, ⟨hA, hΔ⟩, hB => hA.forallE (TelWF.isType_forallTel hΔ (by simpa using hB))

theorem TelWF.hasType_lamTel : ∀ {Γ Δ b B}, env.TelWF U Γ Δ →
    env.HasType U (Δ.reverse ++ Γ) b B → env.HasType U Γ (lamTel Δ b) (forallTel Δ B)
  | _, [], _, _, _, h => h
  | _, _ :: _, _, _, ⟨⟨_, hA⟩, hΔ⟩, h => HasType.lam hA (TelWF.hasType_lamTel hΔ (by simpa using h))

theorem HasType.appN_of_args : ∀ {Γ f Δ B as}, env.HasType U Γ f (forallTel Δ B) →
    env.ArgsWF U Γ as Δ → env.HasType U Γ (appN f as) (substArgs B as)
  | _, _, [], _, [], h, _ => h
  | _, _, _ :: Δ, B, _ :: as, h, ⟨ha, has⟩ => by
    have h1 := HasType.app h ha
    rw [inst_forallTel, Nat.zero_add] at h1
    have h2 := HasType.appN_of_args h1 has
    have hl : as.length = Δ.length := by simpa using has.length_eq
    show env.HasType U _ (appN (.app _ _) as) (substArgs (B.inst _ as.length) as)
    rw [hl]; exact h2

/-- The variables of a telescope's binders are typed against the telescope, lifted over them. -/
theorem TelWF.argsWF_bvars : ∀ {Γ Δ}, env.TelWF U Γ Δ →
    env.ArgsWF U (Δ.reverse ++ Γ) (bvarsFrom 0 Δ.length) (liftTel Δ.length 0 Δ)
  | _, [], _ => trivial
  | Γ, A :: Δ, ⟨_, hΔ⟩ => by
    refine ⟨?_, ?_⟩
    · have := Lookup.lift_mid (A := A) (Γ := Γ) Δ.reverse
      simpa using HasType.bvar this
    · have := TelWF.argsWF_bvars (Γ := A :: Γ) hΔ
      simpa [instTel_liftTel_bvar] using this

variable! (henv : Ordered env) in
/-- A term typed at a telescope, lifted over the telescope's binders and applied to their
variables, has the telescope's body as its type. -/
theorem HasType.appN_bvars {Γ f Δ B} (hf : env.HasType U Γ f (forallTel Δ B))
    (hΔ : env.TelWF U Γ Δ) :
    env.HasType U (Δ.reverse ++ Γ) (appN (f.liftN Δ.length) (bvarsFrom 0 Δ.length)) B := by
  have h1 := hf.weakN henv (Ctx.LiftN.zero (n := Δ.length) Δ.reverse (by simp))
  rw [liftN_forallTel, Nat.zero_add] at h1
  simpa [substArgs_liftN_bvarsFrom] using h1.appN_of_args hΔ.argsWF_bvars

theorem TelWF.mono {env env' : VEnv} (h : env ≤ env') : ∀ {Γ Δ}, env.TelWF U Γ Δ → env'.TelWF U Γ Δ
  | _, [], _ => trivial
  | _, _ :: _, ⟨hA, hΔ⟩ => ⟨hA.mono h, TelWF.mono h hΔ⟩

theorem ArgsWF.mono {env env' : VEnv} (h : env ≤ env') :
    ∀ {Γ as Δ}, env.ArgsWF U Γ as Δ → env'.ArgsWF U Γ as Δ
  | _, [], [], _ => trivial
  | _, _ :: _, _ :: _, ⟨ha, has⟩ => ⟨ha.mono h, ArgsWF.mono h has⟩
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem TelWF.instL {ls : List VLevel} {U' : Nat} (hls : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ Δ}, env.TelWF U Γ Δ → env.TelWF U' (Γ.map (·.instL ls)) (Δ.map (·.instL ls))
  | _, [], _ => trivial
  | _, _ :: _, ⟨hA, hΔ⟩ => ⟨hA.instL hls, TelWF.instL hls hΔ⟩

theorem ArgsWF.instL {ls : List VLevel} {U' : Nat} (hls : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ as Δ}, env.ArgsWF U Γ as Δ →
      env.ArgsWF U' (Γ.map (·.instL ls)) (as.map (·.instL ls)) (Δ.map (·.instL ls))
  | _, [], [], _ => trivial
  | _, _ :: _, _ :: _, ⟨ha, has⟩ => by
    refine ⟨ha.instL hls, ?_⟩
    have := ArgsWF.instL hls has
    rwa [instL_instTel] at this
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

variable! (henv : Ordered env) in
theorem TelWF.weakN : ∀ {n k Γ Γ' Δ}, Ctx.LiftN n k Γ Γ' → env.TelWF U Γ Δ →
    env.TelWF U Γ' (liftTel n k Δ)
  | _, _, _, _, [], _, _ => trivial
  | _, _, _, _, _ :: _, W, ⟨hA, hΔ⟩ => ⟨hA.weakN henv W, TelWF.weakN W.succ hΔ⟩

variable! (henv : Ordered env) in
theorem ArgsWF.weakN : ∀ {n k Γ Γ' as Δ}, Ctx.LiftN n k Γ Γ' → env.ArgsWF U Γ as Δ →
    env.ArgsWF U Γ' (as.map (·.liftN n k)) (liftTel n k Δ)
  | _, _, _, _, [], [], _, _ => trivial
  | n, k, _, _, a :: _, _ :: Δ, W, ⟨ha, has⟩ => by
    refine ⟨ha.weakN henv W, ?_⟩
    have := ArgsWF.weakN W has
    have e := liftTel_instTel n k a 0 Δ
    simp only [Nat.add_zero] at e
    rwa [e] at this
  | _, _, _, _, [], _ :: _, _, h => h.elim
  | _, _, _, _, _ :: _, [], _, h => h.elim

variable! (henv : Ordered env) in
/-- Types of one context form a telescope once each is lifted past the binders before it. -/
theorem TelWF.indepTel : ∀ {Ms : List VExpr} {Γ Θ : List VExpr},
    (∀ M ∈ Ms, env.IsType U Γ M) → env.TelWF U (Θ ++ Γ) (indepTel Θ.length Ms)
  | [], _, _, _ => trivial
  | M :: Ms, Γ, Θ, h => by
    refine ⟨(h M (.head _)).weakN henv (.zero Θ), ?_⟩
    have := TelWF.indepTel (Ms := Ms) (Γ := Γ) (Θ := M.liftN Θ.length :: Θ)
      fun M' hM' => h M' (.tail _ hM')
    simpa using this

theorem ArgsWF.snoc : ∀ {Γ as Δ M m}, env.ArgsWF U Γ as Δ →
    env.HasType U Γ m (substArgs M as) → env.ArgsWF U Γ (as ++ [m]) (Δ ++ [M])
  | _, [], [], _, _, _, h => ⟨h, trivial⟩
  | _, a :: as, _ :: Δ, M, m, ⟨ha, has⟩, hm => by
    refine ⟨ha, ?_⟩
    show env.ArgsWF U _ (as ++ [m]) (instTel _ 0 (Δ ++ [M]))
    rw [instTel_append, Nat.zero_add]
    have hl : as.length = Δ.length := by simpa using has.length_eq
    refine ArgsWF.snoc has ?_
    simpa [hl] using hm
  | _, [], _ :: _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, h, _ => h.elim

/-- Arguments against a telescope of independent types: each argument has its own type. -/
theorem ArgsWF.indep : ∀ {Γ as Ms}, List.Forall₂ (env.HasType U Γ) as Ms →
    env.ArgsWF U Γ as (indepTel 0 Ms)
  | _, [], [], .nil => trivial
  | _, a :: as, M :: Ms, .cons h hs => by
    refine ⟨by simpa using h, ?_⟩
    show env.ArgsWF U _ as (instTel a 0 (indepTel (0 + 1) Ms))
    rw [instTel_indepTel]; exact ArgsWF.indep hs

variable! (henv : Ordered env) in
theorem TelWF.instN {Γ₀ : List VExpr} {a A : VExpr} (ha : env.HasType U Γ₀ a A) :
    ∀ {k Γ₁ Γ₂ Δ}, Ctx.InstN Γ₀ a A k Γ₁ Γ₂ → env.TelWF U Γ₁ Δ → env.TelWF U Γ₂ (instTel a k Δ)
  | _, _, _, [], _, _ => trivial
  | _, _, _, _ :: _, W, ⟨hB, hΔ⟩ => ⟨hB.instN henv W ha, TelWF.instN ha W.succ hΔ⟩

variable! (henv : Ordered env) in
/-- Substituting typed arguments for a telescope's binders in a definitional equality under it. -/
theorem IsDefEq.instArgs : ∀ {Γ Δ e e' T as}, env.IsDefEq U (Δ.reverse ++ Γ) e e' T →
    env.ArgsWF U Γ as Δ → env.IsDefEq U Γ (substArgs e as) (substArgs e' as) (substArgs T as)
  | _, [], _, _, _, [], h, _ => by simpa using h
  | Γ, A :: Δ, _, _, _, a :: as, h, ⟨ha, has⟩ => by
    have W := Ctx.InstN.tel (Ctx.InstN.zero (Γ₀ := Γ) (e₀ := a) (A₀ := A)) Δ
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.zero_add] at h W
    have h1 := h.instN henv ha W
    have hl : as.length = Δ.length := by simpa using has.length_eq
    simp only [substArgs_cons, hl]
    exact IsDefEq.instArgs h1 has

theorem IsDefEq.appN_congr : ∀ {Γ f f' Δ B as}, env.IsDefEq U Γ f f' (forallTel Δ B) →
    env.ArgsWF U Γ as Δ → env.IsDefEq U Γ (appN f as) (appN f' as) (substArgs B as)
  | _, _, _, [], _, [], h, _ => h
  | _, _, _, _ :: Δ, B, _ :: as, h, ⟨ha, has⟩ => by
    have h1 := VEnv.IsDefEq.appDF h ha
    rw [inst_forallTel, Nat.zero_add] at h1
    have hl : as.length = Δ.length := by simpa using has.length_eq
    show env.IsDefEq U _ (appN (.app _ _) as) (appN (.app _ _) as) (substArgs (B.inst _ as.length) as)
    rw [hl]; exact IsDefEq.appN_congr h1 has

variable! (henv : Ordered env) in
/-- An abstraction over a telescope applied to arguments is its body with them substituted. -/
theorem IsDefEq.appN_lamTel : ∀ {Γ Δ b B as}, env.TelWF U Γ Δ →
    env.HasType U (Δ.reverse ++ Γ) b B → env.ArgsWF U Γ as Δ →
    env.IsDefEq U Γ (appN (lamTel Δ b) as) (substArgs b as) (substArgs B as)
  | _, [], _, _, [], _, h, _ => h
  | Γ, A :: Δ, b, B, a :: as, ⟨_, hΔ⟩, h, ⟨ha, has⟩ => by
    have hL : env.HasType U (A :: Γ) (lamTel Δ b) (forallTel Δ B) :=
      TelWF.hasType_lamTel hΔ (by simpa using h)
    have hβ := VEnv.IsDefEq.beta hL ha
    rw [inst_lamTel, inst_forallTel, Nat.zero_add] at hβ
    have W := Ctx.InstN.tel (Ctx.InstN.zero (Γ₀ := Γ) (e₀ := a) (A₀ := A)) Δ
    simp only [Nat.zero_add] at W
    have hb' := (by simpa using h : env.HasType U (Δ.reverse ++ A :: Γ) b B).instN henv W ha
    have hΔ' := TelWF.instN henv ha (Ctx.InstN.zero (Γ₀ := Γ) (e₀ := a) (A₀ := A)) hΔ
    have ih := IsDefEq.appN_lamTel hΔ' hb' has
    have hc := IsDefEq.appN_congr hβ has
    have hl : as.length = Δ.length := by simpa using has.length_eq
    show env.IsDefEq U _ (appN (.app _ _) as) (substArgs (b.inst a as.length) as)
      (substArgs (B.inst a as.length) as)
    rw [hl]
    exact hc.trans ih

/-- Pairs of definitionally equal arguments against a telescope, instantiated by the first. -/
def ArgsDefEq (env : VEnv) (U : Nat) (Γ : List VExpr) :
    List VExpr → List VExpr → List VExpr → Prop
  | [], [], [] => True
  | a :: as, b :: bs, A :: Δ => env.IsDefEq U Γ a b A ∧ env.ArgsDefEq U Γ as bs (instTel a 0 Δ)
  | _, _, _ => False

theorem ArgsDefEq.length_eq : ∀ {Γ as bs Δ}, env.ArgsDefEq U Γ as bs Δ →
    as.length = Δ.length ∧ bs.length = Δ.length
  | _, [], [], [], _ => ⟨rfl, rfl⟩
  | _, _ :: _, _ :: _, _ :: _, ⟨_, h⟩ => by
    have := ArgsDefEq.length_eq h; simp_all
  | _, [], [], _ :: _, h => h.elim
  | _, [], _ :: _, _, h => by cases ‹List VExpr› <;> exact h.elim
  | _, _ :: _, [], _, h => by cases ‹List VExpr› <;> exact h.elim
  | _, _ :: _, _ :: _, [], h => h.elim

theorem ArgsDefEq.left : ∀ {Γ as bs Δ}, env.ArgsDefEq U Γ as bs Δ → env.ArgsWF U Γ as Δ
  | _, [], [], [], _ => trivial
  | _, _ :: _, _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h.hasType.1, ArgsDefEq.left hs⟩
  | _, [], [], _ :: _, h => h.elim
  | _, [], _ :: _, _, h => by cases ‹List VExpr› <;> exact h.elim
  | _, _ :: _, [], _, h => by cases ‹List VExpr› <;> exact h.elim
  | _, _ :: _, _ :: _, [], h => h.elim

/-- Applying definitionally equal heads to pairwise definitionally equal arguments. -/
theorem IsDefEq.appN_congrArgs : ∀ {Γ F F' Δ B as bs}, env.IsDefEq U Γ F F' (forallTel Δ B) →
    env.ArgsDefEq U Γ as bs Δ → env.IsDefEq U Γ (appN F as) (appN F' bs) (substArgs B as)
  | _, _, _, [], _, [], [], h, _ => h
  | _, _, _, _ :: Δ, B, _ :: as, _ :: bs, h, ⟨ha, has⟩ => by
    have h1 := VEnv.IsDefEq.appDF h ha
    rw [inst_forallTel, Nat.zero_add] at h1
    have hl : as.length = Δ.length := by simpa using has.length_eq.1
    show env.IsDefEq U _ (appN (.app _ _) as) (appN (.app _ _) bs) (substArgs (B.inst _ as.length) as)
    rw [hl]; exact IsDefEq.appN_congrArgs h1 has
  | _, _, _, [], _, [], _ :: _, _, h => h.elim
  | _, _, _, [], _, _ :: _, _, _, h => by cases ‹List VExpr› <;> exact h.elim
  | _, _, _, _ :: _, _, [], _, _, h => by cases ‹List VExpr› <;> exact h.elim
  | _, _, _, _ :: _, _, _ :: _, [], _, h => h.elim

variable! (henv : Ordered env) in
/-- Substituting pairwise definitionally equal arguments into a type. -/
theorem IsDefEq.substArgs_congr {Γ Δ B as bs} {l : VLevel} (hΔ : env.TelWF U Γ Δ)
    (hB : env.HasType U (Δ.reverse ++ Γ) B (.sort l)) (h : env.ArgsDefEq U Γ as bs Δ)
    (hbs : env.ArgsWF U Γ bs Δ) :
    env.IsDefEq U Γ (substArgs B as) (substArgs B bs) (.sort l) := by
  have hL := TelWF.hasType_lamTel hΔ hB
  have e1 := IsDefEq.appN_lamTel henv hΔ hB h.left
  have e2 := IsDefEq.appN_lamTel henv hΔ hB hbs
  have e3 := IsDefEq.appN_congrArgs hL h
  simp only [substArgs_sort] at e1 e2 e3
  exact e1.symm.trans (e3.trans e2)

theorem ArgsDefEq.snoc : ∀ {Γ as bs Δ M a b}, env.ArgsDefEq U Γ as bs Δ →
    env.IsDefEq U Γ a b (substArgs M as) → env.ArgsDefEq U Γ (as ++ [a]) (bs ++ [b]) (Δ ++ [M])
  | _, [], [], [], _, _, _, _, h => ⟨h, trivial⟩
  | _, x :: as, _ :: bs, _ :: Δ, M, a, b, ⟨hx, has⟩, h => by
    refine ⟨hx, ?_⟩
    show env.ArgsDefEq U _ (as ++ [a]) (bs ++ [b]) (instTel x 0 (Δ ++ [M]))
    rw [instTel_append, Nat.zero_add]
    have hl : as.length = Δ.length := by simpa using has.length_eq.1
    refine ArgsDefEq.snoc has ?_
    simpa [hl] using h
  | _, [], [], _ :: _, _, _, _, h, _ => h.elim
  | _, [], _ :: _, _, _, _, _, h, _ => by cases ‹List VExpr› <;> exact h.elim
  | _, _ :: _, [], _, _, _, _, h, _ => by cases ‹List VExpr› <;> exact h.elim
  | _, _ :: _, _ :: _, [], _, _, _, h, _ => h.elim

variable! (henv : Ordered env) in
/-- An abstraction over a telescope, lifted over the telescope's binders and applied to their
variables, reduces to its body. -/
theorem IsDefEq.appN_lamTel_bvars {Γ Δ b B} (hΔ : env.TelWF U Γ Δ)
    (hb : env.HasType U (Δ.reverse ++ Γ) b B) :
    env.IsDefEq U (Δ.reverse ++ Γ) (appN ((lamTel Δ b).liftN Δ.length) (bvarsFrom 0 Δ.length)) b B := by
  have W : Ctx.LiftN Δ.length 0 Γ (Δ.reverse ++ Γ) := Ctx.LiftN.zero Δ.reverse (by simp)
  have WT := Ctx.LiftN.tel W Δ
  rw [Nat.zero_add] at WT
  have e := IsDefEq.appN_lamTel henv (TelWF.weakN henv W hΔ) (hb.weakN henv WT) hΔ.argsWF_bvars
  rw [substArgs_liftN_bvarsFrom, substArgs_liftN_bvarsFrom] at e
  rw [liftN_lamTel, Nat.zero_add]
  exact e

variable! (henv : Ordered env) in
/-- A telescope well formed in a closed context is closed: the context extended by it is closed,
and lifting at the context's length leaves it unchanged. -/
theorem TelWF.closed : ∀ {Γ Δ}, CtxClosed Γ → env.TelWF U Γ Δ →
    CtxClosed (Δ.reverse ++ Γ) ∧ ∀ n, liftTel n Γ.length Δ = Δ
  | _, [], hΓ, _ => ⟨by simpa using hΓ, fun _ => rfl⟩
  | Γ, A :: Δ, hΓ, ⟨⟨_, hA⟩, hΔ⟩ => by
    have hAc : A.ClosedN Γ.length := VEnv.IsDefEq.closedN henv hA hΓ
    have ⟨h1, h2⟩ := TelWF.closed (Γ := A :: Γ) ⟨hΓ, hAc⟩ hΔ
    refine ⟨by simpa using h1, fun n => ?_⟩
    have := h2 n
    simp only [List.length_cons] at this
    simp only [liftTel_cons, hAc.liftN_eq (Nat.le_refl _), this]

/-- Arguments against an appended telescope: those of the first part, then those of the second
with the first part's arguments substituted. -/
theorem ArgsWF.append : ∀ {Γ as bs Δ₁ Δ₂}, env.ArgsWF U Γ as Δ₁ →
    env.ArgsWF U Γ bs (substTel Δ₂ as) → env.ArgsWF U Γ (as ++ bs) (Δ₁ ++ Δ₂)
  | _, [], _, [], _, _, h => h
  | _, a :: as, bs, _ :: Δ₁, Δ₂, ⟨ha, has⟩, h => by
    refine ⟨ha, ?_⟩
    show env.ArgsWF U _ (as ++ bs) (instTel a 0 (Δ₁ ++ Δ₂))
    rw [instTel_append, Nat.zero_add]
    have hl : as.length = Δ₁.length := by simpa using has.length_eq
    refine ArgsWF.append has ?_
    rw [substTel_cons, hl] at h
    exact h
  | _, [], _, _ :: _, _, h, _ => h.elim
  | _, _ :: _, _, [], _, h, _ => h.elim

variable! (henv : Ordered env) in
/-- An equation between abstractions over a closed telescope, at arguments: the bodies with the
arguments substituted are equal. -/
theorem IsDefEq.inst_closed_lamTel {Γ Δ bL bR T as} (hΔ : env.TelWF U [] Δ)
    (hL : env.HasType U Δ.reverse bL T) (hR : env.HasType U Δ.reverse bR T)
    (h : env.IsDefEq U Γ (lamTel Δ bL) (lamTel Δ bR) (forallTel Δ T))
    (has : env.ArgsWF U Γ as Δ) :
    env.IsDefEq U Γ (substArgs bL as) (substArgs bR as) (substArgs T as) := by
  have ⟨hcl, hlift⟩ := TelWF.closed henv (Γ := []) trivial hΔ
  simp only [List.append_nil, List.length_nil] at hcl hlift
  have hLc := VEnv.IsDefEq.closedN' henv.closed hL hcl
  have hRc := VEnv.IsDefEq.closedN' henv.closed hR hcl
  simp only [List.length_reverse] at hLc hRc
  have W : Ctx.LiftN Γ.length 0 [] Γ := by simpa using Ctx.LiftN.zero (n := Γ.length) (Γ := []) Γ rfl
  have hΔΓ := TelWF.weakN henv W hΔ
  rw [hlift] at hΔΓ
  have WT := Ctx.LiftN.tel W Δ
  rw [Nat.zero_add, hlift] at WT
  have hLΓ := hL.weakN henv (by simpa using WT)
  have hRΓ := hR.weakN henv (by simpa using WT)
  rw [hLc.1.liftN_eq (Nat.le_refl _), hLc.2.2.liftN_eq (Nat.le_refl _)] at hLΓ
  rw [hRc.1.liftN_eq (Nat.le_refl _), hRc.2.2.liftN_eq (Nat.le_refl _)] at hRΓ
  have e1 := h.appN_congr has
  have eL := IsDefEq.appN_lamTel henv hΔΓ hLΓ has
  have eR := IsDefEq.appN_lamTel henv hΔΓ hRΓ has
  exact eL.symm.trans (e1.trans eR)

variable! (henv : Ordered env) in
/-- Arguments substituted into a telescope under the binders they are for. -/
theorem TelWF.substTel : ∀ {Γ Δ as X}, env.TelWF U (Δ.reverse ++ Γ) X → env.ArgsWF U Γ as Δ →
    env.TelWF U Γ (VExpr.substTel X as)
  | _, [], [], _, h, _ => by simpa using h
  | Γ, A :: Δ, a :: as, X, h, ⟨ha, has⟩ => by
    have W := Ctx.InstN.tel (Ctx.InstN.zero (Γ₀ := Γ) (e₀ := a) (A₀ := A)) Δ
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.zero_add] at h W
    have h1 := TelWF.instN henv ha W h
    have hl : as.length = Δ.length := by simpa using has.length_eq
    rw [VExpr.substTel_cons, hl]
    exact TelWF.substTel h1 has
  | _, [], _ :: _, _, _, h => h.elim
  | _, _ :: _, [], _, _, h => h.elim

variable! (henv : Ordered env) in
/-- Arguments with a variable of their context substituted. -/
theorem ArgsWF.instN {Γ₀ : List VExpr} {e₀ A₀ : VExpr} (h₀ : env.HasType U Γ₀ e₀ A₀) :
    ∀ {k Γ₁ Γ₂ as Δ}, Ctx.InstN Γ₀ e₀ A₀ k Γ₁ Γ₂ → env.ArgsWF U Γ₁ as Δ →
    env.ArgsWF U Γ₂ (as.map (·.inst e₀ k)) (instTel e₀ k Δ)
  | _, _, _, [], [], _, _ => trivial
  | k, _, _, a :: _, _ :: Δ, W, ⟨ha, has⟩ => by
    refine ⟨ha.instN henv W h₀, ?_⟩
    have := ArgsWF.instN h₀ W has
    have e := instTel_instTel e₀ a k 0 Δ
    simp only [Nat.add_zero] at e
    rwa [e] at this
  | _, _, _, [], _ :: _, _, h => h.elim
  | _, _, _, _ :: _, [], _, h => h.elim

variable! (henv : Ordered env) in
/-- A telescope well formed in a closed context is fixed by lifts and substitutions at or above
the context's length. -/
theorem TelWF.fixed : ∀ {Γ Δ}, CtxClosed Γ → env.TelWF U Γ Δ →
    (∀ n k, Γ.length ≤ k → liftTel n k Δ = Δ) ∧ (∀ e k, Γ.length ≤ k → instTel e k Δ = Δ)
  | _, [], _, _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | Γ, A :: Δ, hΓ, ⟨⟨_, hA⟩, hΔ⟩ => by
    have hAc : A.ClosedN Γ.length := VEnv.IsDefEq.closedN henv hA hΓ
    have ⟨h1, h2⟩ := TelWF.fixed (Γ := A :: Γ) ⟨hΓ, hAc⟩ hΔ
    simp only [List.length_cons] at h1 h2
    refine ⟨fun n k hk => ?_, fun e k hk => ?_⟩
    · simp only [liftTel_cons, hAc.liftN_eq hk, h1 n (k+1) (by omega)]
    · simp only [instTel_cons, hAc.instN_eq hk, h2 e (k+1) (by omega)]

variable! (henv : Ordered env) in
/-- Arguments in a context extended by a telescope, with arguments for the telescope
substituted. -/
theorem ArgsWF.substArgs : ∀ {Γ Δ as xs X}, env.ArgsWF U (Δ.reverse ++ Γ) xs X →
    env.ArgsWF U Γ as Δ → env.ArgsWF U Γ (xs.map (VExpr.substArgs · as)) (VExpr.substTel X as)
  | _, [], [], xs, X, h, _ => by simpa using h
  | Γ, A :: Δ, a :: as, xs, X, h, ⟨ha, has⟩ => by
    have W := Ctx.InstN.tel (Ctx.InstN.zero (Γ₀ := Γ) (e₀ := a) (A₀ := A)) Δ
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.zero_add] at h W
    have h1 := ArgsWF.instN henv ha W h
    have hl : as.length = Δ.length := by simpa using has.length_eq
    rw [VExpr.substTel_cons, hl]
    have h2 := ArgsWF.substArgs h1 has
    rw [List.map_map] at h2
    have e : (fun x => VExpr.substArgs x (a :: as)) = (fun x => VExpr.substArgs x as) ∘ (·.inst a Δ.length) := by
      funext x; simp [VExpr.substArgs, hl]
    rwa [e]
  | _, [], _ :: _, _, _, _, h => h.elim
  | _, _ :: _, [], _, _, _, h => h.elim

variable! (henv : Ordered env) in
/-- Arguments typed in a closed context are closed in it. -/
theorem ArgsWF.closedN : ∀ {Γ as Δ}, CtxClosed Γ → env.ArgsWF U Γ as Δ →
    ∀ a ∈ as, a.ClosedN Γ.length
  | _, [], [], _, _, _, h => nomatch h
  | _, a :: as, _ :: _, hΓ, ⟨ha, has⟩, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (VEnv.IsDefEq.closedN henv ha hΓ)
    · exact ArgsWF.closedN hΓ has b hb
  | _, [], _ :: _, _, h, _, _ => h.elim
  | _, _ :: _, [], _, h, _, _ => h.elim

variable! (henv : Ordered env) in
/-- Arguments typed under a closed telescope, against a telescope well formed there, at
arguments for that telescope in any context. -/
theorem ArgsWF.inst_closed {Γ Δ xs X as : List VExpr} (hΔ : env.TelWF U [] Δ)
    (hX : env.TelWF U Δ.reverse X) (h : env.ArgsWF U Δ.reverse xs X)
    (has : env.ArgsWF U Γ as Δ) :
    env.ArgsWF U Γ (xs.map (VExpr.substArgs · as)) (VExpr.substTel X as) := by
  have ⟨hcl, hlift⟩ := TelWF.closed henv (Γ := []) trivial hΔ
  simp only [List.append_nil, List.length_nil] at hcl hlift
  have W : Ctx.LiftN Γ.length 0 [] Γ := by simpa using Ctx.LiftN.zero (n := Γ.length) (Γ := []) Γ rfl
  have WT := Ctx.LiftN.tel W Δ
  rw [Nat.zero_add, hlift] at WT
  have hw := h.weakN henv (by simpa using WT)
  have hxs : xs.map (·.liftN Γ.length Δ.length) = xs := by
    conv => rhs; rw [← List.map_id xs]
    refine List.map_congr_left fun x hx => ?_
    have := ArgsWF.closedN henv hcl h x hx
    simp only [List.length_reverse] at this
    exact this.liftN_eq (Nat.le_refl _)
  have hXf := (TelWF.fixed henv hcl hX).1 Γ.length Δ.length (by simp)
  rw [hxs, hXf] at hw
  exact ArgsWF.substArgs henv hw has

/-- The arguments for the first part of an appended telescope. -/
theorem ArgsWF.append_left : ∀ {Γ as bs Δ₁ Δ₂}, env.ArgsWF U Γ (as ++ bs) (Δ₁ ++ Δ₂) →
    as.length = Δ₁.length → env.ArgsWF U Γ as Δ₁
  | _, [], _, [], _, _, _ => trivial
  | Γ, a :: as, bs, A :: Δ₁, Δ₂, ⟨ha, has⟩, hl => by
    refine ⟨ha, ?_⟩
    have has' : env.ArgsWF U Γ (as ++ bs) (instTel a 0 Δ₁ ++ instTel a (0 + Δ₁.length) Δ₂) := by
      rw [← instTel_append]; exact has
    exact ArgsWF.append_left has' (by simpa using hl)
  | _, [], _, _ :: _, _, _, hl => by simp at hl
  | _, _ :: _, _, [], _, _, hl => by simp at hl

variable! (henv : Ordered env) in
/-- A telescope under a closed telescope, at arguments for that telescope in any context. -/
theorem TelWF.inst_closed {Γ Δ X as : List VExpr} (hΔ : env.TelWF U [] Δ)
    (hX : env.TelWF U Δ.reverse X) (has : env.ArgsWF U Γ as Δ) :
    env.TelWF U Γ (VExpr.substTel X as) := by
  have ⟨hcl, hlift⟩ := TelWF.closed henv (Γ := []) trivial hΔ
  simp only [List.append_nil, List.length_nil] at hcl hlift
  have W : Ctx.LiftN Γ.length 0 [] Γ := by simpa using Ctx.LiftN.zero (n := Γ.length) (Γ := []) Γ rfl
  have WT := Ctx.LiftN.tel W Δ
  rw [Nat.zero_add, hlift] at WT
  have hw := TelWF.weakN henv (by simpa using WT) hX
  rw [(TelWF.fixed henv hcl hX).1 Γ.length Δ.length (by simp)] at hw
  exact TelWF.substTel henv hw has

end VEnv
end Lean4Lean
