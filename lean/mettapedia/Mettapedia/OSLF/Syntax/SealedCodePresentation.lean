module

public import Mettapedia.OSLF.Syntax.FieldScopes
public import Mettapedia.TypeTheory.Calculi.SealedCode.Syntax

/-!
# Sealed code as a field policy

Quotation starts a new scope. Abstraction adds a local variable;
lift and drop inherit the outer scope. Compare the single signature
with the independently scoped source calculus.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.SealedCodePresentation

open FieldScopes
open Mettapedia.TypeTheory.Calculi

inductive K where | tm
inductive Op where
  | sym (name : String) | lam | app | quote | lift | drop

abbrev sig : Signature where
  Srt := K
  Op _ := Op
  arity op := match op with
    | .sym _ => []
    | .lam => [([.tm], .tm)]
    | .app => [([], .tm), ([], .tm)]
    | _ => [([], .tm)]

def policy : Policy sig
  | _, .quote, _ => true
  | _, _, _ => false

def ctx : Nat → List K
  | 0 => []
  | n + 1 => .tm :: ctx n

abbrev Raw (n : Nat) := Term sig (ctx n) K.tm
abbrev Code (n : Nat) := Scoped policy (ctx n) K.tm
variable {n m : Nat}

def position : {n : Nat} → Fin n → Var (ctx n) K.tm
  | _+1, i => Fin.cases .zero (fun j => .succ (position j)) i

def weakenClosed (n : Nat) (t : Raw 0) : Raw n :=
  rename (emptyRen sig (ctx n)) t

def encode : {n : Nat} → SealedCode.Term n → Raw n
  | _, .var x => .var (position x)
  | _, .sym s => .op (Op.sym s) .nil
  | _, .lam t => .op Op.lam (.cons (encode t) .nil)
  | _, .app f a => .op Op.app (.cons (encode f) (.cons (encode a) .nil))
  | n, .quote t => .op Op.quote (.cons (weakenClosed n (encode t)) .nil)
  | _, .lift t => .op Op.lift (.cons (encode t) .nil)
  | _, .drop t => .op Op.drop (.cons (encode t) .nil)

theorem accepted (t : SealedCode.Term n) : check policy full (encode t) = true := by
  induction t with
  | var | sym => rfl
  | lam t h =>
    change (check policy (under full [K.tm]) (encode t) && true) = true
    rw [under_full, Bool.and_true]
    exact h
  | app f a l r =>
    change (check policy full (encode f) && (check policy full (encode a) && true)) = true
    rw [l, r]; rfl
  | lift t h | drop t h =>
    change (check policy full (encode t) && true) = true
    rw [h]; rfl
  | quote t h =>
    change (check policy shut (weakenClosed _ (encode t)) && true) = true
    rw [Bool.and_true]
    exact map_ok (ρ := emptyRen sig _) (fun _ x _ => nomatch x) _ h

def present (t : SealedCode.Term n) : Code n := ⟨encode t, accepted t⟩

theorem position_injective : ∀ {n}, Function.Injective (@position n)
  | 0 => fun i => nomatch i
  | _+1 => by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro h
    · rfl
    · cases h
    · cases h
    · exact congrArg Fin.succ (position_injective (Var.succ.inj h))

theorem closed_injective (n : Nat) : Function.Injective (weakenClosed n) := by
  intro t u e
  have h := congrArg (strengthenT (emptyCut sig (ctx n))) e
  have undo (z : Raw 0) : strengthenT (emptyCut sig (ctx n)) (weakenClosed n z) = some z :=
    strengthenT_rename (emptyCut sig (ctx n)) z
  exact Option.some.inj ((undo t).symm.trans (h.trans (undo u)))

theorem encode_injective : ∀ {n}, Function.Injective (@encode n) := by
  intro n x
  induction x <;> intro y eq <;> cases y <;>
    simp [encode] at eq ⊢
  all_goals first | assumption | exact position_injective eq | grind [closed_injective]

theorem position_surjective : ∀ n, Function.Surjective (@position n)
  | 0 => fun v => nomatch v
  | k+1 => by
    intro v
    change Var (K.tm :: ctx k) K.tm at v
    cases v with
    | zero => exact ⟨0, rfl⟩
    | succ w =>
      obtain ⟨i, rfl⟩ := position_surjective k w
      exact ⟨i.succ, rfl⟩

private theorem splitTerm {motive : Raw n → Prop} (t : Raw n)
    (var : ∀ v, motive (.var v))
    (op : ∀ (o : Op) args, motive (.op o args)) : motive t :=
  match t with
  | .var v => var v
  | .op o args => op o args

theorem covers (t : Raw n) (ok : check policy full t = true) :
    ∃ src, encode src = t := by
  induction size : termSize t using Nat.strong_induction_on generalizing n t with
  | ind k ih =>
    cases t using splitTerm with
    | var i =>
      obtain ⟨j, rfl⟩ := position_surjective n i
      exact ⟨.var j, rfl⟩
    | op o args =>
      cases o with
      | sym name => cases args; exact ⟨.sym name, rfl⟩
      | lam =>
        match args with
        | .cons a .nil =>
          change (check policy (under full [K.tm]) a && true) = true at ok
          rw [under_full, Bool.and_true] at ok
          obtain ⟨t, rfl⟩ := ih (termSize a) (by simp [termSize, argsSize] at size; omega)
            (n := n+1) a ok rfl
          exact ⟨.lam t, rfl⟩
      | app =>
        match args with
        | .cons f (.cons a .nil) =>
          change (check policy full f && (check policy full a && true)) = true at ok
          simp only [Bool.and_eq_true, and_true] at ok
          simp only [termSize, argsSize] at size
          obtain ⟨t, rfl⟩ := ih _ (by show termSize f < k; omega) (n := n) f ok.1 rfl
          obtain ⟨u, rfl⟩ := ih _ (by show termSize a < k; omega) (n := n) a ok.2 rfl
          exact ⟨.app t u, rfl⟩
      | quote =>
        match args with
        | .cons a .nil =>
          change (check policy shut a && true) = true at ok
          rw [Bool.and_true] at ok
          obtain ⟨z, ⟨eq, good⟩, _⟩ := (sealed_iff policy [] a).mp ok
          have small : termSize z < k := by
            simp only [termSize, argsSize] at size
            have same := congrArg termSize eq
            rw [termSize_rename] at same
            omega
          obtain ⟨t, rfl⟩ := ih _ small (n := 0) z good rfl
          exact ⟨.quote t, by rw [← eq]; rfl⟩
      | lift | drop =>
        match args with
        | .cons a .nil =>
          change (check policy full a && true) = true at ok
          rw [Bool.and_true] at ok
          obtain ⟨t, rfl⟩ := ih (termSize a) (by simp [termSize, argsSize] at size; omega)
            (n := n) a ok rfl
          first | exact ⟨.lift t, rfl⟩ | exact ⟨.drop t, rfl⟩

/-- The entire admitted syntax, not just the image of a generator. -/
noncomputable def presentation (n : Nat) : SealedCode.Term n ≃ Code n :=
  Equiv.ofBijective present
    ⟨fun _ _ h => encode_injective (congrArg Subtype.val h), fun t => by
      obtain ⟨u, h⟩ := covers t.val t.property
      exact ⟨u, Subtype.ext h⟩⟩

theorem rename_closed (ρ : Ren sig (ctx n) (ctx m)) (t : Raw 0) :
    rename ρ (weakenClosed n t) = weakenClosed m t := by
  refine (rename_comp (emptyRen sig (ctx n)) ρ t).trans ?_
  unfold weakenClosed
  congr 1
  funext a v
  exact nomatch v

theorem encode_rename (t : SealedCode.Term n) (ρ : Fin n → Fin m)
    (r : Ren sig (ctx n) (ctx m)) (h : ∀ i, r K.tm (position i) = position (ρ i)) :
    rename r (encode t) = encode (t.rename ρ) := by
  induction t generalizing m with
  | var i => exact congrArg Term.var (h i)
  | sym => rfl
  | quote t _ =>
    change Term.op Op.quote (.cons (rename r (weakenClosed _ (encode t))) .nil) =
      encode (SealedCode.Term.quote t)
    rw [rename_closed]; rfl
  | @lam n t ih =>
    have step : ∀ i : Fin (n+1), liftRen r [K.tm] K.tm (position i) =
        position (SealedCode.Term.liftRen ρ i) := by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg Var.succ (h i)
    exact congrArg (fun v => Term.op (S := sig) (Γ := ctx m) (s := K.tm) Op.lam (.cons v .nil))
      (ih (SealedCode.Term.liftRen ρ) (liftRen r [K.tm]) step)
  | app f a l k =>
    have eq := congrArg₂ (fun x y => Term.op (S := sig) (s := K.tm)
        Op.app (.cons x (.cons y .nil))) (l ρ r h) (k ρ r h)
    exact eq
  | lift t ih =>
    exact congrArg (fun v => Term.op (S := sig) (Γ := ctx m) (s := K.tm) Op.lift (.cons v .nil))
      (ih ρ r h)
  | drop t ih =>
    exact congrArg (fun v => Term.op (S := sig) (Γ := ctx m) (s := K.tm) Op.drop (.cons v .nil))
      (ih ρ r h)

theorem bind_closed (σ : Sub sig (ctx n) (ctx m)) (t : Raw 0) :
    bind σ (weakenClosed n t) = weakenClosed m t := by
  refine (bind_rename (emptyRen sig (ctx n)) σ t).trans ?_
  refine Eq.trans ?_ (bind_var_eq_rename (emptyRen sig (ctx m)) t)
  congr 1
  funext a v
  exact nomatch v

theorem encode_bind (t : SealedCode.Term n) (σ : SealedCode.Term.Sub n m)
    (r : Sub sig (ctx n) (ctx m)) (h : ∀ i, r K.tm (position i) = encode (σ i)) :
    bind r (encode t) = encode (t.subst σ) := by
  induction t generalizing m with
  | var i => exact h i
  | sym => rfl
  | quote t _ =>
    change Term.op Op.quote (.cons (bind r (weakenClosed _ (encode t))) .nil) =
      encode (SealedCode.Term.quote t)
    rw [bind_closed]; rfl
  | @lam n t ih =>
    have step : ∀ i : Fin (n+1), liftSub r [K.tm] K.tm (position i) =
        encode (SealedCode.Term.liftSub σ i) := by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have eq := congrArg (weaken (t := K.tm)) (h i)
        exact eq.trans (encode_rename (σ i) Fin.succ (fun _ x => .succ x) (fun _ => rfl))
    exact congrArg (fun v => Term.op (S := sig) (Γ := ctx m) (s := K.tm) Op.lam (.cons v .nil))
      (ih (SealedCode.Term.liftSub σ) (liftSub r [K.tm]) step)
  | app f a l k =>
    have eq := congrArg₂ (fun x y => Term.op (S := sig) (s := K.tm)
        Op.app (.cons x (.cons y .nil))) (l σ r h) (k σ r h)
    exact eq
  | lift t ih =>
    exact congrArg (fun v => Term.op (S := sig) (Γ := ctx m) (s := K.tm) Op.lift (.cons v .nil))
      (ih σ r h)
  | drop t ih =>
    exact congrArg (fun v => Term.op (S := sig) (Γ := ctx m) (s := K.tm) Op.drop (.cons v .nil))
      (ih σ r h)

theorem instantiate (b : SealedCode.Term (n+1)) (a : SealedCode.Term n) :
    inst (encode b) (encode a) = encode (b.inst a) := by
  apply encode_bind b (SealedCode.Term.single a) (extend (encode a))
  intro i
  cases i using Fin.cases <;> rfl

theorem closed (n : Nat) (t : SealedCode.Term 0) :
    weakenClosed n (encode t) = encode (SealedCode.Term.ofClosed t) :=
  encode_rename t Fin.elim0 (emptyRen sig (ctx n)) (fun i => i.elim0)

/-- A source position smuggled inside a quote cannot be the encoding
of any source term, even when the ordinary sorted tree is well scoped. -/
def capture : Raw 1 := .op Op.quote (.cons (.var .zero) .nil)

theorem no_capture (t : SealedCode.Term 1) : encode t ≠ capture := by
  intro eq
  have yes := accepted t
  rw [eq] at yes
  cases yes

/-- Checking after substitution would miss the original violation:
any closed term fills the illegal slot with a perfectly ordinary name. -/
theorem late_seal (t : SealedCode.Term 0) :
    inst capture (encode t) = encode (SealedCode.Term.quote t : SealedCode.Term 0) := by
  have h := closed 0 t
  rw [SealedCode.Term.ofClosed_zero] at h
  change Term.op (S := sig) (Γ := ctx 0) (s := K.tm) Op.quote (.cons (encode t) .nil) =
    Term.op (S := sig) (Γ := ctx 0) (s := K.tm) Op.quote (.cons (weakenClosed 0 (encode t)) .nil)
  rw [h]

theorem own_binder (n : Nat) :
    check policy full (encode (.quote (.lam (.var 0)) : SealedCode.Term n)) = true :=
  accepted _

/-- A lift is different: its body really does see the caller. -/
theorem lift_moves (x y : SealedCode.Term n) (diff : x ≠ y) :
    let b := encode (.lift (.var 0) : SealedCode.Term (n+1))
    inst b (encode x) ≠ inst b (encode y) := by
  dsimp only
  rw [instantiate, instantiate]
  intro eq
  have same := encode_injective eq
  exact diff (SealedCode.Term.lift.inj same)

end Mettapedia.OSLF.Binding.SealedCodePresentation
