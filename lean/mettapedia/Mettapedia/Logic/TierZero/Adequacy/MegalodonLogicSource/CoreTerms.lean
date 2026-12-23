module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.NamedOperations

/-!
# The terms of the core in a page with further operations

The core is the page without further operations. Each of its operations is one of every page, with the same arguments
(`inclusion`), and so is each of its terms (`included`). The kernel's term for it is the same (`write_included`), and
a plain one equals the simply typed term that it stands for (`shown_included`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Megalodon MathdataKernel
open GuardedPremises (Query)
open FamilyFormation (Equality)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment}

/-- The place of a further operation, when there are none. -/
theorem no_further {k : Nat} (h : k + 4 < (constructors ++ ([] : List (Parametric.Scheme H Constructor))).length) :
    False := Nat.not_lt_of_le (Nat.le_add_left 4 k) h

section
variable {U : Type}

/-- **An operation of the core in a page with further operations**, with the same arguments. -/
def inclusion {Γ : List (Parametric.Ty H U)} : {s : Parametric.Ty H U} → (o : (Ops (noNames [] U)).Op s) →
    Args (Ops (noNames ks U)) ((Ops (noNames [] U)).arity o) Γ → T (noNames ks U) Γ s
  | _, .inr (.mk c), _ => nomatch c
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, h⟩, xs =>
    .op (.inl ⟨.declared ⟨.inl ⟨0, core_lt (by decide)⟩, kernel! τ⟩, kernel! h⟩) (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, h⟩, xs =>
    .op (.inl ⟨.declared ⟨.inl ⟨1, core_lt (by decide)⟩, kernel! τ⟩, kernel! h⟩) (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, τ⟩, h⟩, xs =>
    .op (.inl ⟨.declared ⟨.inl ⟨2, core_lt (by decide)⟩, kernel! τ⟩, kernel! h⟩) (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, h⟩, xs =>
    .op (.inl ⟨.declared ⟨.inl ⟨3, core_lt (by decide)⟩, kernel! τ⟩, kernel! h⟩) (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨_ + 4, h⟩, _⟩, _⟩, _ => (no_further h).elim
  | _, .inl ⟨.declared ⟨.inr i, τ⟩, h⟩, xs => .op (.inl ⟨.declared ⟨.inr i, kernel! τ⟩, kernel! h⟩) (kernel! xs)
  | _, .inl ⟨.lambda a b, h⟩, xs => .op (.inl ⟨.lambda a b, h⟩) xs
  | _, .inl ⟨.multiLambda a b n, h⟩, xs => .op (.inl ⟨.multiLambda a b n, h⟩) xs
  | _, .inl ⟨.substitute a b, h⟩, xs => .op (.inl ⟨.substitute a b, h⟩) xs
  | _, .inl ⟨.collection k a n, h⟩, xs => .op (.inl ⟨.collection k a n, h⟩) xs

mutual
/-- **A term of the core in a page with further operations.** -/
def included : {Γ : List (Parametric.Ty H U)} → {s : Parametric.Ty H U} → T (noNames [] U) Γ s → T (noNames ks U) Γ s
  | _, _, .var x => .var x
  | _, _, .op o xs => inclusion o (includedArgs xs)

def includedArgs : {places : List (List (Parametric.Ty H U) × Parametric.Ty H U)} → {Γ : List (Parametric.Ty H U)} →
    Args (Ops (noNames [] U)) places Γ → Args (Ops (noNames ks U)) places Γ
  | _, _, .nil => .nil
  | _, _, .cons x xs => .cons (included x) (includedArgs xs)
end
end

/-! ## The kernel's term -/

theorem write_inclusion (heads : Heads (noNames ks (Params d))) {Γ : List (Srt d)} : {s : Srt d} →
    (o : (Ops (noNames [] (Params d))).Op s) →
      (xs : Args (Ops (noNames ks (Params d))) ((Ops (noNames [] (Params d))).arity o) Γ) →
        write heads (inclusion o xs) = form (calls []) o (writeArgs heads xs)
  | _, .inr (.mk c), _ => nomatch c
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, _⟩, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, _⟩, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, _⟩, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.declared ⟨.inl ⟨_ + 4, h⟩, _⟩, _⟩, _ => (no_further h).elim
  | _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.lambda _ _, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.multiLambda _ _ _, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.substitute _ _, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.collection _ _ _, rfl⟩, _ => by kernel_rfl

mutual
/-- **The kernel's term for a term of the core is the same on every page.** -/
theorem write_included (heads : Heads (noNames ks (Params d))) : {Γ : List (Srt d)} → {s : Srt d} →
    (t : T (noNames [] (Params d)) Γ s) → write heads (included t) = write (calls []) t
  | _, _, .var _ => rfl
  | _, _, .op o xs => (write_inclusion heads o _).trans (congrArg (form (calls []) o) (writeArgs_included heads xs))

theorem writeArgs_included (heads : Heads (noNames ks (Params d))) : {places : List (List (Srt d) × Srt d)} →
    {Γ : List (Srt d)} → (xs : Args (Ops (noNames [] (Params d))) places Γ) →
      writeArgs heads (includedArgs xs) = writeArgs (calls []) xs
  | _, _, .nil => rfl
  | _, _, .cons x xs => congrArg₂ List.cons (write_included heads x) (writeArgs_included heads xs)
end

/-! ## Equal simply typed terms -/

section
variable {D : Query Judged (noNames ks (Params d)) → Prop} {κ : Written (noNames ks (Params d)) environment}
  (equality : Equality (js := judgments) D)
include equality

theorem shown_inclusion {Γ : List (Srt d)} : {s : Srt d} → (o : (Ops (noNames [] (Params d))).Op s) →
    (∃ as, sortsOf o = some as ∧ ∀ a ∈ as, PlainSort a) →
      {xs : Args (Ops (noNames ks (Params d))) ((Ops (noNames [] (Params d))).arity o) Γ} → {us : List Tm} →
        ShownArgs D κ xs us → Shown D κ (inclusion o xs) (form (calls []) o us)
  | _, .inr (.mk c), _, _, _, _ => nomatch c
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, _, xs, us, h =>
    kernel! ShownArgs.ap (κ := κ) (Γ := Γ) equality (kernel! τ) (xs := kernel! xs) (us := us) (kernel! h)
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, rfl⟩, plain, xs, us, h =>
    kernel! ShownArgs.lam (κ := κ) (Γ := Γ) equality (kernel! τ)
      (kernel! plain_sorts (B := noNames [] (Params d)) (i := ⟨1, core_lt (by decide)⟩) (τ := kernel! τ) (kernel! plain)
        (kernel! A₂)) (xs := kernel! xs) (us := us) (kernel! h)
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, τ⟩, rfl⟩, _, xs, us, h =>
    kernel! ShownArgs.imp (κ := κ) (Γ := Γ) equality (kernel! τ) (xs := kernel! xs) (us := us) (kernel! h)
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, rfl⟩, plain, xs, us, h =>
    kernel! ShownArgs.all (κ := κ) (Γ := Γ) equality (kernel! τ)
      (kernel! plain_sorts (B := noNames [] (Params d)) (i := ⟨3, core_lt (by decide)⟩) (τ := kernel! τ) (kernel! plain)
        (kernel! A₁)) (xs := kernel! xs) (us := us) (kernel! h)
  | _, .inl ⟨.declared ⟨.inl ⟨_ + 4, h⟩, _⟩, _⟩, _, _, _, _ => (no_further h).elim
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.lambda _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.multiLambda _ _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.substitute _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
  | _, .inl ⟨.collection _ _ _, _⟩, ⟨_, found, _⟩, _, _, _ => nomatch found
end

mutual
/-- **A plain term of the core equals, on every page, the simply typed term that it stands for.** -/
theorem shown_included {D : Query Judged (noNames ks (Params d)) → Prop}
    {κ : Written (noNames ks (Params d)) environment} (equality : Equality (js := judgments) D) :
      {Γ : List (Srt d)} → {s : Srt d} → (t : T (noNames [] (Params d)) Γ s) → Plain t →
        Shown D κ (included t) (write (calls []) t)
  | _, _, .var x, _ => .var equality x
  | _, _, .op o xs, plain => shown_inclusion equality o (plain_op.mp plain).1
      (shownArgs_included equality xs (plain_op.mp plain).2)

theorem shownArgs_included {D : Query Judged (noNames ks (Params d)) → Prop}
    {κ : Written (noNames ks (Params d)) environment} (equality : Equality (js := judgments) D) :
      {places : List (List (Srt d) × Srt d)} → {Γ : List (Srt d)} → (xs : Args (Ops (noNames [] (Params d))) places Γ) →
        PlainArgs xs → ShownArgs D κ (includedArgs xs) (writeArgs (calls []) xs)
  | _, _, .nil, _ => .nil
  | _, _, .cons x xs, plain => .cons (shown_included equality x (plain_cons.mp plain).1)
      (shownArgs_included equality xs (plain_cons.mp plain).2)
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
