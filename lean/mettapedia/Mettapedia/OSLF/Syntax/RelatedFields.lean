module

public import Mettapedia.OSLF.Syntax.DisplayedFields

/-!
# Comparing two interpretations, including under local binders

A relation between two sorts of values can be a type of correspondences,
not just a truth value. An operation preserves it when corresponding
fields yield corresponding results. At a binder this is a pointwise
premise over all related substitutions, not equality of functions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.TypeModel.Related

open FieldScopes Displayed

universe u v w

variable {S : Signature} {P : Policy S} {Γ : Ctx S} {s : S.Srt}
  {M : TypeModel.{u} S} {N : TypeModel.{v} S}

abbrev Relation (M : TypeModel.{u} S) (N : TypeModel.{v} S) :=
  (s : S.Srt) → M.value s → N.value s → Sort w

variable (R : Relation M N)

abbrev Agree (ρ : Valuation M.value Γ) (σ : Valuation N.value Γ) :=
  ∀ s (x : Var Γ s), R s (ρ s x) (σ s x)

def cut {ρ : Valuation M.value Γ} {σ : Valuation N.value Γ} (h : Agree R ρ σ) :
    (c : Bool) → Agree R (ambient ρ c) (ambient σ c)
  | false => h
  | true => fun _ x => nomatch x

def extendBoth {ρ : Valuation M.value Γ} {σ : Valuation N.value Γ} (h : Agree R ρ σ) :
    ∀ {bs : Ctx S} {β : Valuation M.value bs} {γ : Valuation N.value bs},
      Agree R β γ → Agree R (β.append ρ) (γ.append σ)
  | [], _, _, _, _, x => h _ x
  | _ :: _, _, _, e, _, .zero => e _ .zero
  | _ :: bs, β, γ, e, _, .succ i =>
    extendBoth h (bs := bs) (β := fun a v => β a (.succ v))
      (γ := fun a v => γ a (.succ v)) (fun a v => e a (.succ v)) _ i

abbrev Synchronized {as : List (MetaArity S)}
    (left : ArgumentValues M.value as) (right : ArgumentValues N.value as) :=
  ∀ a (i : Var as a) (β : Valuation M.value a.1) (γ : Valuation N.value a.1),
    Agree R β γ → R a.2 (field left a i β) (field right a i γ)

abbrev Compatible :=
  ∀ {s : S.Srt} (op : S.Op s)
    (left : ArgumentValues M.value (S.arity op)) (right : ArgumentValues N.value (S.arity op)),
    Synchronized R left right → R s (M.operation op left) (N.operation op right)

abbrev Compare (t : Scoped P Γ s) :=
  ∀ (ρ : Valuation M.value Γ) (σ : Valuation N.value Γ),
    Agree R ρ σ → R s (M.eval t.val ρ) (N.eval t.val σ)

def compareVar (x : Var Γ s) : Compare (P := P) R (Scoped.var x) :=
  fun ρ σ h => by
    change R s (M.eval (.var x) ρ) (N.eval (.var x) σ)
    rw [M.eval_var, N.eval_var]
    exact h s x

variable (compatible : Compatible R)

def compareNode (op : S.Op s) (xs : Fields P Γ op)
    (ih : ∀ a i, Compare R (xs a i)) : Compare R (node op xs) :=
  fun ρ σ h => compatible op (M.evalArgs (pack xs) ρ) (N.evalArgs (pack xs) σ)
    fun a i β γ e => by
      rw [packed_eval, packed_eval]
      exact ih a i _ _ (extendBoth R (cut R h (P op (ordinal i))) e)

/-- Fundamental comparison for the existing interpretations. -/
def compare (t : Scoped P Γ s) : Compare R t :=
  eliminate (fun t => Compare R t) (compareVar R) (compareNode R compatible) t

def closed (t : Scoped P [] s) :
    R s (M.eval t.val Valuation.nil) (N.eval t.val Valuation.nil) :=
  compare R compatible t Valuation.nil Valuation.nil (fun _ x => nomatch x)

end Mettapedia.OSLF.Binding.TypeModel.Related
