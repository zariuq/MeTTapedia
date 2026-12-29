module

public import Mettapedia.OSLF.Framework.WMCalculusProductMorphisms

/-!
# Counting interpretations under relabelling and multiplicity scaling

Any permutation of query names and any common natural multiplier act
naturally on the entire supported context functor, including overlap and
forgetting. Conversely the effect on evidence, states and overlap is forced
at every transported query. For a nonzero multiplier the query map must be
injective, and scope membership is preserved and reflected there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.WMCalculusProducts

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.Syntactic
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.WMCalculusSupportedContextCategory
open Mettapedia.OSLF.Framework.WMCalculusCombinedIntrinsicTransport (CombinedSignature)
open Mettapedia.OSLF.Framework.WMCalculusCombinedConcreteReading
open Mettapedia.OSLF.Framework.WMCalculusCombinedFirstOrderSemantics

variable {State Query Ev Ov Scope State' Query' Ev' Ov' Scope' : Type}
  {Γ : Ctx CombinedSignature} {s : TypeExpr} {t : Term CombinedSignature Γ s}

namespace Counting

abbrev Value := Carrier CountState String Nat Nat CountScope
abbrev Endomorphism := ConstructorMap countingCombined countingCombined

/-- Extend the five carrier maps to the typing universe. Undeclared
sorts have empty carrier and contribute no extra degrees of freedom. -/
def maps (state : CountState → CountState) (query : String → String)
    (evidence overlap : ℕ → ℕ) (scope : CountScope → CountScope) :
    (r : TypeExpr) → Value r → Value r := by
  intro r
  cases r with
  | base name =>
    simp only [Value, Carrier]
    split
    · exact state
    split
    · exact query
    split
    · exact evidence
    split
    · exact overlap
    split
    · exact scope
    exact PEmpty.elim
  | _ => exact PEmpty.elim

theorem ext_app {f g : (r : TypeExpr) → Value r → Value r}
    (state : f StateSort = g StateSort) (query : f QuerySort = g QuerySort)
    (evidence : f EvidenceSort = g EvidenceSort)
    (overlap : f OverlapSort = g OverlapSort) (scope : f ScopeSort = g ScopeSort) : f = g := by
  funext r
  cases r with
  | base name =>
    by_cases h : name = "State"
    · subst name; exact state
    by_cases i : name = "Query"
    · subst name; exact query
    by_cases j : name = "BinaryEvidence"
    · subst name; exact evidence
    by_cases k : name = "Overlap"
    · subst name; exact overlap
    by_cases l : name = "Scope"
    · subst name; exact scope
    funext x
    simp [Value, Carrier, h, i, j, k, l] at x
    exact PEmpty.elim x
  | _ => funext x; exact PEmpty.elim x

def scale (e : Equiv.Perm String) (d : ℕ) : Endomorphism where
  app := maps (fun x q => d * x (e.symm q)) e (d * ·) (d * ·) (fun k q => k (e.symm q))
  revise x y := by
    funext q
    exact Nat.mul_add d _ _
  extract x q := by
    change d * x q = d * x (e.symm (e q))
    rw [e.symm_apply_apply]
  combine x y := Nat.mul_add d x y
  zero := Nat.mul_zero d
  merge x y := by
    funext q
    change d * max (x (e.symm q)) (y (e.symm q)) =
      max (d * x (e.symm q)) (d * y (e.symm q))
    exact (show Monotone (d * ·) from fun _ _ h => Nat.mul_le_mul_left d h).map_max
  factor x y q := by
    change d * min (x q) (y q) =
      min (d * x (e.symm (e q))) (d * y (e.symm (e q)))
    rw [e.symm_apply_apply]
    exact (show Monotone (d * ·) from fun _ _ h => Nat.mul_le_mul_left d h).map_min
  correct x y i := by
    change d * (x + y - i) = d * x + d * y - d * i
    rw [Nat.mul_sub, Nat.mul_add]
  forget k x := by
    funext q
    change d * (if k (e.symm q) then 0 else x (e.symm q)) =
      if k (e.symm q) then 0 else d * x (e.symm q)
    split
    · exact Nat.mul_zero _
    · rfl

variable (f : Endomorphism)

def multiplier : ℕ := f.app EvidenceSort (1 : ℕ)

theorem evidence (n : ℕ) : f.app EvidenceSort n = multiplier f * n := by
  induction n with
  | zero => exact f.zero
  | succ n ih =>
    have step : f.app EvidenceSort (n + 1) = (show ℕ from f.app EvidenceSort n) + multiplier f :=
      f.combine n 1
    rw [step, ih, Nat.mul_succ]

theorem state (x : CountState) (q : String) :
    f.app StateSort x (f.app QuerySort q) = multiplier f * x q :=
  (f.extract x q).symm.trans (evidence f _)

theorem overlap (n : ℕ) : f.app OverlapSort n = multiplier f * n := by
  let x : CountState := fun _ => n
  have eq : f.app OverlapSort (min (α := ℕ) n n) =
      min (α := ℕ) (f.app StateSort x (f.app QuerySort "")) (f.app StateSort x (f.app QuerySort "")) :=
    f.factor x x ""
  rw [min_self, min_self, state] at eq
  exact eq

theorem queries_injective (live : multiplier f ≠ 0) :
    Function.Injective (f.app QuerySort) := by
  intro q q' h
  change String at q q'
  by_contra e
  let x : CountState := fun k => if q = k then 1 else 0
  have eq := (state f x q).symm.trans
    ((congrArg (f.app StateSort x) h).trans (state f x q'))
  simp [x, e, live] at eq

theorem scope (live : multiplier f ≠ 0) (k : CountScope) (q : String) :
    f.app ScopeSort k (f.app QuerySort q) = k q := by
  let x : CountState := fun _ => 1
  have eq := congrFun (f.forget k x) (f.app QuerySort q)
  change f.app StateSort (countingCombined.forget k x) (f.app QuerySort q) =
    if f.app ScopeSort k (f.app QuerySort q) then 0 else f.app StateSort x (f.app QuerySort q) at eq
  rw [state, state] at eq
  change multiplier f * (if k q then 0 else 1) =
    if f.app ScopeSort k (f.app QuerySort q) then 0 else multiplier f * 1 at eq
  cases h : k q <;> cases g : f.app ScopeSort k (f.app QuerySort q) <;>
    simp_all

/-- Among maps covering the target queries, the nonzero ones are exhausted
by relabelling and uniform scaling. -/
theorem classified (live : multiplier f ≠ 0) (e : Equiv.Perm String)
    (effect : f.app QuerySort = e) : f = scale e (multiplier f) := by
  apply ConstructorMap.ext
  apply ext_app
  · funext x q
    have eq := state f x (e.symm q)
    rw [effect, e.apply_symm_apply] at eq
    exact eq
  · exact effect
  · exact funext (evidence f)
  · exact funext (overlap f)
  · funext k q
    have eq := scope f live k (e.symm q)
    rw [effect, e.apply_symm_apply] at eq
    exact eq

theorem normal_form (live : multiplier f ≠ 0) (cover : Function.Surjective (f.app QuerySort)) :
    ∃! e : Equiv.Perm String, f = scale e (multiplier f) := by
  let e : Equiv.Perm String := Equiv.ofBijective _ ⟨queries_injective f live, cover⟩
  refine ⟨e, classified f live e rfl, ?_⟩
  intro d hd
  exact Equiv.ext fun q => (congrArg (fun g : Endomorphism => g.app QuerySort q) hd).symm

end Counting

end Mettapedia.OSLF.Framework.WMCalculusProducts

