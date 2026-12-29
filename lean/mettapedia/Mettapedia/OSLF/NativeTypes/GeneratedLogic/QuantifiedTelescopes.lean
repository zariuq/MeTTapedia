module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedSelectors
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedEvidence

/-!
# Selector laws over dependent tuples of arbitrary finite arity

The domain of each later slot may depend on all earlier values. Guarded
quantification elaborates to the same graded laws as other observations.
The operation graph and its specification remain independent. A selector
has to supply an output class on every admissible tuple, own that choice
uniquely and meet the specification for every admitted representative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {Y : Type v} {S : Reading X} {U : Reading Y} {n : ℕ}

/-- A declaration order. The newest slot has index zero. -/
inductive Telescope : ℕ → Type where
  | empty : Telescope 0
  | bind {n : ℕ} (args : Telescope n) (sort : TypeExpr)
      (condition : Option (Law (n+1)) := none) : Telescope (n+1)

namespace Telescope

def accepts (S : Reading X) : {n : ℕ} → Telescope n → Tuple X n → Prop
  | _,.empty,_ => True
  | _,.bind args sort guard,v =>
    accepts S args (fun i => v i.succ) ∧ S.eligible sort (v 0) ∧
      ∀ p ∈ guard, S.holds p v

def close : {n : ℕ} → Telescope n → Law n → Law 0
  | _,.empty,p => p
  | _,.bind args sort none,p => close args (.allOf sort p)
  | _,.bind args sort (some g),p => close args (.allWithin sort g p)

abbrev Inputs (S : Reading X) (T : Telescope n) := {v : Tuple X n // T.accepts S v}

theorem extend_iff (T : Telescope n) (t : TypeExpr) (g : Option (Law (n+1)))
    (v : Tuple X n) (x : X) :
    (T.bind t g).accepts S (extend v x) ↔
      T.accepts S v ∧ S.eligible t x ∧ ∀ p ∈ g, S.holds p (extend v x) := by
  simp only [accepts, extend_zero, extend_succ]

theorem rebuild (v : Tuple X (n+1)) :
    extend (fun i : Fin n => v i.succ) (v 0) = v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact extend_succ _ _ _

theorem close_iff (T : Telescope n) (p : Law n) :
    S.valid (T.close p) ↔ ∀ v, T.accepts S v → S.holds p v := by
  induction T with
  | empty =>
    exact ⟨fun h v _ => (Subsingleton.elim (Quantified.empty : Tuple X 0) v) ▸ h,
      fun h => h _ trivial⟩
  | bind T t g ih =>
    cases g with
    | none =>
      rw [close,ih]
      constructor
      · intro all v ok
        have h := Reading.holds_all.mp (all _ ok.1) (v 0) ok.2.1
        rwa [rebuild] at h
      · exact fun all v ok => Reading.holds_all.mpr fun x eligible =>
          all _ ((extend_iff T t none v x).mpr ⟨ok, eligible, by simp⟩)
    | some g =>
      rw [close,ih]
      constructor
      · intro all v ok
        have h := Reading.holds_allWithin.mp (all _ ok.1) (v 0) ok.2.1
        rw [rebuild] at h
        exact h (ok.2.2 g rfl)
      · exact fun all v ok => Reading.holds_allWithin.mpr fun x eligible guard =>
          all _ ((extend_iff T t (some g) v x).mpr
            ⟨ok, eligible, by simpa using guard⟩)

def Copies (sort : TypeExpr) : (n : ℕ) → Telescope n
  | 0 => .empty
  | n+1 => (Copies sort n).bind sort

theorem copies_iff (sort : TypeExpr) (v : Tuple X n) :
    (Copies sort n).accepts S v ↔ ∀ i, S.eligible sort (v i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ n ih =>
    rw [Copies,accepts,ih]
    constructor
    · rintro ⟨tail,head,_⟩ i
      cases i using Fin.cases with
      | zero => exact head
      | succ i => exact tail i
    · intro all
      exact ⟨fun i => all i.succ, all 0, by simp⟩

abbrev Outputs (S : Reading X) (B : TypeExpr) (graph : Law (n+1)) (v : Tuple X n) :=
  {y : X // S.eligible B y ∧ S.holds graph (extend v y)}

abbrev Section (S : Reading X) (T : Telescope n) (B : TypeExpr) (graph : Law (n+1)) :=
  (v : Inputs S T) → Outputs S B graph v.val

def selector (T : Telescope n) (B : TypeExpr) (graph spec : Law (n+1)) : Law 0 :=
  T.close ((Law.unique B graph).both (Law.allWithin B graph spec))

variable {T : Telescope n} {B : TypeExpr} {graph spec : Law (n+1)}

theorem selector_iff :
    S.valid (T.selector B graph spec) ↔
      ∀ v : Inputs S T, Nonempty (Outputs S B graph v.val) ∧
        (∀ y z : Outputs S B graph v.val, S.same y.val z.val) ∧
        (∀ y : Outputs S B graph v.val, S.holds spec (extend v.val y.val)) := by
  rw [selector, close_iff]
  constructor
  · intro h v
    obtain ⟨unique,meets⟩ := h v.val v.property
    obtain ⟨⟨y,hy⟩,one⟩ := Reading.holds_unique.mp unique
    exact ⟨⟨⟨y,hy⟩⟩,fun y z => one _ y.property.1 y.property.2 _ z.property.1 z.property.2,
      fun y => Reading.holds_allWithin.mp meets _ y.property.1 y.property.2⟩
  · intro h v domain
    obtain ⟨⟨y⟩,one,meets⟩ := h ⟨v,domain⟩
    exact ⟨Reading.holds_unique.mpr ⟨⟨y.val,y.property⟩,
      fun y hy gy z hz gz => one ⟨y,hy,gy⟩ ⟨z,hz,gz⟩⟩,
      Reading.holds_allWithin.mpr fun z hz gz => meets ⟨z,hz,gz⟩⟩

/-- A dependent section with one result class, including when many listed
representatives supply the same answer. Compliance ranges over the fibre. -/
theorem selector_section (equiv : Equivalence S.same) :
    S.valid (T.selector B graph spec) ↔
      ∃ f : Section S T B graph, ∀ v (y : Outputs S B graph v.val),
        S.same (f v).val y.val ∧ S.holds spec (extend v.val y.val) := by
  rw [selector_iff]
  constructor
  · intro h
    let f : Section S T B graph := fun v => Classical.choice (h v).1
    exact ⟨f, fun v y => ⟨(h v).2.1 _ _, (h v).2.2 _⟩⟩
  · rintro ⟨f,h⟩ v
    exact ⟨⟨f v⟩, fun y z => equiv.trans (equiv.symm (h v y).1) (h v z).1,
      fun y => (h v y).2⟩

theorem selector_transport {R : X → Y → Prop} (h : Interpretation S U unrestricted R)
    (T : Telescope n) (B : TypeExpr) (graph spec : Law (n+1)) :
    S.valid (T.selector B graph spec) ↔ U.valid (T.selector B graph spec) :=
  h.valid (uses_all _)

end Telescope

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

