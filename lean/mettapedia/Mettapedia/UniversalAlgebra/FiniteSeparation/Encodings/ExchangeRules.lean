module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.OneVariableIdentities
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.BalancedLaws

/-!
# Two monadic rules that exchange a left and a right inverse

Unary symbols `a, b, f, g`, a point `c`, and the two rules

    g(f(x)) → x          a(b(f(x))) → f(x).

Observations: `O1 : b(c) ≠ c` and `O2 : b(a(c)) ≠ c`. Words are written outermost letter
first, so `b(a(c))` is the word `[b, a]` at `c`.

Five labels are kept apart:

1. **source consequence** — identified in every model (`SourceConsequence`);
2. **named normal-form model** — the syntactic model of words modulo the rules (`synAct`);
3. **named finite image** — a specific finite model (`swapAct` on two points);
4. **some finite separator** — `FinSepU`, an existential over all finite models;
5. **impossibility for every finite model** — `FiniteImpossible`.

Results: neither equation `b(c) = c` nor `b(a(c)) = c` is a source consequence (they
fail in a model on `ℕ`); the syntactic model separates both; the two-point swap model separates `O1`
only; *every* finite model identifies `b(a(c))` with `c` (`g ∘ f = id` makes `f` onto, so
`a ∘ b = id`, so `b` is onto and `b ∘ a = id`); a one-element model collapses both. The same
pattern holds verbatim for the one-variable magma translation (`exchange_magma`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.ExchangeRules

open Magma.BalancedLaws Magma Encodings.OneVariableIdentities GuardedMonoidPresentations
open Relation

inductive XL : Type
  | a | b | f | g
  deriving DecidableEq

/-- The two rules, as words. -/
def XR : List (Rule XL) := [⟨[.g, .f], []⟩, ⟨[.a, .b, .f], [.f]⟩]

def O1 : List XL := [.b]
def O2 : List XL := [.b, .a]

variable {α : Type}

/-- Label 1: identified at every point of every model. -/
def SourceConsequence (R : List (Rule α)) (u v : List α) : Prop :=
  ∀ (D : Type) (act : α → D → D), Models act R → ∀ c, evalW act u c = evalW act v c

/-- Label 5: identified at every point of every finite model. -/
def FiniteImpossible (R : List (Rule α)) (u v : List α) : Prop :=
  ∀ (D : Type) [Finite D] (act : α → D → D), Models act R → ∀ c, evalW act u c = evalW act v c

theorem finSepU_iff_not_impossible (R : List (Rule α)) (u v : List α) :
    FinSepU R u v ↔ ¬ FiniteImpossible R u v := by
  constructor
  · rintro ⟨D, hD, act, c, hR, hne⟩ himp
    exact hne (himp D act hR c)
  · intro h
    simp only [FiniteImpossible, not_forall] at h
    obtain ⟨D, hD, act, hR, c, hne⟩ := h
    exact ⟨D, hD, act, c, hR, hne⟩

theorem models_XR {D : Type} (act : XL → D → D) :
    Models act XR ↔ (∀ x, act .g (act .f x) = x) ∧ (∀ x, act .a (act .b (act .f x)) = act .f x) := by
  simp [Models, XR]

/-! ## Named models -/

/-- A model on `ℕ`: `a` truncated predecessor, `b` successor, `f = g = id`. -/
def natAct : XL → ℕ → ℕ
  | .a => fun n => n - 1
  | .b => fun n => n + 1
  | .f => id
  | .g => id

/-- Two points: `a = b = swap`, `f = g = id`. -/
def swapAct : XL → Bool → Bool
  | .a => not
  | .b => not
  | .f => id
  | .g => id

def unitAct : XL → Unit → Unit := fun _ _ => ()

theorem natAct_models : Models natAct XR := (models_XR natAct).mpr ⟨fun _ => rfl, fun x => by simp [natAct]⟩
theorem swapAct_models : Models swapAct XR := (models_XR swapAct).mpr ⟨fun _ => rfl, fun x => by simp [swapAct]⟩
theorem unitAct_models : Models unitAct XR := (models_XR unitAct).mpr ⟨fun _ => rfl, fun _ => rfl⟩

/-- Neither equation is a source consequence. -/
theorem not_consequence_O1 : ¬ SourceConsequence XR O1 [] := fun h => by
  have := h ℕ natAct natAct_models 0
  simp [O1, natAct] at this

theorem not_consequence_O2 : ¬ SourceConsequence XR O2 [] := fun h => by
  have := h ℕ natAct natAct_models 0
  simp [O2, natAct] at this

/-- The syntactic (normal-form) model separates both observations at the empty word. -/
theorem synAct_separates :
    evalW (synAct XR) O1 (Quot.mk _ []) ≠ evalW (synAct XR) [] (Quot.mk _ []) ∧
    evalW (synAct XR) O2 (Quot.mk _ []) ≠ evalW (synAct XR) [] (Quot.mk _ []) := by
  have key : ∀ u : List XL, Quot.mk (Step XR) u = Quot.mk (Step XR) [] →
      evalW natAct u 0 = 0 := by
    intro u h
    have heq := Quot.eqvGen_exact h
    have : ∀ x y, EqvGen (Step XR) x y → evalW natAct x 0 = evalW natAct y 0 := by
      intro x y hxy
      induction hxy with
      | rel _ _ hs => exact models_step natAct_models hs 0
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    simpa using this _ _ heq
  rw [synAct_evalW, synAct_evalW, synAct_evalW]
  simp only [List.append_nil]
  exact ⟨fun h => by have := key _ h; simp [O1, natAct] at this,
    fun h => by have := key _ h; simp [O2, natAct] at this⟩

/-- The named finite image separates `O1` and identifies `O2` everywhere. -/
theorem swap_separates_O1 : evalW swapAct O1 false ≠ evalW swapAct [] false := by
  simp [O1, swapAct]

theorem swap_identifies_O2 (c : Bool) : evalW swapAct O2 c = evalW swapAct [] c := by
  simp [O2, swapAct]

theorem finSep_O1 : FinSepU XR O1 [] :=
  ⟨Bool, inferInstance, swapAct, false, swapAct_models, swap_separates_O1⟩

/-- Every finite model identifies `b(a(c))` with `c`. -/
theorem impossible_O2 : FiniteImpossible XR O2 [] := by
  intro D _ act h c
  obtain ⟨h1, h2⟩ := (models_XR act).mp h
  have finj : Function.Injective (act .f) := fun x y hxy => by rw [← h1 x, ← h1 y, hxy]
  have fsurj : Function.Surjective (act .f) := Finite.injective_iff_surjective.mp finj
  have hab : ∀ y, act .a (act .b y) = y := fun y => by
    obtain ⟨x, rfl⟩ := fsurj y
    exact h2 x
  have binj : Function.Injective (act .b) := fun x y hxy => by rw [← hab x, ← hab y, hxy]
  obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.mp binj c
  simp [O2, hab]

theorem not_finSep_O2 : ¬ FinSepU XR O2 [] :=
  (finSepU_iff_not_impossible XR O2 []).not.mpr (not_not.mpr impossible_O2)

/-- A one-element model collapses both. -/
theorem unit_collapses : evalW unitAct O1 () = () ∧ evalW unitAct O2 () = () := ⟨rfl, rfl⟩

/-- The signed queries are disequalities. The singleton refutes each
universal disequality, while natAct refutes the corresponding equalities. -/
theorem signed_not_entailed (u : List XL) :
    ¬ ∀ (D : Type) (act : XL → D → D), Models act XR → ∀ c, evalW act u c ≠ c :=
  fun h => h Unit unitAct unitAct_models () (Subsingleton.elim _ _)

/-! ## The same pattern for the one-variable magma translation -/

def xidx : XL → ℕ
  | .a => 0
  | .b => 1
  | .f => 2
  | .g => 3

theorem xidx_injective : Function.Injective xidx := by
  intro x y h
  cases x <;> cases y <;> simp_all [xidx]

theorem xidx_lt (x : XL) : xidx x < 4 := by cases x <;> simp [xidx]

/-- The two translated one-variable identities. -/
def XE : List (MagmaTerm × MagmaTerm) := transRules xidx XR

/-- Exchange case in one binary operation and one variable. `O1` has a finite separator,
`O2` has none, and some (infinite) magma satisfying the identities separates both. -/
theorem exchange_magma :
    FinSepM XE (wordT xidx O1) (.var 0) ∧ ¬ FinSepM XE (wordT xidx O2) (.var 0) ∧
    (∃ (M : Type) (op : M → M → M), MModels op XE ∧ ∃ γ : ℕ → M,
      (wordT xidx O1).eval op γ ≠ (MagmaTerm.var 0).eval op γ ∧
      (wordT xidx O2).eval op γ ≠ (MagmaTerm.var 0).eval op γ) := by
  have hiff := fun u => onevar_iff xidx xidx_injective 4 xidx_lt XR u []
  refine ⟨(hiff O1).mp finSep_O1, fun h => not_finSep_O2 ((hiff O2).mpr h), ?_⟩
  refine ⟨MV ℕ 4, mvOp 4 xidx natAct, mv_models 4 xidx natAct xidx_injective xidx_lt XR
    natAct_models, fun _ => .pt 0, ?_, ?_⟩
  · exact mv_sep 4 xidx natAct xidx_injective xidx_lt (w₁ := O1) (w₂ := []) (by simp [O1, natAct])
  · exact mv_sep 4 xidx natAct xidx_injective xidx_lt (w₁ := O2) (w₂ := []) (by simp [O2, natAct])

/-! ## Near miss: regular but unbalanced -/

open Encodings.OneVariableIdentities in
/-- Dropping balance breaks the equivalence, already for two one-variable laws. -/
theorem balanced_needed :
    ¬ Balanced XE ∧ ¬ Derives XE (wordT xidx O2) (.var 0) ∧ ¬ FinSepM XE (wordT xidx O2) (.var 0) := by
  obtain ⟨-, hno, M, op, hM, γ, -, hsep⟩ := exchange_magma
  refine ⟨?_, fun hd => hsep (sound hd op hM γ), hno⟩
  intro hB
  have := (hB _ (List.mem_cons_self ..)).length_eq
  simp [wordT, shT, rcT, leaves, xidx] at this

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.ExchangeRules
