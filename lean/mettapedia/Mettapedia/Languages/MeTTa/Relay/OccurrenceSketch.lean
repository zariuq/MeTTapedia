module

public import Mettapedia.Languages.MeTTa.Relay.OccurrenceWords
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.RecoverArguments

/-!
# A compressed proof of position

The target supplies the element and list. At a first occurrence
the constructor has no remaining arguments. At a skip it has
exactly one: the recursive result. The size of an expanded proof
counts repeated list suffixes; this is a syntactic cost, not a
memory bound for an implementation that can share them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.OccurrenceSketch

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open MaterialSets.Hypersets (PresentedType)
open MaterialOccurrence OccurrenceWords ConstructorSystem
open ProductRecursion (Plain)

universe u

variable {A : Type u} (a : Plain) (write : A → Plain) (x : A)

theorem entries_bound (xs : List A) :
    3 + 6 * xs.length ≤ nodeCount (entries a write xs) := by
  induction xs with
  | nil =>
    simp only [entries,List.length_nil,nodeCount]
    have := nodeCount_pos a
    omega
  | cons y ys ih =>
    simp only [entries,List.length_cons,nodeCount]
    have := nodeCount_pos a
    have := nodeCount_pos (write y)
    omega

theorem word_bound (xs : List A) (p : Position x xs) :
    3 * (p.val+1) * (2 * xs.length+1) ≤
      nodeCount (word a write x xs p) + 3 * p.val * p.val := by
  have ha := nodeCount_pos a
  have hx := nodeCount_pos (write x)
  induction xs with
  | nil => have := p.property; simp at this
  | cons y ys ih =>
    have tail := entries_bound a write ys
    rcases p with ⟨_|k,h⟩
    · simp only [word,frontTerm,nodeCount,List.length_cons]
      omega
    · have hy := nodeCount_pos (write y)
      have step := ih ⟨k,h⟩
      simp only [word,nextTerm,nodeCount,List.length_cons] at step ⊢
      grind

theorem last_bound {xs : List A} (p : Position x xs) (last : xs.length = p.val+1) :
    3 * xs.length * xs.length + 9 * xs.length ≤ nodeCount (word a write x xs p) + 3 := by
  have cost := word_bound a write x xs p
  rw [last] at cost ⊢
  grind

/-- Attained on lists of zeros in the unary presentation. -/
theorem zeros_cost (n : Nat) :
    nodeCount (entries (.const `Nat) ProductRecursion.numeral (List.replicate n 0)) = 3 + 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,entries,ProductRecursion.numeral,nodeCount,nodeCount,nodeCount,
      nodeCount,nodeCount,nodeCount,ih]
    omega

theorem zeros_sharp (n : Nat) (p : Position 0 (List.replicate n 0)) :
    nodeCount (word (.const `Nat) ProductRecursion.numeral 0 (List.replicate n 0) p) +
      3 * p.val * p.val = 3 * (p.val+1) * (2*n+1) := by
  induction n with
  | zero => have := p.property; simp at this
  | succ n ih =>
    revert p
    rw [List.replicate_succ]
    intro p
    rcases p with ⟨_|k,h⟩
    · simp only [word,frontTerm,nodeCount,ProductRecursion.numeral,zeros_cost]
      omega
    · have step := ih ⟨k,h⟩
      simp only [word,nextTerm,nodeCount,ProductRecursion.numeral,zeros_cost]
      grind

open RecoverArguments TelescopeAbstraction

/-- The selected constructor types are the declared types, not
tables of instructions keyed by constructor labels. -/
def info (i : MaterialFormation.Case source) :=
  openSpine .nil (source.constructors.get i).body

theorem visible_front (j : Fin (info first).length) :
    j ∈ (info first).result.support := by
  revert j
  decide +kernel

theorem visible_skip (j : Fin (info second).length) :
    j ∈ (info second).result.support ↔ j.val ≠ 0 := by
  revert j
  decide +kernel

def build (i : MaterialFormation.Case source) (goal : Plain)
    (xs : Extras (info i).result 0) : Option Plain :=
  (restore (info i).result goal xs).map fun σ =>
    applyClosed (info i).context σ (.const (source.constructors.get i).label)

def automatic : Extras (info first).result 0 :=
  fun i => False.elim (i.property (visible_front i))

theorem head_ok (xs : List A) :
    build first (claim a write x (x :: xs)) automatic = some (frontTerm a write x xs) := by
  let σ : Sub Nat 3 0 := ![entries a write xs,write x,a]
  have ok : restore (info first).result (claim a write x (x::xs)) automatic = some σ := by
    refine (restore_iff _ _ _ _).mpr ⟨?_,?_⟩
    · rfl
    · funext i; exact False.elim (i.property (visible_front i))
  rw [build,ok]; rfl

theorem skip_ok (y : A) (xs : List A) (p : Plain) :
    build second (claim a write x (y::xs)) (fun _ => p) = some (nextTerm a write x y xs p) := by
  let σ : Sub Nat 5 0 := ![p,entries a write xs,write y,write x,a]
  have ok : restore (info second).result (claim a write x (y::xs)) (fun _ => p) = some σ := by
    refine (restore_iff _ _ _ _).mpr ⟨?_,?_⟩
    · rfl
    · funext i
      have slot : i.val.val = 0 := by
        by_contra clash
        exact i.property ((visible_skip i.val).mpr clash)
      have eq : i.val = (⟨0,by decide +kernel⟩ : Fin (info second).length) := Fin.ext slot
      unfold complement
      rw [eq]
      rfl
  rw [build,ok]; rfl

theorem head_requires {y : A} {xs : List A} {t : Plain}
    (ok : build first (claim a write x (y::xs)) automatic = some t) : write x = write y := by
  obtain ⟨σ,found,_⟩ := Option.map_eq_some_iff.mp ok
  change Sub Nat 3 0 at σ
  have matched := ((restore_iff _ _ _ _).mp found).1
  change Tm.app (.app (.app (.const `Occurs) (σ 2)) (σ 1))
      (.app (.app (.app (.const `cons) (σ 2)) (σ 1)) (σ 0)) = _ at matched
  have ux : σ 1 = write x := (Tm.app.inj (Tm.app.inj matched).1).2
  have uy : σ 1 = write y := (Tm.app.inj (Tm.app.inj (Tm.app.inj matched).2).1).2
  exact ux.symm.trans uy

def expand : List A → ℕ → Option Plain
  | [],_ => none
  | y::ys,0 => build first (claim a write x (y::ys)) automatic
  | y::ys,k+1 => do
    let child ← expand ys k
    build second (claim a write x (y::ys)) (fun _ => child)

theorem reconstruct (xs : List A) (p : Position x xs) :
    expand a write x xs p.val = some (word a write x xs p) := by
  induction xs with
  | nil => have := p.property; simp at this
  | cons y ys ih =>
    rcases p with ⟨_|k,h⟩
    · obtain rfl := Option.some.inj (show some y = some x from h)
      exact head_ok a write y ys
    · have step : expand a write x ys k = _ := ih ⟨k,h⟩
      change expand a write x (y::ys) (k+1) = _
      rw [expand,step]
      exact skip_ok a write x y ys (word a write x ys ⟨k,h⟩)

theorem selected (distinct : Function.Injective write)
    {xs : List A} {i : ℕ} {t : Plain} (ok : expand a write x xs i = some t) :
    xs[i]? = some x := by
  induction xs generalizing i t with
  | nil => cases ok
  | cons y ys ih =>
    cases i with
    | zero =>
      have e := distinct (head_requires a write x ok)
      exact congrArg some e.symm
    | succ k =>
      obtain ⟨p,h,_⟩ := Option.bind_eq_some_iff.mp ok
      exact ih h

/-- The arithmetic address, the material position and the spelling
of the witness must all agree. Checking a path is not a search for
an alternative position with the same label. -/
theorem occurrence_iff (distinct : Function.Injective write)
    (D : PresentedType A) (xs : List A) (i : ℕ) (t : Plain) :
    expand a write x xs i = some t ↔
      ∃ w : Member D x xs,
        (graphPositions D x xs w).val = i ∧ term a write x D xs w = t := by
  constructor
  · intro read
    let p : Position x xs := ⟨i,selected a write x distinct read⟩
    let w := (positions D x xs).symm p
    have pos : positions D x xs w = p := (positions D x xs).apply_symm_apply _
    refine ⟨w,congrArg Subtype.val pos,?_⟩
    rw [term,pos]
    exact Option.some.inj ((reconstruct a write x xs p).symm.trans read)
  · rintro ⟨w,rfl,rfl⟩
    exact reconstruct a write x xs (positions D x xs w)

end Mettapedia.Languages.MeTTa.Relay.OccurrenceSketch
