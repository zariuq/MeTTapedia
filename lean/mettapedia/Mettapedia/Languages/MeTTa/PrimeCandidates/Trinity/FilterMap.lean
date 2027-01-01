module

public import Mathlib.Data.List.Basic
public import Mettapedia.Languages.MeTTa.Relay.GroundedCases
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.MapQuestions

/-!
# Moving a filter across a branching map

A callback offers a finite list of alternatives, each carrying a
value and an ordered trace. The list may be empty. Mapping a list
uses the Cartesian product in source order. Filtering is a pure
total decision. These laws concern completed alternatives, with
no state shared between invocations.

Equality of answer streams and equality of output sets impose
different conditions on callbacks at dropped inputs. Neither is
established just by checking the tests on returned elements.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterMap

abbrev Output (B E : Type) := List B × List E
abbrev Callback (A B E : Type) := A → List (B × List E)

variable {A B E : Type} (f : Callback A B E) (p : A → Bool) (q : B → Bool)

def prepend (b : B × List E) (rest : Output B E) : Output B E :=
  (b.1 :: rest.1, b.2 ++ rest.2)

def run : List A → List (Output B E)
  | [] => [([], [])]
  | x :: xs => (f x).flatMap fun b => (run xs).map (prepend b)

def keep (r : Output B E) : Output B E := (r.1.filter q, r.2)

def after (xs : List A) := (run f xs).map (keep q)

def before (xs : List A) := run f (xs.filter p)

def one (b : B × List E) : Output B E := ([b.1], b.2)

def expand (first rest : List (Output B E)) :=
  first.flatMap fun a => rest.map fun b => (a.1 ++ b.1, a.2 ++ b.2)

theorem run_one (x : A) : run f [x] = (f x).map one := by
  rw [run, run]
  induction f x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, ih]
    simp [prepend, one]

theorem after_one (x : A) : after f q [x] = (f x).map (keep q ∘ one) := by
  rw [after, run_one, List.map_map]

theorem before_one (x : A) :
    before f p [x] = if p x then (f x).map one else [([],[])] := by
  cases h : p x <;> simp [before, h, run_one]
  rfl

theorem after_cons (x : A) (xs : List A) :
    after f q (x::xs) = expand (after f q [x]) (after f q xs) := by
  rw [after_one]
  simp only [after, run, expand, List.map_flatMap, List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro b _
  apply List.map_congr_left
  intro y _
  cases h : q b.1 <;> simp [keep, one, prepend, h]

theorem before_cons (x : A) (xs : List A) :
    before f p (x::xs) = expand (before f p [x]) (before f p xs) := by
  rw [before_one]
  cases h : p x <;> simp [before, h, run, expand, List.flatMap_map, one]
  rfl

theorem local_iff :
    (∀ xs, after f q xs = before f p xs) ↔ ∀ x, after f q [x] = before f p [x] := by
  refine ⟨fun h x => h [x], ?_⟩
  intro localEq xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [after_cons, before_cons, localEq, ih]

def Pointwise : Prop := ∀ x b, b ∈ f x → q b.1 = p x

/-- At each input which the source predicate drops, demand for the
callback disappears. It must have exactly one silent outcome there. -/
theorem ordered :
    (∀ xs, after f q xs = before f p xs) ↔
      Pointwise f p q ∧ ∀ x, p x = false → ∃ b, f x = [(b,[])] := by
  rw [local_iff]
  simp only [before_one, after_one]
  constructor
  · intro test
    constructor
    · intro x b mem
      have eq := test x
      cases h : p x with
      | true =>
        rw [h, ite_eq_left rfl] at eq
        have same := List.map_inj_left.mp eq b mem
        cases e : q b.1 <;> simp [keep, one, e] at same ⊢
      | false =>
        have elem := List.mem_map_of_mem (f := keep q ∘ one) mem
        rw [eq, h] at elem
        cases e : q b.1 <;> simp [keep, one, e] at elem ⊢
    · intro x h
      have eq := test x
      rw [h] at eq
      cases hx : f x with
      | nil => simp [hx] at eq
      | cons a xs =>
        obtain ⟨b,t⟩ := a
        simp [hx, keep, one] at eq
        exact ⟨b,by simp_all⟩
  · rintro ⟨point,dropped⟩ x
    cases h : p x with
    | true =>
      rw [ite_eq_left rfl]
      apply List.map_inj_left.mpr
      intro b mem
      simp [keep, one, point x b mem, h]
    | false =>
      obtain ⟨b,eq⟩ := dropped x h
      have same := point x (b,[]) (by simp [eq])
      change q b = _ at same
      simp [eq, keep, one, same, h]

/-- A set of lists retains the order of the elements in each answer,
but forgets traces, the order of answers and how many times each occurs. -/
def visible (out : List (Output B E)) : Set (List B) := {ys | ∃ t, (ys,t) ∈ out}

theorem visible_expand (x y : List (Output B E)) (zs : List B) :
    zs ∈ visible (expand x y) ↔
      ∃ xs ∈ visible x, ∃ ys ∈ visible y, xs ++ ys = zs := by
  constructor
  · rintro ⟨_,mem⟩
    obtain ⟨a,ma,mb⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,inside,eq⟩ := List.mem_map.mp mb
    exact ⟨a.1, ⟨_,ma⟩, b.1, ⟨_,inside⟩, congrArg Prod.fst eq⟩
  · rintro ⟨a,⟨s,ma⟩,b,⟨t,mb⟩,rfl⟩
    exact ⟨s ++ t, List.mem_flatMap.mpr ⟨_,ma,List.mem_map.mpr ⟨_,mb,rfl⟩⟩⟩

theorem visible_iff :
    (∀ xs, visible (after f q xs) = visible (before f p xs)) ↔
      ∀ x, visible (after f q [x]) = visible (before f p [x]) := by
  refine ⟨fun h x => h [x], ?_⟩
  intro single xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [after_cons, before_cons]
    ext zs
    rw [visible_expand, visible_expand, single, ih]

theorem sets :
    (∀ xs, visible (after f q xs) = visible (before f p xs)) ↔
      Pointwise f p q ∧ ∀ x, p x = false → ∃ b, b ∈ f x := by
  rw [visible_iff]
  simp only [before_one, after_one]
  constructor
  · intro test
    constructor
    · intro x b mem
      have hit : (keep q (one b)).1 ∈ visible ((f x).map (keep q ∘ one)) :=
        ⟨_, List.mem_map.mpr ⟨b,mem,rfl⟩⟩
      rw [test x] at hit
      cases h : p x <;> cases e : q b.1 <;> simp [h, e, visible, keep, one] at hit ⊢
    · intro x no
      have found : [] ∈ visible ((f x).map (keep q ∘ one)) := by
        rw [test x, no]
        exact ⟨[], by simp⟩
      obtain ⟨_,hit⟩ := found
      obtain ⟨b,member,_⟩ := List.mem_map.mp hit
      exact ⟨b,member⟩
  · rintro ⟨point,dropped⟩ x
    cases h : p x with
    | true =>
      rw [ite_eq_left rfl]
      apply congrArg visible
      apply List.map_inj_left.mpr
      intro b mem
      simp [keep, one, point x b mem, h]
    | false =>
      obtain ⟨b,mem⟩ := dropped x h
      ext zs
      constructor
      · rintro ⟨t,hit⟩
        obtain ⟨a,ma,e⟩ := List.mem_map.mp hit
        have eq := congrArg Prod.fst e
        simp [keep, one, point x a ma, h] at eq
        exact ⟨[],by simp [← eq]⟩
      · rintro ⟨t,hit⟩
        simp at hit
        exact ⟨b.2, List.mem_map.mpr ⟨b,mem,by simp [keep, one, point x b mem, h,hit.1]⟩⟩

def values (xs : List (Output B E)) := xs.map Prod.fst

theorem values_expand (x y : List (Output B E)) :
    values (expand x y) = (values x).flatMap fun a => (values y).map (a ++ ·) := by
  simp [expand, values, List.map_flatMap, List.flatMap_map, Function.comp_def]

/-- Requiring only a permutation of the answers for every input already
forces the same ordered lists here. Testing a singleton detects any
incorrect multiplicity at a skipped callback. -/
theorem bag_requires :
    (∀ xs, (values (after f q xs)).Perm (values (before f p xs))) →
      Pointwise f p q ∧ ∀ x, p x = false → (f x).length = 1 := by
  intro valid
  constructor
  · apply ((sets f p q).mp ?_).1
    intro xs
    ext ys
    have mem (r : List (Output B E)) : ys ∈ visible r ↔ ys ∈ values r := by
      simp [values, visible, List.mem_map]
    rw [mem,mem]
    exact (valid xs).mem_iff
  · intro x no
    have same := (valid [x]).length_eq
    simpa [values, after_one, before_one, no] using same

theorem condition_suffices (point : Pointwise f p q)
    (single : ∀ x, p x = false → (f x).length = 1) :
    ∀ xs, values (after f q xs) = values (before f p xs) := by
  have step (x : A) : values (after f q [x]) = values (before f p [x]) := by
    rw [after_one, before_one]
    cases h : p x with
    | true =>
      rw [ite_eq_left rfl]
      apply congrArg values
      apply List.map_inj_left.mpr
      intro b mem
      simp [keep, one, point x b mem, h]
    | false =>
      obtain ⟨b,eq⟩ := List.length_eq_one_iff.mp (single x h)
      have same := point x b (by simp [eq])
      simp [eq, values, keep, one, same, h]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [after_cons, before_cons, values_expand, values_expand, step, ih]

theorem ordered_values :
    (∀ xs, values (after f q xs) = values (before f p xs)) ↔
      Pointwise f p q ∧ ∀ x, p x = false → (f x).length = 1 :=
  ⟨fun h => bag_requires f p q (fun xs => by rw [h]),
   fun h => condition_suffices f p q h.1 h.2⟩

theorem bag :
    (∀ xs, (values (after f q xs)).Perm (values (before f p xs))) ↔
      Pointwise f p q ∧ ∀ x, p x = false → (f x).length = 1 :=
  ⟨bag_requires f p q, fun h xs => by rw [(ordered_values f p q).mpr h xs]⟩

/-- The familiar total, pure case. -/
theorem pure_map (g : A → B) :
    (∀ xs : List A, (xs.map g).filter q = (xs.filter p).map g) ↔
      ∀ x, q (g x) = p x := by
  constructor
  · intro all x
    have eq := all [x]
    cases h : p x <;> cases e : q (g x) <;> simp [h,e] at eq ⊢
  · intro point xs
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp [point, ih, h]

theorem shift (k : ℕ) :
    ∀ xs : List ℕ,
      (xs.map Nat.succ).filter (fun x => decide (k+1 < x)) =
        (xs.filter (fun x => decide (k < x))).map Nat.succ :=
  (pure_map ..).mpr fun _ => by simp

open Mettapedia.Languages.MeTTa.Relay.GroundedCases in
/-- Moving a strict bound past an additive callback determines the
new bound uniquely. The callback may offer several answers with traces.
On discarded inputs exactly one answer with no trace is necessary.
Every input must offer an answer to identify the boundary this way. -/
theorem move_cut (g : Callback ℕ ℕ E) (k amount target : ℕ)
    (total : ∀ x, ∃ b, b ∈ g x)
    (add : ∀ x b, b ∈ g x → b.1 = x + amount) :
    (∀ xs, after g (cut false target) xs = before g (cut false k) xs) ↔
      target = k + amount ∧ ∀ x, x ≤ k → g x = [(x + amount, [])] := by
  rw [ordered, ← cut_translation]
  constructor
  · rintro ⟨point, silent⟩
    constructor
    · intro x
      obtain ⟨b,mem⟩ := total x
      rw [← add x b mem]
      exact point x b mem
    · intro x le
      obtain ⟨b,one⟩ := silent x (by simp [cut_spec, Nat.not_lt.mpr le])
      have value : b = x + amount := add x (b,[]) (by simp [one])
      rw [one,value]
  · rintro ⟨test, silent⟩
    constructor
    · intro x b mem
      rw [add x b mem, test]
    · intro x dropped
      refine ⟨_, silent x ?_⟩
      by_contra! less
      simp [cut_spec, less] at dropped

section Controls

def duplicate (x : Bool) : List (Bool × List Unit) := [(x,[]), (x,[])]

theorem duplicates :
    (∀ xs, visible (after duplicate id xs) = visible (before duplicate id xs)) ∧
    ¬(∀ xs, (values (after duplicate id xs)).Perm (values (before duplicate id xs))) := by
  constructor
  · apply (sets ..).mpr
    simp [Pointwise, duplicate]
  · intro all
    have wrong := ((bag ..).mp all).2 false rfl
    contradiction

def writing (x : Bool) : List (Bool × List Bool) := [(x,[x])]

theorem skipped_effect :
    (∀ xs, values (after writing id xs) = values (before writing id xs)) ∧
    ¬(∀ xs, after writing id xs = before writing id xs) := by
  constructor
  · apply (ordered_values ..).mpr
    simp [Pointwise, writing]
  · intro all
    obtain ⟨_,wrong⟩ := ((ordered ..).mp all).2 false rfl
    simp [writing] at wrong

theorem missing :
    let fail : Callback Bool Bool Unit := fun _ => []
    Pointwise fail id id ∧ ¬(∀ xs, visible (after fail id xs) = visible (before fail id xs)) := by
  intro fail
  constructor
  · simp [Pointwise, fail]
  · intro all
    obtain ⟨_,wrong⟩ := ((sets ..).mp all).2 false rfl
    exact List.not_mem_nil wrong

end Controls

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterMap
