module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Triangle

/-!
# What observations determine a list map?

Consider finite lists and a total function. The caller supplies d for
a missing input position and uses f d at a missing output position.
The position observer can ask about every d and index. In contrast
a predicate observer asks whether a property holds everywhere.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.MapQuestions

open Mettapedia.Computability.ComputationalTrinity

variable {A B : Type} {f g : A → B} {xs : List A} {ys : List B}

def lookup (d : A) : Nat → List A → A
  | _, [] => d
  | 0, x :: _ => x
  | i+1, _ :: ts => lookup d i ts

def Positions (f : A → B) (xs : List A) (ys : List B) : Prop :=
  ∀ d i, lookup (f d) i ys = f (lookup d i xs)

theorem mapped (f : A → B) (xs : List A) : Positions f xs (xs.map f) := by
  intro d i
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons x ts ih => cases i <;> simp [lookup, ih]

theorem determine (atIndex : Positions f xs ys) (count : ys.length = xs.length) :
    ys = xs.map f := by
  induction xs generalizing ys with
  | nil => simpa using count
  | cons x ts ih =>
    cases ys with
    | nil => simp at count
    | cons y us =>
      have first : y = f x := atIndex x 0
      have later : Positions f ts us := fun d i => atIndex d (i+1)
      exact congrArg₂ List.cons first (ih later (Nat.succ.inj count))

theorem specification :
    (Positions f xs ys ∧ ys.length = xs.length) ↔ ys = xs.map f := by
  exact ⟨fun h => determine h.1 h.2, fun eq => eq.symm ▸ ⟨mapped f xs, List.length_map f⟩⟩

/-- This condition includes the possibility that either type is empty.
It does not require the caller to exhibit two distinct elements. -/
theorem positions_alone :
    (∀ x y, Positions f x y → y = x.map f) ↔ ¬∃ b, ∀ a, f a = b := by
  constructor
  · rintro complete ⟨b, all⟩
    have wrong : Positions f [] [b] := by
      intro d i
      cases i <;> simp [lookup, all]
    exact List.cons_ne_nil b [] (complete [] [b] wrong)
  · intro nonconstant x y atIndex
    induction x generalizing y with
    | nil =>
      cases y with
      | nil => rfl
      | cons b us => exact (nonconstant ⟨b, fun a => (atIndex a 0).symm⟩).elim
    | cons a ts ih =>
      cases y with
      | nil => exact (nonconstant ⟨f a, fun d => atIndex d 0⟩).elim
      | cons b us => exact congrArg₂ List.cons (atIndex a 0) (ih us (fun d i => atIndex d (i+1)))

def Every (P : A → Prop) (xs : List A) := ∀ a ∈ xs, P a

/-- The pointwise condition is recoverable on singleton lists. -/
theorem lift_iff (P : A → Prop) (Q : B → Prop) :
    (∀ input, Every P input → Every Q (input.map f)) ↔ ∀ a, P a → Q (f a) := by
  constructor
  · intro send a pa
    exact send [a] (by simpa [Every]) (f a) (by simp)
  · intro send input good b member
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
    exact send a (good a ha)

/-- For an unknown candidate output, passing every such test
characterizes one inclusion. It does not ensure coverage. -/
theorem universal_tests :
    (∀ (P : A → Prop) (Q : B → Prop), (∀ a, P a → Q (f a)) → Every P xs → Every Q ys) ↔
      {b | b ∈ ys} ⊆ f '' {a | a ∈ xs} := by
  constructor
  · intro valid b hb
    exact valid (· ∈ xs) (fun y => y ∈ f '' {a | a ∈ xs})
      (fun a ha => ⟨a, ha, rfl⟩) (fun _ ha => ha) b hb
  · intro incl P Q send good b hb
    obtain ⟨a, ha, rfl⟩ := incl hb
    exact send a (good a ha)

/-- Truth of every unary predicate forgets order and multiplicity,
and retains the entire support. -/
theorem tests_iff (left right : List B) :
    (∀ P, Every P left ↔ Every P right) ↔ {b | b ∈ left} = {b | b ∈ right} := by
  constructor
  · intro h
    exact Set.Subset.antisymm
      (fun b hb => (h (· ∈ right)).mpr (fun _ hx => hx) b hb)
      (fun b hb => (h (· ∈ left)).mp (fun _ hx => hx) b hb)
  · intro h P
    have same : ∀ b, b ∈ left ↔ b ∈ right := fun b => Set.ext_iff.mp h b
    simp only [Every, same]

section Visits

/-- Store the delivered prefix in reverse order. A visit inspects
one input at a time. Repeated inputs are distinct occurrences. -/
structure Page (A B : Type) where
  doneRev : List B
  pending : List A

def start (B : Type) (xs : List A) : Page A B := ⟨[], xs⟩

def advance (f : A → B) : Nat → Page A B → Page A B
  | 0, p => p
  | _+1, ⟨acc, []⟩ => ⟨acc, []⟩
  | fuel+1, ⟨acc, a :: tail⟩ => advance f fuel ⟨f a :: acc, tail⟩

theorem visit (f : A → B) (fuel : Nat) (p : Page A B) :
    (advance f fuel p).doneRev.reverse = p.doneRev.reverse ++ (p.pending.take fuel).map f ∧
    (advance f fuel p).pending = p.pending.drop fuel := by
  induction fuel generalizing p with
  | zero => simp [advance]
  | succ fuel ih =>
    obtain ⟨acc, _ | ⟨a, ts⟩⟩ := p
    · simp [advance]
    · simpa [advance] using ih ⟨f a :: acc, ts⟩

theorem more (f : A → B) (i j : Nat) (p : Page A B) :
    advance f j (advance f i p) = advance f (i + j) p := by
  induction i generalizing p with
  | zero => simp [advance]
  | succ i ih =>
    rw [Nat.succ_add]
    obtain ⟨acc, _ | ⟨a, ts⟩⟩ := p
    · cases j <;> rfl
    · exact ih ⟨f a :: acc, ts⟩

/-- Editing the function before resumption agrees with a fresh visit
exactly when no delivered occurrence changes. Nothing is required of
the pending inputs. -/
theorem reuse (f g : A → B) (xs : List A) (i j : Nat) :
    advance g j (advance f i (start B xs)) = advance g (i + j) (start B xs) ↔
      ∀ a ∈ xs.take i, f a = g a := by
  rw [← more]
  have same {u v : Page A B} : u = v ↔
      u.doneRev.reverse = v.doneRev.reverse ∧ u.pending = v.pending := by
    cases u
    cases v
    simp
  have output (h : A → B) (fuel : Nat) (p : Page A B) := (visit h fuel p).1
  have rest (h : A → B) (fuel : Nat) (p : Page A B) := (visit h fuel p).2
  rw [same]
  simp [output, rest, start, -List.map_take, List.map_inj_left]

/-- A request keeps its original input and stopping point. -/
structure Request (A : Type) where
  input : List A
  fuel : Nat

structure Checked (f : A → B) where
  selected : List A
  result : List B
  count : result.length = selected.length
  reads : Positions f selected result

def check (f : A → B) (q : Request A) : Checked f :=
  let p := advance f q.fuel (start B q.input)
  have read : p.doneRev.reverse = (q.input.take q.fuel).map f := by
    simpa [p, start] using (visit f q.fuel (start B q.input)).1
  ⟨q.input.take q.fuel, p.doneRev.reverse, (specification.mpr read).2, (specification.mpr read).1⟩

def observe (c : Checked f) : Set B := {b | b ∈ c.result}

def direct (f : A → B) (q : Request A) : Set B := f '' {a | a ∈ q.input.take q.fuel}

theorem agrees (f : A → B) (q : Request A) : observe (check f q) = direct f q := by
  ext b
  change b ∈ (check f q).result ↔ _
  rw [determine (check f q).reads (check f q).count, List.mem_map]
  rfl

def comparison (f : A → B) : Comparison.{0,0,0} Closed :=
  triangleOfThree (check f) observe (direct f) (agrees f)

/-- A second equal occurrence changes the checked length. The set
observer cannot detect it even with every unary predicate available. -/
theorem forgets_duplicate (f : A → B) (a : A) :
    (check f ⟨[a,a],1⟩).result ≠ (check f ⟨[a,a],2⟩).result ∧
      (comparison f).LosesProgramInformation := by
  have diff : (check f ⟨[a,a],1⟩).result ≠ (check f ⟨[a,a],2⟩).result := by
    intro h
    have counts := congrArg List.length h
    rw [(check f _).count, (check f _).count] at counts
    exact (by decide : (1 : Nat) ≠ 2) counts
  refine ⟨diff, triangleOfThree_loses (check f) observe (direct f) (agrees f)
    (left := ⟨[a,a],1⟩) (right := ⟨[a,a],2⟩) ?_ ?_⟩
  · exact fun h => diff (congrArg (fun q => (check f q).result) h)
  · simp [direct]

end Visits

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.MapQuestions
