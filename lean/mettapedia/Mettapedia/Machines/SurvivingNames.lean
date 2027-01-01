module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm

/-!
# Fresh identities escaping a private computation

An identity has a place in a birth order. A result can mention it more than
once, or lose it altogether. Publication must preserve sharing and the order
of names, including comparison with the names of the caller. Absolute birth
numbers remain private. Old names form an initial segment.

A result with k distinct surviving private names needs exactly k new names.
There is just one way to use the next k available names. Storing only an
equality partition can lose information. Even for k distinct occurrences
there are k! distinguishable orders if a later comparison may ask about any
pair of occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SurvivingNames

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- Number the surviving names in their original order. -/
def compact (s : Finset X) : s ≃o Fin s.card :=
  (s.orderIsoOfFin rfl).symm

theorem sharing (s : Finset X) (x y : s) :
    compact s x = compact s y ↔ x = y := (compact s).injective.eq_iff

theorem birth_order (s : Finset X) (x y : s) :
    compact s x < compact s y ↔ (x : X) < (y : X) := (compact s).lt_iff_lt

/-- Each slot of the compact representation is used by a witness. -/
theorem used (s : Finset X) (k : Fin s.card) :
    ∃ x : s, compact s x = k := (compact s).surjective k

omit [LinearOrder X] in
theorem least (s : Finset X) {k : Nat} (name : s → Fin k)
    (distinct : Function.Injective name) : s.card ≤ k := by
  simpa using Fintype.card_le_of_injective name distinct

/-- The order on a finite chain has no nontrivial increasing endomorphism. -/
theorem rigid {k : Nat} (f : Fin k → Fin k) (inc : StrictMono f) : f = id := by
  let s : Finset (Fin k) := Finset.univ
  have count : s.card = k := by simp [s]
  have all (i : Fin k) : i ∈ s := Finset.mem_univ _
  exact (Finset.orderEmbOfFin_unique count (fun i => all (f i)) inc).trans
    (Finset.orderEmbOfFin_unique count (f := id) all strictMono_id).symm

theorem unique (s : Finset X) (name : s → Fin s.card) (inc : StrictMono name) :
    name = compact s := by
  have eq := rigid (name ∘ (compact s).symm) (inc.comp (compact s).symm.strictMono)
  funext x
  simpa using congrFun eq (compact s x)

/-- A second collection may discard more names. Re-ranking the smaller
support directly agrees with re-ranking the surviving compact names. -/
theorem collect_again (s : Finset X) (t : Finset Y) (move : s → t)
    (inc : StrictMono move) (onto : Function.Surjective move) :
    ∀ x, (compact t (move x)).val = (compact s x).val := by
  have same : t.card = s.card := by
    simpa using (Fintype.card_congr (Equiv.ofBijective move ⟨inc.injective, onto⟩)).symm
  let name (x : s) := Fin.cast same (compact t (move x))
  have mono : StrictMono name := by
    intro x y h
    exact (compact t).strictMono (inc h)
  intro x
  exact congrArg Fin.val (congrFun (unique s name mono) x)

/-- Earlier identities stay put. Each escaping fresh identity is later
than every earlier one, however mixed their positions in the result. -/
def publish (base : Nat) (s : Finset X) : Fin base ⊕ s → Nat
  | .inl old => old.val
  | .inr fresh => base + (compact s fresh).val

theorem reflects (base : Nat) (s : Finset X) (a b : Fin base ⊕ s) :
    publish base s a < publish base s b ↔
      match a, b with
      | .inl x, .inl y => x < y
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False
      | .inr x, .inr y => x < y := by
  cases a <;> cases b
  · rfl
  · simp only [publish, iff_true]
    omega
  · simp only [publish, iff_false]
    omega
  · simp only [publish, Nat.add_lt_add_iff_left]
    exact (compact s).lt_iff_lt

theorem no_capture (base : Nat) (s : Finset X) :
    Function.Injective (publish base s) := by
  intro a b h
  cases a <;> cases b <;> simp only [publish] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr ((compact s).injective (Fin.ext (Nat.add_left_cancel h)))

/-- The order carried by the result's occurrences determines the
permutation of k distinct names. -/
theorem recover {k : Nat} (p q : Equiv.Perm (Fin k))
    (same : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  have inc : StrictMono (q ∘ p.symm) := by
    intro x y h
    apply (same (p.symm x) (p.symm y)).mp
    simpa using h
  have eq := rigid _ inc
  apply Equiv.ext
  intro i
  simpa using (congrFun eq (p i)).symm

theorem order_states {k : Nat} {Code : Type*} [Fintype Code]
    (encode : Equiv.Perm (Fin k) → Code) (earlier : Code → Fin k → Fin k → Bool)
    (right : ∀ p i j, earlier (encode p) i j = true ↔ p i < p j) :
    Nat.factorial k ≤ Fintype.card Code := by
  have inj : Function.Injective encode := by
    intro p q eq
    apply recover
    intro i j
    rw [← right, ← right, eq]
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective encode inj

/-- A traversal that encounters the younger variable first cannot simply
number in traversal order. The equality pattern alone is unchanged. -/
theorem encounter_order_fails :
    let reversed := Equiv.swap (0 : Fin 2) 1
    (∀ i j, reversed i = reversed j ↔ i = j) ∧
      (0 : Fin 2) < 1 ∧ ¬ reversed 0 < reversed 1 := by
  intro reversed
  exact ⟨fun _ _ => reversed.injective.eq_iff, by decide, by decide +kernel⟩

end Mettapedia.Machines.SurvivingNames
