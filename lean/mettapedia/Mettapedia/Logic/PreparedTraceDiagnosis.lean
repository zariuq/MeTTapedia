module

public import Mettapedia.Logic.ModalMuCalculusDiagnosis
public import Mettapedia.SetTheory.Hyperuniverse.Finite

/-!
# When a prepared monitor can use codes instead of reports

A classification asks which hypotheses can emit a word. It may keep
a partition of the alphabet rather than a table of observations.
The names of the classes are private to the instrument. A criterion
for word recognition does not license recovering the original reports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ModalMuCalculus.Diagnosis

open Mettapedia.SetTheory.Hyperuniverse

variable {S T A B C : Type}

def Monitor.readAs (m : Monitor S A) (f : A → B) : Monitor S B :=
  ⟨m.step, f ∘ m.report⟩

theorem emits_as (m : Monitor S A) (f : A → B) (g : A → C)
    (same : ∀ x y, f x = f y ↔ g x = g y) (s : S) (w : List A) :
    Emits (m.readAs f) s (w.map f) ↔ Emits (m.readAs g) s (w.map g) := by
  induction w generalizing s with
  | nil => simp [Emits]
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, Emits, Emits]
    simp only [Monitor.readAs, Function.comp_apply, same, List.map_eq_nil_iff]
    exact and_congr_right fun _ => or_congr_right <|
      exists_congr fun t => and_congr_right fun _ => ih t

/-- Testing even a single-state, single-tick observation is necessary:
classifying every monitor correctly cannot identify two distinguishable
letters. Splitting a visible class can change the answer too. -/
theorem faithful_iff (f : A → B) (g : A → C) :
    (∀ (m : Monitor Bool A) (s : Bool) (w : List A),
      Emits (m.readAs f) s (w.map f) ↔ Emits (m.readAs g) s (w.map g)) ↔
      ∀ x y, f x = f y ↔ g x = g y := by
  constructor
  · intro h x y
    let m : Monitor Bool A := ⟨fun p q => decide (q = !p), fun b => if b then x else y⟩
    simpa [Monitor.readAs, Emits, m] using h m false [x]
  · exact fun h m s w => emits_as m f g h s w

/-- Advance a set of possible *next* states. The empty set means that
no run produced this record from any of the current states. -/
def advance (m : Monitor S B) (states : Set S) (v : B) : Set S :=
  {t | ∃ s ∈ states, m.report s = v ∧ m.step s t = true}

theorem advance_iff (m : Monitor S B) (total : ∀ s, ∃ t, m.step s t = true)
    (states : Set S) (w : List B) :
    (w.foldl (advance m) states).Nonempty ↔ ∃ s ∈ states, Emits m s w := by
  induction w generalizing states with
  | nil => simp [Emits, Set.Nonempty]
  | cons v w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨t, ⟨s, hs, hv, e⟩, hw⟩
      exact ⟨s,hs,by rw [Emits]; exact ⟨hv.symm, .inr ⟨t,e,hw⟩⟩⟩
    · rintro ⟨s,hs,hw⟩
      rw [Emits] at hw
      rcases hw with ⟨hv, rfl | ⟨t,e,ht⟩⟩
      · obtain ⟨t,e⟩ := total s
        exact ⟨t,⟨s,hs,hv.symm,e⟩,by simp [Emits]⟩
      · exact ⟨t,⟨s,hs,hv.symm,e⟩,ht⟩

theorem prepared_iff (m : Monitor S A) (total : ∀ s, ∃ t, m.step s t = true)
    (f : A → B) (g : A → C) (same : ∀ x y, f x = f y ↔ g x = g y)
    (s : S) (w : List A) :
    ((w.map g).foldl (advance (m.readAs g)) {s}).Nonempty ↔
      Emits (m.readAs f) s (w.map f) := by
  rw [advance_iff (m.readAs g) total, emits_as m f g same s w]
  simp

/-- Only observing the successor set of colours matters, not how
a dictionary happens to number these sets. -/
def signature (edges : A → A → Prop) (code : A → B) (x : A) : Set B :=
  {v | ∃ y, edges x y ∧ code y = v}

theorem signature_transfer (edges : A → A → Prop)
    (f : A → B) (g : A → C) (le : ∀ x y, f x = f y → g x = g y)
    {x y : A} (h : signature edges f x ⊆ signature edges f y) :
    signature edges g x ⊆ signature edges g y := by
  rintro _ ⟨i,e,rfl⟩
  obtain ⟨j,hj,he⟩ := h (show f i ∈ signature edges f x from ⟨i,e,rfl⟩)
  exact ⟨j,hj,le j i he⟩

theorem signature_eq (edges : A → A → Prop)
    (f : A → B) (g : A → C) (same : ∀ x y, f x = f y ↔ g x = g y)
    (x y : A) :
    signature edges f x = signature edges f y ↔ signature edges g x = signature edges g y := by
  constructor
  · intro h
    have le := fun i j => (same i j).mp
    exact Set.Subset.antisymm (signature_transfer edges f g le h.le)
      (signature_transfer edges f g le h.ge)
  · intro h
    have le := fun i j => (same i j).mpr
    exact Set.Subset.antisymm (signature_transfer edges g f le h.le)
      (signature_transfer edges g f le h.ge)

variable (edges : A → A → Prop)

section

variable [Finite A]

theorem next_stage (n : ℕ) (x y : A) :
    approxAt edges x (n+1) = approxAt edges y (n+1) ↔
      signature edges (fun z => approxAt edges z n) x =
      signature edges (fun z => approxAt edges z n) y := by
  have one (u : A) :
      (approxAt edges u (n+1) : Set (Stage n)) =
        signature edges (fun z => approxAt edges z n) u := by
    rw [approxAt_succ_coe]
    ext v
    exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,h⟩, fun ⟨z,e,h⟩ => ⟨⟨z,e⟩,h⟩⟩
  rw [← one, ← one]
  exact ⟨fun h => congrArg (fun t : Stage (n+1) => (t : Set (Stage n))) h,
    TopologicalSpace.Compacts.ext⟩

/-- An intern table only has to assign the same key exactly to equal
successor signatures. It need not use any particular enumeration. -/
theorem refine_iff (keys : ℕ → A → B)
    (init : ∀ x y, keys 0 x = keys 0 y)
    (step : ∀ n x y, keys (n+1) x = keys (n+1) y ↔
      signature edges (keys n) x = signature edges (keys n) y) (d : ℕ) :
    ∀ x y, approxAt edges x d = approxAt edges y d ↔ keys d x = keys d y := by
  induction d with
  | zero => exact fun x y => ⟨fun _ => init x y, fun _ => rfl⟩
  | succ n ih =>
    intro x y
    rw [next_stage, step]
    exact signature_eq edges _ _ ih x y

end

section

variable [Fintype A]

open Classical in
noncomputable def block (f : A → B) (x : A) := Finset.univ.filter (fun y => f y = f x)

theorem block_nonempty (f : A → B) (x : A) : (block f x).Nonempty :=
  ⟨x, by simp [block]⟩

variable [LinearOrder A]

/-- Name the class by its least representative in an ordered alphabet. -/
noncomputable def firstIn (f : A → B) (x : A) : A := (block f x).min' (block_nonempty f x)

theorem firstIn_iff (f : A → B) (x y : A) : firstIn f x = firstIn f y ↔ f x = f y := by
  have law (z : A) : f (firstIn f z) = f z := by
    have mem : firstIn f z ∈ block f z := Finset.min'_mem _ _
    simpa [block] using mem
  constructor
  · intro h
    exact (law x).symm.trans ((congrArg f h).trans (law y))
  · intro h
    have same : block f x = block f y := by ext i; simp [block, h]
    unfold firstIn
    simp [same]

noncomputable def keys : ℕ → A → A
  | 0 => firstIn (fun x => approxAt edges x 0)
  | n+1 => firstIn (signature edges (keys n))

theorem keys_iff (n : ℕ) (x y : A) :
    approxAt edges x n = approxAt edges y n ↔ keys edges n x = keys edges n y :=
  refine_iff edges (keys edges) (fun u v => (firstIn_iff (fun z => approxAt edges z 0) u v).mpr rfl)
    (fun k u v => firstIn_iff (signature edges (keys edges k)) u v) n x y

/-- The state set computed with the private names is nonempty exactly
for the observed words of this monitor at the selected depth. -/
theorem finite_read_iff (d : ℕ) (m : Monitor S A)
    (total : ∀ s, ∃ t, m.step s t = true) (s : S) (w : List A) :
    ((w.map (keys edges d)).foldl (advance (m.readAs (keys edges d))) {s}).Nonempty ↔
      Emits (m.readAs (fun x => approxAt edges x d)) s
        (w.map (fun x => approxAt edges x d)) :=
  prepared_iff m total _ _ (keys_iff edges d) s w

/-- At a positive ranked root, an observed word longer than its rank
cannot leave candidates on both sides. Empty on both is still possible. -/
theorem no_double_answer (d : ℕ) (l : Monitor S A) (r : Monitor T A)
    (tl : ∀ s, ∃ t, l.step s t = true) (tr : ∀ s, ∃ t, r.step s t = true)
    (rank : S × T → ℕ)
    (h : ExactRanks (l.readAs (fun x => approxAt edges x d))
                    (r.readAs (fun x => approxAt edges x d)) rank)
    (p : S × T) (hp : 0 < rank p) (w : List A) (len : rank p < w.length) :
    ¬ (((w.map (keys edges d)).foldl (advance (l.readAs (keys edges d))) {p.1}).Nonempty ∧
       ((w.map (keys edges d)).foldl (advance (r.readAs (keys edges d))) {p.2}).Nonempty) := by
  rintro ⟨hl,hr⟩
  apply Nat.not_le_of_lt len
  apply (ranked_iff _ _ h p hp w.length).mp
  exact ⟨w.map (fun x => approxAt edges x d), List.length_map _, (finite_read_iff edges d l tl p.1 w).mp hl,
    (finite_read_iff edges d r tr p.2 w).mp hr⟩

end

namespace Controls

/-- Two messages: a terminal record and a repeating record. -/
def alphabet (x y : Bool) : Prop := x = true ∧ y = true

theorem alias_at_zero : keys alphabet 0 false = keys alphabet 0 true :=
  (keys_iff alphabet 0 false true).mp rfl

theorem split_at_one : keys alphabet 1 false ≠ keys alphabet 1 true := by
  intro e
  have eq := (next_stage alphabet 0 false true).mp ((keys_iff alphabet 1 false true).mpr e)
  have here : approxAt alphabet true 0 ∈ signature alphabet (fun z => approxAt alphabet z 0) true :=
    ⟨true,⟨rfl,rfl⟩,rfl⟩
  rw [← eq] at here
  obtain ⟨_,⟨bad,_⟩,_⟩ := here
  contradiction

/-- A terminal can emit its final word even though there is no state
afterwards. This is why the reader above requires total transitions. -/
theorem missing_final_step :
    let m : Monitor Bool Bool := ⟨fun x _ => x, id⟩
    Emits m false [false] ∧ ¬ ([false].foldl (advance m) {false}).Nonempty := by
  dsimp only
  constructor
  · simp [Emits]
  · rintro ⟨t,s,hs,_,step⟩
    have e : s = false := hs
    cases e
    contradiction

end Controls

end Mettapedia.Logic.ModalMuCalculus.Diagnosis
