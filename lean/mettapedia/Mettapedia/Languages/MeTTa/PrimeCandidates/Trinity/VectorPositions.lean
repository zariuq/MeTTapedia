module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.MapQuestions
public import Mettapedia.Languages.MeTTa.Relay.Induction

/-!
# Vector programs determined by their action on positions

The operation acts on the indexed polynomial, with naturality for
its dependent eliminator. Applying the operation to all positions
computes its unique selection of inputs. This includes repetitions,
permutations, unused inputs and empty lengths.

A visit can read the selected inputs directly. At a pause the ordered
prefix has the dependent specification below. The set of values at
those positions loses both their order and the number of copies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.VectorPositions

open Mettapedia.TypeTheory.IndexedPolynomial VectorExample VectorRepresentation
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.Languages.MeTTa.Relay.Induction

noncomputable section

variable {n m : ℕ} {A B : Type}

abbrev Operation (n m : ℕ) := ∀ A : Type, VectorP A n → VectorP A m

def Natural (h : Operation n m) : Prop :=
  ∀ (A B : Type) (f : A → B) (v : VectorP A n),
    h B (mapEntries f n v) = mapEntries f m (h A v)

def numbers (n : ℕ) : VectorP (Fin n) n := (entries n).symm id

@[simp] theorem position (i : Fin n) : entries n (numbers n) i = i := by
  simp [numbers]

def slots (h : Operation n m) : Fin m → Fin n :=
  entries m (h (Fin n) (numbers n))

def gather (s : Fin m → Fin n) : Operation n m :=
  fun _ v => mapEntries (entries n v) m ((entries m).symm s)

theorem read_gather (s : Fin m → Fin n) (v : VectorP A n) (i : Fin m) :
    entries m (gather s A v) i = entries n v (s i) := by
  simp [gather, entry_map]

theorem natural_gather (s : Fin m → Fin n) : Natural (gather s) := by
  intro X Y f v
  apply (entries m).injective
  funext i
  rw [entry_map, read_gather, read_gather, entry_map]

theorem recover (s : Fin m → Fin n) : slots (gather s) = s := by
  funext i
  exact (read_gather s (numbers n) i).trans (position (s i))

theorem restore (v : VectorP A n) : mapEntries (entries n v) n (numbers n) = v := by
  apply (entries n).injective
  funext i
  rw [entry_map, position]

theorem represented {h : Operation n m} (law : Natural h) (v : VectorP A n) :
    h A v = gather (slots h) A v := by
  have special := law (Fin n) A (entries n v) (numbers n)
  rw [restore] at special
  simpa only [gather, slots, Equiv.symm_apply_apply] using special

theorem classification (h : Operation n m) :
    Natural h ↔ ∃! s : Fin m → Fin n, ∀ X v, h X v = gather s X v := by
  constructor
  · intro law
    refine ⟨slots h, fun _ v => represented law v, ?_⟩
    intro s eq
    have e : h = gather s := funext fun X => funext (eq X)
    rw [e, recover]
  · rintro ⟨s, eq, _⟩
    have e : h = gather s := funext fun X => funext (eq X)
    rw [e]
    exact natural_gather s

theorem agrees_iff {h g : Operation n m} (left : Natural h) (right : Natural g) :
    (∀ X v, h X v = g X v) ↔ slots h = slots g := by
  constructor
  · intro eq
    exact congrArg (entries m) (eq (Fin n) (numbers n))
  · intro eq X v
    rw [represented left v, represented right v, eq]

/-- Every recursive request for the selection vector must be allowed.
The observable result of that demand computation is forced by the law. -/
theorem run_iff {h : Operation n m} (law : Natural h) (v : VectorP A n)
    (ok : ℕ → Bool) (out : VectorP A m) :
    (mapping (entries n v)).run ok .star m (h (Fin n) (numbers n)) = some out ↔
      out = h A v ∧ ∀ j < m, ok j = true := by
  rw [vector_iff, ← encode_map]
  have step := law (Fin n) A (entries n v) (numbers n)
  rw [restore] at step
  rw [← step]
  have inj : Function.Injective (encode (A := A) m) := by
    intro x y he
    rw [← decode_encode m x, he, decode_encode]
  exact and_congr ⟨fun he => inj (Subtype.ext he), fun he => he ▸ rfl⟩ Iff.rfl

section Visits

open MapQuestions

/-- Order is the list of output occurrences, even if several of them
will read the same input. -/
def order (m : ℕ) := List.ofFn (id : Fin m → Fin m)

theorem reached (fuel : ℕ) (i : Fin m) :
    i ∈ (order m).take fuel ↔ i.val < fuel := by
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
    have low : j < fuel := by
      rw [List.length_take] at hj
      exact (lt_min_iff.mp hj).1
    simp only [List.getElem_take, order, List.getElem_ofFn, id_eq] at eq
    rw [← eq]
    exact low
  · intro low
    have hj : i.val < ((order m).take fuel).length := by
      simpa only [List.length_take, order, List.length_ofFn] using lt_min low i.isLt
    have mem := List.getElem_mem hj
    simp only [List.getElem_take, order, List.getElem_ofFn, id_eq] at mem
    exact mem

def request (s : Fin m → Fin n) (v : VectorP A n) (i : Fin m) := entries n v (s i)

def deliver (s : Fin m → Fin n) (v : VectorP A n) (fuel : ℕ) : List A :=
  (advance (request s v) fuel (start A (order m))).doneRev.reverse

theorem delivery {h : Operation n m} (law : Natural h) (v : VectorP A n) (fuel : ℕ) :
    deliver (slots h) v fuel = ((order m).take fuel).map (entries m (h A v)) := by
  have eq : entries m (h A v) = request (slots h) v := by
    funext i
    rw [represented law v, read_gather]
    rfl
  unfold deliver
  rw [eq, (visit ..).1]
  rfl

/-- Revise both the operation and its input. Earlier deliveries may
be kept exactly when the selected entries agree on that prefix. -/
theorem resume (s t : Fin m → Fin n) (v w : VectorP A n) (i j : ℕ) :
    advance (request t w) j (advance (request s v) i (start A (order m))) =
    advance (request t w) (i + j) (start A (order m)) ↔
      ∀ p : Fin m, p.val < i → entries n v (s p) = entries n w (t p) := by
  rw [reuse]
  simp only [reached, request]

/-- Uniform permission over all inputs is stricter than permission on
one input. A vector of positions witnesses every change. -/
theorem uniform_resume (s t : Fin m → Fin n) (i j : ℕ) :
    (∀ (X : Type) (v : VectorP X n),
      advance (request t v) j (advance (request s v) i (start X (order m))) =
      advance (request t v) (i + j) (start X (order m))) ↔
      ∀ p : Fin m, p.val < i → s p = t p := by
  simp only [resume]
  constructor
  · intro holds p hp
    simpa using holds (Fin n) (numbers n) p hp
  · intro eq X v p hp
    rw [eq p hp]

structure Call (A : Type) (n : ℕ) where
  input : VectorP A n
  fuel : ℕ

structure Evidence (A : Type) (m : ℕ) where
  vector : VectorP A m
  fuel : ℕ
  prefixValues : List A
  positions : prefixValues = ((order m).take fuel).map (entries m vector)

def evidence {h : Operation n m} (law : Natural h) (q : Call A n) : Evidence A m :=
  ⟨h A q.input, q.fuel, deliver (slots h) q.input q.fuel, delivery law q.input q.fuel⟩

def observed (e : Evidence A m) : Set A := {x | x ∈ e.prefixValues}

def image (s : Fin m → Fin n) (q : Call A n) : Set A :=
  {x | ∃ i : Fin m, i.val < q.fuel ∧ entries n q.input (s i) = x}

theorem agrees {h : Operation n m} (law : Natural h) (q : Call A n) :
    observed (evidence law q) = image (slots h) q := by
  ext x
  change x ∈ (evidence law q).prefixValues ↔ _
  rw [(evidence law q).positions]
  change x ∈ ((order m).take q.fuel).map (entries m (h A q.input)) ↔ _
  rw [represented law q.input]
  simp only [List.mem_map, reached, read_gather, image, Set.mem_ofPred_eq]

def comparison (A : Type) {h : Operation n m} (law : Natural h) : Comparison.{0,0,0} Closed :=
  triangleOfThree (evidence (A := A) law) observed (image (slots h)) (agrees law)

def used (s : Fin m → Fin n) (k : ℕ) : Set (Fin n) :=
  s '' {p | p.val < k}

/-- Even over all input types, an observer retaining only the set of
delivered values can recover exactly the set of input positions read. -/
theorem sets_iff (s t : Fin m → Fin n) (k : ℕ) :
    (∀ (X : Type) (v : VectorP X n), image s ⟨v,k⟩ = image t ⟨v,k⟩) ↔
      used s k = used t k := by
  have act (r : Fin m → Fin n) {X : Type} (v : VectorP X n) :
      image r ⟨v,k⟩ = entries n v '' used r k := by
    rw [used, Set.image_image]
    rfl
  constructor
  · intro eq
    simpa only [act, numbers, Equiv.apply_symm_apply, Set.image_id] using
      eq (Fin n) (numbers n)
  · intro same X v
    rw [act, act, same]

/-- At every pause a repeated read after the first can be invisible.
The selections (a,b,a) and (a,b,b) have different multiplicities. -/
def repeatAt (a b c : Fin n) (p : Fin 3) : Fin n :=
  if p.val = 0 then a else if p.val = 1 then b else c

theorem repeated (a b : Fin n) (diff : a ≠ b) :
    (∀ k (X : Type) (v : VectorP X n),
        image (repeatAt a b a) ⟨v,k⟩ = image (repeatAt a b b) ⟨v,k⟩) ∧
    gather (repeatAt a b a) ≠ gather (repeatAt a b b) := by
  have simplify (c : Fin n) (k : ℕ) (p : Fin 3) (seen : p.val < k) :
      repeatAt a b c p = a ∨ (repeatAt a b c p = b ∧ 1 < k) ∨
        (repeatAt a b c p = c ∧ 1 < k) := by
    unfold repeatAt
    split
    · exact .inl rfl
    · split
      · exact .inr (.inl ⟨rfl, by omega⟩)
      · exact .inr (.inr ⟨rfl, by omega⟩)
  constructor
  · intro k
    apply (sets_iff ..).mpr
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      change p.val < k at hp
      rcases simplify a k p hp with h | ⟨h,lt⟩ | ⟨h,_⟩
      · exact ⟨0, Nat.zero_lt_of_lt hp, h.symm⟩
      · exact ⟨1, lt, h.symm⟩
      · exact ⟨0, Nat.zero_lt_of_lt hp, h.symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      change p.val < k at hp
      rcases simplify b k p hp with h | ⟨h,lt⟩ | ⟨h,lt⟩
      · exact ⟨0, Nat.zero_lt_of_lt hp, h.symm⟩
      · exact ⟨1, lt, h.symm⟩
      · exact ⟨1, lt, h.symm⟩
  · intro eq
    have choices := congrArg slots eq
    rw [recover, recover] at choices
    exact diff (congrFun choices 2)

/-- Even when the input is held fixed and the operation is the same,
delivery evidence distinguishes repeated reads at successive pauses. -/
theorem loses {h : Operation n m} (law : Natural h) (v : VectorP A n) (i j : Fin m)
    (earlier : i.val < j.val) (copy : slots h i = slots h j) :
    (evidence law ⟨v,j.val⟩).prefixValues ≠ (evidence law ⟨v,j.val + 1⟩).prefixValues ∧
    (comparison A law).LosesProgramInformation := by
  have diff : (evidence law ⟨v,j.val⟩).prefixValues ≠
      (evidence law ⟨v,j.val + 1⟩).prefixValues := by
    intro eq
    have len := congrArg List.length eq
    rw [(evidence law _).positions, (evidence law _).positions] at len
    simp only [List.length_map, List.length_take, order, List.length_ofFn] at len
    change min j.val m = min (j.val + 1) m at len
    omega
  refine ⟨diff, triangleOfThree_loses (evidence (A := A) law) observed (image (slots h))
    (agrees law) (left := ⟨v,j.val⟩) (right := ⟨v,j.val + 1⟩) ?_ ?_⟩
  · exact fun eq => diff (congrArg (fun q => (evidence law q).prefixValues) eq)
  · ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p, Nat.lt_succ_of_lt hp, rfl⟩
    · rintro ⟨p,hp,rfl⟩
      change p.val < j.val + 1 at hp
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with lt | eq
      · exact ⟨p, lt, rfl⟩
      · obtain rfl := Fin.ext eq
        exact ⟨i, earlier, congrArg (entries n v) copy⟩

end Visits

end

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.VectorPositions
