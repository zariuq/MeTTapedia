module

public import Mettapedia.Logic.WorldModel.DefiniteViews.ReflectedOrder
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List

/-!
# The agent as a program

A *pattern* is a finite list of questions with yes/no answers; as a law it says "not all of these
answers".  Every law that finitely many answers can refute is a conjunction of such laws, and the
sequences that satisfy a computable list of them are the effectively closed classes.

* `patternAgent`: one program that computes, from any finite list of patterns, the answers of the first
  sequence that is still possible in the reflected order (`patternAgent_primrec`,
  `patternAgent_eq`).
* `patternAgent_settles`: on every satisfiable source, computable or not, this program settles on a
  sequence that satisfies all laws, and changes its answer to question `q` at most `2 ^ q` times.
* `program_in_a_world_beyond_programs`: a source that reveals a sequence bit by bit.  The program settles
  on the only lawful sequence, with one change for each question, although no program could compute that
  sequence without being told.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.EffectivelyClosed

open Set Filter
open Mettapedia.Logic.WorldModel.OpenEnded Mettapedia.Logic.WorldModel.FiniteEvidence
open Mettapedia.Logic.WorldModel.DefiniteViews

/-- Finitely many questions with answers. -/
abbrev Pattern := List (ℕ × Bool)

/-- The law "not all of these answers". -/
def Allows (x : ℕ → Bool) (pattern : Pattern) : Prop := ∃ a ∈ pattern, x a.1 ≠ a.2

/-- One more than the largest question that is mentioned. -/
def reach (laws : List Pattern) : ℕ := laws.flatten.foldr (fun a m => max (a.1 + 1) m) 0

theorem lt_reach {laws : List Pattern} {pattern : Pattern} (told : pattern ∈ laws) {a : ℕ × Bool}
    (mentioned : a ∈ pattern) : a.1 < reach laws := by
  have member : a ∈ laws.flatten := List.mem_flatten.mpr ⟨pattern, told, mentioned⟩
  have general : ∀ l : List (ℕ × Bool), a ∈ l → a.1 < l.foldr (fun a m => max (a.1 + 1) m) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact Nat.lt_of_succ_le (le_max_left _ _)
      · exact (ih later).trans_le (le_max_right _ _)
  exact general _ member

/-- Whether a law holds depends only on the answers it mentions. -/
theorem allows_congr {laws : List Pattern} {x y : ℕ → Bool} (same : ∀ q < reach laws, x q = y q) :
    x ∈ possible Allows laws ↔ y ∈ possible Allows laws := by
  simp only [mem_possible, Allows]
  refine forall_congr' fun pattern => forall_congr' fun told => exists_congr fun a => ?_
  refine and_congr_right fun mentioned => ?_
  rw [same _ (lt_reach told mentioned)]

theorem allows_finitelyRefutable (pattern : Pattern) :
    FinitelyRefutable (questionObservation (id : (ℕ → Bool) → ℕ → Bool)) fun x => Allows x pattern := by
  intro x violated
  refine ⟨reach [pattern], fun y same holds => violated ?_⟩
  have agree := (questionObservation_eq_iff id _ y x).mp same
  have := (allows_congr (laws := [pattern]) agree).mp (by simpa [mem_possible] using holds)
  simpa [mem_possible] using this

/-! ## The program -/

/-- The sequence that a string of answers begins; no from its end on. -/
def extend (s : List Bool) (q : ℕ) : Bool := s.getD q false

/-- All strings of a given length. -/
def strings : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (strings n).flatMap fun s => [s ++ [false], s ++ [true]]

theorem mem_strings {n : ℕ} {s : List Bool} : s ∈ strings n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [strings]
  | succ n ih =>
    simp only [strings, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t, member, rfl | rfl⟩ <;> simp [ih.mp member]
    · intro size
      have nonempty : s ≠ [] := by
        rintro rfl
        simp at size
      refine ⟨s.dropLast, ih.mpr (by simp [size]), ?_⟩
      have := List.dropLast_append_getLast nonempty
      cases last : s.getLast nonempty with
      | false => exact Or.inl (by rw [← last, this])
      | true => exact Or.inr (by rw [← last, this])

/-- Whether the sequence begun by `s` satisfies the laws. -/
def lawful (laws : List Pattern) (s : List Bool) : Bool :=
  laws.all fun pattern => pattern.any fun a => extend s a.1 != a.2

theorem lawful_iff {laws : List Pattern} {s : List Bool} :
    lawful laws s = true ↔ extend s ∈ possible Allows laws := by
  simp [lawful, mem_possible, Allows]

/-- The place of the first `k` answers of `s` in the reflected order. -/
def stringPlace (s : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * stringPlace s k + if (stringPlace s k % 2 = 0 ↔ extend s k = true) then 1 else 0

theorem stringPlace_eq (s : List Bool) (k : ℕ) :
    stringPlace s k = place Numbering.bool (fun _ => () = ()) (extend s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [place_succ_of_mem (B := fun _ => () = ()) (k := k) rfl, ← ih, stringPlace]
    simp only [Numbering.bool, reflect]
    by_cases even : stringPlace s k % 2 = 0 <;> cases extend s k <;> simp [even]

/-- Keep the lawful string whose first `k` answers come first. -/
def better (laws : List Pattern) (k : ℕ) (s : List Bool) : Option (List Bool) → Option (List Bool)
  | none => if lawful laws s then some s else none
  | some t => if lawful laws s && decide (stringPlace s k ≤ stringPlace t k) then some s else some t

/-- The lawful string of length `n` whose first `k` answers come first. -/
def best (laws : List Pattern) (n k : ℕ) : Option (List Bool) :=
  (strings n).foldr (better laws k) none

/-- **The program**: from the laws told so far, the answer of the first sequence that is still possible. -/
def patternAgent (laws : List Pattern) (q : ℕ) : Bool :=
  extend ((best laws (max (q + 1) (reach laws)) (q + 1)).getD []) q

theorem better_spec (laws : List Pattern) (k : ℕ) (l : List (List Bool)) :
    (∀ t, l.foldr (better laws k) none = some t →
      lawful laws t = true ∧ ∀ s ∈ l, lawful laws s = true → stringPlace t k ≤ stringPlace s k) ∧
    (l.foldr (better laws k) none = none → ∀ s ∈ l, lawful laws s = false) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    cases before : l.foldr (better laws k) none with
    | none =>
      have none_lawful := ih.2 before
      constructor
      · intro t result
        simp only [better] at result
        split at result
        · next good =>
          obtain rfl := Option.some.inj result
          refine ⟨good, fun s member lawful_s => ?_⟩
          rcases List.mem_cons.mp member with rfl | later
          · exact le_rfl
          · rw [none_lawful s later] at lawful_s
            exact absurd lawful_s (by decide)
        · exact absurd result (by simp)
      · intro result s member
        simp only [better] at result
        split at result
        · exact absurd result (by simp)
        · next bad =>
          rcases List.mem_cons.mp member with rfl | later
          · simpa using bad
          · exact none_lawful s later
    | some t =>
      obtain ⟨good, least_t⟩ := ih.1 t before
      constructor
      · intro r result
        simp only [better] at result
        split at result
        · next wins =>
          obtain rfl := Option.some.inj result
          simp only [Bool.and_eq_true, decide_eq_true_eq] at wins
          refine ⟨wins.1, fun s member lawful_s => ?_⟩
          rcases List.mem_cons.mp member with rfl | later
          · exact le_rfl
          · exact wins.2.trans (least_t s later lawful_s)
        · next loses =>
          obtain rfl := Option.some.inj result
          refine ⟨good, fun s member lawful_s => ?_⟩
          rcases List.mem_cons.mp member with rfl | later
          · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at loses
            exact (not_le.mp (loses lawful_s)).le
          · exact least_t s later lawful_s
      · intro result
        simp only [better] at result
        split at result <;> exact absurd result (by simp)

/-- The first `n` answers of a sequence, as a string. -/
def restrictTo (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

theorem extend_restrictTo (x : ℕ → Bool) {n q : ℕ} (less : q < n) : extend (restrictTo x n) q = x q := by
  simp [extend, restrictTo, List.getD_eq_getElem?_getD, less]

theorem place_congr {x y : ℕ → Bool} {k : ℕ} (same : ∀ q < k, x q = y q) :
    place Numbering.bool (fun _ => () = ()) x k = place Numbering.bool (fun _ => () = ()) y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [place_succ_of_mem (B := fun _ => () = ()) (k := k) rfl, place_succ_of_mem (B := fun _ => () = ()) (k := k) rfl,
      ih fun q less => same q (Nat.lt_succ_of_lt less), same k (Nat.lt_succ_self k)]

/-- **The program computes the first possible answers.** -/
theorem patternAgent_eq {laws : List Pattern} (nonempty : (possible Allows laws).Nonempty) (q : ℕ) :
    patternAgent laws q = firstPossible Numbering.bool Allows (id : (ℕ → Bool) → ℕ → Bool) (fun _ => ()) laws q := by
  classical
  let n : ℕ := max (q + 1) (reach laws)
  -- every possible sequence has a string of length `n` that does as well
  have represent (y : ℕ → Bool) (member : y ∈ possible Allows laws) :
      ∃ s ∈ strings n, lawful laws s = true ∧
        stringPlace s (q + 1) = place Numbering.bool (fun _ => () = ()) y (q + 1) := by
    refine ⟨restrictTo y n, mem_strings.mpr (by simp [restrictTo]), lawful_iff.mpr ?_, ?_⟩
    · exact (allows_congr fun i less =>
        extend_restrictTo y (less.trans_le (le_max_right _ _))).mpr member
    · rw [stringPlace_eq]
      exact place_congr fun i less => extend_restrictTo y (less.trans_le (le_max_left _ _))
  obtain ⟨y₀, member₀⟩ := nonempty
  obtain ⟨s₀, inside₀, good₀, _⟩ := represent y₀ member₀
  have spec := better_spec laws (q + 1) (strings n)
  cases result : (strings n).foldr (better laws (q + 1)) none with
  | none => exact absurd (spec.2 result s₀ inside₀) (by simp [good₀])
  | some t =>
    obtain ⟨good, first⟩ := spec.1 t result
    have answer : patternAgent laws q = extend t q := by
      change extend (((strings n).foldr (better laws (q + 1)) none).getD []) q = _
      rw [result]
      rfl
    have member : extend t ∈ (id : (ℕ → Bool) → ℕ → Bool) '' possible Allows laws :=
      ⟨_, lawful_iff.mp good, rfl⟩
    have least_eq : place Numbering.bool (fun _ => () = ()) (extend t) (q + 1) =
        least Numbering.bool (fun _ => () = ()) ((id : (ℕ → Bool) → ℕ → Bool) '' possible Allows laws) (q + 1) := by
      refine le_antisymm ?_ (least_le member _)
      obtain ⟨_, ⟨y, inside, rfl⟩, here⟩ := exists_least (N := Numbering.bool) (B := fun _ => () = ())
        ⟨_, member⟩ (q + 1)
      rw [← here (q + 1) le_rfl, ← stringPlace_eq]
      obtain ⟨s, inside', good', same⟩ := represent y inside
      exact (first s inside' good').trans_eq same
    rw [answer, firstPossible]
    have := firstView_eq (N := Numbering.bool) (B := fun _ => () = ()) (q := q) rfl member least_eq
    rw [← this]
    congr

/-! ## It is primitive recursive -/

section Primitive

open Primrec

theorem extend_primrec : Primrec₂ extend := Primrec.list_getD false

theorem reach_primrec : Primrec reach := by
  have joined : Primrec fun laws : List Pattern => laws.flatten :=
    (Primrec.list_flatMap (g := fun (_ : List Pattern) (p : Pattern) => p) Primrec.id Primrec₂.right).of_eq
      fun laws => by simp [List.flatMap]
  exact Primrec.list_foldr joined (Primrec.const 0)
    ((Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂)

theorem strings_primrec : Primrec strings := by
  have step : Primrec₂ fun (_ : ℕ) (l : List (List Bool)) => l.flatMap fun s => [s ++ [false], s ++ [true]] := by
    refine Primrec.list_flatMap Primrec.snd ?_
    have app (b : Bool) : Primrec fun p : (ℕ × List (List Bool)) × List Bool => p.2 ++ [b] :=
      Primrec.list_concat.comp Primrec.snd (Primrec.const b)
    exact (Primrec.list_cons.comp (app false) (Primrec.list_cons.comp (app true) (Primrec.const []))).to₂
  refine (Primrec.nat_rec₁ [[]] (step.comp Primrec.fst Primrec.snd |>.to₂)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [strings, ← ih]

theorem lawful_primrec : Primrec₂ lawful := by
  have one : Primrec₂ fun (s : List Bool) (a : ℕ × Bool) => extend s a.1 != a.2 := by
    have : Primrec₂ fun (s : List Bool) (a : ℕ × Bool) => decide (extend s a.1 = a.2) :=
      (Primrec.eq.decide.comp (extend_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
    refine (Primrec.not.comp this).to₂.of_eq fun s a => ?_
    obtain ⟨q, b⟩ := a
    change (!decide (extend s q = b)) = (extend s q != b)
    cases extend s q <;> cases b <;> rfl
  have inner : Primrec₂ fun (p : List Pattern × List Bool) (pattern : Pattern) =>
      pattern.any fun a => extend p.2 a.1 != a.2 :=
    (Primrec.list_any Primrec.snd (one.comp₂ (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to₂
      Primrec.snd.to₂)).to₂
  exact Primrec.list_all Primrec.fst inner

theorem stringPlace_primrec : Primrec₂ stringPlace := by
  have step : Primrec₂ fun (s : List Bool) (p : ℕ × ℕ) =>
      2 * p.2 + if (p.2 % 2 = 0 ↔ extend s p.1 = true) then 1 else 0 := by
    have number : Primrec fun q : List Bool × (ℕ × ℕ) => q.2.2 := Primrec.snd.comp Primrec.snd
    have bit : Primrec fun q : List Bool × (ℕ × ℕ) => extend q.1 q.2.1 :=
      extend_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have even : Primrec fun q : List Bool × (ℕ × ℕ) => decide (q.2.2 % 2 = 0) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp number (Primrec.const 2)) (Primrec.const 0)
    have test : PrimrecPred fun q : List Bool × (ℕ × ℕ) => (q.2.2 % 2 = 0 ↔ extend q.1 q.2.1 = true) :=
      (Primrec.eq.comp even bit).of_eq fun q => by
        cases extend q.1 q.2.1 <;> by_cases h : q.2.2 % 2 = 0 <;> simp [h]
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) number)
      (Primrec.ite test (Primrec.const 1) (Primrec.const 0))
  refine (Primrec.nat_rec (Primrec.const 0) step).of_eq fun s k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * (Nat.rec 0 _ k : ℕ) + _ = _
    rw [ih, stringPlace]

theorem patternAgent_primrec : Primrec₂ patternAgent := by
  have start : Primrec₂ fun (p : (List Pattern × ℕ) × List Bool) (t : List Bool) =>
      if lawful p.1.1 p.2 && decide (stringPlace p.2 p.1.2 ≤ stringPlace t p.1.2) then some p.2 else some t := by
    have laws : Primrec fun q : ((List Pattern × ℕ) × List Bool) × List Bool => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have number : Primrec fun q : ((List Pattern × ℕ) × List Bool) × List Bool => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have mine : Primrec fun q : ((List Pattern × ℕ) × List Bool) × List Bool => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have test : Primrec fun q : ((List Pattern × ℕ) × List Bool) × List Bool =>
        lawful q.1.1.1 q.1.2 && decide (stringPlace q.1.2 q.1.1.2 ≤ stringPlace q.2 q.1.1.2) :=
      Primrec.and.comp (lawful_primrec.comp laws mine)
        (Primrec.nat_le.decide.comp (stringPlace_primrec.comp mine number)
          (stringPlace_primrec.comp Primrec.snd number))
    exact Primrec.ite (Primrec.eq.comp test (Primrec.const true)) (Primrec.option_some.comp mine)
      (Primrec.option_some.comp Primrec.snd)
  have empty : Primrec fun p : (List Pattern × ℕ) × List Bool =>
      if lawful p.1.1 p.2 then some p.2 else none :=
    Primrec.ite (Primrec.eq.comp (lawful_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have better_primrec : Primrec₂ fun (p : List Pattern × ℕ) (q : List Bool × Option (List Bool)) =>
      better p.1 p.2 q.1 q.2 := by
    refine (Primrec.option_casesOn (o := fun r : (List Pattern × ℕ) × (List Bool × Option (List Bool)) => r.2.2)
      (f := fun r => if lawful r.1.1 r.2.1 then some r.2.1 else none)
      (g := fun r t => if lawful r.1.1 r.2.1 && decide (stringPlace r.2.1 r.1.2 ≤ stringPlace t r.1.2)
        then some r.2.1 else some t)
      (Primrec.snd.comp Primrec.snd)
      (empty.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (start.comp₂ (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂ Primrec.snd.to₂)).of_eq fun r => ?_
    rcases r with ⟨⟨laws, k⟩, s, _ | t⟩ <;> rfl
  have length : Primrec fun p : List Pattern × ℕ => max (p.2 + 1) (reach p.1) :=
    Primrec.nat_max.comp (Primrec.succ.comp Primrec.snd) (reach_primrec.comp Primrec.fst)
  have chosen : Primrec fun p : List Pattern × ℕ => best p.1 (max (p.2 + 1) (reach p.1)) (p.2 + 1) :=
    Primrec.list_foldr (strings_primrec.comp length) (Primrec.const none)
      (better_primrec.comp₂ (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂ Primrec.snd.to₂)
  exact extend_primrec.comp (Primrec.option_getD.comp chosen (Primrec.const [])) Primrec.snd

end Primitive

/-- **One program for every source.**  On every source of patterns whose finite parts are satisfiable, be
it computable or not, the program settles on a sequence that satisfies all laws, and it changes its answer
to question `q` at most `2 ^ q` times. -/
theorem patternAgent_settles {L : ℕ → Pattern} (soFar : SatisfiableSoFar Allows L) :
    ∃ v, Settles (run patternAgent L) v ∧ (∀ i, Allows v (L i)) ∧
      ∀ q, price (run patternAgent L) q ≤ (2 ^ q : ℕ) := by
  obtain ⟨v, settles, fits⟩ := exists_settles_firstPossible (N := Numbering.bool)
    (ask := (id : (ℕ → Bool) → ℕ → Bool)) (group := fun _ => ()) soFar
  have same : run patternAgent L =
      run (firstPossible Numbering.bool Allows (id : (ℕ → Bool) → ℕ → Bool) fun _ => ()) L :=
    funext fun n => funext fun q => patternAgent_eq (soFar n) q
  have coherent : CoherentSoFar Allows (id : (ℕ → Bool) → ℕ → Bool) L v := fun n k => by
    obtain ⟨w, member, agrees⟩ := fits () n k
    exact ⟨w, member, fun q less => agrees q less rfl⟩
  obtain ⟨w, all, rfl⟩ := coherent_of_coherentSoFar limitsRealized_id
    (fun i => allows_finitelyRefutable (L i)) coherent
  refine ⟨w, same ▸ settles, all, fun q => ?_⟩
  rw [same]
  have cheap := price_firstPossible_le (N := Numbering.bool)
    (ask := (id : (ℕ → Bool) → ℕ → Bool)) (group := fun _ => ()) soFar q
  simpa [ways, Numbering.bool] using cheap

/-! ## A program in a world beyond programs -/

/-- The source that reveals the sequence `x` bit by bit: law `n` says that answer `n` is `x n`. -/
def revealing (x : ℕ → Bool) (n : ℕ) : Pattern := [(n, !x n)]

theorem allows_revealing {x y : ℕ → Bool} {n : ℕ} : Allows y (revealing x n) ↔ y n = x n := by
  simp only [Allows, revealing, List.mem_singleton, exists_eq_left]
  cases x n <;> cases y n <;> simp

/-- This program only repeats what it was told: yes to question `q` if a law said so, otherwise no. -/
def listener (laws : List Pattern) (q : ℕ) : Bool := laws.any fun pattern => decide (pattern = [(q, false)])

theorem listener_primrec : Primrec₂ listener := by
  have wanted : Primrec fun p : (List Pattern × ℕ) × Pattern => ([(p.1.2, false)] : Pattern) :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const false))
      (Primrec.const [])
  exact Primrec.list_any Primrec.fst (Primrec.eq.decide.comp Primrec.snd wanted).to₂

theorem listener_revealing (x : ℕ → Bool) (n q : ℕ) :
    run listener (revealing x) n q = (decide (q < n) && x q) := by
  rw [Bool.eq_iff_iff]
  simp only [run, listener, List.any_eq_true, mem_history, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨i, less, rfl⟩, same⟩
    simp only [revealing, List.cons.injEq, Prod.mk.injEq, Bool.not_eq_false', and_true] at same
    exact ⟨same.1 ▸ less, same.1 ▸ same.2⟩
  · rintro ⟨less, yes⟩
    exact ⟨_, ⟨q, less, rfl⟩, by simp [revealing, yes]⟩

/-- **A computable mind in a world that no program can compute.**  There are a source of laws and a
program such that no computable sequence satisfies the laws, and yet the program, told one law after the
other, settles on the sequence that does, with at most one change of its answer to each question. -/
theorem program_in_a_world_beyond_programs :
    ∃ L : ℕ → Pattern, Satisfiable Allows L ∧ (∀ v, (∀ i, Allows v (L i)) → ¬ Computable v) ∧
      ∃ program : List Pattern → ℕ → Bool, Computable₂ program ∧
        ∃ v, Settles (run program L) v ∧ (∀ i, Allows v (L i)) ∧ ∀ q, price (run program L) q ≤ 1 := by
  classical
  let x : ℕ → Bool := fun n => decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom)
  refine ⟨revealing x, ⟨x, fun i => allows_revealing.mpr rfl⟩, fun v lawful computable => ?_,
    listener, listener_primrec.to_comp, x, fun q => ?_, fun i => allows_revealing.mpr rfl, fun q => ?_⟩
  · -- a computable lawful sequence would solve the halting problem
    have same : v = x := funext fun n => allows_revealing.mp (lawful n)
    subst same
    refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr
      ⟨fun c => x (Encodable.encode c), computable.comp Computable.encode, ?_⟩)
    funext c
    simp [x]
  · refine eventually_atTop.mpr ⟨q + 1, fun n later => ?_⟩
    rw [listener_revealing]
    simp [show q < n by omega]
  · have only : {n | run listener (revealing x) (n + 1) q ≠ run listener (revealing x) n q} ⊆ {q} := by
      intro n changed
      by_contra other
      apply changed
      rw [listener_revealing, listener_revealing]
      have : q < n + 1 ↔ q < n := by
        have : n ≠ q := other
        omega
      simp [this]
    exact (encard_le_encard only).trans (encard_singleton q).le

end Mettapedia.Computability.EffectivelyClosed
