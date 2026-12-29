module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Reconstruction
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Archive replies of variable length

An archive answers with single bits.  If some values come more often than others, or if their number is no power of
two, it pays to use words of different lengths.  Then a word has to show by itself where it ends.

1. **Whoever reads bit by bit and stops alone is a binary tree** (`BitReader`), and its words form a prefix-free set in
   Mathlib's sense (`BitReader.isPrefixFree_words`).  This holds for every rule for stopping
   (`isPrefixFree_stopsWith`), and every prefix-free set belongs to one (`stopsWith_iff_of_isPrefixFree`).  If the rule
   always stops, it is a finite tree (`exists_bitReader_of_always_stops`), and every finite prefix-free set of words,
   if it is not empty, belongs to a tree with the same words (`exists_bitReader_of_isPrefixFree`,
   `exists_reads_iff`).  Words that stand one after the other are read back without marks between them, and nothing
   else is read (`BitReader.read_inTurn_iff`).  Bits that were kept are saved (`BitReader.read_after`).
2. **Equally likely values.**  With `k = log₂ n` rounded down, `n` values need `n * k + 2 * (n - 2 ^ k)` bits
   altogether (`least_length`).  If a tag with `S` possible values is kept, `N * k + 2 * (N - S * 2 ^ k)` are left to
   read, now with `k = log₂ (N / S)` (`least_length_with_tag`), and every division attains this if its classes differ
   in size by at most one (`exists_finds_of_even`).  One more kept bit saves at most one bit for each value
   (`evenLength_le_double`).
3. **One division cannot serve both.**  Against somebody who watches the class it is best to make the classes as
   unequal as possible, for reading as equal as possible.  So no division is best for both if classes may be empty
   (`no_division_serves_both`).  With at least two classes, none of them empty, one division is best for both exactly if
   there is at most one more value than classes (`one_division_serves_both_iff`): with two labels the two disagree from
   four values on (`four_values_two_labels`).
4. **A given distribution.**  The least weighted length is what Huffman's rule adds up: join the two least weights
   (`least_weighted_length`, and `least_weighted_length_with_tag` if a tag is kept).  So a claimed best code can be
   checked by computing the rule (`best_iff_huffmanCost`).  The least length lies between the entropy and one bit more
   for each unit of weight (`Finds.entropy_le`, `huffmanCost_lt`).

Huffman's rule and the bounds by the entropy are classical (D. Huffman 1952; T. Cover, J. Thomas, *Elements of
information theory*, chapter 5).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RevisableMemory

open InformationTheory

universe uV uU

/-! ## 1. Whoever reads bit by bit and stops alone -/

/-- A reader of single bits: it is done and gives a value, or the next bit decides how it goes on. -/
inductive BitReader (V : Type uV) where
  | give (v : V)
  | ask (zero one : BitReader V)
  deriving DecidableEq, Repr

namespace BitReader

variable {V : Type uV} {U : Type uU}

/-- What a reader makes of a string of bits: a value and the bits that it has not touched, or nothing if the string ends
too early. -/
def read : BitReader V → List Bool → Option (V × List Bool)
  | give v, bits => some (v, bits)
  | ask _ _, [] => none
  | ask zero _, false :: bits => zero.read bits
  | ask _ one, true :: bits => one.read bits

/-- What follows after the value does not matter, and it is left alone. -/
theorem read_append {r : BitReader V} {bits rest more : List Bool} {v : V} (done : r.read bits = some (v, rest)) :
    r.read (bits ++ more) = some (v, rest ++ more) := by
  induction r generalizing bits with
  | give u => simpa [read] using done
  | ask zero one zeroIH oneIH =>
    match bits, done with
    | false :: bits, done => exact zeroIH done
    | true :: bits, done => exact oneIH done

/-- What was read is a beginning of the string, and this beginning alone would have been enough. -/
theorem read_eq_some_iff {r : BitReader V} {bits rest : List Bool} {v : V} :
    r.read bits = some (v, rest) ↔ ∃ w, bits = w ++ rest ∧ r.read w = some (v, []) := by
  constructor
  · intro done
    induction r generalizing bits with
    | give u =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj done
      exact ⟨[], rfl, rfl⟩
    | ask zero one zeroIH oneIH =>
      match bits, done with
      | false :: bits, done =>
        obtain ⟨w, rfl, enough⟩ := zeroIH done
        exact ⟨false :: w, rfl, enough⟩
      | true :: bits, done =>
        obtain ⟨w, rfl, enough⟩ := oneIH done
        exact ⟨true :: w, rfl, enough⟩
  · rintro ⟨w, rfl, enough⟩
    simpa using read_append (more := rest) enough

/-- The words after which a reader stops. -/
def words (r : BitReader V) : Set (List Bool) := {w | ∃ v, r.read w = some (v, [])}

/-- Every reader stops after some word. -/
theorem words_nonempty (r : BitReader V) : r.words.Nonempty := by
  induction r with
  | give v => exact ⟨[], v, rfl⟩
  | ask zero one zeroIH _ =>
    obtain ⟨w, v, reads⟩ := zeroIH
    exact ⟨false :: w, v, reads⟩

/-- **The words of a reader form a prefix-free set.** -/
theorem isPrefixFree_words (r : BitReader V) : IsPrefixFree r.words := by
  rintro x ⟨v, atX⟩ y ⟨u, atY⟩ ⟨t, rfl⟩
  have := (read_append (more := t) atX).symm.trans atY
  simp_all

/-! ### The word of a value -/

/-- The values that a reader can give, from left to right and as often as they occur. -/
def values : BitReader V → List V
  | give v => [v]
  | ask zero one => zero.values ++ one.values

/-- The word for a value, the first one if there are several. -/
def word [DecidableEq V] : BitReader V → V → Option (List Bool)
  | give u, v => if u = v then some [] else none
  | ask zero one, v =>
    match zero.word v with
    | some w => some (false :: w)
    | none => (one.word v).map (true :: ·)

/-- **Reading back.**  Whatever follows the word of a value, the reader gives the value and leaves exactly the rest. -/
theorem read_word_append [DecidableEq V] {r : BitReader V} {v : V} {w : List Bool} (found : r.word v = some w)
    (rest : List Bool) : r.read (w ++ rest) = some (v, rest) := by
  induction r generalizing w with
  | give u =>
    simp only [word, Option.ite_none_right_eq_some, Option.some.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    rfl
  | ask zero one zeroIH oneIH =>
    simp only [word] at found
    split at found
    · next u here =>
      obtain rfl := Option.some.inj found
      exact zeroIH here
    · obtain ⟨u, here, rfl⟩ := Option.map_eq_some_iff.mp found
      exact oneIH here

/-- Exactly the values at the leaves have a word. -/
theorem word_isSome_iff [DecidableEq V] {r : BitReader V} {v : V} : (r.word v).isSome ↔ v ∈ r.values := by
  induction r with
  | give u => simp only [word, values, List.mem_singleton]; split <;> simp_all [eq_comm]
  | ask zero one zeroIH oneIH =>
    rw [values, List.mem_append, ← zeroIH, ← oneIH, word]
    cases zero.word v <;> simp

/-- What a reader gives stands at one of its leaves. -/
theorem mem_values_of_read {r : BitReader V} {bits rest : List Bool} {v : V} (done : r.read bits = some (v, rest)) :
    v ∈ r.values := by
  induction r generalizing bits with
  | give u =>
    simp only [read, Option.some.injEq, Prod.mk.injEq] at done
    simp [values, done.1]
  | ask zero one zeroIH oneIH =>
    match bits, done with
    | false :: bits, done => exact List.mem_append_left _ (zeroIH done)
    | true :: bits, done => exact List.mem_append_right _ (oneIH done)

/-- If every value stands at one leaf, its word is the only one after which the reader gives it. -/
theorem word_eq_some_iff [DecidableEq V] {r : BitReader V} (once : r.values.Nodup) {v : V} {w : List Bool} :
    r.word v = some w ↔ r.read w = some (v, []) := by
  refine ⟨fun found => by simpa using read_word_append found [], fun done => ?_⟩
  induction r generalizing w with
  | give u =>
    simp only [read, Option.some.injEq, Prod.mk.injEq] at done
    simp [word, done]
  | ask zero one zeroIH oneIH =>
    obtain ⟨zeroOnce, oneOnce, apart⟩ := List.nodup_append.mp once
    match w, done with
    | false :: w, done => simp [word, zeroIH zeroOnce done]
    | true :: w, done =>
      have none : zero.word v = none := by
        rw [← Option.not_isSome_iff_eq_none, word_isSome_iff]
        exact fun inside => apart v inside v (mem_values_of_read done) rfl
      simp [word, none, oneIH oneOnce done]

/-- **The words of the values form a prefix-free set.** -/
theorem isPrefixFree_word [DecidableEq V] (r : BitReader V) : IsPrefixFree {w | ∃ v, r.word v = some w} :=
  r.isPrefixFree_words.anti fun _ ⟨v, found⟩ => ⟨v, by simpa using read_word_append found []⟩

end BitReader

/-! ### Every way of stopping alone is such a tree -/

section Stopping

variable {V : Type uV}

/-- Anybody who reads bit by bit knows at each moment only what was read so far.  `tells` is what is made of it: a
value, or `none` for one more bit.  Such a rule stops after `w` with `v` if it gives `v` there and has asked for more
at every earlier moment. -/
def StopsWith (tells : List Bool → Option V) (w : List Bool) (v : V) : Prop :=
  tells w = some v ∧ ∀ u, u <+: w → u ≠ w → tells u = none

/-- **Whoever stops alone, by whatever rule, stops after the words of a prefix-free set.** -/
theorem isPrefixFree_stopsWith (tells : List Bool → Option V) : IsPrefixFree {w | ∃ v, StopsWith tells w v} := by
  rintro x ⟨v, atX, _⟩ y ⟨_, _, before⟩ pre
  by_contra other
  simp [before x pre other] at atX

/-- **And every prefix-free set of words, finite or not, belongs to such a rule**: stop exactly after its words. -/
theorem stopsWith_iff_of_isPrefixFree {S : Set (List Bool)} [DecidablePred (· ∈ S)] (free : IsPrefixFree S)
    (value : List Bool → V) {w : List Bool} {v : V} :
    StopsWith (fun u => if u ∈ S then some (value u) else none) w v ↔ w ∈ S ∧ value w = v := by
  constructor
  · rintro ⟨atW, _⟩
    simpa using atW
  · rintro ⟨member, rfl⟩
    exact ⟨by simp [member], fun u pre other => ite_eq_right fun inside => other (free u inside w member pre)⟩

/-- A rule that has asked for a first bit goes on with the other bits by itself. -/
theorem stopsWith_cons {tells : List Bool → Option V} (first : tells [] = none) {b : Bool} {w : List Bool} {v : V} :
    StopsWith tells (b :: w) v ↔ StopsWith (fun x => tells (b :: x)) w v := by
  refine and_congr_right fun _ => ⟨fun before u pre other => before _ (List.cons_prefix_cons.mpr ⟨rfl, pre⟩) (by simpa),
    fun before u pre other => ?_⟩
  cases u with
  | nil => exact first
  | cons c u =>
    obtain ⟨rfl, inner⟩ := List.cons_prefix_cons.mp pre
    exact before u inner (by simpa using other)

/-- **Whoever always stops is a finite tree**: if the rule stops on every endless string of bits, there is a reader
that stops after the same words with the same values. -/
theorem exists_bitReader_of_always_stops (tells : List Bool → Option V)
    (stops : ∀ s : ℕ → Bool, ∃ n, tells ((List.range n).map s) ≠ none) :
    ∃ r : BitReader V, ∀ w v, r.read w = some (v, []) ↔ StopsWith tells w v := by
  -- from `u` on it is a tree
  let Tree (u : List Bool) : Prop :=
    ∃ r : BitReader V, ∀ w v, r.read w = some (v, []) ↔ StopsWith (fun x => tells (u ++ x)) w v
  have stop {u : List Bool} {v : V} (here : tells u = some v) : Tree u := by
    refine ⟨.give v, fun w v' => ?_⟩
    simp only [BitReader.read, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simpa using here, fun x pre other => absurd (List.prefix_nil.mp pre) other⟩
    · rintro ⟨atW, before⟩
      by_cases empty : w = []
      · subst empty
        simpa [here] using atW
      · simpa [here] using before [] List.nil_prefix (Ne.symm empty)
  have more {u : List Bool} (here : tells u = none) (each : ∀ b, Tree (u ++ [b])) : Tree u := by
    obtain ⟨zero, zeroSame⟩ := each false
    obtain ⟨one, oneSame⟩ := each true
    have first : (fun x => tells (u ++ x)) [] = none := by simpa using here
    refine ⟨.ask zero one, fun w v => ?_⟩
    match w with
    | [] => simp [BitReader.read, StopsWith, here]
    | false :: w => rw [stopsWith_cons first]; simpa [BitReader.read] using zeroSame w v
    | true :: w => rw [stopsWith_cons first]; simpa [BitReader.read] using oneSame w v
  by_contra no
  -- otherwise it can be led on for ever
  have next (u : {u // ¬ Tree u}) : ∃ b, ¬ Tree (u.1 ++ [b]) := by
    by_contra all
    push Not at all
    cases here : tells u.1 with
    | none => exact u.2 (more here all)
    | some v => exact u.2 (stop here)
  choose bit still using next
  let path (n : ℕ) : {u // ¬ Tree u} := Nat.rec ⟨[], by simpa [Tree] using no⟩ (fun _ u => ⟨u.1 ++ [bit u], still u⟩) n
  have along (n : ℕ) : (path n).1 = (List.range n).map fun n => bit (path n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ← ih]; rfl
  obtain ⟨n, done⟩ := stops fun n => bit (path n)
  rw [← along] at done
  obtain ⟨v, here⟩ := Option.ne_none_iff_exists'.mp done
  exact (path n).2 (stop here)

/-- **Every finite prefix-free set of words that is not empty is read by a tree**, whatever the words stand for.  The
words stay as they are, and so do their lengths. -/
theorem exists_bitReader_of_isPrefixFree {S : Set (List Bool)} (finite : S.Finite) (nonempty : S.Nonempty)
    (free : IsPrefixFree S) (value : List Bool → V) :
    ∃ r : BitReader V, ∀ w ∈ S, r.read w = some (value w, []) := by
  classical
  obtain ⟨w₀, _⟩ := nonempty
  obtain ⟨m, long⟩ := (finite.image List.length).bddAbove
  have short {w : List Bool} (member : w ∈ S) : w.length ≤ m := long ⟨w, member, rfl⟩
  -- the rule: stop after a word, and also when no word can follow any more
  let tells (u : List Bool) : Option V :=
    if u ∈ S then some (value u) else if ∃ w ∈ S, u <+: w then none else some (value w₀)
  obtain ⟨r, same⟩ := exists_bitReader_of_always_stops tells fun s => ⟨m + 1, by
    have beyond : ¬ ∃ w ∈ S, (List.range (m + 1)).map s <+: w := fun ⟨w, member, pre⟩ => by
      have := pre.length_le.trans (short member)
      simp at this
    have out : (List.range (m + 1)).map s ∉ S := fun inside => beyond ⟨_, inside, List.prefix_rfl⟩
    simp only [tells, ite_eq_right out, ite_eq_right beyond]
    simp⟩
  refine ⟨r, fun w member => (same w _).mpr ⟨by simp only [tells, ite_eq_left member], fun u pre other => ?_⟩⟩
  have out : u ∉ S := fun inside => other (free u inside w member pre)
  simp only [tells, ite_eq_right out, ite_eq_left (⟨w, member, pre⟩ : ∃ w ∈ S, u <+: w)]

/-- **Trees and prefix-free codes are the same thing.**  There is a reader that gives `v` after `word v`, for all values
in a finite set that is not empty, exactly if these words are different and form a prefix-free set. -/
theorem exists_reads_iff {A : Finset V} (nonempty : A.Nonempty) {word : V → List Bool} :
    (∃ r : BitReader V, ∀ v ∈ A, r.read (word v) = some (v, [])) ↔
      Set.InjOn word A ∧ IsPrefixFree (word '' (A : Set V)) := by
  constructor
  · rintro ⟨r, reads⟩
    refine ⟨fun u inU v inV same => ?_, r.isPrefixFree_words.anti ?_⟩
    · have := (reads u inU).symm.trans ((congrArg r.read same).trans (reads v inV))
      simpa using this
    · rintro _ ⟨v, member, rfl⟩
      exact ⟨v, reads v member⟩
  · rintro ⟨injective, free⟩
    obtain ⟨v₀, member₀⟩ := nonempty
    have : Nonempty V := ⟨v₀⟩
    obtain ⟨r, reads⟩ := exists_bitReader_of_isPrefixFree (A.finite_toSet.image word) ⟨_, v₀, member₀, rfl⟩ free
      (Function.invFunOn word A)
    refine ⟨r, fun v member => ?_⟩
    rw [reads _ ⟨v, member, rfl⟩, injective.leftInvOn_invFunOn member]

end Stopping

/-! ### One value after the other, and what is known before -/

namespace BitReader

variable {V : Type uV} {U : Type uU}

/-- Go on, after the value of `r`, with the reader that `next` has for it. -/
def bind : BitReader V → (V → BitReader U) → BitReader U
  | give v, next => next v
  | ask zero one, next => ask (zero.bind next) (one.bind next)

/-- Whoever goes on reads on where the first value ended. -/
theorem read_bind_eq_some_iff {r : BitReader V} {next : V → BitReader U} {bits rest : List Bool} {u : U} :
    (r.bind next).read bits = some (u, rest) ↔
      ∃ v middle, r.read bits = some (v, middle) ∧ (next v).read middle = some (u, rest) := by
  induction r generalizing bits with
  | give v =>
    simp only [bind, read, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun done => ⟨v, bits, ⟨rfl, rfl⟩, done⟩, fun ⟨_, _, ⟨rfl, rfl⟩, done⟩ => done⟩
  | ask zero one zeroIH oneIH =>
    match bits with
    | [] => simp [bind, read]
    | false :: bits => exact zeroIH
    | true :: bits => exact oneIH

/-- One value with each of the readers, in turn. -/
def inTurn : List (BitReader V) → BitReader (List V)
  | [] => give []
  | r :: rs => r.bind fun v => (inTurn rs).bind fun vs => give (v :: vs)

/-- The words of the values, one after the other, each in the code of the reader whose turn it is. -/
def encode [DecidableEq V] : List (BitReader V) → List V → Option (List Bool)
  | [], [] => some []
  | r :: rs, v :: vs => (r.word v).bind fun w => (encode rs vs).map (w ++ ·)
  | _, _ => none

/-- **Words that stand one after the other need no marks.**  The readers, in turn, make the values `vs` of a string of
bits and leave `rest`, exactly if the string consists of the words of `vs` and then `rest`.  So what was written is
read back, and nothing is ever read that was not written. -/
theorem read_inTurn_iff [DecidableEq V] {rs : List (BitReader V)} (once : ∀ r ∈ rs, r.values.Nodup)
    {bits rest : List Bool} {vs : List V} :
    (inTurn rs).read bits = some (vs, rest) ↔ ∃ w, encode rs vs = some w ∧ bits = w ++ rest := by
  induction rs generalizing bits rest vs with
  | nil =>
    cases vs with
    | nil => simp [inTurn, read, encode]
    | cons v vs => simp [inTurn, read, encode]
  | cons r rs ih =>
    have here := once r List.mem_cons_self
    have later {bits rest : List Bool} {vs : List V} :
        (inTurn rs).read bits = some (vs, rest) ↔ ∃ w, encode rs vs = some w ∧ bits = w ++ rest :=
      ih fun r' member => once r' (List.mem_cons_of_mem r member)
    have first {bits middle : List Bool} {v : V} :
        r.read bits = some (v, middle) ↔ ∃ w, bits = w ++ middle ∧ r.word v = some w := by
      rw [read_eq_some_iff]
      simp only [word_eq_some_iff here]
    simp only [inTurn, read_bind_eq_some_iff, later, first]
    constructor
    · rintro ⟨v, middle, ⟨w, rfl, found⟩, vs', _, ⟨w', encoded, rfl⟩, done⟩
      simp only [read, Option.some.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl⟩ := done
      exact ⟨w ++ w', by simp [encode, found, encoded], by simp⟩
    · rintro ⟨w, encoded, rfl⟩
      cases vs with
      | nil => simp [encode] at encoded
      | cons v vs =>
        obtain ⟨first, found, others⟩ := Option.bind_eq_some_iff.mp encoded
        obtain ⟨w', encoded', rfl⟩ := Option.map_eq_some_iff.mp others
        exact ⟨v, w' ++ rest, ⟨first, by simp, found⟩, vs, rest, ⟨w', encoded', rfl⟩, rfl⟩

/-- What is left of a reader who knows the first bits already. -/
def after : BitReader V → List Bool → BitReader V
  | give v, _ => give v
  | ask zero one, [] => ask zero one
  | ask zero _, false :: bits => zero.after bits
  | ask _ one, true :: bits => one.after bits

/-- **Bits that were kept are saved**: whoever knows the first bits of a word reads the other ones and gives the same
value. -/
theorem read_after {r : BitReader V} {kept rest : List Bool} {v : V} (whole : r.read (kept ++ rest) = some (v, [])) :
    (r.after kept).read rest = some (v, []) := by
  induction r generalizing kept with
  | give u =>
    simp only [read, Option.some.injEq, Prod.mk.injEq, List.append_eq_nil_iff] at whole
    simp [after, read, whole]
  | ask zero one zeroIH oneIH =>
    match kept, whole with
    | [], whole => exact whole
    | false :: kept, whole => exact zeroIH whole
    | true :: kept, whole => exact oneIH whole

end BitReader

/-! ## 2. Equally likely values, with and without a kept tag -/

section Even

variable {V : Type uV} {κ : Type uU}

/-- Whoever has kept the tag of a value reads with the reader for this tag.  Every value `v` in `A` is found: the reader
gives it after `word v`. -/
def Finds (A : Finset V) (tag : V → κ) (r : κ → BitReader V) (word : V → List Bool) : Prop :=
  ∀ v ∈ A, (r (tag v)).read (word v) = some (v, [])

variable [Fintype κ] {A : Finset V} {tag : V → κ} {r : κ → BitReader V} {word : V → List Bool}

/-- **Kraft's inequality with a tag**: a word of length `l` takes the room `(1 / 2) ^ l`, and there is room `1` for each
tag. -/
theorem Finds.kraft (finds : Finds A tag r word) : ∑ v ∈ A, (1 / 2 : ℝ) ^ (word v).length ≤ Fintype.card κ := by
  classical
  have each (c : κ) : ∑ v ∈ A.filter (fun v => tag v = c), (1 / 2 : ℝ) ^ (word v).length ≤ 1 := by
    have reads (v : V) (member : v ∈ A.filter fun v => tag v = c) : (r c).read (word v) = some (v, []) := by
      obtain ⟨inside, rfl⟩ := Finset.mem_filter.mp member
      exact finds v inside
    have injective : Set.InjOn word (A.filter fun v => tag v = c) := fun u inU v inV same => by
      have := (reads u inU).symm.trans ((congrArg (r c).read same).trans (reads v inV))
      simpa using this
    have free : IsPrefixFree (((A.filter fun v => tag v = c).image word : Finset (List Bool)) : Set (List Bool)) :=
      (r c).isPrefixFree_words.anti fun w member => by
        obtain ⟨v, inside, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp member)
        exact ⟨v, reads v inside⟩
    simpa [Finset.sum_image injective] using free.finsetSum_one_div_card_pow_length_le_one
  calc ∑ v ∈ A, (1 / 2 : ℝ) ^ (word v).length
      = ∑ c, ∑ v ∈ A.filter (fun v => tag v = c), (1 / 2 : ℝ) ^ (word v).length := (Finset.sum_fiberwise A tag _).symm
    _ ≤ ∑ _c : κ, (1 : ℝ) := Finset.sum_le_sum fun c _ => each c
    _ = Fintype.card κ := by simp

/-- The line through two neighbours on the curve `l ↦ 2 ^ (k - l)` lies nowhere above it. -/
theorem line_le_curve (k l : ℕ) : (k + 2 : ℝ) ≤ l + 2 * (2 ^ k * (1 / 2) ^ l) := by
  rcases Nat.lt_or_ge k l with less | le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt less
    have half : (2 : ℝ) ^ k * (1 / 2) ^ (k + d + 1) = (1 / 2) ^ (d + 1) := by
      rw [add_assoc, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [half]
    cases d with
    | zero => norm_num; linarith
    | succ d =>
      have : (0 : ℝ) < (1 / 2) ^ (d + 1 + 1) := by positivity
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) d]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    have double : (2 : ℝ) ^ (l + d) * (1 / 2) ^ l = 2 ^ d := by
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num
    have : (d + 1 : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
    rw [double]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]

/-- A lower bound for every `k`. -/
theorem Finds.card_mul_le (finds : Finds A tag r word) (k : ℕ) :
    A.card * (k + 2) ≤ ∑ v ∈ A, (word v).length + 2 * (Fintype.card κ * 2 ^ k) := by
  have : (A.card * (k + 2) : ℝ) ≤ ∑ v ∈ A, ((word v).length : ℝ) + 2 * (Fintype.card κ * 2 ^ k) := by
    calc (A.card * (k + 2) : ℝ) = ∑ _v ∈ A, (k + 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ A, ((word v).length + 2 * (2 ^ k * (1 / 2) ^ (word v).length) : ℝ) :=
        Finset.sum_le_sum fun v _ => line_le_curve k _
      _ = ∑ v ∈ A, ((word v).length : ℝ) + 2 * (2 ^ k * ∑ v ∈ A, (1 / 2 : ℝ) ^ (word v).length) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left finds.kraft (by positivity : (0 : ℝ) ≤ 2 ^ k)
        linarith
  exact_mod_cast this

/-- `N * k + 2 * (N - S * 2 ^ k)`, where `k` is the logarithm of `N / S`, rounded down: the least total length of the
words for `N` values if a tag with `S` possible values is kept (`least_length_with_tag`). -/
def evenLength (S N : ℕ) : ℕ := N * Nat.log 2 (N / S) + 2 * (N - S * 2 ^ Nat.log 2 (N / S))

/-- **No tag and no readers need less than `evenLength`.** -/
theorem Finds.evenLength_le (finds : Finds A tag r word) :
    evenLength (Fintype.card κ) A.card ≤ ∑ v ∈ A, (word v).length := by
  have bound := finds.card_mul_le (Nat.log 2 (A.card / Fintype.card κ))
  unfold evenLength
  rcases Nat.eq_zero_or_pos (A.card / Fintype.card κ) with none | some
  · rw [none] at bound ⊢
    simp only [Nat.log_zero_right, zero_add, pow_zero, mul_one, mul_zero] at bound ⊢
    omega
  · have fits := (Nat.mul_le_mul_left (Fintype.card κ) (Nat.pow_log_le_self 2 some.ne')).trans
      (Nat.mul_div_le A.card (Fintype.card κ))
    rw [mul_add] at bound
    omega

/-- For `n` values with `2 ^ k ≤ n ≤ 2 ^ (k + 1)` there is a reader whose words have the total length
`n * (k + 2) - 2 * 2 ^ k`: halve the values again and again. -/
theorem exists_even_reader (k : ℕ) (A : Finset V) (low : 2 ^ k ≤ A.card) (high : A.card ≤ 2 ^ (k + 1)) :
    ∃ (r : BitReader V) (word : V → List Bool), (∀ v ∈ A, r.read (word v) = some (v, [])) ∧
      ∑ v ∈ A, (word v).length + 2 * 2 ^ k = A.card * (k + 2) := by
  classical
  induction k generalizing A with
  | zero =>
    rw [pow_zero] at low
    rw [zero_add, pow_one] at high
    obtain one | two : A.card = 1 ∨ A.card = 2 := by omega
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨.give v, fun _ => [], by simp [BitReader.read], by simp⟩
    · obtain ⟨u, v, different, rfl⟩ := Finset.card_eq_two.mp two
      refine ⟨.ask (.give u) (.give v), fun x => if x = u then [false] else [true], ?_, ?_⟩
      · simp [BitReader.read, different.symm]
      · simp [Finset.sum_pair different, different.symm, two]
  | succ k ih =>
    obtain ⟨B, inside, half⟩ := Finset.exists_subset_card_eq (Nat.div_le_self A.card 2)
    have both : (A \ B).card = A.card - A.card / 2 := by rw [Finset.card_sdiff_of_subset inside, half]
    rw [pow_succ] at low high
    obtain ⟨zero, zeroWord, zeroReads, zeroSum⟩ := ih B (by omega) (by omega)
    obtain ⟨one, oneWord, oneReads, oneSum⟩ := ih (A \ B) (by omega) (by omega)
    refine ⟨.ask zero one, fun v => if v ∈ B then false :: zeroWord v else true :: oneWord v, fun v member => ?_, ?_⟩
    · by_cases here : v ∈ B
      · simp only [here, ite_true]
        exact zeroReads v here
      · simp only [here, ite_false]
        exact oneReads v (Finset.mem_sdiff.mpr ⟨member, here⟩)
    · have inB : ∑ v ∈ B, (if v ∈ B then false :: zeroWord v else true :: oneWord v).length =
          ∑ v ∈ B, (zeroWord v).length + B.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v here => by simp [here]
      have outB : ∑ v ∈ A \ B, (if v ∈ B then false :: zeroWord v else true :: oneWord v).length =
          ∑ v ∈ A \ B, (oneWord v).length + (A \ B).card := by
        rw [Finset.card_eq_sum_ones (A \ B), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v out => by simp [(Finset.mem_sdiff.mp out).2]
      rw [← Finset.sum_sdiff inside, inB, outB, pow_succ]
      have total : A.card = B.card + (A \ B).card := by omega
      rw [total, add_mul]
      have grow (n : ℕ) : n * (k + 1 + 2) = n * (k + 2) + n := by ring
      rw [grow, grow]
      omega

open Classical in
/-- **Every division into classes whose sizes differ by at most one attains `evenLength`**, if the class is the tag. -/
theorem exists_finds_of_even [Nonempty V] (tag : V → κ) (even : ∀ c d, (A.filter fun v => tag v = c).card ≤
    (A.filter fun v => tag v = d).card + 1) :
    ∃ (r : κ → BitReader V) (word : V → List Bool), Finds A tag r word ∧
      ∑ v ∈ A, (word v).length = evenLength (Fintype.card κ) A.card := by
  have : Nonempty κ := ⟨tag (Classical.arbitrary V)⟩
  have some : 0 < Fintype.card κ := Fintype.card_pos
  have total : ∑ c, (A.filter fun v => tag v = c).card = A.card := (Finset.card_eq_sum_card_fiberwise fun v _ =>
    Finset.mem_coe.mpr (Finset.mem_univ (tag v))).symm
  set size := fun c => (A.filter fun v => tag v = c).card with hsize
  set q := A.card / Fintype.card κ with hq
  -- so every class has `q` or `q + 1` values
  have low (c : κ) : q ≤ size c := by
    by_contra less
    have : ∑ d, size d < ∑ _d : κ, q := Finset.sum_lt_sum
      (fun d _ => (even d c).trans (by change size c + 1 ≤ q; omega)) ⟨c, Finset.mem_univ c, by omega⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, total] at this
    exact absurd (Nat.mul_div_le A.card (Fintype.card κ)) (not_le.mpr this)
  have high (c : κ) : size c ≤ q + 1 := by
    by_contra more
    have : ∑ _d : κ, (q + 1) ≤ ∑ d, size d :=
      Finset.sum_le_sum fun d _ => by have := even c d; change size c ≤ size d + 1 at this; omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, total] at this
    exact absurd (Nat.lt_mul_div_succ A.card some) (not_lt.mpr this)
  rcases Nat.eq_zero_or_pos q with none | positive
  · -- the tag says everything
    refine ⟨fun c => .give (if h : (A.filter fun v => tag v = c).Nonempty then h.choose else Classical.arbitrary V),
      fun _ => [], fun v member => ?_, ?_⟩
    · have here : v ∈ A.filter fun u => tag u = tag v := Finset.mem_filter.mpr ⟨member, rfl⟩
      have single := Finset.card_le_one.mp ((high (tag v)).trans (by omega))
      have filled : (A.filter fun u => tag u = tag v).Nonempty := ⟨v, here⟩
      simp only [BitReader.read, dite_eq_left filled, single _ filled.choose_spec _ here]
    · have few : A.card < Fintype.card κ := by
        by_contra enough
        exact absurd (Nat.div_pos (not_lt.mp enough) some) (by omega)
      simp only [evenLength, ← hq, none, Nat.log_zero_right, pow_zero, List.length_nil, Finset.sum_const_zero]
      omega
  · set k := Nat.log 2 q with hk
    have atMost : 2 ^ k ≤ q := Nat.pow_log_le_self 2 positive.ne'
    have below : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
    choose r word reads sum using fun c =>
      exists_even_reader k (A.filter fun v => tag v = c) (atMost.trans (low c)) ((high c).trans below)
    refine ⟨r, fun v => word (tag v) v, fun v member => reads _ v (Finset.mem_filter.mpr ⟨member, rfl⟩), ?_⟩
    have split : ∑ v ∈ A, (word (tag v) v).length =
        ∑ c, ∑ v ∈ A.filter (fun v => tag v = c), (word c v).length := by
      rw [← Finset.sum_fiberwise A tag]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v member => by
        rw [(Finset.mem_filter.mp member).2]
    have whole : ∑ v ∈ A, (word (tag v) v).length + 2 * (Fintype.card κ * 2 ^ k) = A.card * k + 2 * A.card := by
      calc ∑ v ∈ A, (word (tag v) v).length + 2 * (Fintype.card κ * 2 ^ k)
          = ∑ c, (∑ v ∈ A.filter (fun v => tag v = c), (word c v).length + 2 * 2 ^ k) := by
            rw [split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
        _ = ∑ c, size c * (k + 2) := Finset.sum_congr rfl fun c _ => sum c
        _ = A.card * k + 2 * A.card := by rw [← Finset.sum_mul, total]; ring
    have fits : Fintype.card κ * 2 ^ k ≤ A.card :=
      (Nat.mul_le_mul_left _ atMost).trans (Nat.mul_div_le A.card (Fintype.card κ))
    rw [evenLength, ← hq, ← hk]
    change ∑ v ∈ A, (word (tag v) v).length = _
    omega

end Even

/-- To divide numbers by their rest modulo `S` is such a division. -/
theorem even_mod {N S : ℕ} (positive : 0 < S) (c d : Fin S) :
    (Finset.univ.filter fun i : Fin N => (⟨i % S, Nat.mod_lt _ positive⟩ : Fin S) = c).card ≤
      (Finset.univ.filter fun i : Fin N => (⟨i % S, Nat.mod_lt _ positive⟩ : Fin S) = d).card + 1 := by
  have size (c : Fin S) : (Finset.univ.filter fun i : Fin N => (⟨i % S, Nat.mod_lt _ positive⟩ : Fin S) = c).card =
      N / S + if (c : ℕ) % S < N % S then 1 else 0 := by
    rw [← Nat.count_modEq_card N positive, Nat.count_eq_card_filter_range, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range,
      Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt c.isLt]
    exact ⟨fun ⟨i, same, equal⟩ => equal ▸ ⟨i.isLt, same⟩, fun ⟨less, same⟩ => ⟨⟨x, less⟩, same, rfl⟩⟩
  rw [size, size]
  split <;> split <;> omega

/-- **The least number of bits with a kept tag.**  Of `N` equally likely values a tag with `S` possible values is
kept, and the rest is read with a reader for each tag.  Over all tags and all readers, the least total length is
`N * k + 2 * (N - S * 2 ^ k)`, where `k` is the logarithm of `N / S`, rounded down. -/
theorem least_length_with_tag {N S : ℕ} (values : 0 < N) (tags : 0 < S) :
    IsLeast {L | ∃ (tag : Fin N → Fin S) (r : Fin S → BitReader (Fin N)) (word : Fin N → List Bool),
      (∀ i, (r (tag i)).read (word i) = some (i, [])) ∧ ∑ i, (word i).length = L}
      (N * Nat.log 2 (N / S) + 2 * (N - S * 2 ^ Nat.log 2 (N / S))) := by
  have : Nonempty (Fin N) := ⟨⟨0, values⟩⟩
  constructor
  · obtain ⟨r, word, finds, sum⟩ := exists_finds_of_even (A := Finset.univ)
      (fun i : Fin N => (⟨i % S, Nat.mod_lt _ tags⟩ : Fin S)) fun c d => by convert even_mod tags c d
    refine ⟨_, r, word, fun i => finds i (Finset.mem_univ i), ?_⟩
    simpa [evenLength] using sum
  · rintro _ ⟨tag, r, word, reads, rfl⟩
    simpa [evenLength] using Finds.evenLength_le (A := Finset.univ) fun i _ => reads i

/-- **Equally likely values.**  The least total length of the words of `n` values, over all readers that can give each
of them, is `n * k + 2 * (n - 2 ^ k)`, where `k` is the logarithm of `n`, rounded down. -/
theorem least_length {n : ℕ} (positive : 0 < n) :
    IsLeast {L | ∃ (r : BitReader (Fin n)) (word : Fin n → List Bool),
      (∀ i, r.read (word i) = some (i, [])) ∧ ∑ i, (word i).length = L}
      (n * Nat.log 2 n + 2 * (n - 2 ^ Nat.log 2 n)) := by
  have least := least_length_with_tag positive one_pos
  simp only [Nat.div_one, one_mul] at least
  refine ⟨?_, ?_⟩
  · obtain ⟨tag, r, word, reads, sum⟩ := least.1
    exact ⟨r 0, word, fun i => by rw [← Subsingleton.elim (tag i) 0]; exact reads i, sum⟩
  · rintro _ ⟨r, word, reads, rfl⟩
    exact least.2 ⟨fun _ => 0, fun _ => r, word, reads, rfl⟩

/-- As long as there are two values for each tag, **one more kept bit saves exactly one bit for each value**. -/
theorem evenLength_double {S N : ℕ} (positive : 0 < S) (enough : 2 * S ≤ N) :
    evenLength S N = evenLength (2 * S) N + N := by
  have two : 2 ≤ N / S := (Nat.le_div_iff_mul_le positive).mpr enough
  have less : Nat.log 2 (N / (2 * S)) + 1 = Nat.log 2 (N / S) := by
    rw [mul_comm 2 S, ← Nat.div_div_eq_div_mul, Nat.log_div_base]
    exact Nat.sub_add_cancel (Nat.log_pos one_lt_two two)
  rw [evenLength, evenLength, ← less, pow_succ, mul_add_one, mul_comm 2 S, mul_assoc S 2, mul_comm (2 ^ _) 2]
  ring

/-- **One more kept bit saves at most one bit for each value**, on the average over all of them. -/
theorem evenLength_le_double {S N : ℕ} (positive : 0 < S) : evenLength S N ≤ evenLength (2 * S) N + N := by
  rcases Nat.lt_or_ge N (2 * S) with few | enough
  · have small : N / S < 2 := (Nat.div_lt_iff_lt_mul positive).mpr few
    have zero : Nat.log 2 (N / S) = 0 := Nat.log_of_lt small
    rw [evenLength, zero]
    omega
  · exact (evenLength_double positive enough).le

/-- If the numbers of values and of tags are powers of two, words of different lengths do not help: each value needs
`n - b` bits. -/
theorem evenLength_two_pow {b n : ℕ} (le : b ≤ n) : evenLength (2 ^ b) (2 ^ n) = 2 ^ n * (n - b) := by
  rw [evenLength, Nat.pow_div le two_pos, Nat.log_pow one_lt_two, ← pow_add, Nat.add_sub_cancel' le, Nat.sub_self,
    mul_zero, add_zero]

/-- Whatever the cost, readers that can give each value and prefix-free codes have the same costs. -/
theorem costs_of_readers_eq {n : ℕ} (positive : 0 < n) (cost : (Fin n → List Bool) → ℕ) :
    {L | ∃ (r : BitReader (Fin n)) (word : Fin n → List Bool), (∀ i, r.read (word i) = some (i, [])) ∧ cost word = L} =
      {L | ∃ word : Fin n → List Bool, Function.Injective word ∧ IsPrefixFree (Set.range word) ∧ cost word = L} := by
  have : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, positive⟩, Finset.mem_univ _⟩
  have same (word : Fin n → List Bool) : (∃ r : BitReader (Fin n), ∀ i, r.read (word i) = some (i, [])) ↔
      Function.Injective word ∧ IsPrefixFree (Set.range word) := by
    simpa [Set.injOn_univ] using exists_reads_iff this (word := word)
  ext L
  constructor
  · rintro ⟨r, word, reads, sum⟩
    obtain ⟨injective, free⟩ := (same word).mp ⟨r, reads⟩
    exact ⟨word, injective, free, sum⟩
  · rintro ⟨word, injective, free, sum⟩
    obtain ⟨r, reads⟩ := (same word).mpr ⟨injective, free⟩
    exact ⟨r, word, reads, sum⟩

/-- `least_length` for codes: no `n` words that form a prefix-free set are shorter. -/
theorem least_length_of_isPrefixFree {n : ℕ} (positive : 0 < n) :
    IsLeast {L | ∃ word : Fin n → List Bool, Function.Injective word ∧ IsPrefixFree (Set.range word) ∧
      ∑ i, (word i).length = L} (n * Nat.log 2 n + 2 * (n - 2 ^ Nat.log 2 n)) :=
  costs_of_readers_eq positive (fun word => ∑ i, (word i).length) ▸ least_length positive

/-! ## 3. One division cannot serve both -/

section Both

open Mettapedia.Logic.WorldModel.DefiniteViews

variable {V : Type uV} {κ : Type uU} [Fintype κ]

open Classical in
/-- How many bits have to be read, for all values together, by somebody who knows the class. -/
noncomputable def classLength (cls : V → κ) (A : Finset V) : ℕ :=
  ∑ c, evenLength 1 (A.filter fun v => cls v = c).card

/-- **What a given division costs a reader**: if the class is the tag, `classLength` is the least total length. -/
theorem isLeast_classLength [Nonempty V] (cls : V → κ) (A : Finset V) :
    IsLeast {L | ∃ (r : κ → BitReader V) (word : V → List Bool), Finds A cls r word ∧ ∑ v ∈ A, (word v).length = L}
      (classLength cls A) := by
  classical
  have split (length : V → ℕ) : ∑ v ∈ A, length v = ∑ c, ∑ v ∈ A.filter (fun v => cls v = c), length v :=
    (Finset.sum_fiberwise A cls length).symm
  constructor
  · choose r word finds sum using fun c => exists_finds_of_even (A := A.filter fun v => cls v = c) (fun _ : V => ())
      fun _ _ => by simp
    refine ⟨fun c => r c (), fun v => word (cls v) v, fun v member => finds _ v (Finset.mem_filter.mpr ⟨member, rfl⟩), ?_⟩
    rw [split, classLength]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc ∑ v ∈ A.filter (fun v => cls v = c), (word (cls v) v).length
        = ∑ v ∈ A.filter (fun v => cls v = c), (word c v).length :=
          Finset.sum_congr rfl fun v member => by rw [(Finset.mem_filter.mp member).2]
      _ = _ := by rw [sum c, Fintype.card_unit]
  · rintro _ ⟨r, word, finds, rfl⟩
    rw [split, classLength]
    refine Finset.sum_le_sum fun c _ => ?_
    have inClass : Finds (A.filter fun v => cls v = c) (fun _ => ()) (fun _ => r c) word := fun v member => by
      obtain ⟨inside, rfl⟩ := Finset.mem_filter.mp member
      exact finds v inside
    have := inClass.evenLength_le
    rw [Fintype.card_unit] at this
    convert this

/-- The value, for any way to decide which class a value belongs to. -/
theorem classLength_eq [DecidableEq κ] (cls : V → κ) (A : Finset V) :
    classLength cls A = ∑ c, evenLength 1 (A.filter fun v => cls v = c).card := by
  rw [classLength]
  congr!

/-- One value moves from class `cls p` to class `d`: only the terms of these two classes change. -/
theorem sum_card_move [DecidableEq V] [DecidableEq κ] {M : Type*} [AddCommMonoid M] (f : ℕ → M) (cls : V → κ)
    {A : Finset V} {p : V} (member : p ∈ A) {d : κ} (other : d ≠ cls p) :
    (∑ e, f (A.filter fun v => Function.update cls p d v = e).card) + (f (A.filter fun v => cls v = cls p).card +
        f (A.filter fun v => cls v = d).card) =
      (∑ e, f (A.filter fun v => cls v = e).card) + (f ((A.filter fun v => cls v = cls p).card - 1) +
        f ((A.filter fun v => cls v = d).card + 1)) := by
  have leaves : (A.filter fun v => Function.update cls p d v = cls p) = (A.filter fun v => cls v = cls p).erase p := by
    ext v
    by_cases here : v = p
    · subst here; simp [other]
    · simp [here]
  have enters : (A.filter fun v => Function.update cls p d v = d) = insert p (A.filter fun v => cls v = d) := by
    ext v
    by_cases here : v = p
    · subst here; simp [member]
    · simp [here]
  have stays (e : κ) (notFrom : e ≠ cls p) (notTo : e ≠ d) :
      (A.filter fun v => Function.update cls p d v = e) = A.filter fun v => cls v = e := by
    ext v
    by_cases here : v = p
    · subst here; simp [notFrom.symm, notTo.symm]
    · simp [here]
  have inD : d ∈ (Finset.univ : Finset κ).erase (cls p) := Finset.mem_erase.mpr ⟨other, Finset.mem_univ d⟩
  have rest : ∑ e ∈ (Finset.univ.erase (cls p)).erase d, f (A.filter fun v => Function.update cls p d v = e).card =
      ∑ e ∈ (Finset.univ.erase (cls p)).erase d, f (A.filter fun v => cls v = e).card :=
    Finset.sum_congr rfl fun e inside => by
      rw [stays e (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase inside)) (Finset.ne_of_mem_erase inside)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cls p)), ← Finset.add_sum_erase _ _ inD, rest, leaves, enters,
    Finset.card_erase_of_mem (s := A.filter fun v => cls v = cls p) (Finset.mem_filter.mpr ⟨member, rfl⟩),
    Finset.card_insert_of_notMem fun inside => other (Finset.mem_filter.mp inside).2.symm,
    ← Finset.add_sum_erase _ (fun e => f (A.filter fun v => cls v = e).card) (Finset.mem_univ (cls p)),
    ← Finset.add_sum_erase _ (fun e => f (A.filter fun v => cls v = e).card) inD]
  abel

/-- What one more value adds: the logarithm of the number of values before, rounded down, and two. -/
theorem evenLength_succ {m : ℕ} (positive : 0 < m) :
    evenLength 1 (m + 1) = evenLength 1 m + Nat.log 2 m + 2 := by
  simp only [evenLength, Nat.div_one, one_mul]
  set k := Nat.log 2 m with hk
  have low : 2 ^ k ≤ m := Nat.pow_log_le_self 2 positive.ne'
  have high : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  rcases Nat.lt_or_ge (m + 1) (2 ^ (k + 1)) with less | full
  · rw [(Nat.log_eq_iff (by omega)).mpr ⟨by omega, less⟩, add_mul]
    omega
  · have equal : m + 1 = 2 ^ (k + 1) := le_antisymm high full
    have value : Nat.log 2 (m + 1) = k + 1 := by rw [equal, Nat.log_pow one_lt_two]
    have expand : (m + 1) * (k + 1) = m * k + k + m + 1 := by ring
    rw [value, ← equal, Nat.sub_self, expand]
    rw [pow_succ] at equal
    omega

omit [Fintype κ] in
/-- To move a value out of a class with at least two of them leaves no class empty. -/
theorem surjective_move {cls : V → κ} [DecidableEq V] [DecidableEq κ] (onto : Function.Surjective cls) {p q : V}
    (other : q ≠ p) (same : cls q = cls p) (d : κ) : Function.Surjective (Function.update cls p d) := fun e => by
  obtain ⟨v, rfl⟩ := onto e
  by_cases here : v = p
  · exact ⟨q, by rw [Function.update_of_ne other, same, here]⟩
  · exact ⟨v, Function.update_of_ne here _ _⟩

variable [Fintype V] [DecidableEq V] [DecidableEq κ]

/-- The price of being observed falls if a value moves to a class that is not smaller than its own. -/
theorem classPrice_move_lt (cls : V → κ) {p : V} {d : κ} (apart : d ≠ cls p)
    (le : (Finset.univ.filter fun v => cls v = cls p).card ≤ (Finset.univ.filter fun v => cls v = d).card) :
    classPrice (Function.update cls p d) Finset.univ < classPrice cls Finset.univ := by
  have moved := sum_card_move harmonicSum cls (Finset.mem_univ p) apart
  rw [← classPrice_eq (Function.update cls p d), ← classPrice_eq cls] at moved
  have some : 0 < (Finset.univ.filter fun v => cls v = cls p).card := Finset.card_pos.mpr ⟨p, by simp⟩
  set n := (Finset.univ.filter fun v => cls v = cls p).card
  set m := (Finset.univ.filter fun v => cls v = d).card
  obtain ⟨k, size⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [size, Nat.add_sub_cancel, harmonicSum_succ, harmonicSum_succ, add_right_comm, ← add_assoc (harmonicSum k),
    ← add_assoc, ← add_assoc (classPrice cls Finset.univ)] at moved
  have finite : classPrice cls Finset.univ + (harmonicSum k + harmonicSum m) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨classPrice_ne_top cls Finset.univ,
      ENNReal.add_ne_top.mpr ⟨harmonicSum_ne_top k, harmonicSum_ne_top m⟩⟩
  by_contra more
  have less : classPrice cls Finset.univ + (harmonicSum k + harmonicSum m) + ((m + 1 : ℕ) : ENNReal)⁻¹ <
      classPrice cls Finset.univ + (harmonicSum k + harmonicSum m) + ((k + 1 : ℕ) : ENNReal)⁻¹ :=
    (ENNReal.add_lt_add_iff_left finite).mpr (ENNReal.inv_lt_inv.mpr (by exact_mod_cast (by omega : k + 1 < m + 1)))
  exact absurd (moved ▸ less) (not_lt.mpr (add_le_add (add_le_add (not_lt.mp more) le_rfl) le_rfl))

/-- The rest becomes shorter to read if a value moves and the two classes together become shorter. -/
theorem classLength_move_lt (cls : V → κ) {p : V} {d : κ} (apart : d ≠ cls p) {n m : ℕ}
    (before : (Finset.univ.filter fun v => cls v = cls p).card = n + 1)
    (there : (Finset.univ.filter fun v => cls v = d).card = m)
    (less : evenLength 1 n + evenLength 1 (m + 1) < evenLength 1 (n + 1) + evenLength 1 m) :
    classLength (Function.update cls p d) Finset.univ < classLength cls Finset.univ := by
  have moved := sum_card_move (evenLength 1) cls (Finset.mem_univ p) apart
  rw [← classLength_eq (Function.update cls p d), ← classLength_eq cls, before, there,
    Nat.add_sub_cancel] at moved
  omega

omit [DecidableEq V] in
/-- All classes together have all values. -/
theorem sum_card_class (cls : V → κ) : ∑ c, (Finset.univ.filter fun v => cls v = c).card = Fintype.card V :=
  (Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ) (t := Finset.univ) fun v _ =>
    Finset.mem_coe.mpr (Finset.mem_univ (cls v))).symm

/-- **No division serves both** if classes may be empty: with at least two values and two classes, none is best both for
the price of being observed and for reading the rest. -/
theorem no_division_serves_both {N S : ℕ} (labels : 2 ≤ S) (values : 2 ≤ N) :
    ¬ ∃ cls : Fin N → Fin S, (∀ other : Fin N → Fin S, classPrice cls Finset.univ ≤ classPrice other Finset.univ) ∧
      ∀ other : Fin N → Fin S, classLength cls Finset.univ ≤ classLength other Finset.univ := by
  rintro ⟨cls, price, length⟩
  have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.mpr labels
  obtain ⟨c, _, largest⟩ := Finset.univ.exists_max_image (fun c => (Finset.univ.filter fun v => cls v = c).card)
    Finset.univ_nonempty
  have empty (d : Fin S) (other : d ≠ c) : (Finset.univ.filter fun v => cls v = d).card = 0 := by
    by_contra some
    obtain ⟨p, inP⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero some)
    obtain rfl := (Finset.mem_filter.mp inP).2
    exact absurd (price _) (not_le.mpr (classPrice_move_lt cls other.symm (largest _ (Finset.mem_univ _))))
  have all : (Finset.univ.filter fun v => cls v = c).card = N := by
    have sum := sum_card_class cls
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Finset.sum_eq_zero fun d inside =>
      empty d (Finset.ne_of_mem_erase inside), add_zero, Fintype.card_fin] at sum
  obtain ⟨p, inP⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun v => cls v = c).card)
  obtain rfl := (Finset.mem_filter.mp inP).2
  obtain ⟨d, other⟩ := exists_ne (cls p)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine absurd (length _) (not_le.mpr (classLength_move_lt cls other all (empty d other) ?_))
  rw [evenLength_succ (m := n) (by omega), show evenLength 1 (0 + 1) = 0 by decide]
  omega

/-- **When one division serves both.**  Let `N` values be divided into `S ≥ 2` classes, none of them empty.  Some
division is best both for the price of being observed and for reading the rest exactly if there is at most one more
value than classes. -/
theorem one_division_serves_both_iff {N S : ℕ} (two : 2 ≤ S) (enough : S ≤ N) :
    (∃ cls : Fin N → Fin S, Function.Surjective cls ∧
      (∀ other : Fin N → Fin S, Function.Surjective other → classPrice cls Finset.univ ≤ classPrice other Finset.univ) ∧
      ∀ other : Fin N → Fin S, Function.Surjective other → classLength cls Finset.univ ≤ classLength other Finset.univ) ↔
    N ≤ S + 1 := by
  have total (cls : Fin N → Fin S) : ∑ c, (Finset.univ.filter fun v => cls v = c).card = N := by
    simpa using sum_card_class cls
  have filled {cls : Fin N → Fin S} (onto : Function.Surjective cls) (c : Fin S) :
      1 ≤ (Finset.univ.filter fun v => cls v = c).card := by
    obtain ⟨v, here⟩ := onto c
    exact Finset.card_pos.mpr ⟨v, by simp [here]⟩
  constructor
  · rintro ⟨cls, onto, price, length⟩
    by_contra many
    have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.mpr two
    obtain ⟨c, _, largest⟩ := Finset.univ.exists_max_image (fun c => (Finset.univ.filter fun v => cls v = c).card)
      Finset.univ_nonempty
    -- at most one class has more than one value
    have single (d : Fin S) (other : d ≠ c) : (Finset.univ.filter fun v => cls v = d).card = 1 := by
      refine le_antisymm (not_lt.mp fun more => ?_) (filled onto d)
      obtain ⟨p, inP, q, inQ, different⟩ := Finset.one_lt_card.mp more
      obtain rfl := (Finset.mem_filter.mp inP).2
      exact absurd (price _ (surjective_move onto different.symm (Finset.mem_filter.mp inQ).2 c))
        (not_le.mpr (classPrice_move_lt cls other.symm (largest _ (Finset.mem_univ _))))
    have sum := total cls
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Finset.sum_congr rfl fun d inside =>
      single d (Finset.ne_of_mem_erase inside), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at sum
    -- this class has at least three values, and it is shorter to read if it gives one away
    obtain ⟨p, inP, q, inQ, different⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (Finset.univ.filter fun v => cls v = c).card)
    obtain rfl := (Finset.mem_filter.mp inP).2
    obtain ⟨d, other⟩ := exists_ne (cls p)
    obtain ⟨n, size⟩ : ∃ n, (Finset.univ.filter fun v => cls v = cls p).card = n + 1 :=
      ⟨(Finset.univ.filter fun v => cls v = cls p).card - 1, by omega⟩
    refine absurd (length _ (surjective_move onto different.symm (Finset.mem_filter.mp inQ).2 d))
      (not_le.mpr (classLength_move_lt cls other size (single d other) ?_))
    have long : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two (by omega)
    rw [evenLength_succ (m := n) (by omega), show evenLength 1 1 = 0 by decide,
      show evenLength 1 (1 + 1) = 2 by decide]
    omega
  · intro few
    -- then no class has more than two values, and the length is the same for all divisions
    have same {cls : Fin N → Fin S} (onto : Function.Surjective cls) : classLength cls Finset.univ + 2 * S = 2 * N := by
      have small (c : Fin S) : (Finset.univ.filter fun v => cls v = c).card ≤ 2 := by
        have sum := total cls
        have rest : S - 1 ≤ ∑ d ∈ Finset.univ.erase c, (Finset.univ.filter fun v => cls v = d).card := by
          have := Finset.card_nsmul_le_sum (Finset.univ.erase c) (fun d => (Finset.univ.filter fun v => cls v = d).card) 1
            fun d _ => filled onto d
          rwa [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at sum
        omega
      have each (c : Fin S) : evenLength 1 (Finset.univ.filter fun v => cls v = c).card + 2 =
          2 * (Finset.univ.filter fun v => cls v = c).card := by
        obtain one | two : (Finset.univ.filter fun v => cls v = c).card = 1 ∨
            (Finset.univ.filter fun v => cls v = c).card = 2 := by have := small c; have := filled onto c; omega
        · rw [one]; decide
        · rw [two]; decide
      calc classLength cls Finset.univ + 2 * S
          = ∑ c, (evenLength 1 (Finset.univ.filter fun v => cls v = c).card + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm S,
              classLength_eq]
        _ = ∑ c, 2 * (Finset.univ.filter fun v => cls v = c).card := Finset.sum_congr rfl fun c _ => each c
        _ = 2 * N := by rw [← Finset.mul_sum, total]
    have some : ((Finset.univ : Finset (Fin N → Fin S)).filter Function.Surjective).Nonempty := by
      refine ⟨fun i => if h : (i : ℕ) < S then ⟨i, h⟩ else ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact fun c => ⟨⟨c, c.isLt.trans_le enough⟩, by simp⟩
    obtain ⟨cls, inside, least⟩ := Finset.exists_min_image _ (fun cls => classPrice cls Finset.univ) some
    have onto := (Finset.mem_filter.mp inside).2
    refine ⟨cls, onto, fun other ontoToo => least other (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ontoToo⟩),
      fun other ontoToo => ?_⟩
    have := same onto
    have := same ontoToo
    omega

/-- **Four values and two labels**, both in use.  To be observed costs least with classes of three and one, namely
`packed 3 4`, which is `H 3 + H 1`.  To read costs least with classes of two and two, namely four bits for all values
together.  No division attains both. -/
theorem four_values_two_labels :
    IsLeast {x | ∃ cls : Fin 4 → Fin 2, Function.Surjective cls ∧ classPrice cls Finset.univ = x} (packed 3 4) ∧
    IsLeast {L | ∃ cls : Fin 4 → Fin 2, Function.Surjective cls ∧ classLength cls Finset.univ = L} 4 ∧
    ¬ ∃ cls : Fin 4 → Fin 2, Function.Surjective cls ∧
      classPrice cls Finset.univ = packed 3 4 ∧ classLength cls Finset.univ = 4 := by
  have sizes {cls : Fin 4 → Fin 2} (onto : Function.Surjective cls) :
      ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b = 4 ∧ classPrice cls Finset.univ = harmonicSum a + harmonicSum b ∧
        classLength cls Finset.univ = evenLength 1 a + evenLength 1 b := by
    refine ⟨_, _, ?_, ?_, ?_, by rw [classPrice_eq, Fin.sum_univ_two], by rw [classLength_eq, Fin.sum_univ_two]⟩
    · obtain ⟨v, here⟩ := onto 0
      exact Finset.card_pos.mpr ⟨v, by simp [here]⟩
    · obtain ⟨v, here⟩ := onto 1
      exact Finset.card_pos.mpr ⟨v, by simp [here]⟩
    · have := sum_card_class cls
      rwa [Fin.sum_univ_two, Fintype.card_fin] at this
  have least : packed 3 4 = harmonicSum 3 + harmonicSum 1 := by simp [packed]
  have strict : harmonicSum 3 + harmonicSum 1 < harmonicSum 2 + harmonicSum 2 := by
    rw [harmonicSum_succ 2, add_assoc, harmonicSum_one]
    refine (ENNReal.add_lt_add_iff_left (harmonicSum_ne_top 2)).mpr ?_
    rw [harmonicSum_succ 1, harmonicSum_one, add_comm]
    exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mpr (ENNReal.inv_lt_inv.mpr (by norm_num))
  refine ⟨⟨⟨![0, 0, 0, 1], by decide, by rw [least]; exact four_three_one⟩, ?_⟩,
    ⟨⟨![0, 0, 1, 1], by decide, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨cls, onto, rfl⟩
    obtain ⟨a, b, one, oneB, sum, price, _⟩ := sizes onto
    rw [price, least]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 2 ∨ a = 3 ∧ b = 1 := by omega
    · rw [add_comm]
    · exact strict.le
    · exact le_rfl
  · rw [classLength_eq, Fin.sum_univ_two]
    decide
  · rintro _ ⟨cls, onto, rfl⟩
    obtain ⟨a, b, one, oneB, sum, _, length⟩ := sizes onto
    rw [length]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 2 ∨ a = 3 ∧ b = 1 := by omega
    all_goals decide
  · rintro ⟨cls, onto, cheap, short⟩
    obtain ⟨a, b, one, oneB, sum, price, length⟩ := sizes onto
    rw [length] at short
    rw [price, least] at cheap
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 2 ∨ a = 3 ∧ b = 1 := by omega
    · exact absurd short (by decide)
    · exact strict.ne' cheap
    · exact absurd short (by decide)

end Both

/-! ## 4. A given distribution: join the two least weights -/

section Weighted

/-- Join the first two weights of a sorted list, put the sum where it belongs, and do this so many times.  All sums are
added up. -/
def joinCost : ℕ → List ℕ → ℕ
  | joins + 1, a :: b :: rest => a + b + joinCost joins (rest.orderedInsert (· ≤ ·) (a + b))
  | _, _ => 0

/-- **Huffman's rule**: join the two least weights again and again until `S` are left, and add up all sums. -/
def huffmanCost (S : ℕ) (weights : List ℕ) : ℕ :=
  joinCost (weights.length - S) (weights.insertionSort (· ≤ ·))

/-- To sort with one more weight is to put it where it belongs. -/
theorem sort_cons_eq_orderedInsert (a : ℕ) {rest : List ℕ} (sorted : rest.Pairwise (· ≤ ·)) :
    (a ::ₘ (rest : Multiset ℕ)).sort (· ≤ ·) = rest.orderedInsert (· ≤ ·) a := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) (sorted.orderedInsert a) ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact Quot.sound (List.perm_orderedInsert _ a rest).symm

/-- The room that words take, given as pairs of a weight and a length. -/
noncomputable def room (P : Multiset (ℕ × ℕ)) : ℝ := (P.map fun p => (1 / 2 : ℝ) ^ p.2).sum

/-- The weighted total length. -/
def weightedLength (P : Multiset (ℕ × ℕ)) : ℕ := (P.map fun p => p.1 * p.2).sum

@[simp] theorem room_cons (p : ℕ × ℕ) (P : Multiset (ℕ × ℕ)) : room (p ::ₘ P) = (1 / 2 : ℝ) ^ p.2 + room P := by
  simp [room]

@[simp] theorem weightedLength_cons (p : ℕ × ℕ) (P : Multiset (ℕ × ℕ)) :
    weightedLength (p ::ₘ P) = p.1 * p.2 + weightedLength P := by simp [weightedLength]

/-- **The least weight may as well have the longest word**: if it takes the longest word in exchange for its own, the
room is the same and the weighted length is not greater. -/
theorem exists_longest_first (a x : ℕ) (Q : Multiset (ℕ × ℕ)) (least : ∀ q ∈ Q, a ≤ q.1) :
    ∃ (y : ℕ) (Q' : Multiset (ℕ × ℕ)), Q'.map Prod.fst = Q.map Prod.fst ∧ (∀ q ∈ Q', q.2 ≤ y) ∧
      (∀ m, x ≤ m → (∀ q ∈ Q, q.2 ≤ m) → y ≤ m) ∧ (1 / 2 : ℝ) ^ y + room Q' = (1 / 2 : ℝ) ^ x + room Q ∧
      a * y + weightedLength Q' ≤ a * x + weightedLength Q := by
  classical
  by_cases all : ∀ q ∈ Q, q.2 ≤ x
  · exact ⟨x, Q, rfl, all, fun m le _ => le, rfl, le_rfl⟩
  push Not at all
  obtain ⟨p, member, longer⟩ := all
  obtain ⟨m, inside, longest⟩ := Q.toFinset.exists_max_image Prod.snd ⟨p, Multiset.mem_toFinset.mpr member⟩
  have more : x < m.2 := longer.trans_le (longest p (Multiset.mem_toFinset.mpr member))
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp inside)
  refine ⟨m.2, (m.1, x) ::ₘ R, by simp, fun q here => ?_, fun _ _ bound => bound m (Multiset.mem_cons_self m R), ?_, ?_⟩
  · rcases Multiset.mem_cons.mp here with rfl | here
    · exact more.le
    · exact longest q (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem here))
  · rw [room_cons, room_cons]
    ring
  · rw [weightedLength_cons, weightedLength_cons]
    have := mul_add_mul_le_mul_add_mul (least m (Multiset.mem_cons_self m R)) more.le
    simp only
    omega

/-- **Two words can be put on one fork.**  If there are more than `S` words, and the other words are not longer than the
second one of length `y`, then there is room for a word of length `y - 1` instead of these two. -/
theorem room_join {S x y : ℕ} {Q : Multiset (ℕ × ℕ)} (many : S < Q.card + 2) (longest : ∀ q ∈ Q, q.2 ≤ y)
    (fits : (1 / 2 : ℝ) ^ x + ((1 / 2) ^ y + room Q) ≤ S) : ∃ z, y = z + 1 ∧ (1 / 2 : ℝ) ^ z + room Q ≤ S := by
  -- in units of `(1 / 2) ^ y` all rooms are whole numbers, except the one of `x`
  let units : ℕ := (Q.map fun q => 2 ^ (y - q.2)).sum
  have whole : (units : ℝ) = 2 ^ y * room Q := by
    simp only [units, room, Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun q member => ?_)
    obtain ⟨d, equal⟩ := Nat.exists_eq_add_of_le (longest q member)
    rw [equal, Function.comp_apply, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow]
    norm_num
  have one : (2 : ℝ) ^ y * (1 / 2) ^ y = 1 := by rw [← mul_pow]; norm_num
  have less : units + 1 < S * 2 ^ y := by
    have : (units + 1 : ℝ) < S * 2 ^ y := by
      have positive : (0 : ℝ) < 2 ^ y * (1 / 2) ^ x := by positivity
      have := mul_le_mul_of_nonneg_left fits (by positivity : (0 : ℝ) ≤ 2 ^ y)
      rw [mul_add, mul_add, one, ← whole] at this
      linarith
    exact_mod_cast this
  cases y with
  | zero =>
    have : units = Q.card := by
      simp only [units, Nat.zero_sub, pow_zero, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    rw [this] at less
    omega
  | succ z =>
    refine ⟨z, rfl, ?_⟩
    have enough : (units + 2 : ℝ) ≤ S * 2 ^ (z + 1) := by exact_mod_cast less
    have two : (2 : ℝ) ^ (z + 1) * (1 / 2) ^ z = 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]
      norm_num
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ (z + 1))
    rw [mul_add, two, ← whole]
    linarith

/-- **Nothing beats the rule**: words that have room, whatever they are, cost at least what the rule adds up. -/
theorem joinCost_le_weightedLength (joins : ℕ) {S : ℕ} (P : Multiset (ℕ × ℕ)) (positive : 0 < S)
    (size : P.card = S + joins) (fits : room P ≤ S) :
    joinCost joins ((P.map Prod.fst).sort (· ≤ ·)) ≤ weightedLength P := by
  induction joins generalizing P with
  | zero => simp [joinCost]
  | succ joins ih =>
    have sorted := Multiset.pairwise_sort (P.map Prod.fst) (· ≤ ·)
    have length : ((P.map Prod.fst).sort (· ≤ ·)).length = S + (joins + 1) := by simp [size]
    have weights : (((P.map Prod.fst).sort (· ≤ ·) : List ℕ) : Multiset ℕ) = P.map Prod.fst := Multiset.sort_eq _ _
    match equal : (P.map Prod.fst).sort (· ≤ ·) with
    | [] => rw [equal] at length; simp at length
    | [_] => rw [equal] at length; simp at length; omega
    | a :: b :: rest =>
      rw [equal] at sorted weights length
      obtain ⟨leastA, sortedB⟩ := List.pairwise_cons.mp sorted
      obtain ⟨leastB, sortedRest⟩ := List.pairwise_cons.mp sortedB
      -- the least weight gets the longest word
      obtain ⟨⟨a', x⟩, inside, same, others⟩ :=
        (Multiset.map_eq_cons _ _ (↑(b :: rest)) a).mpr (weights.symm.trans (Multiset.cons_coe a _).symm)
      obtain rfl : a = a' := same.symm
      obtain ⟨x', Q, sameQ, longestX, _, roomQ, costQ⟩ := exists_longest_first a x (P.erase (a, x)) fun q member => by
        have : q.1 ∈ (P.erase (a, x)).map Prod.fst := Multiset.mem_map_of_mem _ member
        rw [others] at this
        exact leastA _ (Multiset.mem_coe.mp this)
      -- and the second least the longest of the rest
      obtain ⟨⟨b', y⟩, insideB, sameB, othersB⟩ :=
        (Multiset.map_eq_cons _ _ (↑rest) b).mpr ((sameQ.trans others).trans (Multiset.cons_coe b _).symm)
      obtain rfl : b = b' := sameB.symm
      obtain ⟨y', R, sameR, longestY, small, roomR, costR⟩ := exists_longest_first b y (Q.erase (b, y)) fun q member => by
        have : q.1 ∈ (Q.erase (b, y)).map Prod.fst := Multiset.mem_map_of_mem _ member
        rw [othersB] at this
        exact leastB _ (Multiset.mem_coe.mp this)
      have le : y' ≤ x' := small x' (longestX _ insideB) fun q member => longestX q (Multiset.mem_of_mem_erase member)
      have restSize : R.card = rest.length := by
        rw [← Multiset.card_map Prod.fst R, sameR, othersB, Multiset.coe_card]
      simp only [List.length_cons] at length
      have wholeP : room P = (1 / 2 : ℝ) ^ x + room (P.erase (a, x)) := by
        rw [← room_cons (a, x), Multiset.cons_erase inside]
      have wholeQ : room Q = (1 / 2 : ℝ) ^ y + room (Q.erase (b, y)) := by
        rw [← room_cons (b, y), Multiset.cons_erase insideB]
      have costP : weightedLength P = a * x + weightedLength (P.erase (a, x)) := by
        rw [← weightedLength_cons (a, x), Multiset.cons_erase inside]
      have costQ' : weightedLength Q = b * y + weightedLength (Q.erase (b, y)) := by
        rw [← weightedLength_cons (b, y), Multiset.cons_erase insideB]
      obtain ⟨z, rfl, joined⟩ := room_join (S := S) (x := x') (y := y') (Q := R) (by omega) longestY
        (by rw [roomR, ← wholeQ, roomQ, ← wholeP]; exact fits)
      have := ih ((a + b, z) ::ₘ R) (by rw [Multiset.card_cons]; omega) (by rw [room_cons]; exact joined)
      rw [Multiset.map_cons, sameR, othersB, sort_cons_eq_orderedInsert _ sortedRest, weightedLength_cons] at this
      rw [joinCost]
      have shorter : a * (z + 1) ≤ a * x' := Nat.mul_le_mul_left a le
      have expand : (a + b) * z + (a + b) = a * (z + 1) + b * (z + 1) := by ring
      simp only at this
      omega

variable {V : Type uV}

/-- **The rule is attained**, by putting the values of two joined weights on one fork. -/
theorem exists_finds_joinCost [Nonempty V] {S : ℕ} (tags : 0 < S) (joins : ℕ) (A : Finset V) (w : V → ℕ)
    (size : A.card - S = joins) :
    ∃ (tag : V → Fin S) (r : Fin S → BitReader V) (word : V → List Bool), Finds A tag r word ∧
      ∑ v ∈ A, w v * (word v).length = joinCost joins ((A.val.map w).sort (· ≤ ·)) := by
  classical
  induction joins generalizing A w with
  | zero =>
    -- there are enough tags to tell the values apart
    let tag (v : V) : Fin S := if h : v ∈ A then Fin.castLE (by omega) (A.equivFin ⟨v, h⟩) else ⟨0, tags⟩
    have injective : Set.InjOn tag A := fun u inU v inV same => by
      simpa [tag, Finset.mem_coe.mp inU, Finset.mem_coe.mp inV] using same
    refine ⟨tag, fun c => .give (Function.invFunOn tag A c), fun _ => [], fun v member => ?_, by simp [joinCost]⟩
    rw [BitReader.read, injective.leftInvOn_invFunOn member]
  | succ joins ih =>
    have sorted := Multiset.pairwise_sort (A.val.map w) (· ≤ ·)
    have length : ((A.val.map w).sort (· ≤ ·)).length = A.card := by simp
    have weights : (((A.val.map w).sort (· ≤ ·) : List ℕ) : Multiset ℕ) = A.val.map w := Multiset.sort_eq _ _
    match equal : (A.val.map w).sort (· ≤ ·) with
    | [] => rw [equal] at length; simp at length; omega
    | [_] => rw [equal] at length; simp at length; omega
    | a :: b :: rest =>
      rw [equal] at sorted weights length
      obtain ⟨i, inI, rfl, others⟩ :=
        (Multiset.map_eq_cons _ _ (↑(b :: rest)) a).mpr (weights.symm.trans (Multiset.cons_coe a _).symm)
      rw [← Finset.erase_val] at others
      obtain ⟨j, inJ, rfl, rests⟩ :=
        (Multiset.map_eq_cons _ _ (↑rest) b).mpr (others.trans (Multiset.cons_coe b _).symm)
      rw [← Finset.erase_val] at rests
      have different : i ≠ j := fun same => Finset.notMem_erase i A (same ▸ inJ)
      have memberJ : j ∈ A := Finset.mem_of_mem_erase inJ
      set B := (A.erase i).erase j with hB
      have outI : i ∉ B := fun h => Finset.notMem_erase i A (Finset.mem_of_mem_erase h)
      have outJ : j ∉ B := Finset.notMem_erase j _
      have splitA : A = insert i (insert j B) := by
        rw [hB, Finset.insert_erase inJ, Finset.insert_erase inI]
      -- the tree for `B` and one value that weighs as much as `i` and `j` together
      let w' := Function.update w i (w i + w j)
      have sameB : ∀ v ∈ B, w' v = w v := fun v member =>
        Function.update_of_ne (ne_of_mem_of_not_mem member outI) _ _
      have joined : (insert i B).val.map w' = (w i + w j) ::ₘ (rest : Multiset ℕ) := by
        rw [Finset.insert_val_of_notMem outI, Multiset.map_cons, ← rests]
        congr 1
        · exact Function.update_self ..
        · exact Multiset.map_congr rfl sameB
      have sizes : A.card = B.card + 2 := by
        rw [splitA, Finset.card_insert_of_notMem (by simp [different, outI]), Finset.card_insert_of_notMem outJ]
      obtain ⟨tag, r, word, finds, sum⟩ := ih (insert i B) w' (by rw [Finset.card_insert_of_notMem outI]; omega)
      rw [joined, sort_cons_eq_orderedInsert _ (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2] at sum
      let fork (v : V) : BitReader V := if v = i then .ask (.give i) (.give j) else .give v
      refine ⟨fun v => if v = j then tag i else tag v, fun c => (r c).bind fork,
        fun v => if v = i then word i ++ [false] else if v = j then word i ++ [true] else word v, ?_, ?_⟩
      · intro v member
        have atI := finds i (Finset.mem_insert_self i B)
        by_cases isI : v = i
        · subst isI
          simp only [different, ite_true, ite_false]
          refine BitReader.read_bind_eq_some_iff.mpr ⟨v, _, BitReader.read_append (more := [false]) atI, ?_⟩
          simp [fork, BitReader.read]
        by_cases isJ : v = j
        · subst isJ
          simp only [isI, ite_true, ite_false]
          refine BitReader.read_bind_eq_some_iff.mpr ⟨i, _, BitReader.read_append (more := [true]) atI, ?_⟩
          simp [fork, BitReader.read]
        · have inside : v ∈ insert i B := by
            rw [splitA] at member
            simpa [isI, isJ] using member
          simp only [isI, isJ, ite_false]
          refine BitReader.read_bind_eq_some_iff.mpr ⟨v, _, finds v inside, ?_⟩
          simp [fork, isI, BitReader.read]
      · rw [joinCost, ← sum, splitA, Finset.sum_insert (by simp [different, outI]), Finset.sum_insert outJ,
          Finset.sum_insert outI]
        have same : ∑ v ∈ B, w v * (if v = i then word i ++ [false] else if v = j then word i ++ [true] else
            word v).length = ∑ v ∈ B, w' v * (word v).length := Finset.sum_congr rfl fun v member => by
          rw [ite_eq_right (ne_of_mem_of_not_mem member outI), ite_eq_right (ne_of_mem_of_not_mem member outJ),
            sameB v member]
        have atI : w' i = w i + w j := Function.update_self ..
        rw [same, atI]
        simp only [different.symm, ite_true, ite_false, List.length_append, List.length_singleton]
        ring

/-- The rule for the weights of `N` values. -/
theorem huffmanCost_ofFn (S : ℕ) {N : ℕ} (w : Fin N → ℕ) :
    huffmanCost S (List.ofFn w) = joinCost (N - S) (((Finset.univ : Finset (Fin N)).val.map w).sort (· ≤ ·)) := by
  rw [huffmanCost, List.length_ofFn, Fin.univ_val_map]
  congr 1
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort _ _) (Multiset.pairwise_sort _ _)
    ((List.perm_insertionSort _ _).trans (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).symm)

/-- **The least weighted length with a kept tag.**  Value `i` weighs `w i`, a tag with `S` possible values is kept,
and the rest is read with a reader for each tag.  Over all tags and all readers, the least sum of weight times length
is what Huffman's rule adds up until `S` weights are left. -/
theorem least_weighted_length_with_tag {N S : ℕ} (values : 0 < N) (tags : 0 < S) (w : Fin N → ℕ) :
    IsLeast {L | ∃ (tag : Fin N → Fin S) (r : Fin S → BitReader (Fin N)) (word : Fin N → List Bool),
      (∀ i, (r (tag i)).read (word i) = some (i, [])) ∧ ∑ i, w i * (word i).length = L}
      (huffmanCost S (List.ofFn w)) := by
  have : Nonempty (Fin N) := ⟨⟨0, values⟩⟩
  rw [huffmanCost_ofFn]
  constructor
  · obtain ⟨tag, r, word, finds, sum⟩ := exists_finds_joinCost tags (N - S) Finset.univ w (by simp)
    exact ⟨tag, r, word, fun i => finds i (Finset.mem_univ i), sum⟩
  · rintro _ ⟨tag, r, word, reads, rfl⟩
    rcases Nat.le_total N S with few | many
    · simp [Nat.sub_eq_zero_of_le few, joinCost]
    · have finds : Finds Finset.univ tag r word := fun i _ => reads i
      have := joinCost_le_weightedLength (N - S) ((Finset.univ : Finset (Fin N)).val.map fun i => (w i, (word i).length))
        tags (by simp; omega) (by simpa only [room, Multiset.map_map, Fintype.card_fin] using! finds.kraft)
      simpa only [weightedLength, Multiset.map_map] using! this

/-- **Huffman's rule is right.**  Over all readers that can give each value, the least sum of weight times length is
what the rule adds up. -/
theorem least_weighted_length {n : ℕ} (positive : 0 < n) (w : Fin n → ℕ) :
    IsLeast {L | ∃ (r : BitReader (Fin n)) (word : Fin n → List Bool),
      (∀ i, r.read (word i) = some (i, [])) ∧ ∑ i, w i * (word i).length = L} (huffmanCost 1 (List.ofFn w)) := by
  have least := least_weighted_length_with_tag positive one_pos w
  refine ⟨?_, ?_⟩
  · obtain ⟨tag, r, word, reads, sum⟩ := least.1
    exact ⟨r 0, word, fun i => by rw [← Subsingleton.elim (tag i) 0]; exact reads i, sum⟩
  · rintro _ ⟨r, word, reads, rfl⟩
    exact least.2 ⟨fun _ => 0, fun _ => r, word, reads, rfl⟩

/-- **How to check a claimed best reader**: it is best exactly if it costs what the rule adds up. -/
theorem best_iff_huffmanCost {n : ℕ} (positive : 0 < n) (w : Fin n → ℕ) {r : BitReader (Fin n)} {word : Fin n → List Bool}
    (reads : ∀ i, r.read (word i) = some (i, [])) :
    (∀ (r' : BitReader (Fin n)) (word' : Fin n → List Bool), (∀ i, r'.read (word' i) = some (i, [])) →
      ∑ i, w i * (word i).length ≤ ∑ i, w i * (word' i).length) ↔
    ∑ i, w i * (word i).length = huffmanCost 1 (List.ofFn w) := by
  have least := least_weighted_length positive w
  constructor
  · intro best
    obtain ⟨r', word', reads', sum⟩ := least.1
    exact le_antisymm (sum ▸ best r' word' reads') (least.2 ⟨r, word, reads, rfl⟩)
  · intro equal r' word' reads'
    exact equal ▸ least.2 ⟨r', word', reads', rfl⟩

/-- `least_weighted_length` for codes: no words that form a prefix-free set cost less. -/
theorem least_weighted_length_of_isPrefixFree {n : ℕ} (positive : 0 < n) (w : Fin n → ℕ) :
    IsLeast {L | ∃ word : Fin n → List Bool, Function.Injective word ∧ IsPrefixFree (Set.range word) ∧
      ∑ i, w i * (word i).length = L} (huffmanCost 1 (List.ofFn w)) :=
  costs_of_readers_eq positive (fun word => ∑ i, w i * (word i).length) ▸ least_weighted_length positive w

/-- For equal weights the rule adds up to the closed formula. -/
theorem huffmanCost_replicate {N S : ℕ} (values : 0 < N) (tags : 0 < S) :
    huffmanCost S (List.replicate N 1) = evenLength S N := by
  have rule := least_weighted_length_with_tag values tags fun _ => 1
  simp only [one_mul, List.ofFn_const] at rule
  exact rule.unique (least_length_with_tag values tags)

/-- **The entropy is a lower bound.**  Let value `v` weigh `p v`, and all together `W`.  Then the entropy
`∑ v, p v * log₂ (W / p v)` is at most the weighted length of any words that are found, and `log₂ S` more for each unit
of weight if a tag with `S` values is kept. -/
theorem Finds.entropy_le {κ : Type uU} [Fintype κ] {A : Finset V} {tag : V → κ} {r : κ → BitReader V}
    {word : V → List Bool} (finds : Finds A tag r word) (p : V → ℝ) (nonneg : ∀ v ∈ A, 0 ≤ p v) :
    ∑ v ∈ A, p v * Real.logb 2 ((∑ u ∈ A, p u) / p v) ≤
      ∑ v ∈ A, p v * (word v).length + (∑ v ∈ A, p v) * Real.logb 2 (Fintype.card κ) := by
  set W := ∑ u ∈ A, p u with hW
  rcases (Finset.sum_nonneg nonneg).eq_or_lt with zero | positive
  · have all : ∀ v ∈ A, p v = 0 := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero.symm
    rw [← hW] at zero
    rw [Finset.sum_eq_zero fun v member => by rw [all v member, zero_mul],
      Finset.sum_eq_zero fun v member => by rw [all v member, zero_mul], ← zero, zero_mul, add_zero]
  rw [← hW] at positive
  have some : (0 : ℝ) < Fintype.card κ := by
    obtain ⟨v, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero positive.ne'
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨tag v⟩
  have two : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- for one value: `log x ≤ x - 1`
  have each (v : V) (member : v ∈ A) : p v * Real.log (W / p v) ≤
      p v * (word v).length * Real.log 2 + p v * Real.log (Fintype.card κ) +
        (W / Fintype.card κ * (1 / 2) ^ (word v).length - p v) := by
    rcases (nonneg v member).eq_or_lt with zero | heavy
    · rw [← zero]
      simp only [zero_mul, sub_zero, zero_add]
      positivity
    have small := Real.log_le_sub_one_of_pos
      (by positivity : 0 < W / Fintype.card κ * (1 / 2) ^ (word v).length / p v)
    have split : Real.log (W / Fintype.card κ * (1 / 2) ^ (word v).length / p v) =
        Real.log (W / p v) - (word v).length * Real.log 2 - Real.log (Fintype.card κ) := by
      rw [show W / Fintype.card κ * (1 / 2) ^ (word v).length / p v =
          W / p v * (1 / 2) ^ (word v).length / Fintype.card κ by ring,
        Real.log_div (by positivity) some.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div,
        Real.log_inv]
      ring
    rw [split] at small
    have := mul_le_mul_of_nonneg_left small heavy.le
    have cancel : p v * (W / Fintype.card κ * (1 / 2) ^ (word v).length / p v - 1) =
        W / Fintype.card κ * (1 / 2) ^ (word v).length - p v := by
      rw [mul_sub, mul_div_cancel₀ _ heavy.ne', mul_one]
    rw [cancel] at this
    linarith
  have sum : ∑ v ∈ A, p v * Real.log (W / p v) ≤
      (∑ v ∈ A, p v * (word v).length) * Real.log 2 + W * Real.log (Fintype.card κ) := by
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hW]
    have : W / Fintype.card κ * ∑ v ∈ A, (1 / 2 : ℝ) ^ (word v).length ≤ W := by
      calc _ ≤ W / Fintype.card κ * Fintype.card κ := mul_le_mul_of_nonneg_left finds.kraft (by positivity)
        _ = W := div_mul_cancel₀ _ some.ne'
    linarith
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ two, add_mul, div_mul_cancel₀ _ two.ne']
  exact sum

/-- **The rule comes close to the entropy**: it adds up to less than one bit more for each unit of weight. -/
theorem huffmanCost_lt {n : ℕ} (some : 0 < n) (w : Fin n → ℕ) (positive : ∀ i, 0 < w i) :
    (huffmanCost 1 (List.ofFn w) : ℝ) < ∑ i, w i * Real.logb 2 ((∑ j, w j : ℕ) / w i) + (∑ i, w i : ℕ) := by
  have : Nonempty (Fin n) := ⟨⟨0, some⟩⟩
  set W := ∑ i, w i with hW
  have heavy (i : Fin n) : (0 : ℝ) < w i := by exact_mod_cast positive i
  have whole : (0 : ℝ) < W := by exact_mod_cast Finset.sum_pos (fun i _ => positive i) Finset.univ_nonempty
  -- words of the length `log₂ (W / w i)`, rounded up, have room
  let length (i : Fin n) : ℕ := ⌈Real.logb 2 (W / w i)⌉₊
  have fits (i : Fin n) : (1 / 2 : ℝ) ^ length i ≤ w i / W := by
    have := (Real.logb_le_iff_le_rpow one_lt_two (div_pos whole (heavy i))).mp (Nat.le_ceil (Real.logb 2 (W / w i)))
    rw [Real.rpow_natCast] at this
    rw [one_div, inv_pow, ← inv_div]
    exact inv_anti₀ (div_pos whole (heavy i)) this
  have room : room ((Finset.univ : Finset (Fin n)).val.map fun i => (w i, length i)) ≤ (1 : ℕ) := by
    simp only [room, Multiset.map_map]
    change ∑ i, (1 / 2 : ℝ) ^ length i ≤ (1 : ℕ)
    refine (Finset.sum_le_sum fun i _ => fits i).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum, ← hW, div_self whole.ne', Nat.cast_one]
  have bound := joinCost_le_weightedLength (n - 1) _ one_pos (by simp; omega) room
  simp only [weightedLength, Multiset.map_map] at bound
  rw [huffmanCost_ofFn]
  calc (joinCost (n - 1) (((Finset.univ : Finset (Fin n)).val.map w).sort (· ≤ ·)) : ℝ)
      ≤ (∑ i, w i * length i : ℕ) := by exact_mod_cast bound
    _ = ∑ i, (w i : ℝ) * length i := by push_cast; rfl
    _ < ∑ i, (w i : ℝ) * (Real.logb 2 (W / w i) + 1) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        refine mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two ?_)) (heavy i)
        rw [le_div_iff₀ (heavy i), one_mul]
        exact_mod_cast Finset.single_le_sum (f := w) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = _ := by simp only [mul_add, mul_one, Finset.sum_add_distrib, hW, Nat.cast_sum]

end Weighted

/-! ## 5. Examples -/

section Examples

/-- The words `0`, `10` and `11`. -/
def threeLetters : BitReader Char := .ask (.give 'a') (.ask (.give 'b') (.give 'c'))

/-- Three values in five bits, read back without marks; the bit that follows is left alone. -/
example : (BitReader.inTurn [threeLetters, threeLetters, threeLetters]).read [true, false, false, true, true, false] =
    some (['b', 'a', 'c'], [false]) := by decide

/-- If the first two bits are known, three are left to read. -/
example : ((BitReader.inTurn [threeLetters, threeLetters, threeLetters]).after [true, false]).read [false, true, true] =
    some (['b', 'a', 'c'], []) := by decide

/-- `0` and `01` cannot both be words of one reader: it has stopped after `0`. -/
example : ¬ ∃ r : BitReader Bool, r.read [false] = some (true, []) ∧ r.read [false, true] = some (false, []) := by
  rintro ⟨r, one, two⟩
  have := r.isPrefixFree_words _ ⟨_, one⟩ _ ⟨_, two⟩ ⟨[true], rfl⟩
  simp at this

/-- A tree has to know how it goes on after either bit.  So a single word of one bit is not the whole set of words of any
tree, though it is prefix-free, and some tree reads it among others. -/
example : ¬ ∃ r : BitReader Unit, r.words = {[false]} := by
  rintro ⟨r, only⟩
  cases r with
  | give v =>
    have : ([] : List Bool) ∈ ({[false]} : Set (List Bool)) := only ▸ ⟨v, rfl⟩
    simp at this
  | ask zero one =>
    obtain ⟨w, v, reads⟩ := one.words_nonempty
    have : true :: w ∈ ({[false]} : Set (List Bool)) := only ▸ ⟨v, reads⟩
    simp at this

/-- Five values need twelve bits altogether; six need ten if one bit was kept, and sixteen if none was. -/
example : evenLength 1 5 = 12 ∧ evenLength 2 6 = 10 ∧ evenLength 1 6 = 16 := by decide

/-- Eleven bits are not enough for five values. -/
example : ¬ ∃ (r : BitReader (Fin 5)) (word : Fin 5 → List Bool),
    (∀ i, r.read (word i) = some (i, [])) ∧ ∑ i, (word i).length = 11 := fun found =>
  absurd ((least_length (by decide : 0 < 5)).2 found) (by decide)

/-- Of six values, classes of one and five leave twelve bits to read instead of ten.  Classes of two and four are as
good as classes of three and three: to be nearly equal is enough, but it is not necessary. -/
example : evenLength 1 1 + evenLength 1 5 = 12 ∧ evenLength 1 2 + evenLength 1 4 = 10 ∧
    evenLength 1 3 + evenLength 1 3 = 10 := by decide

/-- For three values and two labels one division serves both. -/
example : ∃ cls : Fin 3 → Fin 2, Function.Surjective cls ∧
    (∀ other : Fin 3 → Fin 2, Function.Surjective other →
      Mettapedia.Logic.WorldModel.DefiniteViews.classPrice cls Finset.univ ≤
        Mettapedia.Logic.WorldModel.DefiniteViews.classPrice other Finset.univ) ∧
    ∀ other : Fin 3 → Fin 2, Function.Surjective other → classLength cls Finset.univ ≤ classLength other Finset.univ :=
  (one_division_serves_both_iff (by decide) (by decide)).mpr (by decide)

/-- The weights 5, 2, 1, 1: fifteen, with words of one, two, three and three bits.  Six are left to read if one bit was
kept. -/
example : huffmanCost 1 [5, 2, 1, 1] = 15 ∧ 5 * 1 + 2 * 2 + 1 * 3 + 1 * 3 = 15 ∧ huffmanCost 2 [5, 2, 1, 1] = 6 := by
  simp [huffmanCost, joinCost]

/-- Words of two bits each cost eighteen.  To join the two greatest weights first costs twenty-four. -/
example : huffmanCost 1 [5, 2, 1, 1] < 5 * 2 + 2 * 2 + 1 * 2 + 1 * 2 ∧
    huffmanCost 1 [5, 2, 1, 1] < (5 + 2) + (5 + 2 + 1) + (5 + 2 + 1 + 1) := by simp [huffmanCost, joinCost]

/-- The entropy can be reached: for the weights 2, 1, 1 it is six, and so is the cost. -/
example : huffmanCost 1 [2, 1, 1] = 6 ∧
    2 * Real.logb 2 (4 / 2) + 1 * Real.logb 2 (4 / 1) + 1 * Real.logb 2 (4 / 1) = 6 := by
  have two : Real.logb 2 (4 / 2) = 1 := by rw [show (4 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
  have four : Real.logb 2 (4 / 1) = 2 := by
    rw [show (4 / 1 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [two, four]
  exact ⟨by simp [huffmanCost, joinCost], by norm_num⟩

/-- For three equal weights it cannot: five bits are needed, and the entropy is less. -/
example : huffmanCost 1 [1, 1, 1] = 5 ∧ 3 * Real.logb 2 (3 / 1) < 5 := by
  refine ⟨by simp [huffmanCost, joinCost], ?_⟩
  have : Real.logb 2 ((3 / 1 : ℝ) ^ 3) < 5 :=
    (Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)).mpr (by norm_num)
  rwa [Real.logb_pow] at this

end Examples

end Mettapedia.Logic.SaturatedModels.RevisableMemory
