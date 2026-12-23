module

public import Mettapedia.Computability.Coded
public import Mathlib.Computability.RE

/-!
# Relations decidable or enumerable on codes

A relation between coded types is **decidable on codes** when a computable test
on pairs of numbers agrees with it on codes, and **enumerable on codes** when a
recursively enumerable relation on pairs of numbers does (`DecidableOnCodes`,
`EnumerableOnCodes`).

For types coded by Mathlib's own encodings these are Mathlib's computable and
recursively enumerable predicates (`decidableOnCodes_iff`,
`enumerableOnCodes_iff`), and a function computable on codes is computable
(`CodeComputable.computable`). So Mathlib's notions are the instance of these
at its encodings.

A relation is enumerable on codes when a function computable on codes lists,
for a bound and a first argument, finitely many second arguments, every
related one at some bound, and distinct values have distinct codes
(`enumerableOnCodes_of_bounded`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability

section Relations

variable {α β : Type} [Coded α] [Coded β]

/-- **Decidable on codes**: a computable test on pairs of numbers agrees with the relation on codes. -/
def DecidableOnCodes (R : α → β → Prop) : Prop :=
  ∃ test : ℕ × ℕ → Bool, Computable test ∧ ∀ a b, test (code a, code b) = true ↔ R a b

/-- **Enumerable on codes**: a recursively enumerable relation on pairs of numbers agrees with the relation on
codes. -/
def EnumerableOnCodes (R : α → β → Prop) : Prop :=
  ∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ a b, listed (code a, code b) ↔ R a b

theorem DecidableOnCodes.enumerable {R : α → β → Prop} (decidable : DecidableOnCodes R) :
    EnumerableOnCodes R := by
  obtain ⟨test, computable, agrees⟩ := decidable
  exact ⟨fun p => test p = true, (ComputablePred.computable_iff.mpr ⟨test, computable, rfl⟩).to_re, agrees⟩

/-- Membership in a computed list is computable. -/
theorem member_computable {γ δ : Type} [Primcodable γ] [Primcodable δ] [DecidableEq δ]
    {list : γ → List δ} {item : γ → δ} (listed : Computable list) (picked : Computable item) :
    Computable fun a => decide (item a ∈ list a) := by
  have index : Computable fun a => (list a).idxOf (item a) :=
    Primrec.list_idxOf.to_comp.comp picked listed
  refine (Primrec.nat_lt.decide.to_comp.comp index (Computable.list_length.comp listed)).of_eq fun a => ?_
  simp [List.idxOf_lt_length_iff]

/-- **Bounded listings enumerate**: when a function computable on codes lists, for a bound and a first argument,
finitely many second arguments, every related second argument at some bound, and distinct second arguments have
distinct codes, the relation is enumerable on codes. -/
theorem enumerableOnCodes_of_bounded {R : α → β → Prop} {listing : ℕ → α → List β}
    (injective : Function.Injective (code : β → ℕ)) (computable : CodeComputable₂ listing)
    (exact : ∀ a b, R a b ↔ ∃ bound, b ∈ listing bound a) : EnumerableOnCodes R := by
  obtain ⟨track, trackComputable, tracks⟩ := computable
  have decoded : ∀ bound a, Denumerable.ofNat (List ℕ) (track (Nat.pair bound (code a))) =
      (listing bound a).map code := fun bound a => by
    have tracked := tracks (bound, a)
    simp only [code_pair, code_nat] at tracked
    rw [tracked, ofNat_code_list]
  have test : Computable fun x : (ℕ × ℕ) × ℕ =>
      decide (x.1.2 ∈ Denumerable.ofNat (List ℕ) (track (Nat.pair x.2 x.1.1))) :=
    member_computable ((Primrec.ofNat (List ℕ)).to_comp.comp (trackComputable.comp
      (Primrec₂.natPair.to_comp.comp Computable.snd (Computable.fst.comp Computable.fst))))
      (Computable.snd.comp Computable.fst)
  have search : Partrec fun p : ℕ × ℕ => Nat.rfind fun bound =>
      (decide (p.2 ∈ Denumerable.ofNat (List ℕ) (track (Nat.pair bound p.1))) : Part Bool) :=
    Partrec.rfind test.partrec
  refine ⟨fun p => ∃ bound, p.2 ∈ Denumerable.ofNat (List ℕ) (track (Nat.pair bound p.1)),
    (Partrec.dom_re search).of_eq fun p => Nat.rfind_dom.trans ?_, fun a b => ?_⟩
  · simp
  · rw [exact]
    simp only [decoded]
    constructor
    · rintro ⟨bound, member⟩
      obtain ⟨found, inside, same⟩ := List.mem_map.mp member
      exact ⟨bound, injective same ▸ inside⟩
    · rintro ⟨bound, inside⟩
      exact ⟨bound, List.mem_map_of_mem inside⟩

end Relations

/-! ## Mathlib's encodings -/

section Mathlib

variable {γ δ : Type} [Primcodable γ] [Primcodable δ] [Coded γ] [Coded δ]

/-- Decoding a pair of numbers into a pair of values. -/
def decodePair (p : ℕ × ℕ) : Option (γ × δ) :=
  (Encodable.decode p.1 : Option γ).bind fun a => (Encodable.decode p.2 : Option δ).map fun b => (a, b)

omit [Coded γ] [Coded δ] in
theorem decodePair_computable : Computable (decodePair (γ := γ) (δ := δ)) :=
  Computable.option_bind (Computable.decode.comp Computable.fst)
    (Computable.option_map (Computable.decode.comp (Computable.snd.comp Computable.fst))
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂

omit [Coded γ] [Coded δ] in
theorem decodePair_encode (a : γ) (b : δ) :
    decodePair (Encodable.encode a, Encodable.encode b) = some (a, b) := by
  simp [decodePair, Encodable.encodek]

/-- **Decidable on codes is Mathlib's computable predicate** at Mathlib's encodings. -/
theorem decidableOnCodes_iff (codeLeft : ∀ a : γ, code a = Encodable.encode a)
    (codeRight : ∀ b : δ, code b = Encodable.encode b) (R : γ → δ → Prop) :
    DecidableOnCodes R ↔ ComputablePred fun p : γ × δ => R p.1 p.2 := by
  constructor
  · rintro ⟨test, computable, agrees⟩
    refine ComputablePred.computable_iff.mpr ⟨fun p => test (Encodable.encode p.1, Encodable.encode p.2),
      computable.comp ((Computable.encode.comp Computable.fst).pair (Computable.encode.comp Computable.snd)), ?_⟩
    funext p
    beta_reduce
    rw [← codeLeft, ← codeRight]
    exact propext (agrees p.1 p.2).symm
  · intro decidable
    obtain ⟨test, computable, same⟩ := ComputablePred.computable_iff.mp decidable
    refine ⟨fun p => ((decodePair p).map test).getD false,
      Computable.option_getD (Computable.option_map decodePair_computable (computable.comp Computable.snd).to₂)
        (Computable.const false), fun a b => ?_⟩
    have here := congrFun same (a, b)
    simp only at here
    rw [codeLeft, codeRight]
    beta_reduce
    rw [decodePair_encode, here]
    rfl

omit [Primcodable γ] [Primcodable δ] [Coded γ] [Coded δ] in
private theorem assert_unit_dom (P : Prop) : (Part.assert P fun _ => Part.some ()).Dom ↔ P := by
  by_cases held : P
  · rw [Part.assert_pos held]; simp [held]
  · rw [Part.assert_neg held]; simp [held]

/-- **Enumerable on codes is Mathlib's recursively enumerable predicate** at Mathlib's encodings. -/
theorem enumerableOnCodes_iff (codeLeft : ∀ a : γ, code a = Encodable.encode a)
    (codeRight : ∀ b : δ, code b = Encodable.encode b) (R : γ → δ → Prop) :
    EnumerableOnCodes R ↔ REPred fun p : γ × δ => R p.1 p.2 := by
  constructor
  · rintro ⟨listed, enumerable, agrees⟩
    have composed : REPred fun p : γ × δ => listed (Encodable.encode p.1, Encodable.encode p.2) :=
      Partrec.comp enumerable ((Computable.encode.comp Computable.fst).pair (Computable.encode.comp Computable.snd))
    refine composed.of_eq fun p => ?_
    rw [← codeLeft, ← codeRight]
    exact agrees p.1 p.2
  · intro enumerable
    have bound : Partrec fun p : ℕ × ℕ => ((decodePair p : Option (γ × δ)) : Part (γ × δ)).bind
        fun x => Part.assert (R x.1 x.2) fun _ => Part.some () :=
      Partrec.bind (Computable.ofOption decodePair_computable) (Partrec.comp enumerable Computable.snd)
    refine ⟨fun p => ∃ x, decodePair p = some x ∧ R x.1 x.2, (Partrec.dom_re bound).of_eq fun p => ?_,
      fun a b => ?_⟩
    · cases found : (decodePair p : Option (γ × δ)) with
      | none => simp
      | some x => simp [assert_unit_dom]
    · rw [codeLeft, codeRight]
      beta_reduce
      rw [decodePair_encode]
      simp

theorem code_list_of_encode (agree : ∀ a : γ, code a = Encodable.encode a) :
    ∀ members : List γ, code members = Encodable.encode members
  | [] => rfl
  | first :: rest => by
      have later := code_list_of_encode agree rest
      rw [code_list] at later ⊢
      rw [List.map_cons, Encodable.encode_list_cons, Encodable.encode_list_cons, later, agree]
      rfl

/-- **Computable on codes is computable** at Mathlib's encodings. -/
theorem CodeComputable.computable {f : γ → δ} (codeLeft : ∀ a : γ, code a = Encodable.encode a)
    (codeRight : ∀ b : δ, code b = Encodable.encode b) (computable : CodeComputable f) : Computable f := by
  obtain ⟨track, trackComputable, tracks⟩ := computable
  exact Computable.encode_iff.mp ((trackComputable.comp Computable.encode).of_eq fun a => by
    rw [← codeLeft, tracks, codeRight])

end Mathlib

end Mettapedia.Computability

#print axioms Mettapedia.Computability.enumerableOnCodes_of_bounded
#print axioms Mettapedia.Computability.decidableOnCodes_iff
#print axioms Mettapedia.Computability.enumerableOnCodes_iff
#print axioms Mettapedia.Computability.CodeComputable.computable

/-! ## Closure properties

Both notions pass to equivalent relations (`EnumerableOnCodes.of_iff`, `DecidableOnCodes.of_iff`). Relations
enumerable on codes pull back along maps computable on codes (`EnumerableOnCodes.comap`), a computable choice between
two of them is enumerable (`EnumerableOnCodes.select`), and so is a relation that holds exactly when a test computable
on codes succeeds at some bound (`enumerable_of_test`). When values can be read back from their codes, a relation is
decidable on codes exactly when it and its complement are enumerable on codes (`decidable_iff_enumerable_compl`,
Post's theorem). -/

namespace Mettapedia.Computability

section Closure

variable {α β γ δ : Type} [Coded α] [Coded β] [Coded γ] [Coded δ]

/-- Enumerability on codes passes to an equivalent relation. -/
theorem EnumerableOnCodes.of_iff {R S : α → β → Prop} (enumerable : EnumerableOnCodes R)
    (same : ∀ a b, R a b ↔ S a b) : EnumerableOnCodes S := by
  obtain ⟨listed, re, agrees⟩ := enumerable
  exact ⟨listed, re, fun a b => (agrees a b).trans (same a b)⟩

/-- Decidability on codes passes to an equivalent relation. -/
theorem DecidableOnCodes.of_iff {R S : α → β → Prop} (decidable : DecidableOnCodes R)
    (same : ∀ a b, R a b ↔ S a b) : DecidableOnCodes S := by
  obtain ⟨test, computable, agrees⟩ := decidable
  exact ⟨test, computable, fun a b => (agrees a b).trans (same a b)⟩

/-- **Post's theorem on codes**: when values can be read back from their codes by maps computable on codes, a
relation is decidable on codes exactly when both the relation and its complement are enumerable on codes. This is
`ComputablePred.computable_iff_re_compl_re` of Mathlib, read on codes (E. L. Post, *Recursively enumerable sets of
positive integers and their decision problems*, Bull. Amer. Math. Soc. 50 (1944) 284–316). -/
theorem decidable_iff_enumerable_compl {R : α → β → Prop}
    (readLeft : ℕ → α) (leftRead : CodeComputable readLeft) (leftBack : ∀ a, readLeft (code a) = a)
    (readRight : ℕ → β) (rightRead : CodeComputable readRight) (rightBack : ∀ b, readRight (code b) = b) :
    DecidableOnCodes R ↔ EnumerableOnCodes R ∧ EnumerableOnCodes fun a b => ¬ R a b := by
  constructor
  · intro decidable
    refine ⟨decidable.enumerable, ?_⟩
    obtain ⟨test, computable, agrees⟩ := decidable
    refine DecidableOnCodes.enumerable ⟨fun p => !test p, Primrec.not.to_comp.comp computable, fun a b => ?_⟩
    show (!test (code a, code b)) = true ↔ ¬ R a b
    rw [← agrees a b]
    cases test (code a, code b) <;> decide
  · rintro ⟨⟨yes, yesRe, yesAgrees⟩, ⟨no, noRe, noAgrees⟩⟩
    obtain ⟨left, leftComputable, leftTracks⟩ := leftRead
    obtain ⟨right, rightComputable, rightTracks⟩ := rightRead
    have normal : Computable fun p : ℕ × ℕ => (left p.1, right p.2) :=
      (leftComputable.comp Computable.fst).pair (rightComputable.comp Computable.snd)
    have read (p : ℕ × ℕ) : (left p.1, right p.2) = (code (readLeft p.1), code (readRight p.2)) := by
      have first := leftTracks p.1
      have second := rightTracks p.2
      simp only [code_nat] at first second
      rw [first, second]
    have positive : REPred fun p : ℕ × ℕ => R (readLeft p.1) (readRight p.2) :=
      (show REPred fun p : ℕ × ℕ => yes (left p.1, right p.2) from Partrec.comp yesRe normal).of_eq fun p => by
        rw [read]
        exact yesAgrees _ _
    have negative : REPred fun p : ℕ × ℕ => ¬ R (readLeft p.1) (readRight p.2) :=
      (show REPred fun p : ℕ × ℕ => no (left p.1, right p.2) from Partrec.comp noRe normal).of_eq fun p => by
        rw [read]
        exact noAgrees _ _
    obtain ⟨test, computable, spec⟩ :=
      ComputablePred.computable_iff.mp (ComputablePred.computable_iff_re_compl_re'.mpr ⟨positive, negative⟩)
    refine ⟨test, computable, fun a b => ?_⟩
    have same := congrFun spec (code a, code b)
    simp only [leftBack, rightBack] at same
    rw [same]

/-- **Enumerable relations pull back along maps computable on codes.** -/
theorem EnumerableOnCodes.comap {R : γ → δ → Prop} (enumerable : EnumerableOnCodes R) {f : α → γ}
    {g : α → β → δ} (left : CodeComputable f) (right : CodeComputable₂ g) :
    EnumerableOnCodes fun a b => R (f a) (g a b) := by
  obtain ⟨listed, re, agrees⟩ := enumerable
  obtain ⟨tf, computesF, tracksF⟩ := left
  obtain ⟨tg, computesG, tracksG⟩ := right
  refine ⟨fun p => listed (tf p.1, tg (Nat.pair p.1 p.2)), Partrec.comp re ((computesF.comp Computable.fst).pair
    (computesG.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd))), fun a b => ?_⟩
  change listed (tf (code a), tg (code (a, b))) ↔ R (f a) (g a b)
  rw [tracksF a, tracksG (a, b)]
  exact agrees (f a) (g a b)

/-- **A choice computable on codes between two enumerable relations is enumerable.** -/
theorem EnumerableOnCodes.select {R S : α → β → Prop} {test : α → Bool} (computes : CodeComputable test)
    (first : EnumerableOnCodes R) (second : EnumerableOnCodes S) :
    EnumerableOnCodes fun a b => if test a = true then S a b else R a b := by
  obtain ⟨listedR, reR, agreesR⟩ := first
  obtain ⟨listedS, reS, agreesS⟩ := second
  obtain ⟨track, computable, tracks⟩ := computes
  have runs : Partrec fun p : ℕ × ℕ => cond (track p.1 == 1) (Part.assert (listedS p) fun _ => Part.some ())
      (Part.assert (listedR p) fun _ => Part.some ()) :=
    Partrec.cond ((Primrec.beq.to_comp).comp (computable.comp Computable.fst) (Computable.const 1)) reS reR
  refine ⟨_, Partrec.dom_re runs, fun a b => ?_⟩
  change (cond (track (code a) == 1) (Part.assert (listedS (code a, code b)) fun _ => Part.some ())
    (Part.assert (listedR (code a, code b)) fun _ => Part.some ())).Dom ↔ _
  rw [tracks a]
  show _ ↔ (if test a = true then S a b else R a b)
  cases test a with
  | false => exact (assert_unit_dom _).trans (agreesR a b)
  | true => exact (assert_unit_dom _).trans (agreesS a b)

/-- **A relation that holds exactly when a test computable on codes succeeds at some bound is enumerable on
codes.** -/
theorem enumerable_of_test {R : α → β → Prop} {test : ℕ → α × β → Bool} (computes : CodeComputable₂ test)
    (exact : ∀ a b, R a b ↔ ∃ n, test n (a, b) = true) : EnumerableOnCodes R := by
  obtain ⟨track, computable, tracks⟩ := computes
  have check : Computable fun x : (ℕ × ℕ) × ℕ => track (Nat.pair x.2 (Nat.pair x.1.1 x.1.2)) == 1 :=
    (Primrec.beq.to_comp).comp (computable.comp (Primrec₂.natPair.to_comp.comp Computable.snd
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))))
      (Computable.const 1)
  have search : Partrec fun p : ℕ × ℕ => Nat.rfind fun n => (track (Nat.pair n (Nat.pair p.1 p.2)) == 1 : Part Bool) :=
    Partrec.rfind check.partrec
  refine ⟨fun p => ∃ n, (track (Nat.pair n (Nat.pair p.1 p.2)) == 1) = true,
    (Partrec.dom_re search).of_eq fun p => Nat.rfind_dom.trans (by simp), fun a b => ?_⟩
  rw [exact]
  refine exists_congr fun n => ?_
  change (track (code (n, (a, b))) == 1) = true ↔ _
  rw [tracks (n, (a, b))]
  show (code (test n (a, b)) == 1) = true ↔ test n (a, b) = true
  cases test n (a, b) <;> exact Iff.rfl

end Closure

#print axioms EnumerableOnCodes.comap
#print axioms EnumerableOnCodes.select
#print axioms enumerable_of_test
#print axioms decidable_iff_enumerable_compl

end Mettapedia.Computability
