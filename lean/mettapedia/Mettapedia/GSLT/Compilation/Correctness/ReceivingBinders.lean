module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingWords
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Receiving collection words whose members contain binders

Members of a bag are patterns with native binders, whose names are kept as metadata. The
receiving relation on proof words of the bag compares members by their labels. Comparing up to
α-equivalence means labelling each position by its member with binder metadata erased
(`upToAlpha`); comparing with names labels it by the member itself (`withNames`).

* The relation reads labels only at the positions of the bag (`image_congr`), so receiving up to
  α is invariant under α-equivalence of the members on both sides (`alpha_invariant`).
* `bag_lam_alpha_dup`: the bag `Lam(x. Tag(x)), Lam(y. Tag(y))` with the selection word
  `[1,0,1]`. Up to α the two members are equal, so the identity relates the word to itself and
  to the exchanged word `[0,1,1]`: both are receiving evidence. With names, only `[1,0,1]` is,
  and it keeps the member named `x` for the first argument (`alpha_dup`).
* `bag_box_v_B`: under the binder of `Box(v. Use(P(v, B)))` the members are the bound variable
  and `B`. The carried word `[1,0,1]` is the only one the identity relates to it, and renaming the
  binder changes neither the members nor the receiving relation (`box_bound`).

Every example uses the identity value map `id`. For another interpretation of the members,
receiving up to α is a relation on α-classes only if the interpretation commutes with erasing
binder metadata.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingBinders

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex.Contributions (first_two)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Placement
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Placement.Bag
open Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind (Labels Readable bagWords)
open Mettapedia.GSLT.Compilation.Correctness.ReceivingWords (binary bag_word_101 bag_word_011)

variable {p : Pool}

/-- Members compared up to α-equivalence: binder metadata is erased. -/
abbrev upToAlpha (p : Pool) (members : ℕ → Pattern) : Labels p :=
  ⟨Pattern, fun k => (members k).eraseBinderMetadata⟩

/-- Members compared together with their binder names. -/
abbrev withNames (p : Pool) (members : ℕ → Pattern) : Labels p := ⟨Pattern, members⟩

/-- The receiving relation reads labels only at the positions of the bag. -/
theorem image_congr {α β : Type} {q : Pool} {x x' : ℕ → α} {y y' : ℕ → β} {f : α → β}
    {closed : Bool} {fs : List Field} {ds es : Word}
    (hx : ∀ a ∈ p, x a = x' a) (hy : ∀ b ∈ q, y b = y' b) :
    Image p q x y f closed fs ds es ↔ Image p q x' y' f closed fs ds es := by
  unfold Image
  refine exists_congr fun i => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨bij, val⟩
    exact ⟨bij, fun a ha => by rw [← hy _ (bij.mapsTo ha), ← hx a ha]; exact val a ha⟩
  · rintro ⟨bij, val⟩
    exact ⟨bij, fun a ha => by rw [hy _ (bij.mapsTo ha), hx a ha]; exact val a ha⟩

/-- **Receiving up to α is invariant under α on both sides.** -/
theorem alpha_invariant (φ : Pattern → Pattern) {m m' n n' : ℕ → Pattern}
    (hm : ∀ a ∈ p, Pattern.AlphaEquiv (m a) (m' a))
    (hn : ∀ b ∈ p, Pattern.AlphaEquiv (n b) (n' b)) (x y : Readable p) :
    (bagWords p).rel (c := upToAlpha p m) (d := upToAlpha p n) φ x y ↔
      (bagWords p).rel (c := upToAlpha p m') (d := upToAlpha p n') φ x y :=
  and_congr_right fun _ => and_congr_right fun _ => image_congr hm hn

/-! ## Two members of one bag -/

theorem reads_of_receives {ds : Word} {parts : List Pool}
    (h : Packing.receives .hashBag binary {0, 1} ds = some parts) :
    ∃ as, (align .hashBag true binary {0, 1}).finish ds = some as := by
  obtain ⟨as, ha, -⟩ := Option.map_eq_some_iff.mp h
  exact ⟨as, ha⟩

/-- The word picking position `0` for the first argument. -/
def word101 : Readable {0, 1} := ⟨true, binary, [1, 0, 1], reads_of_receives bag_word_101⟩

/-- The word picking position `1` for the first argument. -/
def word011 : Readable {0, 1} := ⟨true, binary, [0, 1, 1], reads_of_receives bag_word_011⟩

/-- Exchange the two positions. -/
def exchange (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 0 else k

theorem exchange_bij : Set.BijOn exchange (↑({0, 1} : Pool)) (↑({0, 1} : Pool)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hk ⊢
    rcases hk with rfl | rfl <;> simp [exchange]
  · intro a ha b hb e
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [exchange]
  · intro k hk
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact ⟨1, by simp, by simp [exchange]⟩
    · exact ⟨0, by simp, by simp [exchange]⟩

theorem exchange_word :
    (rename exchange).translate .hashBag true binary {0, 1} [1, 0, 1] = some [0, 1, 1] := by
  have pair : ({0, 1} : Pool).image exchange = {0, 1} := by decide
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  simp [Placement.translate, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
    atField, field, allGroups, groups, assign, first_two, single, Split.choices,
    Split.add, guard, Placement.move, Placement.pool, rename, pair, exchange]
  decide

/-- A bijection of the two positions fixing distinct labels is the identity on the bag. -/
theorem fixed_of_distinct {members : ℕ → Pattern} (distinct : members 0 ≠ members 1)
    {i : ℕ → ℕ} (l : Lift {0, 1} {0, 1} members members id i) : i 0 = 0 ∧ i 1 = 1 := by
  have in0 := l.positions.mapsTo (show (0 : ℕ) ∈ (↑({0, 1} : Pool) : Set ℕ) by simp)
  have in1 := l.positions.mapsTo (show (1 : ℕ) ∈ (↑({0, 1} : Pool) : Set ℕ) by simp)
  have v0 : members (i 0) = members 0 := l.value 0 (by simp)
  have v1 : members (i 1) = members 1 := l.value 1 (by simp)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at in0 in1
  refine ⟨?_, ?_⟩
  · rcases in0 with h | h
    · exact h
    · rw [h] at v0
      exact absurd v0.symm distinct
  · rcases in1 with h | h
    · rw [h] at v1
      exact absurd v1 distinct
    · exact h

theorem fixed_word {i : ℕ → ℕ} (h0 : i 0 = 0) (h1 : i 1 = 1) :
    (rename i).translate .hashBag true binary {0, 1} [1, 0, 1] = some [1, 0, 1] := by
  have pair : ({0, 1} : Pool).image i = {0, 1} := by
    rw [Finset.image_insert, Finset.image_singleton, h0, h1]
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  simp [Placement.translate, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
    atField, field, allGroups, groups, assign, first_two, single, Split.choices,
    Split.add, guard, Placement.move, Placement.pool, rename, pair, h0, h1]
  decide

/-- With distinct named members, the identity relates the carried word only to itself. -/
theorem named_unique {members : ℕ → Pattern} (distinct : members 0 ≠ members 1) :
    (bagWords {0, 1}).rel (c := withNames {0, 1} members) (d := withNames {0, 1} members)
        id word101 word101 ∧
      ¬ (bagWords {0, 1}).rel (c := withNames {0, 1} members) (d := withNames {0, 1} members)
        id word101 word011 := by
  refine ⟨(bagWords {0, 1}).rel_id _ word101, ?_⟩
  rintro ⟨-, -, i, l, moved⟩
  obtain ⟨h0, h1⟩ := fixed_of_distinct distinct l
  have same := (fixed_word h0 h1).symm.trans moved
  simp [word011] at same

/-! ## `bag_lam_alpha_dup` -/

/-- `Lam(name. Tag(name))`, keeping the binder name. -/
def lamTag (name : String) : Pattern :=
  .apply "Lam" [.lambda (some name) (.apply "Tag" [.bvar 0])]

/-- The members of `Bag(Lam(x. Tag(x)), Lam(y. Tag(y)))` at their sorted positions. -/
def dup (k : ℕ) : Pattern := if k = 0 then lamTag "x" else lamTag "y"

/-- **`bag_lam_alpha_dup` as receiving evidence.** Up to α, the identity relates the carried word
`[1,0,1]` to itself and to the exchanged word `[0,1,1]`. With names it relates `[1,0,1]` only to
itself, and the first argument keeps the member named `x`. -/
theorem alpha_dup :
    (bagWords {0, 1}).rel (c := upToAlpha {0, 1} dup) (d := upToAlpha {0, 1} dup)
        id word101 word101 ∧
      (bagWords {0, 1}).rel (c := upToAlpha {0, 1} dup) (d := upToAlpha {0, 1} dup)
        id word101 word011 ∧
      ¬ (bagWords {0, 1}).rel (c := withNames {0, 1} dup) (d := withNames {0, 1} dup)
        id word101 word011 ∧
      Packing.receives .hashBag binary {0, 1} [1, 0, 1] = some [{0}, {1}] ∧ dup 0 = lamTag "x" := by
  have lift : Lift {0, 1} {0, 1} (fun k => (dup k).eraseBinderMetadata)
      (fun k => (dup k).eraseBinderMetadata) id exchange := by
    refine ⟨exchange_bij, fun a ha => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> rfl
  refine ⟨(bagWords {0, 1}).rel_id _ word101, ⟨rfl, rfl, exchange, lift, exchange_word⟩,
    (named_unique (by decide)).2, bag_word_101, rfl⟩

/-- Renaming the binders of the members leaves receiving up to α unchanged. -/
theorem alpha_dup_renamed (x y : Readable {0, 1}) :
    (bagWords {0, 1}).rel (c := upToAlpha {0, 1} dup) (d := upToAlpha {0, 1} dup) id x y ↔
      (bagWords {0, 1}).rel
        (c := upToAlpha {0, 1} fun k => if k = 0 then lamTag "z" else lamTag "w")
        (d := upToAlpha {0, 1} dup) id x y :=
  alpha_invariant id (fun a _ => by unfold dup; split <;> rfl) (fun _ _ => rfl) x y

/-! ## A binder containing a repeated occurrence -/

/-- `λv. P(v, v)` read as a collection under the binder: both members are the bound variable. -/
def repeatedBound (_ : ℕ) : Pattern := .bvar 0

/-- **A binder containing a repeated occurrence.** The two members are the same bound variable,
even with names, so the identity relates the word picking the first occurrence to the word
picking the second: both are receiving evidence, and only the word records which occurrence each
argument took. -/
theorem repeated_bound :
    (bagWords {0, 1}).rel (c := withNames {0, 1} repeatedBound)
        (d := withNames {0, 1} repeatedBound) id word101 word011 ∧
      word101.word ≠ word011.word := by
  refine ⟨⟨rfl, rfl, exchange, ⟨exchange_bij, fun a _ => rfl⟩, exchange_word⟩, by decide⟩

/-! ## `bag_box_v_B` -/

/-- `Box(name. Use(P(name, B)))`. -/
def box (name : String) : Pattern :=
  .apply "Box" [.lambda (some name) (.apply "Use" [.apply "P" [.bvar 0, .apply "B" []]])]

/-- The members under the binder at their sorted positions: the bound variable, then `B`. -/
def bound (k : ℕ) : Pattern := if k = 0 then .bvar 0 else .apply "B" []

/-- **`bag_box_v_B` as receiving evidence.** The carried word `[1,0,1]` selects the bound
variable for the first argument and is the only word the identity relates to it. Renaming the
binder gives an α-equivalent term. Its members are the same by construction: `bound` is written
down as the members of `box` under its binder, and nothing here links `box` to `bound`. -/
theorem box_bound :
    Packing.receives .hashBag binary {0, 1} [1, 0, 1] = some [{0}, {1}] ∧
      ¬ (bagWords {0, 1}).rel (c := withNames {0, 1} bound) (d := withNames {0, 1} bound)
        id word101 word011 ∧
      Pattern.AlphaEquiv (box "v") (box "u") ∧ box "v" ≠ box "u" := by
  refine ⟨bag_word_101, (named_unique (by decide)).2, rfl, by decide⟩

end Mettapedia.GSLT.Compilation.Correctness.ReceivingBinders
