module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases

/-!
# Replay of receiving words

**Premises are tied to the parent's selection.** A congruence through a receiving collection,
such as `InP0 : if S ~> U then P(S,y) ~> P(U,y)` read in the target, selects from the receiving
pool the group bound to `S`; its premise is a step whose subject is the collection of that group
(`Cut.Valid`). In a folding bag the assembled collection determines its members
(`assemble_perm`), so with pairwise distinct members the premise's subject determines the parent's
word (`Cut.valid_unique`). For `bag_inP0_cut` the parent word `[1,1,0,1]` is valid with the premise
`Root` on `Bag(A,B)`, and the parent word `[1,0,1,1]`, which selects `{A,C}`, is rejected with that
child (`tamper_rejected`); it is valid only with a child on `Bag(A,C)`.

**The placement is the content.** `carries_iff_word` says that, given a placement, one word reads
the carried partition. The identity placement also has one, which reads the wrong partition
(`placement_matters`). The receiving order fixes every position whose member is distinct from the
others (`rank_determined`): only equal members leave a choice, and then every choice replays.

**What a checker observes.** A checker of the target accepts a word when the rule instance it
reads has the stated conclusion (`Accepts`). The carried word is accepted (`replays_accepts`);
acceptance coincides with replay of the carried binding exactly when the conclusion determines
the binding (`accepts_iff_replays`). `Root`, whose conclusion `Done` does not depend on its
binding, accepts all four splits of `Bag(A,B)`, among them `[1,0,1]`, which binds `A` to `x`;
CeTTa likewise checks that premise word. `See`, whose conclusion is `Out(x,y)`, accepts only the
carried word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing
open Mettapedia.GSLT.Compilation.Correctness.ReceivingWords (binary)

/-! ## Assembled collections determine their members -/

/-- A member of a collection of `r` in normal form: neither the unit nor a collection of `r`. -/
def Proper (r : Reception) (v : Pattern) : Prop :=
  unitTerm r ≠ some v ∧ ∀ es, v ≠ .apply r.label [.collection r.kind es none]

theorem unit_shape (r : Reception) {u : Pattern} (h : unitTerm r = some u) (es : List Pattern) :
    u ≠ .apply r.label [.collection r.kind es none] := by
  unfold unitTerm at h
  obtain ⟨name, -, rfl⟩ := Option.map_eq_some_iff.mp h
  intro e
  have := congrArg (fun t => match t with | .apply _ xs => xs.length | _ => 0) e
  simp at this

/-- **A folding collection determines its presented members.** -/
theorem collapse_inj (r : Reception) {es fs : List Pattern} (pe : ∀ e ∈ es, Proper r e)
    (pf : ∀ f ∈ fs, Proper r f) (h : collapse r es = collapse r fs) : es = fs := by
  have empty (gs : List Pattern) (pg : ∀ g ∈ gs, Proper r g) (hg : gs ≠ [])
      (e : (unitTerm r).getD (.apply r.label [.collection r.kind [] none]) = collapse r gs) :
      False := by
    match gs, hg, e with
    | [g], _, e =>
      have pg := pg g List.mem_cons_self
      cases hu : unitTerm r with
      | none =>
        rw [hu] at e
        exact pg.2 [] e.symm
      | some u =>
        rw [hu] at e
        exact pg.1 (hu.trans (congrArg some e))
    | g₁ :: g₂ :: gs, _, e =>
      cases hu : unitTerm r with
      | none =>
        rw [hu] at e
        simp only [Option.getD_none, collapse, Pattern.apply.injEq, List.cons.injEq,
          Pattern.collection.injEq, and_true, true_and] at e
        exact List.cons_ne_nil _ _ e.symm
      | some u =>
        rw [hu] at e
        exact unit_shape r hu _ e
  have single (g : Pattern) (pg : Proper r g) (gs : List Pattern) (two : 2 ≤ gs.length)
      (e : g = collapse r gs) : False := by
    match gs, two with
    | _ :: _ :: _, _ => exact pg.2 _ e
  match es, fs, pe, pf, h with
  | [], [], _, _, _ => rfl
  | [], f :: fs, _, pf, h => exact (empty _ pf (List.cons_ne_nil _ _) h).elim
  | e :: es, [], pe, _, h => exact (empty _ pe (List.cons_ne_nil _ _) h.symm).elim
  | [e], [f], _, _, h => exact congrArg (· :: []) h
  | [e], f₁ :: f₂ :: fs, pe, _, h =>
    exact (single e (pe e List.mem_cons_self) _ (by simp) h).elim
  | e₁ :: e₂ :: es, [f], _, pf, h =>
    exact (single f (pf f List.mem_cons_self) _ (by simp) h.symm).elim
  | e₁ :: e₂ :: es, f₁ :: f₂ :: fs, _, _, h =>
    simpa only [collapse, Pattern.apply.injEq, List.cons.injEq, Pattern.collection.injEq,
      and_true, true_and] using h

/-- **A folding bag determines its members**, up to order. -/
theorem assemble_perm (r : Reception) (bag : r.kind = .hashBag) (folds : r.folds = true)
    {xs ys : List Pattern} (px : ∀ x ∈ xs, Proper r x) (py : ∀ y ∈ ys, Proper r y)
    (h : assemble r xs = assemble r ys) : xs.Perm ys := by
  unfold assemble at h
  simp only [folds, ↓reduceIte] at h
  rw [bag] at h
  have sx := sortBy_perm presentLe xs
  have sy := sortBy_perm presentLe ys
  have same := collapse_inj r (fun e he => px e (sx.mem_iff.mp he))
    (fun f hf => py f (sy.mem_iff.mp hf)) h
  exact sx.symm.trans (same ▸ sy)

/-! ## A congruence through a receiving collection -/

/-- A congruence step through a receiving bag of `reception`: the receiving pool in receiving
order, the parent's word, and the subject of its premise. -/
structure Cut where
  reception : Reception
  pool : List Pattern
  word : Word
  premise : Pattern

namespace Cut

variable (c : Cut)

def size : ℕ := c.pool.length

/-- The member at a receiving position. -/
def member (k : ℕ) : Pattern := c.pool.getD k absent

/-- The members at a set of positions, in receiving order. -/
def selected (S : Pool) : List Pattern :=
  ((List.range c.size).filter (· ∈ S)).map c.member

/-- **A cut is valid** when its word reads a selection whose collection is its premise's
subject. -/
def Valid : Prop :=
  ∃ S R, receives .hashBag binary (Finset.range c.size) c.word = some [S, R] ∧
    assemble c.reception (c.selected S) = c.premise

theorem valid_iff : c.Valid ↔ ∃ S ⊆ Finset.range c.size,
    c.word = groupWord (Finset.range c.size) S ∧ assemble c.reception (c.selected S) = c.premise := by
  constructor
  · rintro ⟨S, R, h, e⟩
    obtain ⟨sub, -, w⟩ := (receives_binary_iff _ S R _).mp h
    exact ⟨S, sub, w, e⟩
  · rintro ⟨S, sub, w, e⟩
    exact ⟨S, _, (receives_binary_iff _ S _ _).mpr ⟨sub, rfl, w⟩, e⟩

theorem selected_val {S : Pool} (sub : S ⊆ Finset.range c.size) :
    (↑(c.selected S) : Multiset Pattern) = S.val.map c.member := by
  have filtered : (Finset.range c.size).filter (· ∈ S) = S := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨Finset.mem_range.mp (sub h), h⟩⟩
  have vals : (↑((List.range c.size).filter (· ∈ S)) : Multiset ℕ) = S.val := by
    have := congrArg Finset.val filtered
    simp only [Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe] at this
    exact this
  unfold selected
  rw [← Multiset.map_coe, vals]

/-- **The premise's subject determines the parent's word** in a folding bag with pairwise
distinct proper members. -/
theorem valid_unique {c' : Cut} (reception : c'.reception = c.reception) (pool : c'.pool = c.pool)
    (premise : c'.premise = c.premise) (bag : c.reception.kind = .hashBag)
    (folds : c.reception.folds = true)
    (distinct : Set.InjOn c.member ↑(Finset.range c.size))
    (proper : ∀ k < c.size, Proper c.reception (c.member k))
    (h : c.Valid) (h' : c'.Valid) : c'.word = c.word := by
  obtain ⟨S, sub, w, e⟩ := c.valid_iff.mp h
  obtain ⟨S', sub', w', e'⟩ := c'.valid_iff.mp h'
  have size : c'.size = c.size := by unfold size; rw [pool]
  have member : c'.member = c.member := by funext k; unfold member; rw [pool]
  have sel : c'.selected S' = c.selected S' := by unfold selected; rw [size, member]
  rw [size] at sub' w'
  rw [sel, reception, premise, ← e] at e'
  have properOf (T : Pool) (sub : T ⊆ Finset.range c.size) : ∀ x ∈ c.selected T,
      Proper c.reception x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact proper k (List.mem_range.mp (List.mem_filter.mp hk).1)
  have perm := assemble_perm c.reception bag folds (properOf S' sub') (properOf S sub) e'
  have vals : S'.val.map c.member = S.val.map c.member := by
    rw [← c.selected_val sub', ← c.selected_val sub]
    exact Multiset.coe_eq_coe.mpr perm
  rw [w', w, selection_unique distinct sub' sub vals]

end Cut

/-! ## `bag_inP0_cut`: the premise is the collection of the parent's selection -/

/-- The receiving bag of `BagACURich`. -/
def bagReception : Reception := ⟨"Bag", .hashBag, some { flatten := true, unit := some "Z" }⟩

/-- The receiving pool of the cut, in receiving order. -/
def cutPool : List Pattern := [Cases.c "A", Cases.c "B", Cases.c "C"]

/-- The premise's subject: the target normal form of `P(B,A)`. -/
def cutPremise : Pattern := image Cases.bag (Cases.p (Cases.c "B") (Cases.c "A"))

/-- The pool and the premise, computed from the declarations: the cut's members sorted by their
keys, and `Bag(A,B)`. -/
theorem cut_pool :
    (bagOrder (Cases.cutOccurrence.key Cases.bag) 3).map
        (fun k => (Cases.cutOccurrence.members Cases.bag).getD k absent) = cutPool ∧
      cutPremise = .apply "Bag" [.collection .hashBag [Cases.c "A", Cases.c "B"] none] ∧
      Cases.cutOccurrence.reception = bagReception := by
  decide +kernel

theorem cut_distinct : Set.InjOn (⟨bagReception, cutPool, [], cutPremise⟩ : Cut).member
    ↑(Finset.range 3) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem cut_proper : ∀ k < 3, Proper bagReception
    ((⟨bagReception, cutPool, [], cutPremise⟩ : Cut).member k) := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    exact ⟨by decide, fun es e => absurd (congrArg (fun t => match t with
      | .apply _ xs => xs.length | _ => 0) e) (by simp [Cut.member, cutPool, Cases.c])⟩

/-- **The carried cut is valid**: `[1,1,0,1]` selects `{A,B}`, whose collection is the premise's
subject. -/
theorem cut_valid : (⟨bagReception, cutPool, [1, 1, 0, 1], cutPremise⟩ : Cut).Valid := by
  refine (Cut.valid_iff _).mpr ⟨{0, 1}, by decide, ?_, by decide +kernel⟩
  simp only [Cut.size, groupWord, positions, Finset.sort_range]
  decide +kernel

/-- **A tampered parent word is rejected with the child intact.** `[1,0,1,1]` selects `{A,C}`;
with the premise on `Bag(A,B)` it is not valid. -/
theorem tamper_rejected : ¬ (⟨bagReception, cutPool, [1, 0, 1, 1], cutPremise⟩ : Cut).Valid := by
  intro tampered
  have := Cut.valid_unique (c' := ⟨bagReception, cutPool, [1, 0, 1, 1], cutPremise⟩)
    ⟨bagReception, cutPool, [1, 1, 0, 1], cutPremise⟩ rfl rfl rfl rfl rfl
    cut_distinct cut_proper cut_valid tampered
  exact absurd this (by decide)

/-- The same parent word is valid only with a child on `Bag(A,C)`. -/
theorem tamper_needs_other_child :
    (⟨bagReception, cutPool, [1, 0, 1, 1],
      .apply "Bag" [.collection .hashBag [Cases.c "A", Cases.c "C"] none]⟩ : Cut).Valid := by
  refine (Cut.valid_iff _).mpr ⟨{0, 2}, by decide, ?_, by decide +kernel⟩
  simp only [Cut.size, groupWord, positions, Finset.sort_range]
  decide +kernel

/-! ## The placement is the content -/

/-- **The identity placement also has a unique word**, `[1,0,1]` for `P(B,A)`: it reads the first
position, `A`, for `x`. The receiving order of the target gives `[0,1,1]`, which reads `B`. -/
theorem placement_matters :
    address .hashBag Placement.identity (Finset.range 2) (fieldOf [1, 1]) (List.range 2)
        (List.range 2) binary = [1, 0, 1] ∧
      ruleWordAt Cases.bag (Cases.bagRule "Flip") (Cases.use (Cases.p (Cases.c "B") (Cases.c "A")))
        [] = some [0, 1, 1] := by
  decide +kernel

/-- **The receiving order determines the placement up to ties.** A dense placement ordered by a
strict order sends each occurrence to the number of occurrences before it; on occurrences whose
members are pairwise distinct, every dense placement ordered by the members' order is the same. -/
theorem rank_determined {p : Pool} {m : ℕ → ℕ} (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (dense : StableOrder.Dense p m) (sorted : ∀ i ∈ p, ∀ j ∈ p, m j < m i ↔ lt j i) {i : ℕ}
    (hi : i ∈ p) : m i = (p.filter (fun j => lt j i)).card := by
  rw [← dense.rank hi]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact and_congr_right fun hj => sorted i hi j hj

theorem placements_agree {p : Pool} {m n : ℕ → ℕ} (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (dm : StableOrder.Dense p m) (dn : StableOrder.Dense p n)
    (sm : ∀ i ∈ p, ∀ j ∈ p, m j < m i ↔ lt j i) (sn : ∀ i ∈ p, ∀ j ∈ p, n j < n i ↔ lt j i) :
    Set.EqOn m n ↑p := fun _ hi =>
  (rank_determined lt dm sm hi).trans (rank_determined lt dn sn hi).symm

/-- **Equal members leave a choice, and every choice replays.** Below `Box(v. …)` the two members
`Tag(v)` are equal: the canonical word keeps source order, and the other placement replays too. -/
theorem equal_members :
    ruleWordAt Cases.bag (Cases.bagRule "Flip")
        (Cases.box "v" (Cases.use (Cases.p (Cases.tag (.bvar 0)) (Cases.tag (.bvar 0))))) [0, 0] =
        some [1, 0, 1] ∧
      Replays (Finset.range 2) (fun _ => Cases.tag (.bvar 0)) {Cases.tag (.bvar 0)}
        {Cases.tag (.bvar 0)} [1, 0, 1] ∧
      Replays (Finset.range 2) (fun _ => Cases.tag (.bvar 0)) {Cases.tag (.bvar 0)}
        {Cases.tag (.bvar 0)} [0, 1, 1] := by
  refine ⟨by decide +kernel, (replays_iff _ _ _ _ _).mpr ⟨{0}, by decide, by decide,
    by decide, ?_⟩, (replays_iff _ _ _ _ _).mpr ⟨{1}, by decide, by decide, by decide, ?_⟩⟩ <;>
  · simp only [groupWord, positions, Finset.sort_range]
    decide +kernel

/-! ## Repeated uses of one collection -/

/-- The receiving occurrence of `Box(v. Use(P(P(Tag(v),Tag(v)),P(Tag(v),Tag(v)))))`: four equal
members below one binder. -/
def fourTags : Occurrence := ofVariables bagReception 1
  [Cases.p (Cases.tag (.bvar 0)) (Cases.tag (.bvar 0)), Cases.p (Cases.tag (.bvar 0)) (Cases.tag (.bvar 0))]

/-- The member at each receiving position of `fourTags`. -/
def fourMembers (k : ℕ) : Pattern :=
  (fourTags.members Cases.bag).getD ((bagOrder (fourTags.key Cases.bag) 4).getD k 0) absent

/-- **Three uses of one collection need one correspondence.** On the receiving pool of
`fourTags`, labelled by its actual members (all `Tag(v)`), three group selections of two of its
members, each moved to another selection of two, agree pairwise on a relabelling of positions
that keeps members, and have no common one. Each use replaying on its own is not enough: every
use of one occurrence is read through its one placement. -/
theorem three_use_conflict :
    (fourTags.sizes Cases.bag).sum = 4 ∧
      (let test := Placement.Bag.joint (Finset.range 4) (Finset.range 4) fourMembers fourMembers id
       let a : Placement.Bag.Use := ⟨false, [.group], [0, 0, 1, 1], [0, 0, 1, 1]⟩
       let b : Placement.Bag.Use := ⟨false, [.group], [0, 1, 0, 1], [0, 1, 0, 1]⟩
       let c : Placement.Bag.Use := ⟨false, [.group], [0, 1, 1, 0], [1, 0, 0, 1]⟩
       test [a, b] ∧ test [b, c] ∧ test [a, c] ∧ ¬ test [a, b, c]) := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [Placement.Bag.joint, align, field, allGroups, groups, Search.cons, Search.followedBy,
    Search.stop, Search.finish, positions, Finset.sort_range]
  decide +kernel

/-! ## What a checker observes -/

/-- **A checker of the target accepts a word** when the rule instance it reads has the stated
conclusion; `see` gives the conclusion from the members bound to the two fields. -/
def Accepts {α β : Type} (p : Pool) (val : ℕ → α) (see : Multiset α → Multiset α → β)
    (conclusion : β) (ds : Word) : Prop :=
  ∃ S ⊆ p, see (S.val.map val) ((p \ S).val.map val) = conclusion ∧ ds = groupWord p S

/-- The carried word is accepted. -/
theorem replays_accepts {α β : Type} {p : Pool} {val : ℕ → α} {see : Multiset α → Multiset α → β}
    {left right : Multiset α} {ds : Word} (h : Replays p val left right ds) :
    Accepts p val see (see left right) ds := by
  obtain ⟨S, sub, hl, hr, rfl⟩ := (replays_iff p val left right ds).mp h
  exact ⟨S, sub, by rw [hl, hr], rfl⟩

/-- If the conclusion determines the binding, acceptance is replay. -/
theorem accepts_iff_replays {α β : Type} {p : Pool} {val : ℕ → α}
    {see : Multiset α → Multiset α → β} {left right : Multiset α}
    (determines : ∀ S ⊆ p, see (S.val.map val) ((p \ S).val.map val) = see left right →
      S.val.map val = left ∧ (p \ S).val.map val = right) (ds : Word) :
    Accepts p val see (see left right) ds ↔ Replays p val left right ds := by
  constructor
  · rintro ⟨S, sub, e, rfl⟩
    obtain ⟨hl, hr⟩ := determines S sub e
    exact (replays_iff p val left right _).mpr ⟨S, sub, hl, hr, rfl⟩
  · exact replays_accepts

/-- A binary bag word determines its selection among the subsets of the pool. -/
theorem groupWord_inj {p S S' : Pool} (sub : S ⊆ p) (sub' : S' ⊆ p)
    (h : groupWord p S = groupWord p S') : S = S' := by
  unfold groupWord at h
  have masks := (List.append_inj h (by simp)).1
  have pointwise := List.map_inj_left.mp masks
  ext k
  constructor
  · intro hk
    have := pointwise k ((Finset.mem_sort _).mpr (sub hk))
    by_contra out
    simp [hk, out] at this
  · intro hk
    have := pointwise k ((Finset.mem_sort _).mpr (sub' hk))
    by_contra out
    simp [hk, out] at this

/-- **Acceptance is replay exactly when the conclusion determines the binding**: conversely, if
the accepted words are the replaying words, the conclusion determines the binding. -/
theorem accepts_eq_replays_iff {α β : Type} {p : Pool} {val : ℕ → α}
    {see : Multiset α → Multiset α → β} {left right : Multiset α} :
    (∀ ds, Accepts p val see (see left right) ds ↔ Replays p val left right ds) ↔
      ∀ S ⊆ p, see (S.val.map val) ((p \ S).val.map val) = see left right →
        S.val.map val = left ∧ (p \ S).val.map val = right := by
  constructor
  · intro same S sub e
    obtain ⟨S', sub', hl, hr, w⟩ :=
      (replays_iff p val left right _).mp ((same _).mp ⟨S, sub, e, rfl⟩)
    obtain rfl := groupWord_inj sub sub' w
    exact ⟨hl, hr⟩
  · exact fun determines ds => accepts_iff_replays determines ds

/-- A conclusion that does not depend on the binding accepts every split. -/
theorem constant_accepts {α : Type} (p : Pool) (val : ℕ → α) {S : Pool} (sub : S ⊆ p) :
    Accepts p val (fun _ _ => ()) () (groupWord p S) :=
  ⟨S, sub, rfl, rfl⟩

/-- The pool `A, B` of `Bag(A,B)`. -/
def rootPool (k : ℕ) : Pattern := [Cases.c "A", Cases.c "B"].getD k absent

/-- **`Root` against `See` on `Bag(A,B)`.** The carried binding is `x = B`, `y = A`: word
`[0,1,1]`. `Root` concludes `Done` whatever the binding, so all four splits are accepted, among
them `[1,0,1]`, which binds `A` to `x` and does not replay the carried binding. `See` concludes
`Out(x,y)`: only the carried word is accepted. -/
theorem root_and_see :
    (∀ S ⊆ Finset.range 2, Accepts (Finset.range 2) rootPool (fun _ _ => ()) ()
      (groupWord (Finset.range 2) S)) ∧
      ¬ Replays (Finset.range 2) rootPool {Cases.c "B"} {Cases.c "A"} [1, 0, 1] ∧
      Replays (Finset.range 2) rootPool {Cases.c "B"} {Cases.c "A"} [0, 1, 1] ∧
      (∀ ds, Accepts (Finset.range 2) rootPool Prod.mk ({Cases.c "B"}, {Cases.c "A"}) ds ↔
        Replays (Finset.range 2) rootPool {Cases.c "B"} {Cases.c "A"} ds) := by
  have carried : Replays (Finset.range 2) rootPool {Cases.c "B"} {Cases.c "A"} [0, 1, 1] := by
    refine (replays_iff _ _ _ _ _).mpr ⟨{1}, by decide, by decide +kernel, by decide +kernel, ?_⟩
    simp only [groupWord, positions, Finset.sort_range]
    decide +kernel
  have distinct : Set.InjOn rootPool ↑(Finset.range 2) := by
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  refine ⟨fun S sub => constant_accepts _ _ sub, fun h => ?_, carried, fun ds => ?_⟩
  · exact absurd (replays_unique distinct h carried) (by decide)
  · exact accepts_iff_replays (see := Prod.mk) (fun S _ e => Prod.mk.inj e) ds

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins
