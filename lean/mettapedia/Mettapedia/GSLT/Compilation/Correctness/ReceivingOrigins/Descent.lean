module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins
public import Mettapedia.GSLT.Compilation.Correctness.ReceivingSplits
public import Mettapedia.GSLT.Compilation.Correctness.CollectionPacking
public import Mettapedia.GSLT.Compilation.Correctness.TemplateMatches

/-!
# Descent of proofs along maps that change occurrences

An interpretation followed by the laws of a receiving collection can identify two members, expand
one member into several, or erase one. The proofs of the target that come from a proof of the
source are fixed by one relation: each receiving contribution has the source occurrence it comes
from, and the receiving collection gives it a position (`OccurrenceMap`). Equality of endpoints
does not fix them.

* **Origins.** The receiving leaves of a template action have the source leaves that
  `TemplateOrigins` traces them to (`leafOrigin`, by `Occurrences.pull`), and the instantiated
  receiving term holds at each receiving leaf the image of the source member it comes from
  (`leafValues_spec`, by `Occurrences.selected`). The receiving collection splices a nested
  collection of its own constructor and drops its unit (`contribute`, read from the declarations
  as a `Reception`), and places the contributions by their keys (`placement`): a bag sorts them
  stably, a set ranks their distinct keys, a vector keeps them in order (`ofAction`). Origins of
  a composite action compose (`leafOrigin_comp`), and so do the occurrence maps
  (`ofAction_comp`). The same construction applies to every arrow of the stage category, which
  renames symbols (`ofArrow`), and to every arrow of the category of authored interpretations,
  which also interprets operations by templates (`ofInterpretation`). Where a member comes from
  several leaves, origins form a relation and a part descends through it (`imageThrough`).
* **Descent of a selection.** Each part of a selection goes to the positions of its contributions
  (`descend`): the expansion along origins followed by the placement (`descend_eq_move`). Where
  the receiving collection keeps contributions apart, the descendant is the only selection of the
  image that keeps the disposition of every contribution (`keeps_iff`), and distinct selections
  have distinct descendants when nothing is erased (`descend_injective`). A set identifies: after
  `B ↦ A` both selections of `Expose(Items(A, B))` descend to one, read by `[2, 1]`
  (`identification_count`).
* **Endpoint replay does not determine provenance.** After `B ↦ Items(A, Done)` the bag words
  `[1,0,0,1,1]` and `[0,1,0,1,1]` read selections whose fields hold the same members, so both
  replay to `View(A, Items(A, Done))`; only the first keeps the origins of the source selection
  (`endpoint_not_provenance`). In general a conclusion accepts exactly the replaying selections
  of a pool when it determines the binding among the splits of the pool (`accepts_iff_replays`,
  `accepts_eq_replays_iff`); a conclusion that does not depend on the binding accepts every
  selection, replaying or not (`constant_accepts`, `constant_not_replay`); and replay determines
  provenance exactly when equal members share an origin (`replay_determines_iff`).
* **Derivations.** A step has a subject pool, sites and premises. A site has its own collection
  kind and reads a pool or the union of named groups of the step's selections: the written
  grouping of a nested pattern is a later site, and a nested collection of another kind is a site
  of its own (`Site`). A premise's subject is the union of the groups it cites, any number of them
  (`Valid`). A derivation is carried by carrying every pool and every selection
  (`Derivation.along`); this is functorial (`along_along`) and keeps every premise's subject the
  part its parent names (`part_along`). Validity is kept for bags, sets and vectors exactly when
  every member field still receives one position (`Site.Fits`, `along_valid_iff`); fields that
  read groups always fit (`along_valid`), and member fields paired with a folding reception, which
  no declaration does, do not fit an expansion (`members_refused`). The derivations that keep the
  origins at every site are exactly the carried one (`descends_iff`, `descends_iff_carried`), and
  a derivation descends to its carried tree exactly when every split it makes keeps its
  disposition (`carried_descends_iff`). The declared `Observe` (`observe_carried`,
  `observe_descends_iff`) and rules whose premises cite parts of the selection (`applied_carried`,
  `applied_descends_iff`) are carried.
* **The square.** Packing then identifying and identifying then packing have the same origins.
  Their placements differ by a permutation of positions that fixes the members, so every carried
  derivation of one route is the other's renamed (`square_derivations`); the renaming is an
  involution and fixes the members (`square_two_cell`). On the bag of `Pair(B, A)` the permutation
  exchanges the two copies of `A`: `Observe` reads `[0,1,1]` along one route and `[1,0,1]` along
  the other, so the routes do not agree on derivations (`square_obstruction`). In general a bag
  square commutes exactly when no two occurrences that the later stage ties were placed by the
  first against their source order: by positions on `Finset.range n` (`square_iff`,
  `square_fails`, `square_condition`), and for proof words on any pool (`square_words_iff`,
  `square_words_of_injOn`, `square_words_fails`), where the receiving bag placement is the stable
  placement (`placement_eq_plan`, `placement_translate`). On a set and on a vector the routes agree
  (`square_agrees`).
* **Proofs placed together.** The transports of checked proofs take an alignment of
  contributions and a matching of child proofs as input. The origin relation is that alignment
  (`alignment`). Receiving proofs related to the source proofs along it exist exactly when the
  proofs of contributions placed together agree after transport (`sends_iff`, `fits_iff`), so a
  map that keeps contributions apart refuses none (`apart_accepted`) and a set refuses a merge
  whose proofs disagree (`merge_refused`, `set_merge_refused`). A stage arrow renames symbols and
  keeps the shape of every term, so checked records cannot follow an expansion or a packing
  (`stage_keeps_shape`, `stage_cannot_expand`). Authored interpretations interpret operations by
  templates, but none is checked out of a stage whose language has a rule that is not a head rule,
  as the entries of `argument_partitions` have `Observe` (`Arrows.checked_refused`,
  `Arrows.checked_refused_entries`). That the checkers' receiving rows read the carried selection is
  `ReceivingOrigins.Acceptance`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Descent

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

/-! ## Occurrence maps -/

/-- **The positions a reading gives to source occurrences.** The occurrence `i` takes the part
`sel` reads for it, and a set of occurrences the union of their parts. A reading consults no
occurrence map. -/
def readImage (sel : List Pool) (g : Pool) : Pool := g.biUnion fun i => sel.getD i ∅

/-- **An occurrence map at one collection.** The receiving contribution `c ∈ live` comes from the
source occurrence `origin c`, and the receiving collection puts it at `position c`. -/
structure OccurrenceMap where
  live : Pool
  origin : ℕ → ℕ
  position : ℕ → ℕ

namespace OccurrenceMap

variable (φ : OccurrenceMap)

/-- The positions of the contributions of the occurrences in `g`. -/
def image (g : Pool) : Pool := (Reindex.Contributions.over φ.live φ.origin g).image φ.position

/-- The positions of the receiving collection. -/
def pool : Pool := φ.live.image φ.position

/-- **The descendant of a selection**: each part goes to the positions of its contributions. -/
def descend (a : Split) : Split := ⟨φ.image a.picked, φ.image a.rest⟩

/-- The placement of the packing theory. -/
def placement : Placement := ⟨φ.position, ∅⟩

/-- The descendant expands the selection along the origins and moves it by the placement. -/
theorem descend_eq_move (a : Split) :
    φ.descend a = φ.placement.move (Reindex.Contributions.expand φ.live φ.origin a) := by
  simp [descend, image, placement, Placement.move, Placement.pool, Reindex.Contributions.expand]

theorem image_eq_pool (g : Pool) :
    φ.image g = φ.placement.pool (Reindex.Contributions.over φ.live φ.origin g) := by
  simp [image, placement, Placement.pool]

variable {φ}

theorem mem_image {g : Pool} {q : ℕ} :
    q ∈ φ.image g ↔ ∃ c ∈ φ.live, φ.origin c ∈ g ∧ φ.position c = q := by
  simp only [image, Reindex.Contributions.over, Finset.mem_image, Finset.mem_filter, and_assoc]

variable (φ)

theorem image_union (g h : Pool) : φ.image (g ∪ h) = φ.image g ∪ φ.image h := by
  ext q
  simp only [mem_image, Finset.mem_union]
  constructor
  · rintro ⟨c, hc, hg | hh, rfl⟩
    · exact .inl ⟨c, hc, hg, rfl⟩
    · exact .inr ⟨c, hc, hh, rfl⟩
  · rintro (⟨c, hc, hg, rfl⟩ | ⟨c, hc, hh, rfl⟩)
    · exact ⟨c, hc, .inl hg, rfl⟩
    · exact ⟨c, hc, .inr hh, rfl⟩

theorem image_empty : φ.image ∅ = ∅ := by
  ext q
  simp [mem_image]

/-- Every contribution comes from an occurrence of `p`. -/
def Maps (p : Pool) : Prop := ∀ c ∈ φ.live, φ.origin c ∈ p

variable {φ}

theorem image_of_maps {p : Pool} (maps : φ.Maps p) : φ.image p = φ.pool := by
  ext q
  simp only [mem_image, pool, Finset.mem_image]
  exact ⟨fun ⟨c, hc, _, e⟩ => ⟨c, hc, e⟩, fun ⟨c, hc, e⟩ => ⟨c, hc, maps c hc, e⟩⟩

/-- Only the occurrences of the source pool contribute. -/
theorem image_inter {p : Pool} (maps : φ.Maps p) (g : Pool) : φ.image g = φ.image (g ∩ p) := by
  ext q
  simp only [mem_image, Finset.mem_inter]
  exact ⟨fun ⟨c, hc, hg, e⟩ => ⟨c, hc, ⟨hg, maps c hc⟩, e⟩, fun ⟨c, hc, ⟨hg, _⟩, e⟩ => ⟨c, hc, hg, e⟩⟩

/-- **An image is read occurrence by occurrence.** When every contribution comes from one of the
first `n` occurrences, the image of a set of occurrences is the union of the images of its
members: the images of the single occurrences, read as a selection, give the map's image. -/
theorem image_eq_readImage {n : ℕ} (maps : φ.Maps (Finset.range n)) :
    φ.image = readImage ((List.range n).map fun i => φ.image {i}) := by
  funext g
  ext q
  rw [readImage, Finset.mem_biUnion, mem_image]
  constructor
  · rintro ⟨c, hc, hg, rfl⟩
    refine ⟨φ.origin c, hg, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Finset.mem_range.mp (maps c hc))]
    exact mem_image.mpr ⟨c, hc, Finset.mem_singleton_self _, rfl⟩
  · rintro ⟨i, hi, hq⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hq
    by_cases lt : i < n
    · rw [List.getElem?_range lt] at hq
      change q ∈ φ.image {i} at hq
      obtain ⟨c, hc, hci, rfl⟩ := mem_image.mp hq
      exact ⟨c, hc, Finset.mem_singleton.mp hci ▸ hi, rfl⟩
    · rw [List.getElem?_eq_none (by simpa using lt)] at hq
      simp at hq

/-- The descendant of a selection of `g` is a selection of the image of `g`. Its parts overlap
only where the receiving collection puts two contributions at one position. -/
theorem descend_covers {s : Bool} {g : Pool} {a : Split} (ok : a.covers s g)
    (apart : s = false → Set.InjOn φ.position φ.live) : (φ.descend a).covers s (φ.image g) := by
  refine ⟨?_, ?_⟩
  · change φ.image a.picked ∪ φ.image a.rest = φ.image g
    rw [← image_union, ok.1]
  · cases s with
    | true => exact .inl rfl
    | false =>
      have disjoint := ok.2.resolve_left Bool.false_ne_true
      refine .inr (Finset.disjoint_left.mpr fun {q} hp hr => ?_)
      obtain ⟨c, hc, pc, rfl⟩ := mem_image.mp hp
      obtain ⟨c', hc', rc', e⟩ := mem_image.mp hr
      obtain rfl := apart rfl hc' hc e
      exact Finset.disjoint_left.mp disjoint pc rc'

/-! ## Provenance -/

variable (φ) in
/-- A receiving selection **keeps the origins**: at every contribution it has the disposition of
the occurrence the contribution comes from. -/
def Keeps (a b : Split) : Prop := ∀ c ∈ φ.live, b.action (φ.position c) = a.action (φ.origin c)

instance (a b : Split) : Decidable (φ.Keeps a b) := by
  unfold Keeps
  infer_instance

theorem descend_keeps (apart : Set.InjOn φ.position φ.live) (a : Split) :
    φ.Keeps a (φ.descend a) := by
  intro c hc
  have here (g : Pool) : φ.position c ∈ φ.image g ↔ φ.origin c ∈ g := by
    rw [mem_image]
    exact ⟨fun ⟨c', hc', hg, e⟩ => apart hc' hc e ▸ hg, fun h => ⟨c, hc, h, rfl⟩⟩
  simp only [Split.action, descend, here]

/-- **The origin relation determines the descendant.** Where the receiving collection keeps the
contributions apart (a bag or a vector), the descendant is the only selection of the image that
keeps the origins. -/
theorem keeps_iff (apart : Set.InjOn φ.position φ.live) {s s' : Bool} {g : Pool} {a b : Split}
    (ok : a.covers s g) (hb : b.covers s' (φ.image g)) : φ.Keeps a b ↔ b = φ.descend a := by
  refine ⟨fun keeps => ?_, fun e => by rw [e]; exact descend_keeps apart a⟩
  have mine := descend_covers ok (fun _ => apart)
  refine ReceivingSplits.eq_of_action (s := true) ⟨hb.1, .inl rfl⟩ ⟨mine.1, .inl rfl⟩ fun q hq => ?_
  obtain ⟨c, hc, -, rfl⟩ := mem_image.mp hq
  rw [keeps c hc, descend_keeps apart a c hc]

/-- A selection descends exactly when it keeps the origins and covers the image of its part. -/
theorem descends_split_iff (apart : Set.InjOn φ.position φ.live) {a b : Split} :
    (φ.Keeps a b ∧ b.picked ∪ b.rest = φ.image (a.picked ∪ a.rest)) ↔ b = φ.descend a := by
  constructor
  · rintro ⟨keeps, e⟩
    exact (keeps_iff apart (s := true) (s' := true) ⟨rfl, .inl rfl⟩ ⟨e, .inl rfl⟩).mp keeps
  · rintro rfl
    exact ⟨descend_keeps apart a, (image_union φ _ _).symm⟩

/-- **A bag or a vector keeps multiplicity.** When every source occurrence contributes, distinct
selections have distinct descendants. -/
theorem descend_injective (apart : Set.InjOn φ.position φ.live) {s : Bool} {p : Pool}
    {a b : Split} (onto : ∀ x ∈ p, ∃ c ∈ φ.live, φ.origin c = x) (ha : a.covers s p)
    (hb : b.covers s p) (same : φ.descend a = φ.descend b) : a = b :=
  ReceivingSplits.eq_of_action ha hb fun x hx => by
    obtain ⟨c, hc, rfl⟩ := onto x hx
    rw [← descend_keeps apart a c hc, ← descend_keeps apart b c hc, same]

/-! ## Origins that form a relation -/

/-- **Descent when origins form a relation.** Let each source occurrence `o` of the map's
template stand for the set `J o` of leaves of a finer template: a leaf that holds a nested site
stands for that site's leaves. A receiving contribution then comes from all the leaves of its
origin, and a part of the finer leaves picks it exactly when it holds all of them. -/
def imageThrough (φ : OccurrenceMap) (J : ℕ → Pool) (g : Pool) : Pool :=
  (φ.live.filter fun c => J (φ.origin c) ⊆ g).image φ.position

/-- With one leaf for each occurrence, origins form a function and this is the descent. -/
theorem imageThrough_single (g : Pool) : φ.imageThrough (fun o => {o}) g = φ.image g := by
  simp [imageThrough, image, Reindex.Contributions.over]

/-- **Descent through a relation is descent of the pulled-back part**: a part of the finer leaves
picks the occurrences all of whose leaves it holds, and those descend along the map. -/
theorem imageThrough_eq (J : ℕ → Pool) {p : Pool} (maps : φ.Maps p) (g : Pool) :
    φ.imageThrough J g = φ.image (p.filter fun o => J o ⊆ g) := by
  unfold imageThrough image Reindex.Contributions.over
  congr 1
  apply Finset.filter_congr
  intro c hc
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨maps c hc, h⟩, fun h => h.2⟩

/-! ## Replay and provenance -/

section Replay

variable {α β : Type}

/-- The members that a part holds, `val` giving the member at each receiving position. -/
def held (val : ℕ → α) (g : Pool) : Multiset α := g.val.map val

/-- **A selection replays another** when each of its parts holds the same members: a checker
that reads only the members cannot tell the two apart. -/
def Replays (val : ℕ → α) (b a : Split) : Prop :=
  held val b.picked = held val a.picked ∧ held val b.rest = held val a.rest

/-- **A checker accepts a selection** when the rule instance it reads, which the members of the
two parts fix, has the stated conclusion. -/
def Accepts (val : ℕ → α) (see : Multiset α → Multiset α → β) (conclusion : β) (b : Split) :
    Prop :=
  see (held val b.picked) (held val b.rest) = conclusion

/-- A renaming of positions that keeps every member keeps what each part holds. -/
theorem held_image {val : ℕ → α} {σ : ℕ → ℕ} (inj : Function.Injective σ)
    (fixes : ∀ q, val (σ q) = val q) (g : Pool) : held val (g.image σ) = held val g := by
  rw [held, Finset.image_val_of_injOn inj.injOn, Multiset.map_map, held]
  exact congrArg (fun f => Multiset.map f g.val) (funext fixes)

/-- A selection that replays is accepted. -/
theorem replays_accepts {val : ℕ → α} {see : Multiset α → Multiset α → β} {a b : Split}
    (h : Replays val b a) : Accepts val see (see (held val a.picked) (held val a.rest)) b := by
  unfold Accepts
  rw [h.1, h.2]

/-- A selection of a pool whose parts are disjoint leaves to its rest what it does not pick. -/
theorem rest_eq_sdiff {P : Pool} {b : Split} (hb : b.covers false P) : b.rest = P \ b.picked := by
  rw [← hb.1, Finset.union_sdiff_cancel_left (hb.2.resolve_left Bool.false_ne_true)]

/-- **Acceptance is replay when the conclusion determines the binding** among the splits of the
pool: if every split of `P` that the checker reads to the carried conclusion holds the carried
members in each part, a selection of `P` is accepted exactly when it replays. -/
theorem accepts_iff_replays {val : ℕ → α} {see : Multiset α → Multiset α → β} {P : Pool}
    {a : Split}
    (determines : ∀ S ⊆ P, see (held val S) (held val (P \ S)) =
        see (held val a.picked) (held val a.rest) →
      held val S = held val a.picked ∧ held val (P \ S) = held val a.rest)
    {b : Split} (hb : b.covers false P) :
    Accepts val see (see (held val a.picked) (held val a.rest)) b ↔ Replays val b a := by
  refine ⟨fun e => ?_, replays_accepts⟩
  have sub : b.picked ⊆ P := hb.1 ▸ Finset.subset_union_left
  unfold Accepts at e
  unfold Replays
  rw [rest_eq_sdiff hb] at e ⊢
  exact determines _ sub e

/-- Two selections of one pool whose parts are disjoint are equal when they pick the same. -/
theorem covers_eq {P : Pool} {x y : Split} (hx : x.covers false P) (hy : y.covers false P)
    (same : x.picked = y.picked) : x = y := by
  obtain ⟨xp, xr⟩ := x
  obtain ⟨yp, yr⟩ := y
  have rx := rest_eq_sdiff hx
  have ry := rest_eq_sdiff hy
  simp only at same rx ry
  subst same
  rw [rx, ry]

/-- **Acceptance is replay exactly when the conclusion determines the binding** among the
selections of a bag: conversely, if the accepted selections are the replaying ones, the conclusion
determines every binding that a selection realizes. -/
theorem accepts_eq_replays_iff {val : ℕ → α} {see : Multiset α → Multiset α → β} {P : Pool}
    {a : Split} :
    (∀ b : Split, b.covers false P →
        (Accepts val see (see (held val a.picked) (held val a.rest)) b ↔ Replays val b a)) ↔
      ∀ S ⊆ P, see (held val S) (held val (P \ S)) = see (held val a.picked) (held val a.rest) →
        held val S = held val a.picked ∧ held val (P \ S) = held val a.rest := by
  constructor
  · intro same S sub e
    exact (same ⟨S, P \ S⟩ ⟨Finset.union_sdiff_of_subset sub, .inr Finset.disjoint_sdiff⟩).mp e
  · exact fun determines _ hb => accepts_iff_replays determines hb

/-- **A conclusion that does not depend on the binding accepts every selection.** Its accepted
selections of a pool are the replaying ones exactly when every split of the pool holds the carried
members in each part (`accepts_eq_replays_iff`); otherwise it accepts selections that do not
replay (`constant_not_replay`). -/
theorem constant_accepts (val : ℕ → α) (P : Pool) (a : Split) :
    (∀ b : Split, b.covers false P → Accepts val (fun _ _ => ()) () b) ∧
      ((∀ b : Split, b.covers false P →
          (Accepts val (fun _ _ => ()) () b ↔ Replays val b a)) ↔
        ∀ S ⊆ P, held val S = held val a.picked ∧ held val (P \ S) = held val a.rest) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  have h := accepts_eq_replays_iff (val := val) (see := fun _ _ => ()) (P := P) (a := a)
  simpa using h

/-- **With two different members the constant conclusion accepts a selection that does not
replay**: `{1} | {0}` is accepted, while `{0} | {1}` was carried. -/
theorem constant_not_replay (val : ℕ → α) (ne : val 0 ≠ val 1) :
    (⟨{1}, {0}⟩ : Split).covers false {0, 1} ∧ Accepts val (fun _ _ => ()) () ⟨{1}, {0}⟩ ∧
      ¬ Replays val ⟨{1}, {0}⟩ ⟨{0}, {1}⟩ := by
  refine ⟨⟨by decide, .inr (by decide)⟩, rfl, fun h => ne ?_⟩
  have e := h.1
  simp only [held, Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj] at e
  exact e.symm

theorem count_held [DecidableEq α] (val : ℕ → α) (g : Pool) (m : α) :
    (held val g).count m = (g.filter fun q => m = val q).card := by
  rw [held, Multiset.count_map, Finset.card_def, Finset.filter_val]

/-- **Replay determines provenance exactly when equal members share an origin.** Let the
receiving collection keep contributions apart, as a bag does, and let `val` give the member at
each receiving position. Every selection of the image of `p` that replays the descendant of a
selection of `p` is that descendant if and only if any two contributions of `p` that hold equal
members come from the same occurrence. -/
theorem replay_determines_iff [DecidableEq α] (apart : Set.InjOn φ.position φ.live)
    (p : Pool) (val : ℕ → α) :
    (∀ a b : Split, a.covers false p → b.covers false (φ.image p) →
        Replays val b (φ.descend a) → b = φ.descend a) ↔
      ∀ c ∈ φ.live, ∀ c' ∈ φ.live, φ.origin c ∈ p → φ.origin c' ∈ p →
        val (φ.position c) = val (φ.position c') → φ.origin c = φ.origin c' := by
  constructor
  · intro determined c hc c' hc' pc pc' same
    by_contra ne
    have ha : (Split.mk {φ.origin c} (p.erase (φ.origin c))).covers false p := by
      refine ⟨?_, .inr ?_⟩
      · change {φ.origin c} ∪ p.erase (φ.origin c) = p
        rw [← Finset.insert_eq, Finset.insert_erase pc]
      · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
    have fixes (q : ℕ) : val (Equiv.swap (φ.position c) (φ.position c') q) = val q := by
      rcases eq_or_ne q (φ.position c) with rfl | h
      · rw [Equiv.swap_apply_left, same]
      rcases eq_or_ne q (φ.position c') with rfl | h'
      · rw [Equiv.swap_apply_right, same]
      rw [Equiv.swap_apply_of_ne_of_ne h h']
    have keep (g : Pool) :
        held val (g.image (Equiv.swap (φ.position c) (φ.position c'))) = held val g := by
      rw [held, Finset.image_val_of_injOn (Equiv.injective _).injOn, Multiset.map_map, held]
      exact congrArg (fun f => Multiset.map f g.val) (funext fixes)
    have inP (q : ℕ) (hq : q ∈ φ.image p) :
        Equiv.swap (φ.position c) (φ.position c') q ∈ φ.image p := by
      have hpc : φ.position c ∈ φ.image p := mem_image.mpr ⟨c, hc, pc, rfl⟩
      have hpc' : φ.position c' ∈ φ.image p := mem_image.mpr ⟨c', hc', pc', rfl⟩
      rcases eq_or_ne q (φ.position c) with rfl | h
      · rw [Equiv.swap_apply_left]; exact hpc'
      rcases eq_or_ne q (φ.position c') with rfl | h'
      · rw [Equiv.swap_apply_right]; exact hpc
      rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hq
    have hd := descend_covers ha (fun _ => apart)
    have hb : (Split.mk
        ((φ.descend ⟨{φ.origin c}, p.erase (φ.origin c)⟩).picked.image
          (Equiv.swap (φ.position c) (φ.position c')))
        ((φ.descend ⟨{φ.origin c}, p.erase (φ.origin c)⟩).rest.image
          (Equiv.swap (φ.position c) (φ.position c')))).covers false (φ.image p) := by
      refine ⟨?_, .inr ?_⟩
      · change Finset.image _ _ ∪ Finset.image _ _ = _
        rw [← Finset.image_union, hd.1]
        apply Finset.Subset.antisymm
        · intro q hq
          obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
          exact inP q' hq'
        · intro q hq
          exact Finset.mem_image.mpr ⟨_, inP q hq, Equiv.swap_apply_self _ _ _⟩
      · exact (Finset.disjoint_image (Equiv.injective _)).mpr
          (hd.2.resolve_left Bool.false_ne_true)
    have eq := determined _ _ ha hb ⟨keep _, keep _⟩
    have inB : φ.position c' ∈
        (φ.descend ⟨{φ.origin c}, p.erase (φ.origin c)⟩).picked.image
          (Equiv.swap (φ.position c) (φ.position c')) :=
      Finset.mem_image.mpr ⟨φ.position c, mem_image.mpr ⟨c, hc, Finset.mem_singleton_self _, rfl⟩,
        Equiv.swap_apply_left _ _⟩
    have inD : φ.position c' ∈ (φ.descend ⟨{φ.origin c}, p.erase (φ.origin c)⟩).picked := by
      rw [← eq]
      exact inB
    obtain ⟨d, hd', hdo, hdp⟩ := mem_image.mp inD
    obtain rfl := apart hd' hc' hdp
    exact ne (Finset.mem_singleton.mp hdo).symm
  · intro shares a b ha hb replays
    have hd := descend_covers ha (fun _ => apart)
    have bsub : b.picked ⊆ φ.image p := hb.1 ▸ Finset.subset_union_left
    have dsub : φ.image a.picked ⊆ φ.image p := hd.1 ▸ Finset.subset_union_left
    have psub : a.picked ⊆ p := ha.1 ▸ Finset.subset_union_left
    have countEq (m : α) : (b.picked.filter fun q => m = val q).card =
        ((φ.image a.picked).filter fun q => m = val q).card := by
      have := congrArg (Multiset.count m) replays.1
      rwa [count_held, count_held] at this
    refine covers_eq hb hd (Finset.Subset.antisymm (fun q hq => ?_) (fun q hq => ?_))
    · obtain ⟨c, hc, pc, rfl⟩ := mem_image.mp (bsub hq)
      have pos : 0 < ((φ.image a.picked).filter fun q => val (φ.position c) = val q).card := by
        rw [← countEq]
        exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
      obtain ⟨q', hq'⟩ := Finset.card_pos.mp pos
      obtain ⟨hq'', e⟩ := Finset.mem_filter.mp hq'
      obtain ⟨c', hc', pc', rfl⟩ := mem_image.mp hq''
      have := shares c hc c' hc' pc (psub pc') e
      exact mem_image.mpr ⟨c, hc, this ▸ pc', rfl⟩
    · change q ∈ φ.image a.picked at hq
      obtain ⟨c, hc, pc, rfl⟩ := mem_image.mp hq
      have all : ((φ.image a.picked).filter fun q => val (φ.position c) = val q) =
          (φ.image p).filter fun q => val (φ.position c) = val q := by
        apply Finset.Subset.antisymm (Finset.filter_subset_filter _ dsub)
        intro q' hq'
        obtain ⟨hq'', e⟩ := Finset.mem_filter.mp hq'
        obtain ⟨c', hc', pc', rfl⟩ := mem_image.mp hq''
        have := shares c' hc' c hc pc' (psub pc) e.symm
        exact Finset.mem_filter.mpr ⟨mem_image.mpr ⟨c', hc', this ▸ pc, rfl⟩, e⟩
      have filtered : (b.picked.filter fun q => val (φ.position c) = val q) =
          (φ.image p).filter fun q => val (φ.position c) = val q :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ bsub)
          (by rw [countEq, all])
      have : φ.position c ∈ (φ.image p).filter fun q => val (φ.position c) = val q :=
        Finset.mem_filter.mpr ⟨dsub hq, rfl⟩
      rw [← filtered] at this
      exact (Finset.mem_filter.mp this).1

end Replay

/-! ## Placement by the receiving collection -/

variable (φ) in
/-- The receiving collection of `kind` places the contributions of the occurrences in `g` as a
collection of `kind` may: apart unless it is a set, in order if it is a vector. -/
structure PlacesOn (kind : CollType) (g : Pool) : Prop where
  apart : kind ≠ .hashSet →
    Set.InjOn φ.position (Reindex.Contributions.over φ.live φ.origin g)
  ordered : kind = .vec → MonotoneOn φ.origin φ.live ∧
    StrictMonoOn φ.position (Reindex.Contributions.over φ.live φ.origin g)

variable (φ) in
/-- The receiving collection of `kind` places all contributions as a collection of `kind` may. -/
structure Places (kind : CollType) : Prop where
  apart : kind ≠ .hashSet → Set.InjOn φ.position φ.live
  ordered : kind = .vec → MonotoneOn φ.origin φ.live ∧ StrictMonoOn φ.position φ.live

theorem Places.on {kind : CollType} (h : φ.Places kind) (g : Pool) : φ.PlacesOn kind g where
  apart k := (h.apart k).mono (Finset.filter_subset _ _)
  ordered k := ⟨(h.ordered k).1, (h.ordered k).2.mono (Finset.filter_subset _ _)⟩

/-- A set places contributions as it may: it identifies what it must. -/
theorem places_set : φ.Places .hashSet := ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩

theorem fits {kind : CollType} {g : Pool} (places : φ.PlacesOn kind g) :
    φ.placement.Fits kind true (Reindex.Contributions.over φ.live φ.origin g) where
  complete _ := rfl
  distinct h := places.apart h
  separate _ := Finset.disjoint_empty_right _
  ordered h := (places.ordered h).2
  later _ _ _ _ h := absurd h (Finset.notMem_empty _)

/-- **A selection descends to a valid selection** of the image, every field read as a group. -/
theorem descend_aligns {kind : CollType} {fs : List Field} {g : Pool} {as : List Split}
    (places : φ.PlacesOn kind g) (ok : Aligns kind true fs g as) :
    Aligns kind true (fs.map fun _ => .group) (φ.image g) (as.map φ.descend) := by
  have ord : Reindex.Contributions.Ordered φ.live φ.origin kind := fun h => (places.ordered h).1
  have moved := (fits places).aligns (Reindex.Contributions.expanded ord ok)
  rw [← image_eq_pool, List.map_map] at moved
  convert moved using 2
  funext a
  exact descend_eq_move φ a

/-- **Validity is admissibility as groups, and one position for every member field.** The kinds of
the fields enter an alignment only through its member fields. -/
theorem aligns_iff_groups {k : CollType} {closed : Bool} :
    ∀ {fs : List Field} {g : Pool} {as : List Split},
      Aligns k closed fs g as ↔ Aligns k closed (fs.map fun _ => .group) g as ∧
        List.Forall₂ (fun f (a : Split) => f = .member → a.picked.card = 1) fs as
  | [], _, _ => by
    simp only [Aligns, List.map_nil, List.forall₂_nil_left_iff]
    exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩
  | _ :: _, _, [] => by simp [Aligns]
  | f :: fs, g, a :: as => by
    simp only [Aligns, List.map_cons, List.forall₂_cons, reduceCtorEq, false_implies, and_true]
    rw [aligns_iff_groups]
    tauto

/-- **The member-field condition.** A selection valid for the fields `fs` descends to a valid
selection for receiving fields `fs'` of the same number exactly when every receiving member field
keeps one position. -/
theorem descend_aligns_iff {kind : CollType} {fs fs' : List Field} {g : Pool} {as : List Split}
    (places : φ.PlacesOn kind g) (ok : Aligns kind true fs g as) (same : fs'.length = fs.length) :
    Aligns kind true fs' (φ.image g) (as.map φ.descend) ↔
      List.Forall₂ (fun f (a : Split) => f = .member → (φ.image a.picked).card = 1) fs' as := by
  have groups : (fs'.map fun _ => Field.group) = fs.map fun _ => Field.group := by
    apply List.ext_getElem (by simp [same])
    intro i _ _
    simp
  rw [aligns_iff_groups, List.forall₂_map_right_iff, groups]
  exact and_iff_right (descend_aligns places ok)

end OccurrenceMap

/-! ## Origins from templates -/

section Templates

open Mettapedia.GSLT.Control (SyntaxAction)
open Mettapedia.GSLT.Control.SyntaxAction.Occurrences (pull pull_comp slot live focus index selected)
open Mettapedia.GSLT.Control.OperatorTemplates (Action term)

/-- **The origin of a receiving leaf** of a template action: the source leaf that
`TemplateOrigins` traces it to (`Occurrences.pull`), both numbered in child order. -/
def leafOrigin {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern) (z : ℕ) : ℕ :=
  if hz : z < (live (f t)).length then (pull h t ⟨z, hz⟩).val else 0

/-- Origins of a composite action compose. -/
theorem leafOrigin_comp {f g : Pattern → Pattern} (h : SyntaxAction f) (k : SyntaxAction g)
    (t : Pattern) {z : ℕ} (hz : z < (live (g (f t))).length) :
    leafOrigin (h.comp k) t z = leafOrigin h t (leafOrigin k (f t) z) := by
  have inner := (pull k (f t) ⟨z, hz⟩).isLt
  simp only [leafOrigin, Function.comp_apply, hz, inner, ↓reduceDIte]
  exact congrArg Fin.val (pull_comp h k t ⟨z, hz⟩)

theorem leafOrigin_lt {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern) {z : ℕ}
    (hz : z < (live (f t)).length) : leafOrigin h t z < (live t).length := by
  simp only [leafOrigin, hz, ↓reduceDIte]
  exact (pull h t ⟨z, hz⟩).isLt

/-- The source member at a leaf of the source template. -/
def leafSlot (t : Pattern) (j : ℕ) : ℕ := (slot ((live t).getD j []) t).getD 0

/-- The values at the receiving leaves of a template action, applied to a source term with
template `t` and members `σ`. -/
def leafValues {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern) (σ : List Pattern) :
    List Pattern :=
  (List.range (live (f t)).length).map fun z =>
    f (σ.getD (leafSlot t (leafOrigin h t z)) absent)

/-- **The receiving leaves hold the images of the source members they come from**: at the
receiving leaf `z` of `f t`, the instantiated receiving term holds the `z`-th leaf value, shifted
by its binder depth. -/
theorem leafValues_spec {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern)
    (σ : List Pattern) (z : Fin (live (f t)).length) :
    ∃ m, focus (index (f t) z).val
        (f (Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute (fun i => σ.getD i absent) t)) =
      some (m, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 m
        ((leafValues h t σ).getD z absent)) := by
  obtain ⟨i, -, m, hslot, -, hfocus⟩ := selected h t (fun i => σ.getD i absent) z
  refine ⟨m, ?_⟩
  have origin : leafOrigin h t z = (pull h t z).val := by
    simp only [leafOrigin, z.isLt, ↓reduceDIte]
  have slotted : leafSlot t (leafOrigin h t z) = i := by
    rw [origin, leafSlot, List.getD_eq_getElem _ _ (pull h t z).isLt]
    change (slot ((index t) (pull h t z)).val t).getD 0 = i
    rw [hslot]
    rfl
  have value : (leafValues h t σ).getD z absent = f (σ.getD i absent) := by
    rw [List.getD_eq_getElem _ _ (by simp [leafValues])]
    simp only [leafValues, List.getElem_map, List.getElem_range, slotted]
  rw [value]
  exact hfocus

/-- An occurrence map whose receiving leaf `z` contributes `sizes[z]` members, in order, keyed
below `depth` binders around the receiving collection. -/
def templated {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern) (sizes : List ℕ)
    (kind : CollType) (members : List Pattern) (depth : ℕ) : OccurrenceMap where
  live := ReceivingSplits.live sizes
  origin := leafOrigin h t ∘ ReceivingSplits.origin sizes
  position :=
    (placement kind (fun c => ckey depth 0 (members.getD c absent)) members.length).position

/-- **The occurrence map of a template action** at a site with template `t` and members `σ`,
received by a collection of `r` below `depth` binders: the receiving members are the
contributions of the values at the receiving leaves (`contribute`), in order; each comes from the
source leaf of its receiving leaf; the receiving collection places them by their keys. The
template is the site's: its leaves are the members of the receiving collection, through nested
collections of `r` (`receiving_members`); a template that wraps a leaf in another constructor
receives a member that is not a leaf value (`wrapped_member`). -/
def ofAction {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern) (σ : List Pattern)
    (r : Reception) (depth : ℕ := 0) : OccurrenceMap :=
  templated h t ((leafValues h t σ).map fun v => (contribute r v).length) r.kind
    ((leafValues h t σ).flatMap (contribute r)) depth

/-- **The occurrence map of a template action whose members are normal forms** under the declared
receptions `rs`: each leaf value is put in normal form (`normalize`) before the collection of `r`
contributes it. A leaf whose value is a collection of another declared reception contributes that
collection's normal form: its single member if it has one, its unit if it has none. -/
def ofActionUnder (rs : List Reception) {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern)
    (σ : List Pattern) (r : Reception) (depth : ℕ := 0) : OccurrenceMap :=
  templated h t ((leafValues h t σ).map fun v => (contribute r (normalize rs v)).length) r.kind
    ((leafValues h t σ).flatMap fun v => contribute r (normalize rs v)) depth

/-- Without declared receptions the members are the leaf values' own contributions. -/
theorem ofActionUnder_nil {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern)
    (σ : List Pattern) (r : Reception) (depth : ℕ) :
    ofActionUnder [] h t σ r depth = ofAction h t σ r depth := by
  simp only [ofActionUnder, ofAction, normalize_nil]

/-- Two proofs that a map is a template action give one occurrence map. -/
theorem ofAction_congr {f g : Pattern → Pattern} (h : SyntaxAction f) (k : SyntaxAction g)
    (e : f = g) (t : Pattern) (σ : List Pattern) (r : Reception) {depth : ℕ} :
    ofAction h t σ r depth = ofAction k t σ r depth := by
  subst e
  rfl

theorem originList_length (sizes : List ℕ) :
    (ReceivingSplits.originList sizes).length = sizes.sum := by
  have same : (List.range sizes.length).map (fun i => sizes.getD i 0) = sizes := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  rw [ReceivingSplits.originList, List.length_flatMap]
  simp only [List.length_replicate]
  exact congrArg List.sum same

theorem origin_lt (sizes : List ℕ) {c : ℕ} (hc : c < (ReceivingSplits.originList sizes).length) :
    ReceivingSplits.origin sizes c < sizes.length := by
  have mem : (ReceivingSplits.originList sizes)[c] ∈ ReceivingSplits.originList sizes :=
    List.getElem_mem hc
  rw [ReceivingSplits.origin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
    Option.getD_some]
  generalize (ReceivingSplits.originList sizes)[c] = x at mem ⊢
  simp only [ReceivingSplits.originList, List.mem_flatMap, List.mem_range, List.mem_replicate] at mem
  obtain ⟨i, hi, -, rfl⟩ := mem
  exact hi

theorem originList_cons (n : ℕ) (sizes : List ℕ) :
    ReceivingSplits.originList (n :: sizes) =
      List.replicate n 0 ++ (ReceivingSplits.originList sizes).map (· + 1) := by
  rw [ReceivingSplits.originList, ReceivingSplits.originList, List.length_cons,
    List.range_succ_eq_map, List.flatMap_cons, List.map_flatMap, List.flatMap_map]
  congr 1
  congr 1
  funext i
  rw [List.map_replicate]
  rfl

/-- **Each contribution holds a member of the value it comes from**: the `c`-th of the members
that the values `vs` contribute is a member of the value at its origin. -/
theorem mem_contribution {β : Type} (vs : List Pattern) (g : Pattern → List β) {c : ℕ}
    (hc : c < (vs.flatMap g).length) :
    (vs.flatMap g)[c] ∈
      g (vs.getD (ReceivingSplits.origin (vs.map fun v => (g v).length) c) absent) := by
  induction vs generalizing c with
  | nil => simp at hc
  | cons v vs ih =>
    have total : (ReceivingSplits.originList (vs.map fun v => (g v).length)).length =
        (vs.flatMap g).length := by
      rw [originList_length, List.length_flatMap]
    simp only [List.flatMap_cons, List.length_append] at hc ⊢
    rw [ReceivingSplits.origin, List.map_cons, originList_cons]
    by_cases first : c < (g v).length
    · have o : (List.replicate (g v).length 0 ++ (ReceivingSplits.originList
          (vs.map fun v => (g v).length)).map (· + 1)).getD c 0 = 0 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show c < (List.replicate (g v).length 0).length by
            simpa using first)]
        simp [first]
      rw [List.getElem_append_left first, o, List.getD_cons_zero]
      exact List.getElem_mem first
    · have later : c - (g v).length < (vs.flatMap g).length := by omega
      have o : (List.replicate (g v).length 0 ++ (ReceivingSplits.originList
          (vs.map fun v => (g v).length)).map (· + 1)).getD c 0 =
          ReceivingSplits.origin (vs.map fun v => (g v).length) (c - (g v).length) + 1 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (show (List.replicate (g v).length 0).length ≤ c by
            simpa using Nat.le_of_not_lt first), List.length_replicate, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [total]; exact later), ReceivingSplits.origin,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [total]; exact later)]
        rfl
      rw [List.getElem_append_right (by omega), o, List.getD_cons_succ]
      exact ih later

/-- **The members at the carried positions belong to the receiving values.** Each contribution of
the occurrence map of a template action holds a member of the value at the receiving leaf it comes
from: the value that the step event at that leaf ends at (`list_values`). -/
theorem ofAction_member {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern)
    (σ : List Pattern) (r : Reception) {c : ℕ}
    (hc : c < ((leafValues h t σ).flatMap (contribute r)).length) :
    ((leafValues h t σ).flatMap (contribute r))[c] ∈
      contribute r ((leafValues h t σ).getD
        (ReceivingSplits.origin ((leafValues h t σ).map fun v => (contribute r v).length) c)
        absent) :=
  mem_contribution _ _ hc

/-- Every contribution comes from a leaf of the source template. -/
theorem ofAction_maps {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern)
    (σ : List Pattern) (r : Reception) {depth : ℕ} :
    (ofAction h t σ r depth).Maps (Finset.range (live t).length) := by
  intro c hc
  have lt := origin_lt _ (Finset.mem_range.mp hc)
  simp only [List.length_map, leafValues, List.length_range] at lt
  exact Finset.mem_range.mpr (leafOrigin_lt h t lt)

/-- **A template action keeps the slot of each receiving leaf**: the receiving leaf `z` of `f t`
holds the slot of the source leaf it comes from. -/
theorem leafSlot_image {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern) {z : ℕ}
    (hz : z < (live (f t)).length) : leafSlot (f t) z = leafSlot t (leafOrigin h t z) := by
  open Mettapedia.GSLT.Control.SyntaxAction.Occurrences in
  obtain ⟨i, source, target⟩ :=
    lives h ((read_iff h).mp (at_parent h t (index (f t) ⟨z, hz⟩)))
  have up : index t (pull h t ⟨z, hz⟩) =
      Mettapedia.GSLT.Control.SyntaxAction.Occurrences.parent h t (index (f t) ⟨z, hz⟩) := by
    simp only [pull, Equiv.apply_symm_apply]
  have left : leafSlot (f t) z = i := by
    rw [leafSlot, List.getD_eq_getElem _ _ hz]
    change (slot (index (f t) ⟨z, hz⟩).val (f t)).getD 0 = i
    rw [target]
    rfl
  have right : leafSlot t (leafOrigin h t z) = i := by
    have lt := (pull h t ⟨z, hz⟩).isLt
    simp only [leafOrigin, hz, ↓reduceDIte]
    rw [leafSlot, List.getD_eq_getElem _ _ lt]
    change (slot (index t (pull h t ⟨z, hz⟩)).val t).getD 0 = i
    rw [up, source]
    rfl
  rw [left, right]

/-- **Leaf values compose**: at the receiving leaves of a composite action, the values are those
of the second action at the image template, applied to the images of the members. -/
theorem leafValues_comp {f g : Pattern → Pattern} (h : SyntaxAction f) (k : SyntaxAction g)
    (t : Pattern) (σ : List Pattern) (fixed : f absent = absent) :
    leafValues (h.comp k) t σ = leafValues k (f t) (σ.map f) := by
  have getD (s : ℕ) : (σ.map f).getD s absent = f (σ.getD s absent) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases σ[s]? <;> simp [fixed]
  apply List.ext_getElem (by simp [leafValues])
  intro z h₁ h₂
  have hz : z < (live (g (f t))).length := by simpa [leafValues] using h₂
  simp only [leafValues, List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [leafOrigin_comp h k t hz, leafSlot_image h t (leafOrigin_lt k (f t) hz), getD]

/-- **The occurrence map of a composite action** is the second action's occurrence map at the
image template and the images of the members, with its origins traced back once more through the
first action. -/
theorem ofAction_comp {f g : Pattern → Pattern} (h : SyntaxAction f) (k : SyntaxAction g)
    (t : Pattern) (σ : List Pattern) (r : Reception) (depth : ℕ) (fixed : f absent = absent) :
    (ofAction (h.comp k) t σ r depth).live = (ofAction k (f t) (σ.map f) r depth).live ∧
      (ofAction (h.comp k) t σ r depth).position =
        (ofAction k (f t) (σ.map f) r depth).position ∧
      ∀ c ∈ (ofAction (h.comp k) t σ r depth).live,
        (ofAction (h.comp k) t σ r depth).origin c =
          leafOrigin h t ((ofAction k (f t) (σ.map f) r depth).origin c) := by
  have values := leafValues_comp h k t σ fixed
  refine ⟨by simp only [ofAction, templated, values], by simp only [ofAction, templated, values],
    fun c hc => ?_⟩
  simp only [ofAction, templated, Function.comp_apply, values] at hc ⊢
  have lt := origin_lt _ (Finset.mem_range.mp hc)
  simp only [List.length_map, leafValues, List.length_range] at lt
  exact leafOrigin_comp h k t lt

/-- The receiving bag and vector placements keep the occurrences apart. -/
theorem placement_injOn {kind : CollType} (hk : kind ≠ .hashSet) (key : ℕ → List ℕ) (n : ℕ) :
    Set.InjOn (placement kind key n).position ↑(Finset.range n) := by
  cases kind with
  | hashBag =>
    have nd := (bagOrder_perm key n).nodup_iff.mpr List.nodup_range
    have fit := (Reindex.bag_order (closed := true) (bagOrder key n) nd).2
    rw [bagOrder_finset] at fit
    exact fit.distinct (by decide)
  | hashSet => exact absurd rfl hk
  | vec => exact fun _ _ _ _ e => e

/-- **A bag or a vector keeps every contribution apart.** -/
theorem ofAction_apart {f : Pattern → Pattern} (h : SyntaxAction f) (t : Pattern)
    (σ : List Pattern) {r : Reception} (hk : r.kind ≠ .hashSet) {depth : ℕ} :
    Set.InjOn (ofAction h t σ r depth).position (ofAction h t σ r depth).live := by
  intro c hc c' hc' e
  have size : (ReceivingSplits.originList ((leafValues h t σ).map fun v =>
      (contribute r v).length)).length = ((leafValues h t σ).flatMap (contribute r)).length := by
    rw [originList_length, List.length_flatMap]
  have inside (x : ℕ) (hx : x ∈ (ofAction h t σ r depth).live) :
      x ∈ (↑(Finset.range ((leafValues h t σ).flatMap (contribute r)).length) : Set ℕ) := by
    have := Finset.mem_range.mp hx
    rw [size] at this
    exact Finset.mem_range.mpr this
  exact placement_injOn hk _ _ (inside c hc) (inside c' hc') e

/-- A constant. -/
def constant (name : String) : Pattern := .apply name []

/-- The receiving constructor `Items` of `kind`, as the entries of `argument_partitions` declare it
(`Cases.entry_items`): it splices a nested `Items` of its kind, and its unit is `Unit`. -/
def items (kind : CollType) : Reception := ⟨"Items", kind, some { unit := some "Unit" }⟩

/-- `Items` of `kind` with the given members. -/
def itemsOf (kind : CollType) (xs : List Pattern) : Pattern := .apply "Items" [.collection kind xs none]

/-- The members of `Items` of two, separated into two leaves. -/
def two (kind : CollType) : Pattern := itemsOf kind [.bvar 0, .bvar 1]

/-- An application of `Pair` to two leaves. -/
def pairOf : Pattern := .apply "Pair" [.bvar 0, .bvar 1]

/-- The arguments of an application: in order, never spliced. -/
def arguments : Reception := ⟨"Pair", .vec, none⟩

/-- `B ↦ A`. -/
def identify : Action := [⟨"B", 0, constant "A", by decide +kernel⟩]

/-- `B ↦ Items(A, Done)`, with `Items` of `kind`. -/
def expandAs (kind : CollType) : Action :=
  [⟨"B", 0, itemsOf kind [constant "A", constant "Done"], by cases kind <;> decide +kernel⟩]

/-- **The packing of a replaced operation**: `source(x, y)` becomes the collection of `r` with the
members `x` and `y`. -/
def packing (source : String) (r : Reception) : Action :=
  [⟨source, 2, .apply r.label [.collection r.kind [.bvar 0, .bvar 1] none], rfl⟩]

/-- `Pair(x, y) ↦ Items(x, y)`, with `Items` of `kind`. -/
def packAs (kind : CollType) : Action := packing "Pair" (items kind)

/-- **Identifying `B` with `A`** at `Items(A, B)` of `kind`. -/
def identification (kind : CollType) : OccurrenceMap :=
  ofAction (SyntaxAction.templates identify) (two kind) [constant "A", constant "B"] (items kind)

/-- **`B ↦ Items(A, Done)`** at `Items(A, B)`. -/
def expansion (kind : CollType) : OccurrenceMap :=
  ofAction (SyntaxAction.templates (expandAs kind)) (two kind) [constant "A", constant "B"]
    (items kind)

/-- **Packing `Pair(x, y)`** with arguments `σ` into `Items` of `kind`. -/
def packed (kind : CollType) (σ : List Pattern) : OccurrenceMap :=
  ofAction (SyntaxAction.templates (packAs kind)) pairOf σ (items kind)

/-- The selection the expansion's descendant reads for `Observe`'s fields `x, y` matched with
`A, B`: `x = {0}`, and `y` the two members of the image of `B`, one position in a set. -/
def expandedSelection : CollType → List Pool
  | .hashSet => [{0}, {0, 1}]
  | _ => [{0}, {1, 2}]

/-- The selection the identification's descendant reads: a set merges the two positions. -/
def identifiedSelection : CollType → List Pool
  | .hashSet => [{0}, {0}]
  | _ => [{0}, {1}]

/-- **The decisive maps' origins give the read selections.** The image under the expansion's
origins is the reading of `expandedSelection`, and the image under the identification's origins
the reading of `identifiedSelection`, on every set of occurrences. -/
theorem image_read (kind : CollType) :
    (expansion kind).image = readImage (expandedSelection kind) ∧
      (identification kind).image = readImage (identifiedSelection kind) := by
  have maps : (expansion kind).Maps (Finset.range 2) ∧
      (identification kind).Maps (Finset.range 2) := by
    unfold OccurrenceMap.Maps
    cases kind <;> decide +kernel
  have singles : (List.range 2).map (fun i => (expansion kind).image {i}) =
        expandedSelection kind ∧
      (List.range 2).map (fun i => (identification kind).image {i}) =
        identifiedSelection kind := by
    cases kind <;> decide +kernel
  exact ⟨singles.1 ▸ OccurrenceMap.image_eq_readImage maps.1,
    singles.2 ▸ OccurrenceMap.image_eq_readImage maps.2⟩

/-- The origins traced through the templates. Neither identification nor expansion acts on the
leaves of `Items(x, y)`; packing sends `x` and `y` to the two leaves of `Items`. A template that
copies a leaf gives it two receiving leaves, one that drops a leaf gives it none. -/
theorem origins :
    (List.range 2).map (identification .hashBag).origin = [0, 1] ∧
    (List.range 3).map (expansion .hashBag).origin = [0, 1, 1] ∧
    (List.range 2).map (packed .hashBag [constant "B", constant "A"]).origin = [0, 1] ∧
    (List.range 3).map (leafOrigin (SyntaxAction.templates
      [⟨"Pair", 2, itemsOf .hashBag [.bvar 0, .bvar 0, .bvar 1], by decide +kernel⟩]) pairOf) =
        [0, 0, 1] ∧
    (List.range 1).map (leafOrigin (SyntaxAction.templates
      [⟨"Pair", 2, itemsOf .hashBag [.bvar 1], by decide +kernel⟩]) pairOf) = [1] := by
  decide +kernel

/-- The receiving members are computed from the action: `B` contributes the members of its image
`Items(A, Done)`, spliced into a bag or a set; identified, it contributes `A`; a unit contributes
nothing, also inside a nested collection; the arguments of an application are never spliced. -/
theorem members :
    (leafValues (SyntaxAction.templates (expandAs .hashBag)) (two .hashBag)
        [constant "A", constant "B"]).flatMap (contribute (items .hashBag)) =
      [constant "A", constant "A", constant "Done"] ∧
    (leafValues (SyntaxAction.templates (expandAs .hashSet)) (two .hashSet)
        [constant "A", constant "B"]).flatMap (contribute (items .hashSet)) =
      [constant "A", constant "A", constant "Done"] ∧
    (leafValues (SyntaxAction.templates identify) (two .hashBag)
        [constant "A", constant "B"]).flatMap (contribute (items .hashBag)) =
      [constant "A", constant "A"] ∧
    (leafValues (SyntaxAction.templates identify) (two .hashBag)
        [constant "Z", constant "B"]).flatMap
          (contribute ⟨"Items", .hashBag, some { unit := some "Z" }⟩) = [constant "A"] ∧
    contribute ⟨"Items", .hashBag, some { unit := some "Z" }⟩
        (itemsOf .hashBag [itemsOf .hashBag [constant "B", constant "Z"], constant "A"]) =
      [constant "B", constant "A"] ∧
    (leafValues (SyntaxAction.templates (expandAs .hashBag)) pairOf
        [constant "A", constant "B"]).flatMap (contribute arguments) =
      [constant "A", itemsOf .hashBag [constant "A", constant "Done"]] := by
  decide +kernel

/-- **The members are those of the actual receiving term.** For identification, expansion and
packing, the receiving collection of the source term, computed by the template action itself,
has the members the occurrence map reads from the receiving leaves. -/
theorem receiving_members (kind : CollType) :
    contribute (items kind) (term (expandAs kind)
        (itemsOf kind [constant "A", constant "B"])) =
      (leafValues (SyntaxAction.templates (expandAs kind)) (two kind)
        [constant "A", constant "B"]).flatMap (contribute (items kind)) ∧
    contribute (items kind) (term identify
        (itemsOf kind [constant "A", constant "B"])) =
      (leafValues (SyntaxAction.templates identify) (two kind)
        [constant "A", constant "B"]).flatMap (contribute (items kind)) ∧
    contribute (items kind) (term (packAs kind)
        (.apply "Pair" [constant "B", constant "A"])) =
      (leafValues (SyntaxAction.templates (packAs kind)) pairOf
        [constant "B", constant "A"]).flatMap (contribute (items kind)) := by
  cases kind <;> decide +kernel

/-- **A wrapped leaf is not a member.** Packing `Pair(x, y)` into `Items(Tag(x), y)` receives the
member `Tag(B)`, not the value `B` at its leaf: the site template of such an action is not the
receiving collection of its leaves, and `ofAction` does not describe it. -/
theorem wrapped_member :
    contribute (items .hashBag) (term
        [⟨"Pair", 2, itemsOf .hashBag [.apply "Tag" [.bvar 0], .bvar 1], by decide +kernel⟩]
        (.apply "Pair" [constant "B", constant "A"])) =
      [.apply "Tag" [constant "B"], constant "A"] ∧
    (leafValues (SyntaxAction.templates
        [⟨"Pair", 2, itemsOf .hashBag [.apply "Tag" [.bvar 0], .bvar 1], by decide +kernel⟩])
        pairOf [constant "B", constant "A"]).flatMap (contribute (items .hashBag)) =
      [constant "B", constant "A"] := by
  decide +kernel

end Templates

/-! ## The decisive cases -/

/-- `Observe`'s selection of `Items(A, B)` that gives `x` the member `A` and `y` the member `B`. -/
def forward : List Split := [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]

/-- The selection that gives `x` the member `B` and `y` the member `A`. -/
def reverse : List Split := [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]

theorem sorted_three : positions ({0, 1, 2} : Pool) = [0, 1, 2] := by
  simp [positions, Finset.sort_insert]

/-- **The descendants of the expansion.** In a bag, `x` keeps the `A` that came from `A`, and `y`
receives both members that came from `B`; in a set the two copies of `A` are one position, which
both fields read; a vector keeps order. -/
theorem expansion_descendants :
    (forward.map (expansion .hashBag).descend).map Split.picked = [{0}, {1, 2}] ∧
    (reverse.map (expansion .hashBag).descend).map Split.picked = [{1, 2}, {0}] ∧
    (forward.map (expansion .hashSet).descend).map Split.picked = [{0}, {0, 1}] ∧
    (reverse.map (expansion .hashSet).descend).map Split.picked = [{0, 1}, {0}] ∧
    (forward.map (expansion .vec).descend).map Split.picked = [{0}, {1, 2}] ∧
    (expansion .hashBag).pool = {0, 1, 2} ∧ (expansion .hashSet).pool = {0, 1} ∧
    (expansion .vec).pool = {0, 1, 2} := by
  decide +kernel

/-- The words that read the descendants in the bag, and the words of the two rival selections. -/
theorem expansion_words :
    Packing.receives .hashBag [.group, .group] {0, 1, 2} [1, 0, 0, 1, 1] = some [{0}, {1, 2}] ∧
    Packing.receives .hashBag [.group, .group] {0, 1, 2} [0, 1, 1, 1] = some [{1, 2}, {0}] ∧
    Packing.receives .hashBag [.group, .group] {0, 1, 2} [0, 1, 0, 1, 1] = some [{1}, {0, 2}] ∧
    Packing.receives .hashBag [.group, .group] {0, 1, 2} [1, 0, 1, 1] = some [{0, 2}, {1}] := by
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have p12 : positions ({1, 2} : Pool) = [1, 2] := by simp [positions, Finset.sort_insert]
  have p02 : positions ({0, 2} : Pool) = [0, 2] := by simp [positions, Finset.sort_insert]
  simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
    atField, field, allGroups, groups, assign, sorted_three, single, p12, p02, Split.choices,
    Split.add, guard]

/-- The words that read the descendants in the set. -/
theorem expansion_set_words :
    Packing.receives .hashSet [.group, .group] {0, 1} [2, 0, 1, 1] = some [{0}, {0, 1}] ∧
    Packing.receives .hashSet [.group, .group] {0, 1} [2, 1, 1] = some [{0, 1}, {0}] := by
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
    atField, field, allGroups, groups, assign, Reindex.Contributions.first_two, single,
    Split.choices, Split.add, Split.action, guard]

/-- The word that reads the descendant in the vector. -/
theorem expansion_vector_word :
    Packing.receives .vec [.group, .group] {0, 1, 2} [1, 2] = some [{0}, {1, 2}] := by
  have first : CollectionSelections.segment {0, 1, 2} 1 = ⟨{0}, {1, 2}⟩ := by
    simp [CollectionSelections.segment, sorted_three]
  have second : CollectionSelections.segment {1, 2} 2 = ⟨{1, 2}, ∅⟩ := by
    simp [CollectionSelections.segment, positions, Finset.sort_insert]
  simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
    atField, field, allGroups, segments, Search.index, first, second]

/-- The members that the contributions of the expansion give to the receiving bag, in
contribution order, computed from the action (`members`). -/
def expandedMembers : List Pattern :=
  (leafValues (Mettapedia.GSLT.Control.SyntaxAction.templates (expandAs .hashBag)) (two .hashBag)
    [constant "A", constant "B"]).flatMap (contribute (items .hashBag))

/-- The members that the contributions of the identification give to the receiving bag. -/
def identifiedMembers : List Pattern :=
  (leafValues (Mettapedia.GSLT.Control.SyntaxAction.templates identify) (two .hashBag)
    [constant "A", constant "B"]).flatMap (contribute (items .hashBag))

/-- **The collection that a part holds**, in normal form: the members at its positions,
assembled by the receiving constructor. -/
def holds (r : Reception) (val : ℕ → Pattern) (n : ℕ) (g : Pool) : Pattern :=
  assemble r (((List.range n).filter (· ∈ g)).map val)

/-- **Endpoint replay does not determine provenance.** The receiving bag of the expansion holds
`A, A, Done` at the positions of the contributions. The words `[1,0,0,1,1]` and `[0,1,0,1,1]`
read selections whose fields hold the same members: both replay, and both endpoints are
`View(A, Items(A, Done))`. Only the first keeps the origins of the forward selection; the second
gives `x` the copy of `A` that came from `B`. By `replay_determines_iff`, replay determines
provenance along neither the expansion nor the identification, since in both the two copies of
`A` come from different occurrences. -/
theorem endpoint_not_provenance :
    expandedMembers = [constant "A", constant "A", constant "Done"] ∧
      (∀ c ∈ (expansion .hashBag).live, (expansion .hashBag).position c = c) ∧
      Packing.receives .hashBag [.group, .group] (expansion .hashBag).pool [1, 0, 0, 1, 1] =
        some [{0}, {1, 2}] ∧
      Packing.receives .hashBag [.group, .group] (expansion .hashBag).pool [0, 1, 0, 1, 1] =
        some [{1}, {0, 2}] ∧
      OccurrenceMap.Replays (expandedMembers.getD · absent) ⟨{1}, {0, 2}⟩ ⟨{0}, {1, 2}⟩ ∧
      Pattern.apply "View" [holds (items .hashBag) (expandedMembers.getD · absent) 3 {0},
          holds (items .hashBag) (expandedMembers.getD · absent) 3 {1, 2}] =
        .apply "View" [constant "A", itemsOf .hashBag [constant "A", constant "Done"]] ∧
      Pattern.apply "View" [holds (items .hashBag) (expandedMembers.getD · absent) 3 {1},
          holds (items .hashBag) (expandedMembers.getD · absent) 3 {0, 2}] =
        .apply "View" [constant "A", itemsOf .hashBag [constant "A", constant "Done"]] ∧
      (expansion .hashBag).Keeps ⟨{0}, {1}⟩ ⟨{0}, {1, 2}⟩ ∧
      ¬ (expansion .hashBag).Keeps ⟨{0}, {1}⟩ ⟨{1}, {0, 2}⟩ ∧
      ¬ (∀ a b : Split, a.covers false {0, 1} → b.covers false ((expansion .hashBag).image {0, 1}) →
          OccurrenceMap.Replays (expandedMembers.getD · absent) b ((expansion .hashBag).descend a) →
            b = (expansion .hashBag).descend a) ∧
      ¬ (∀ a b : Split, a.covers false {0, 1} →
          b.covers false ((identification .hashBag).image {0, 1}) →
          OccurrenceMap.Replays (identifiedMembers.getD · absent) b
            ((identification .hashBag).descend a) → b = (identification .hashBag).descend a) := by
  obtain ⟨first, -, rival, -⟩ := expansion_words
  have apart (φ : OccurrenceMap) (h : ∀ c ∈ φ.live, ∀ c' ∈ φ.live,
      φ.position c = φ.position c' → c = c') : Set.InjOn φ.position φ.live :=
    fun c hc c' hc' e => h c hc c' hc' e
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_, fun h => ?_⟩
  · rw [expansion_descendants.2.2.2.2.2.1]
    exact first
  · rw [expansion_descendants.2.2.2.2.2.1]
    exact rival
  · unfold OccurrenceMap.Replays OccurrenceMap.held
    decide +kernel
  · exact absurd ((OccurrenceMap.replay_determines_iff (apart _ (by decide +kernel)) {0, 1}
      (expandedMembers.getD · absent)).mp h 0 (by decide +kernel) 1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  · exact absurd ((OccurrenceMap.replay_determines_iff (apart _ (by decide +kernel)) {0, 1}
      (identifiedMembers.getD · absent)).mp h 0 (by decide +kernel) 1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- **The count of descendants is the collection's.** After `B ↦ A`, the two selections of
`Expose(Items(A, B))` keep distinct descendants in a bag, read by `[1,0,1]` and `[0,1,1]`; in a
set both descend to one selection, read by `[2,1]`. -/
theorem identification_count :
    (forward.map (identification .hashBag).descend).map Split.picked = [{0}, {1}] ∧
    (reverse.map (identification .hashBag).descend).map Split.picked = [{1}, {0}] ∧
    forward.map (identification .hashSet).descend = reverse.map (identification .hashSet).descend ∧
    (forward.map (identification .hashSet).descend).map Split.picked = [{0}, {0}] ∧
    Packing.receives .hashSet [.group, .group] {0} [2, 1] = some [{0}, {0}] := by
  refine ⟨?_, ?_, ?_, ?_, Packing.shared_image.2.2.2.2.2⟩ <;> decide +kernel

/-- A decidable form of `Set.InjOn` on a pool. -/
theorem injOn_of {φ : OccurrenceMap}
    (h : ∀ c ∈ φ.live, ∀ c' ∈ φ.live, φ.position c = φ.position c' → c = c') :
    Set.InjOn φ.position φ.live :=
  fun c hc c' hc' e => h c hc c' hc' e

/-- The bag and the vector keep the contributions of the expansion apart, so by
`descend_injective` the two source selections keep two descendants. -/
theorem expansion_apart :
    Set.InjOn (expansion .hashBag).position (expansion .hashBag).live ∧
      Set.InjOn (expansion .vec).position (expansion .vec).live :=
  ⟨injOn_of (by decide +kernel), injOn_of (by decide +kernel)⟩

/-- A vector keeps order: each descendant is an initial segment followed by the rest. -/
theorem expansion_vector_order :
    ∀ a ∈ forward.map (expansion .vec).descend, ReceivingSplits.IsPrefix a := by
  unfold ReceivingSplits.IsPrefix
  decide +kernel

/-! ## Derivations -/

/-- A site of a step: its collection kind; the pool it reads when it names no groups (`root`), or
the groups of the step's sites it reads (`part`); the fields of its collection pattern; and its
alignment. -/
structure Site where
  kind : CollType
  root : Pool
  part : List (ℕ × ℕ)
  fields : List Field
  alignment : List Split
  deriving DecidableEq

/-- Carry a selection along a map of pools. -/
def carrySplit (F : Pool → Pool) (a : Split) : Split := ⟨F a.picked, F a.rest⟩

/-- Carry a site: its root and alignment are carried; its fields keep the kinds its rule
declares. -/
def Site.along (F : Pool → Pool) (s : Site) : Site :=
  ⟨s.kind, F s.root, s.part, s.fields, s.alignment.map (carrySplit F)⟩

/-- **A carried site fits** when the selection of each member field keeps exactly one position. -/
def Site.Fits (F : Pool → Pool) (s : Site) : Prop :=
  List.Forall₂ (fun f (a : Split) => f = .member → (F a.picked).card = 1) s.fields s.alignment

/-- A site without member fields fits along every map. -/
theorem Site.fits_of_groups {s : Site} (none : Field.member ∉ s.fields)
    (len : s.fields.length = s.alignment.length) (F : Pool → Pool) : s.Fits F := by
  unfold Site.Fits
  rw [List.forall₂_iff_zip]
  exact ⟨len, fun h e => absurd (e ▸ (List.of_mem_zip h).1) none⟩

theorem Site.along_along (F G : Pool → Pool) (s : Site) :
    Site.along G (Site.along F s) = Site.along (G ∘ F) s := by
  simp [Site.along, carrySplit, Function.comp_def]

/-- **A derivation whose selections address collections.** A step has the part of its parent's
selections that is its subject (`cite`), its subject pool, its sites and its premises. -/
inductive Derivation where
  | step (cite : List (ℕ × ℕ)) (pool : Pool) (sites : List Site) (premises : List Derivation)

namespace Derivation

mutual

/-- Equality of derivations is decidable. -/
def decEq : (a b : Derivation) → Decidable (a = b)
  | .step c p s ps, .step c' p' s' ps' =>
    if hc : c = c' then
      if hp : p = p' then
        if hs : s = s' then
          match decEqList ps ps' with
          | isTrue h => isTrue (by rw [hc, hp, hs, h])
          | isFalse h => isFalse fun e => h (Derivation.step.inj e).2.2.2
        else isFalse fun e => hs (Derivation.step.inj e).2.2.1
      else isFalse fun e => hp (Derivation.step.inj e).2.1
    else isFalse fun e => hc (Derivation.step.inj e).1

def decEqList : (a b : List Derivation) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
    | _, isFalse h' => isFalse fun e => h' (List.cons.inj e).2

end

instance : DecidableEq Derivation := decEq

def cite : Derivation → List (ℕ × ℕ)
  | .step c _ _ _ => c

def pool : Derivation → Pool
  | .step _ p _ _ => p

/-- The group of field `n.2` of site `n.1`. -/
def group (sites : List Site) (n : ℕ × ℕ) : Pool :=
  match sites[n.1]? with
  | some s => (s.alignment.getD n.2 ⟨∅, ∅⟩).picked
  | none => ∅

/-- **A part of a step's selections**: the union of the named groups; naming none is the root. -/
def part (root : Pool) (sites : List Site) : List (ℕ × ℕ) → Pool
  | [] => root
  | n :: ns => ns.foldr (fun m acc => group sites m ∪ acc) (group sites n)

mutual

/-- **Carry a derivation** along a map of pools: every pool and every selection is carried. -/
def along (F : Pool → Pool) : Derivation → Derivation
  | .step c p sites premises => .step c (F p) (sites.map (Site.along F)) (alongAll F premises)

def alongAll (F : Pool → Pool) : List Derivation → List Derivation
  | [] => []
  | t :: ts => along F t :: alongAll F ts

end

theorem alongAll_eq_map (F : Pool → Pool) : ∀ ts, alongAll F ts = ts.map (along F)
  | [] => rfl
  | t :: ts => by rw [alongAll, alongAll_eq_map F ts, List.map_cons]

mutual

/-- **Carrying is functorial.** -/
theorem along_along (F G : Pool → Pool) :
    ∀ t : Derivation, along G (along F t) = along (G ∘ F) t
  | .step c p sites premises => by
    rw [along, along, along, alongAll_along F G premises, List.map_map]
    simp only [Function.comp_def, Site.along_along]

theorem alongAll_along (F G : Pool → Pool) :
    ∀ ts : List Derivation, alongAll G (alongAll F ts) = alongAll (G ∘ F) ts
  | [] => rfl
  | t :: ts => by rw [alongAll, alongAll, alongAll, along_along F G t, alongAll_along F G ts]

end

/-- A map of pools that preserves unions and the empty pool. -/
structure Additive (F : Pool → Pool) : Prop where
  union : ∀ g h, F (g ∪ h) = F g ∪ F h
  empty : F ∅ = ∅

theorem group_along {F : Pool → Pool} (add : Additive F) (sites : List Site) (n : ℕ × ℕ) :
    group (sites.map (Site.along F)) n = F (group sites n) := by
  unfold group
  rw [List.getElem?_map]
  cases sites[n.1]? with
  | none => exact add.empty.symm
  | some s =>
    simp only [Option.map_some, Site.along, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s.alignment[n.2]? with
    | none => exact add.empty.symm
    | some a => rfl

/-- **A premise keeps the subject its parent names**, and a site the part it reads. -/
theorem part_along {F : Pool → Pool} (add : Additive F) (root : Pool) (sites : List Site) :
    ∀ names, part (F root) (sites.map (Site.along F)) names = F (part root sites names)
  | [] => rfl
  | n :: ns => by
    show ns.foldr (fun m acc => group (sites.map (Site.along F)) m ∪ acc)
        (group (sites.map (Site.along F)) n) =
      F (ns.foldr (fun m acc => group sites m ∪ acc) (group sites n))
    induction ns with
    | nil => exact group_along add sites n
    | cons m ms ih => rw [List.foldr_cons, List.foldr_cons, ih, group_along add, add.union]

mutual

/-- **A valid derivation**: each site aligns its fields on the part it reads, in its own kind,
and each premise is valid with the part it cites as its subject. -/
inductive Valid : Derivation → Prop
  | step {c p sites premises} :
      (∀ s ∈ sites, Aligns s.kind true s.fields (part s.root sites s.part) s.alignment) →
      ValidPremises p sites premises → Valid (.step c p sites premises)

/-- The premises of a step with subject `p` and sites `sites` are valid on the parts they cite. -/
inductive ValidPremises : Pool → List Site → List Derivation → Prop
  | nil {p sites} : ValidPremises p sites []
  | cons {p sites t ts} : t.pool = part p sites t.cite → Valid t →
      ValidPremises p sites ts → ValidPremises p sites (t :: ts)

end

mutual

/-- The kinds of the sites of a derivation, at every depth. -/
def kinds : Derivation → List CollType
  | .step _ _ sites premises => sites.map Site.kind ++ kindsAll premises

def kindsAll : List Derivation → List CollType
  | [] => []
  | t :: ts => kinds t ++ kindsAll ts

end

mutual

/-- The selections of the sites of a derivation, at every depth. -/
def splits : Derivation → List Split
  | .step _ _ sites premises => sites.flatMap Site.alignment ++ splitsAll premises

def splitsAll : List Derivation → List Split
  | [] => []
  | t :: ts => splits t ++ splitsAll ts

end

theorem pool_along (F : Pool → Pool) (t : Derivation) : (along F t).pool = F t.pool := by
  cases t
  rfl

theorem cite_along (F : Pool → Pool) (t : Derivation) : (along F t).cite = t.cite := by
  cases t
  rfl

/-- The pools of a site: its root and both parts of each selection. -/
def sitePools (s : Site) : List Pool :=
  s.root :: s.alignment.flatMap fun a => [a.picked, a.rest]

mutual

/-- **The pools a derivation carries**: its subject and the pools of its sites, at every
depth. -/
def pools : Derivation → List Pool
  | .step _ p sites premises => p :: sites.flatMap sitePools ++ poolsAll premises

def poolsAll : List Derivation → List Pool
  | [] => []
  | t :: ts => pools t ++ poolsAll ts

end

theorem site_along_eq_iff {F F' : Pool → Pool} (s : Site) :
    Site.along F s = Site.along F' s ↔ ∀ g ∈ sitePools s, F g = F' g := by
  obtain ⟨k, r, n, f, al⟩ := s
  simp only [Site.along, Site.mk.injEq, true_and, sitePools, List.mem_cons, forall_eq_or_imp]
  refine and_congr_right fun _ => ?_
  induction al with
  | nil => simp
  | cons a al ih =>
    simp only [List.map_cons, List.cons.injEq, carrySplit, Split.mk.injEq, ih, List.flatMap_cons,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
      forall_eq, and_assoc]

theorem sites_along_eq_iff {F F' : Pool → Pool} : ∀ sites : List Site,
    sites.map (Site.along F) = sites.map (Site.along F') ↔
      ∀ g ∈ sites.flatMap sitePools, F g = F' g
  | [] => by simp
  | s :: sites => by
    rw [List.map_cons, List.map_cons, List.cons.injEq, site_along_eq_iff,
      sites_along_eq_iff sites, List.flatMap_cons]
    simp only [List.mem_append, or_imp, forall_and]

mutual

/-- **Two maps carry a derivation to one derivation exactly when they agree on its pools.** -/
theorem along_eq_iff {F F' : Pool → Pool} : ∀ t : Derivation,
    along F t = along F' t ↔ ∀ g ∈ pools t, F g = F' g
  | .step c p sites premises => by
    rw [along, along, pools, step.injEq, sites_along_eq_iff, alongAll_eq_iff premises]
    simp only [true_and, List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq,
      and_assoc]

theorem alongAll_eq_iff {F F' : Pool → Pool} : ∀ ts : List Derivation,
    alongAll F ts = alongAll F' ts ↔ ∀ g ∈ poolsAll ts, F g = F' g
  | [] => by simp [alongAll, poolsAll]
  | t :: ts => by
    rw [alongAll, alongAll, poolsAll, List.cons.injEq, along_eq_iff t, alongAll_eq_iff ts]
    simp only [List.mem_append, or_imp, forall_and]

end

end Derivation

namespace OccurrenceMap

variable (φ : OccurrenceMap)

theorem additive : Derivation.Additive φ.image := ⟨φ.image_union, φ.image_empty⟩

theorem carrySplit_eq (a : Split) : carrySplit φ.image a = φ.descend a := rfl

mutual

/-- Every site of the derivation, at every depth, is placed by its collection. -/
inductive Placed : Derivation → Prop
  | step {c p sites premises} :
      (∀ s ∈ sites, φ.PlacesOn s.kind (Derivation.part s.root sites s.part)) →
      PlacedAll premises → Placed (.step c p sites premises)

inductive PlacedAll : List Derivation → Prop
  | nil : PlacedAll []
  | cons {t ts} : Placed t → PlacedAll ts → PlacedAll (t :: ts)

end

variable {φ}

mutual

/-- A derivation whose kinds the receiving collections place as they may is placed. -/
theorem placed_of_places : ∀ {t : Derivation}, (∀ k ∈ t.kinds, φ.Places k) → φ.Placed t
  | .step c p sites premises, h => by
    refine .step (fun s hs => (h s.kind ?_).on _) (placedAll_of_places fun k hk => h k ?_)
    · rw [Derivation.kinds]
      exact List.mem_append_left _ (List.mem_map_of_mem hs)
    · rw [Derivation.kinds]
      exact List.mem_append_right _ hk

theorem placedAll_of_places : ∀ {ts : List Derivation},
    (∀ k ∈ Derivation.kindsAll ts, φ.Places k) → φ.PlacedAll ts
  | [], _ => .nil
  | t :: ts, h => .cons
      (placed_of_places fun k hk => h k (by rw [Derivation.kindsAll]; exact List.mem_append_left _ hk))
      (placedAll_of_places fun k hk =>
        h k (by rw [Derivation.kindsAll]; exact List.mem_append_right _ hk))

end

variable (φ) in
mutual

/-- **Every member field fits**, at every site and every depth (`Site.Fits`). -/
inductive Fits : Derivation → Prop
  | step {c p sites premises} : (∀ s ∈ sites, s.Fits φ.image) → FitsAll premises →
      Fits (.step c p sites premises)

inductive FitsAll : List Derivation → Prop
  | nil : FitsAll []
  | cons {t ts} : Fits t → FitsAll ts → FitsAll (t :: ts)

end

mutual

/-- **Carrying keeps validity**, at every depth, for bags, sets and vectors, exactly as far as the
member fields fit: every site still aligns on the part it reads, with the kinds its rule declares,
and every premise's subject is still the part its parent cites. -/
theorem along_valid : ∀ {t : Derivation}, φ.Placed t → φ.Fits t → t.Valid →
    (t.along φ.image).Valid
  | .step c p sites premises, .step placed placedAll, .step fits fitsAll, .step aligned rest => by
    rw [Derivation.along]
    refine .step (fun s hs => ?_) ?_
    · obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.mp hs
      change Aligns s₀.kind true s₀.fields
        (Derivation.part (φ.image s₀.root) (sites.map (Site.along φ.image)) s₀.part)
        (s₀.alignment.map (carrySplit φ.image))
      rw [Derivation.part_along φ.additive]
      exact (descend_aligns_iff (placed s₀ h₀) (aligned s₀ h₀) rfl).mpr (fits s₀ h₀)
    · rw [Derivation.alongAll_eq_map]
      exact along_valid_premises placedAll fitsAll rest

theorem along_valid_premises {p : Pool} {sites : List Site} :
    ∀ {ts : List Derivation}, φ.PlacedAll ts → φ.FitsAll ts → Derivation.ValidPremises p sites ts →
      Derivation.ValidPremises (φ.image p) (sites.map (Site.along φ.image))
        (ts.map (Derivation.along φ.image))
  | [], .nil, .nil, .nil => .nil
  | _ :: _, .cons placed placedAll, .cons fits fitsAll, .cons cited valid rest => by
    refine .cons ?_ (along_valid placed fits valid) (along_valid_premises placedAll fitsAll rest)
    rw [Derivation.pool_along, Derivation.cite_along, Derivation.part_along φ.additive, cited]

end

mutual

/-- A valid carried derivation fits. -/
theorem fits_of_valid : ∀ {t : Derivation}, φ.Placed t → t.Valid → (t.along φ.image).Valid →
    φ.Fits t
  | .step c p sites premises, .step placed placedAll, .step aligned rest, carried => by
    rw [Derivation.along] at carried
    obtain ⟨aligned', rest'⟩ := carried
    refine .step (fun s hs => ?_) ?_
    · have h := aligned' _ (List.mem_map_of_mem hs)
      change Aligns s.kind true s.fields
        (Derivation.part (φ.image s.root) (sites.map (Site.along φ.image)) s.part)
        (s.alignment.map (carrySplit φ.image)) at h
      rw [Derivation.part_along φ.additive] at h
      exact (descend_aligns_iff (placed s hs) (aligned s hs) rfl).mp h
    · rw [Derivation.alongAll_eq_map] at rest'
      exact fitsAll_of_valid placedAll rest rest'

theorem fitsAll_of_valid {p p' : Pool} {sites sites' : List Site} :
    ∀ {ts : List Derivation}, φ.PlacedAll ts → Derivation.ValidPremises p sites ts →
      Derivation.ValidPremises p' sites' (ts.map (Derivation.along φ.image)) → φ.FitsAll ts
  | [], .nil, .nil, .nil => .nil
  | _ :: _, .cons placed placedAll, .cons _ valid rest, .cons _ valid' rest' =>
    .cons (fits_of_valid placed valid valid') (fitsAll_of_valid placedAll rest rest')

end

/-- **Exactly the derivations that fit carry** (the member-field condition): a valid derivation
that the receiving collections place is carried to a valid derivation, with the field kinds its
rules declare, if and only if every member field keeps one position. -/
theorem along_valid_iff {t : Derivation} (placed : φ.Placed t) (valid : t.Valid) :
    (t.along φ.image).Valid ↔ φ.Fits t :=
  ⟨fits_of_valid placed valid, fun fits => along_valid placed fits valid⟩

variable (φ)

/-- A receiving site **descends** from a source site: the same kind, names and declared field
kinds, the root carried, and every selection keeps the origins of the source's and covers the
image of its part. -/
def SiteDescends (s s' : Site) : Prop :=
  s'.kind = s.kind ∧ s'.root = φ.image s.root ∧ s'.part = s.part ∧ s'.fields = s.fields ∧
    List.Forall₂ (fun a b => φ.Keeps a b ∧ b.picked ∪ b.rest = φ.image (a.picked ∪ a.rest))
      s.alignment s'.alignment

mutual

/-- **A receiving derivation descends** from a source derivation: the same shape and citations,
every subject carried, every site descending. -/
inductive Descends : Derivation → Derivation → Prop
  | step {c p sites premises sites' premises'} : List.Forall₂ φ.SiteDescends sites sites' →
      DescendsAll premises premises' →
      Descends (.step c p sites premises) (.step c (φ.image p) sites' premises')

inductive DescendsAll : List Derivation → List Derivation → Prop
  | nil : DescendsAll [] []
  | cons {t t' ts ts'} : Descends t t' → DescendsAll ts ts' → DescendsAll (t :: ts) (t' :: ts')

end

variable {φ}

theorem forall₂_iff_map {α β : Type} {R : α → β → Prop} {f : α → β}
    (h : ∀ a b, R a b ↔ b = f a) : ∀ {as : List α} {bs : List β},
      List.Forall₂ R as bs ↔ bs = as.map f
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    rw [List.forall₂_cons, h, forall₂_iff_map h, List.map_cons, List.cons.injEq]

theorem siteDescends_iff (apart : Set.InjOn φ.position φ.live) (s s' : Site) :
    φ.SiteDescends s s' ↔ s' = Site.along φ.image s := by
  rw [SiteDescends, forall₂_iff_map (R := fun a b =>
    φ.Keeps a b ∧ b.picked ∪ b.rest = φ.image (a.picked ∪ a.rest)) fun a b =>
      descends_split_iff apart]
  obtain ⟨k', r', n', f', al'⟩ := s'
  simp only [Site.along, Site.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

mutual

theorem eq_of_descends (apart : Set.InjOn φ.position φ.live) :
    ∀ {t t' : Derivation}, φ.Descends t t' → t' = t.along φ.image
  | .step c p sites premises, _, .step hs hp => by
    rw [Derivation.along, Derivation.alongAll_eq_map, eq_of_descendsAll apart hp,
      (forall₂_iff_map (siteDescends_iff apart)).mp hs]

theorem eq_of_descendsAll (apart : Set.InjOn φ.position φ.live) :
    ∀ {ts ts' : List Derivation}, φ.DescendsAll ts ts' → ts' = ts.map (Derivation.along φ.image)
  | [], _, .nil => rfl
  | _ :: _, _, .cons h hs => by
    rw [eq_of_descends apart h, eq_of_descendsAll apart hs, List.map_cons]

end

mutual

theorem descends_along (apart : Set.InjOn φ.position φ.live) :
    ∀ t : Derivation, φ.Descends t (t.along φ.image)
  | .step c p sites premises => by
    rw [Derivation.along, Derivation.alongAll_eq_map]
    exact .step ((forall₂_iff_map (siteDescends_iff apart)).mpr rfl)
      (descendsAll_along apart premises)

theorem descendsAll_along (apart : Set.InjOn φ.position φ.live) :
    ∀ ts : List Derivation, φ.DescendsAll ts (ts.map (Derivation.along φ.image))
  | [] => .nil
  | t :: ts => .cons (descends_along apart t) (descendsAll_along apart ts)

end

/-- **The origin relation determines the receiving derivation.** Where the receiving collection
keeps contributions apart, the receiving derivations that keep the origins of a source derivation
at every site, with every subject carried, are exactly its carried derivation. -/
theorem descends_iff (apart : Set.InjOn φ.position φ.live) {t t' : Derivation} :
    φ.Descends t t' ↔ t' = t.along φ.image :=
  ⟨eq_of_descends apart, fun e => e ▸ descends_along apart t⟩

/-- A receiving derivation that descends has the carried subject. -/
theorem Descends.pool_eq {t t' : Derivation} (h : φ.Descends t t') : t'.pool = φ.image t.pool := by
  cases h
  rfl

/-- A step without premises descends exactly when its sites descend, one by one. -/
theorem descends_step_iff {c : List (ℕ × ℕ)} {p : Pool} {sites sites' : List Site} :
    φ.Descends (.step c p sites []) (.step c (φ.image p) sites' []) ↔
      List.Forall₂ φ.SiteDescends sites sites' := by
  constructor
  · intro h
    cases h with
    | step hs _ => exact hs
  · intro hs
    exact .step hs .nil

/-- **A carried site descends exactly when its selections keep the origins.** Where the
receiving collection merges contributions with different dispositions, no carried selection keeps
them. -/
theorem siteDescends_along_iff (s : Site) :
    φ.SiteDescends s (s.along φ.image) ↔ ∀ a ∈ s.alignment, φ.Keeps a (φ.descend a) := by
  unfold SiteDescends
  simp only [Site.along, carrySplit, List.forall₂_map_right_iff, List.forall₂_same, true_and]
  exact ⟨fun h a ha => (h a ha).1, fun h a ha => ⟨h a ha, (φ.image_union _ _).symm⟩⟩

/-- **A selection that keeps the origins is the descendant**, whether or not the receiving
collection keeps contributions apart: the contributions placed at one position fix its
disposition. -/
theorem eq_descend_of_keeps {a b : Split} (keeps : φ.Keeps a b)
    (covers : b.picked ∪ b.rest = φ.image (a.picked ∪ a.rest)) : b = φ.descend a := by
  refine ReceivingSplits.eq_of_action (s := true) ⟨covers, .inl rfl⟩
    ⟨(φ.image_union _ _).symm, .inl rfl⟩ fun q hq => ?_
  obtain ⟨c, hc, -, rfl⟩ := mem_image.mp hq
  rw [keeps c hc]
  have agree (c' : ℕ) (hc' : c' ∈ φ.live) (e : φ.position c' = φ.position c) :
      a.action (φ.origin c') = a.action (φ.origin c) := by
    rw [← keeps c' hc', ← keeps c hc, e]
  have picked : φ.position c ∈ φ.image a.picked ↔ φ.origin c ∈ a.picked := by
    rw [mem_image]
    constructor
    · rintro ⟨c', hc', hp, e⟩
      rw [ReceivingSplits.picked_iff] at hp ⊢
      rwa [← agree c' hc' e]
    · exact fun h => ⟨c, hc, h, rfl⟩
  have rest (hp : φ.origin c ∈ a.picked) :
      φ.position c ∈ φ.image a.rest ↔ φ.origin c ∈ a.rest := by
    rw [mem_image]
    constructor
    · rintro ⟨c', hc', hr, e⟩
      have hp' : φ.origin c' ∈ a.picked := by
        rw [ReceivingSplits.picked_iff] at hp ⊢
        rwa [agree c' hc' e]
      have two := (ReceivingSplits.both_iff a _).mp ⟨hp', hr⟩
      rw [agree c' hc' e] at two
      exact ((ReceivingSplits.both_iff a _).mpr two).2
    · exact fun h => ⟨c, hc, h, rfl⟩
  have picked' : φ.position c ∈ (φ.descend a).picked ↔ φ.origin c ∈ a.picked := picked
  by_cases hp : φ.origin c ∈ a.picked
  · have rest' : φ.position c ∈ (φ.descend a).rest ↔ φ.origin c ∈ a.rest := rest hp
    have pp : φ.position c ∈ (φ.descend a).picked := picked'.mpr hp
    by_cases hr : φ.origin c ∈ a.rest
    · have rr : φ.position c ∈ (φ.descend a).rest := rest'.mpr hr
      simp [Split.action, hp, hr, pp, rr]
    · have nr : φ.position c ∉ (φ.descend a).rest := fun h => hr (rest'.mp h)
      simp [Split.action, hp, hr, pp, nr]
  · have np : φ.position c ∉ (φ.descend a).picked := fun h => hp (picked'.mp h)
    simp [Split.action, hp, np]

/-- **A receiving site descends exactly when it is the carried site and the carried selections keep
the origins.** Where the collection keeps contributions apart they always do (`siteDescends_iff`);
where it merges contributions, they do exactly when the merged occurrences have one
disposition. -/
theorem siteDescends_iff_keeps (s s' : Site) :
    φ.SiteDescends s s' ↔ s' = s.along φ.image ∧ ∀ a ∈ s.alignment, φ.Keeps a (φ.descend a) := by
  constructor
  · intro h
    have e : s' = s.along φ.image := by
      obtain ⟨hk, hr, hp, hf, ha⟩ := h
      have al : s'.alignment = s.alignment.map (carrySplit φ.image) :=
        (forall₂_iff_map (R := fun a b => b = carrySplit φ.image a) fun _ _ => Iff.rfl).mp
          (ha.imp fun _ _ hab => eq_descend_of_keeps hab.1 hab.2)
      obtain ⟨k', r', n', f', al'⟩ := s'
      simp only at hk hr hp hf al
      simp only [Site.along, hk, hr, hp, hf, al]
    refine ⟨e, ?_⟩
    rw [e] at h
    exact (siteDescends_along_iff s).mp h
  · rintro ⟨rfl, keeps⟩
    exact (siteDescends_along_iff s).mpr keeps

mutual

/-- **A receiving derivation that descends is the carried derivation**, whether or not the
receiving collections keep contributions apart. -/
theorem along_of_descends : ∀ {t t' : Derivation}, φ.Descends t t' → t' = t.along φ.image
  | .step c p sites premises, _, .step hs hp => by
    rw [Derivation.along, Derivation.alongAll_eq_map, alongAll_of_descends hp,
      (forall₂_iff_map (R := fun s s' => s' = Site.along φ.image s) fun _ _ => Iff.rfl).mp
        (hs.imp fun _ _ h => ((siteDescends_iff_keeps _ _).mp h).1)]

theorem alongAll_of_descends :
    ∀ {ts ts' : List Derivation}, φ.DescendsAll ts ts' → ts' = ts.map (Derivation.along φ.image)
  | [], _, .nil => rfl
  | _ :: _, _, .cons h hs => by rw [along_of_descends h, alongAll_of_descends hs, List.map_cons]

end

/-- **Descent is the carried derivation, when it keeps the origins.** A source derivation has at
most one descendant, its carried derivation; it has one exactly when the carried derivation keeps
the origins at every site. -/
theorem descends_iff_carried {t t' : Derivation} :
    φ.Descends t t' ↔ t' = t.along φ.image ∧ φ.Descends t (t.along φ.image) := by
  constructor
  · intro h
    obtain rfl := along_of_descends h
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact h

mutual

/-- **A carried derivation descends exactly when every selection keeps the origins**, at every
site and every depth, premises behind premises included. -/
theorem carried_descends_iff : ∀ t : Derivation,
    φ.Descends t (t.along φ.image) ↔ ∀ a ∈ t.splits, φ.Keeps a (φ.descend a)
  | .step c p sites premises => by
    rw [Derivation.along, Derivation.splits]
    constructor
    · intro h
      cases h with
      | step hs hp =>
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨s, hs', ha⟩ := List.mem_flatMap.mp ha
          exact (siteDescends_along_iff s).mp
            (List.forall₂_same.mp (List.forall₂_map_right_iff.mp hs) s hs') a ha
        · exact (carriedAll_descends_iff premises).mp hp a ha
    · intro h
      exact .step (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun s hs =>
          (siteDescends_along_iff s).mpr fun a ha =>
            h a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, ha⟩))))
        ((carriedAll_descends_iff premises).mpr fun a ha => h a (List.mem_append_right _ ha))

theorem carriedAll_descends_iff : ∀ ts : List Derivation,
    φ.DescendsAll ts (Derivation.alongAll φ.image ts) ↔
      ∀ a ∈ Derivation.splitsAll ts, φ.Keeps a (φ.descend a)
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => .nil⟩
  | t :: ts => by
    rw [Derivation.alongAll, Derivation.splitsAll]
    constructor
    · intro h
      cases h with
      | cons ht hts =>
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact (carried_descends_iff t).mp ht a ha
        · exact (carriedAll_descends_iff ts).mp hts a ha
    · intro h
      exact .cons ((carried_descends_iff t).mpr fun a ha => h a (List.mem_append_left _ ha))
        ((carriedAll_descends_iff ts).mpr fun a ha => h a (List.mem_append_right _ ha))

end

end OccurrenceMap

/-! ## Derivations of the decisive cases -/

/-- **A derivation of `Observe` on `Items(x, y)`**, as the rule is declared:
`Observe . x:T, y:T |- "Expose"("Pair"(x,y)) ~> "View"(x,y)` has no premises, and its site reads
the fields of `Pair(x, y)` with the kinds that its reception declares (`observe_fields`). -/
def observe (kind : CollType) (fields : List Field) (choice : List Split) : Derivation :=
  .step [] {0, 1} [⟨kind, {0, 1}, [], fields, choice⟩] []

/-- **Field kinds, read from the declaration**: under `Items`, which folds, the variables of
`Pair(x, y)` read groups; under a reception without an algebra they read one member each. -/
theorem observe_fields (T : Table) (kind : CollType) :
    [Pattern.fvar "x", .fvar "y"].map (templateField T (items kind)) = [.group, .group] ∧
      [Pattern.fvar "x", .fvar "y"].map (templateField T ⟨"Items", kind, none⟩) =
        [.member, .member] := by
  cases kind <;> exact ⟨rfl, rfl⟩

/-- `x` takes `g`, and `y` takes `h`. -/
def choiceOf (g h : Pool) : List Split := [⟨g, h⟩, ⟨h, ∅⟩]

theorem observe_valid_iff {kind : CollType} {fields : List Field} {choice : List Split} :
    (observe kind fields choice).Valid ↔ Aligns kind true fields {0, 1} choice := by
  constructor
  · rintro ⟨aligned, -⟩
    exact aligned _ (List.mem_singleton_self _)
  · intro h
    exact .step (fun s hs => by rw [List.mem_singleton.mp hs]; exact h) .nil

/-- **A rule applied at `Items(A, B)` with premises**: one site, and one premise derivation for
each list of citations, whose subject is the part it cites (the whole pool when it cites none). -/
def applied (kind : CollType) (fields : List Field) (choice : List Split)
    (cites : List (List (ℕ × ℕ))) : Derivation :=
  .step [] {0, 1} [⟨kind, {0, 1}, [], fields, choice⟩]
    (cites.map fun c => .step c (Derivation.part {0, 1} [⟨kind, {0, 1}, [], fields, choice⟩] c) [] [])

theorem applied_nil (kind : CollType) (fields : List Field) (choice : List Split) :
    applied kind fields choice [] = observe kind fields choice := rfl

/-- The premises of `applied` are valid: each has the part it cites as its subject. -/
theorem applied_premises (kind : CollType) (fields : List Field) (choice : List Split) :
    ∀ cites : List (List (ℕ × ℕ)), Derivation.ValidPremises {0, 1}
      [⟨kind, {0, 1}, [], fields, choice⟩]
      (cites.map fun c =>
        .step c (Derivation.part {0, 1} [⟨kind, {0, 1}, [], fields, choice⟩] c) [] [])
  | [] => .nil
  | _ :: cs => .cons rfl (.step (fun _ h => absurd h List.not_mem_nil) .nil)
      (applied_premises kind fields choice cs)

theorem applied_valid_iff {kind : CollType} {fields : List Field} {choice : List Split}
    {cites : List (List (ℕ × ℕ))} :
    (applied kind fields choice cites).Valid ↔ Aligns kind true fields {0, 1} choice := by
  constructor
  · rintro ⟨aligned, -⟩
    exact aligned _ (List.mem_singleton_self _)
  · intro h
    exact .step (fun s hs => by rw [List.mem_singleton.mp hs]; exact h)
      (applied_premises kind fields choice cites)

/-- **A rule with premises, carried.** Along a map that places contributions as its kind
requires, a valid application whose fields read groups is carried, premises included, to a valid
application; each carried premise has the carried part it cites as its subject. -/
theorem applied_carried {kind : CollType} {φ : OccurrenceMap} (places : φ.Places kind)
    {choice : List Split} {cites : List (List (ℕ × ℕ))}
    (valid : (applied kind [.group, .group] choice cites).Valid) :
    ((applied kind [.group, .group] choice cites).along φ.image).Valid := by
  have len : [Field.group, .group].length = choice.length :=
    (List.forall₂_iff_zip.mp
      ((OccurrenceMap.aligns_iff_groups.mp (applied_valid_iff.mp valid)).2)).1
  have premises (cs : List (List (ℕ × ℕ))) : OccurrenceMap.FitsAll φ
      (cs.map fun c => .step c (Derivation.part {0, 1}
        [⟨kind, {0, 1}, [], [.group, .group], choice⟩] c) [] []) := by
    induction cs with
    | nil => exact .nil
    | cons _ cs ih => exact .cons (.step (fun _ h => absurd h List.not_mem_nil) .nil) ih
  have kinds (cs : List (List (ℕ × ℕ))) : ∀ k ∈ Derivation.kindsAll
      (cs.map fun c => .step c (Derivation.part {0, 1}
        [⟨kind, {0, 1}, [], [.group, .group], choice⟩] c) [] []), k = kind := by
    induction cs with
    | nil => exact fun k hk => absurd hk List.not_mem_nil
    | cons _ cs ih =>
      intro k hk
      simp only [List.map_cons, Derivation.kindsAll, Derivation.kinds, List.map_nil,
        List.nil_append] at hk
      exact ih k hk
  refine OccurrenceMap.along_valid (OccurrenceMap.placed_of_places fun k hk => ?_)
    (.step (fun s hs => ?_) (premises cites)) valid
  · simp only [applied, Derivation.kinds, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact places
    · exact kinds cites k hk ▸ places
  · rw [List.mem_singleton.mp hs]
    exact Site.fits_of_groups (by simp) len _

/-- **The source derivations of `Observe`** on `Items(A, B)`, with its declared group fields: the
selections of the occurrences of `A` and `B` by `x` and `y`, four in a bag, nine in a set, where
both fields may hold an occurrence, and three in a vector, which cuts once. -/
def sources : CollType → List (Pool × Pool)
  | .hashBag => [(∅, {0, 1}), ({0}, {1}), ({1}, {0}), ({0, 1}, ∅)]
  | .hashSet => [(∅, {0, 1}), ({0}, {1}), ({1}, {0}), ({0, 1}, ∅), ({0}, {0, 1}),
      ({1}, {0, 1}), ({0, 1}, {0}), ({0, 1}, {1}), ({0, 1}, {0, 1})]
  | .vec => [(∅, {0, 1}), ({0}, {1}), ({0, 1}, ∅)]

/-- A premise whose subject is not the part it cites. -/
def misplaced : Derivation :=
  .step [] {0, 1} [⟨.hashBag, {0, 1}, [], [.member, .member], forward⟩]
    [.step [(0, 0)] {0, 1} [] []]

/-- A premise must have the subject its parent cites. -/
theorem misplaced_invalid : ¬ misplaced.Valid := by
  rintro ⟨_, prem⟩
  cases prem with
  | cons cited _ _ => exact absurd cited (by decide)

/-- **Exactly these are the source derivations**: of the selections by `x` and `y` of parts of the
occurrences `{0, 1}`, the listed ones, and only they, are valid. -/
theorem observe_sources (kind : CollType) :
    ∀ g ∈ ({0, 1} : Pool).powerset, ∀ h ∈ ({0, 1} : Pool).powerset,
      (observe kind [.group, .group] (choiceOf g h)).Valid ↔ (g, h) ∈ sources kind := by
  simp only [observe_valid_iff, choiceOf]
  cases kind with
  | vec =>
    have four : ∀ g ∈ ({0, 1} : Pool).powerset, g = ∅ ∨ g = {0} ∨ g = {1} ∨ g = {0, 1} := by
      decide
    have p0 : positions (∅ : Pool) = [] := by simp [positions]
    have p1 (x : ℕ) : positions {x} = [x] := by simp [positions]
    have p01 : positions ({0, 1} : Pool) = [0, 1] := by simp [positions, Finset.sort_insert]
    intro g hg h hh
    rcases four g hg with rfl | rfl | rfl | rfl <;> rcases four h hh with rfl | rfl | rfl | rfl <;>
      simp only [Aligns, allGroups, segments, CollectionSelections.segment, p0, p1, p01,
        reduceCtorEq, false_implies, and_true, true_implies] <;>
      decide
  | hashBag =>
    simp only [Aligns, allGroups, groups, Split.covers, reduceCtorEq, false_implies, and_true,
      true_implies]
    decide +kernel
  | hashSet =>
    simp only [Aligns, allGroups, groups, Split.covers, reduceCtorEq, false_implies, and_true,
      true_implies]
    decide +kernel

/-- The receiving collections place the expansion and the identification as they may. -/
theorem places_decisive (kind : CollType) :
    (expansion kind).Places kind ∧ (identification kind).Places kind := by
  have apart (φ : OccurrenceMap) (h : ∀ c ∈ φ.live, ∀ c' ∈ φ.live, φ.position c = φ.position c' →
      c = c') : Set.InjOn φ.position φ.live := fun c hc c' hc' e => h c hc c' hc' e
  have ordered (φ : OccurrenceMap) (h : ∀ c ∈ φ.live, ∀ c' ∈ φ.live,
      (c ≤ c' → φ.origin c ≤ φ.origin c') ∧ (c < c' → φ.position c < φ.position c')) :
      MonotoneOn φ.origin φ.live ∧ StrictMonoOn φ.position φ.live :=
    ⟨fun c hc c' hc' le => (h c hc c' hc').1 le, fun c hc c' hc' lt => (h c hc c' hc').2 lt⟩
  cases kind with
  | hashSet => exact ⟨OccurrenceMap.places_set, OccurrenceMap.places_set⟩
  | hashBag =>
    exact ⟨⟨fun _ => apart _ (by decide +kernel), fun h => absurd h (by decide)⟩,
      ⟨fun _ => apart _ (by decide +kernel), fun h => absurd h (by decide)⟩⟩
  | vec =>
    exact ⟨⟨fun _ => apart _ (by decide +kernel), fun _ => ordered _ (by decide +kernel)⟩,
      ⟨fun _ => apart _ (by decide +kernel), fun _ => ordered _ (by decide +kernel)⟩⟩

/-- **The declared `Observe` is carried**, along any occurrence map that its collection places:
every source derivation, its fields being groups, is carried to a valid derivation, which is its
unique descendant where the collection keeps contributions apart (`descends_iff`). -/
theorem observe_carried {kind : CollType} {φ : OccurrenceMap} (places : φ.Places kind)
    {choice : List Split} (valid : (observe kind [.group, .group] choice).Valid) :
    ((observe kind [.group, .group] choice).along φ.image).Valid := by
  have len : [Field.group, .group].length = choice.length :=
    (List.forall₂_iff_zip.mp
      ((OccurrenceMap.aligns_iff_groups.mp (observe_valid_iff.mp valid)).2)).1
  refine OccurrenceMap.along_valid (OccurrenceMap.placed_of_places fun k hk => ?_)
    (.step (fun s hs => ?_) .nil) valid
  · have : k = kind := by simpa [observe, Derivation.kinds, Derivation.kindsAll] using hk
    exact this ▸ places
  · rw [List.mem_singleton.mp hs]
    exact Site.fits_of_groups (by simp) len _

/-- **The descendants of a rule applied at `Items(A, B)`, premises included.** Along any occurrence
map a source derivation has at most one descendant, its carried derivation, and it has one exactly
when the carried selections keep the origins: always where the collection keeps contributions
apart, and where it merges contributions exactly when the merged occurrences have one
disposition. -/
theorem applied_descends_iff (φ : OccurrenceMap) {kind : CollType} {fields : List Field}
    {choice : List Split} {cites : List (List (ℕ × ℕ))} {t' : Derivation} :
    φ.Descends (applied kind fields choice cites) t' ↔
      t' = (applied kind fields choice cites).along φ.image ∧
        ∀ a ∈ choice, φ.Keeps a (φ.descend a) := by
  rw [OccurrenceMap.descends_iff_carried]
  refine and_congr_right fun _ => ?_
  have leaves : ∀ cs : List (List (ℕ × ℕ)),
      φ.DescendsAll (cs.map fun c => .step c (Derivation.part {0, 1}
          [⟨kind, {0, 1}, [], fields, choice⟩] c) [] [])
        (Derivation.alongAll φ.image (cs.map fun c => .step c (Derivation.part {0, 1}
          [⟨kind, {0, 1}, [], fields, choice⟩] c) [] [])) := by
    intro cs
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (.step .nil .nil) ih
  constructor
  · intro h
    change φ.Descends (.step [] {0, 1} [⟨kind, {0, 1}, [], fields, choice⟩] _)
      (.step [] (φ.image {0, 1}) [Site.along φ.image ⟨kind, {0, 1}, [], fields, choice⟩] _) at h
    cases h with
    | step hs _ =>
      exact (OccurrenceMap.siteDescends_along_iff _).mp (List.forall₂_cons.mp hs).1
  · intro h
    exact .step (List.forall₂_cons.mpr ⟨(OccurrenceMap.siteDescends_along_iff _).mpr h, .nil⟩)
      (leaves cites)

/-- The descendants of `Observe`, which has no premises (`applied_descends_iff`). -/
theorem observe_descends_iff (φ : OccurrenceMap) {kind : CollType} {fields : List Field}
    {choice : List Split} {t' : Derivation} :
    φ.Descends (observe kind fields choice) t' ↔
      t' = (observe kind fields choice).along φ.image ∧ ∀ a ∈ choice, φ.Keeps a (φ.descend a) :=
  applied_descends_iff φ (cites := [])

/-- Two maps carry a derivation of `Observe` to one derivation exactly when they agree on its
pool and on both parts of every selection. -/
theorem observe_along_eq_iff {kind : CollType} {fields : List Field} {choice : List Split}
    {F F' : Pool → Pool} :
    (observe kind fields choice).along F = (observe kind fields choice).along F' ↔
      F {0, 1} = F' {0, 1} ∧ ∀ a ∈ choice, F a.picked = F' a.picked ∧ F a.rest = F' a.rest := by
  simp [observe, Derivation.along, Derivation.alongAll, Site.along, carrySplit]

/-- The images of the source pairs: `x` takes the image of its part, and `y` the image of its. -/
def carriedPairs (φ : OccurrenceMap) (kind : CollType) : List (Pool × Pool) :=
  (sources kind).map fun gh => (φ.image gh.1, φ.image gh.2)

/-- **The descendants of the declared `Observe` along the expansion.** In a bag and a vector each
of the 4 and 3 sources has its own descendant: the copy of `A` that comes from `B` goes wherever
`B` went. In a set the copy of `A` that comes from `B` is the position of `A`, so the 9 sources
have 5 descendants: `{0} | {1}` and `{0} | {0, 1}` share one, and so do three others. -/
theorem observe_expanded :
    carriedPairs (expansion .hashBag) .hashBag =
        [(∅, {0, 1, 2}), ({0}, {1, 2}), ({1, 2}, {0}), ({0, 1, 2}, ∅)] ∧
      carriedPairs (expansion .hashSet) .hashSet =
        [(∅, {0, 1}), ({0}, {0, 1}), ({0, 1}, {0}), ({0, 1}, ∅), ({0}, {0, 1}),
          ({0, 1}, {0, 1}), ({0, 1}, {0}), ({0, 1}, {0, 1}), ({0, 1}, {0, 1})] ∧
      carriedPairs (expansion .vec) .vec = [(∅, {0, 1, 2}), ({0}, {1, 2}), ({0, 1, 2}, ∅)] := by
  decide +kernel

/-- **The descendants of the declared `Observe` along the identification.** A bag and a vector
keep every source apart; in a set the 9 sources have 3 descendants, since `A` and the copy of
`A` that comes from `B` are one position. -/
theorem observe_identified :
    carriedPairs (identification .hashBag) .hashBag = sources .hashBag ∧
      carriedPairs (identification .hashSet) .hashSet =
        [(∅, {0}), ({0}, {0}), ({0}, {0}), ({0}, ∅), ({0}, {0}), ({0}, {0}), ({0}, {0}),
          ({0}, {0}), ({0}, {0})] ∧
      carriedPairs (identification .vec) .vec = sources .vec := by
  decide +kernel

/-! ### A derived operation with an operand -/

/-- `Tag(x) ↦ Items(x, Done)`, with `Items` of `kind`: a derived operation with one operand. -/
def tagAs (kind : CollType) : Mettapedia.GSLT.Control.OperatorTemplates.Action :=
  [⟨"Tag", 1, itemsOf kind [.bvar 0, constant "Done"], by cases kind <;> decide +kernel⟩]

/-- The source members of `Items(Tag(A), B)` in the order of the source collection: `B` sorts
before `Tag(A)` in a bag and a set, and a vector keeps the written order. -/
def taggedMembers : CollType → List Pattern
  | .vec => [.apply "Tag" [constant "A"], constant "B"]
  | _ => [constant "B", .apply "Tag" [constant "A"]]

/-- **The occurrence map of `Tag(x) ↦ Items(x, Done)`** at `Items(Tag(A), B)`. -/
def operandMap (kind : CollType) : OccurrenceMap :=
  ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates (tagAs kind)) (two kind)
    (taggedMembers kind) (items kind)

/-- **The descendants along an operand template.** The image of `Tag(A)` is the receiving
collection's own `Items(A, Done)`, so its two members are spliced: in a bag and a set `Tag(A)`
descends to the positions `{0, 2}` of `A` and `Done` and `B` to `{1}`; in a vector `Tag(A)`
descends to `{0, 1}` and `B` to `{2}`. Each of the 4, 9 and 3 source derivations of `Observe` has
its own descendant. -/
theorem operand_descendants :
    ((operandMap .hashBag).image {0}, (operandMap .hashBag).image {1}) = ({1}, {0, 2}) ∧
      ((operandMap .hashSet).image {0}, (operandMap .hashSet).image {1}) = ({1}, {0, 2}) ∧
      ((operandMap .vec).image {0}, (operandMap .vec).image {1}) = ({0, 1}, {2}) ∧
      carriedPairs (operandMap .hashBag) .hashBag =
        [(∅, {0, 1, 2}), ({1}, {0, 2}), ({0, 2}, {1}), ({0, 1, 2}, ∅)] ∧
      carriedPairs (operandMap .hashSet) .hashSet =
        [(∅, {0, 1, 2}), ({1}, {0, 2}), ({0, 2}, {1}), ({0, 1, 2}, ∅), ({1}, {0, 1, 2}),
          ({0, 2}, {0, 1, 2}), ({0, 1, 2}, {1}), ({0, 1, 2}, {0, 2}), ({0, 1, 2}, {0, 1, 2})] ∧
      carriedPairs (operandMap .vec) .vec = [(∅, {0, 1, 2}), ({0, 1}, {2}), ({0, 1, 2}, ∅)] := by
  decide +kernel

/-- **The words the receiving program reads for these descendants**: the bag words
`[0,0,0,1,1,1]`, `[1,0,1,1]`, `[0,1,0,1,1]`, `[1,1,1]` and the vector words `[0,3]`, `[2,1]`,
`[3]`, which the transporter returns for the source derivations once it reduces the template's
redex before ordering the receiving members. -/
theorem operand_words :
    Packing.receives .hashBag [.group, .group] {0, 1, 2} [0, 0, 0, 1, 1, 1] =
        some [∅, {0, 1, 2}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1, 2} [1, 0, 1, 1] = some [{0, 2}, {1}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1, 2} [0, 1, 0, 1, 1] = some [{1}, {0, 2}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1, 2} [1, 1, 1] = some [{0, 1, 2}, ∅] ∧
      Packing.receives .vec [.group, .group] {0, 1, 2} [0, 3] = some [∅, {0, 1, 2}] ∧
      Packing.receives .vec [.group, .group] {0, 1, 2} [2, 1] = some [{0, 1}, {2}] ∧
      Packing.receives .vec [.group, .group] {0, 1, 2} [3] = some [{0, 1, 2}, ∅] := by
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have empty : positions (∅ : Pool) = [] := by simp [positions]
  have p02 : positions ({0, 2} : Pool) = [0, 2] := by simp [positions, Finset.sort_insert]
  have s0 : CollectionSelections.segment {0, 1, 2} 0 = ⟨∅, {0, 1, 2}⟩ := by
    simp [CollectionSelections.segment, sorted_three]
  have s2 : CollectionSelections.segment {0, 1, 2} 2 = ⟨{0, 1}, {2}⟩ := by
    simp [CollectionSelections.segment, sorted_three]
  have s3 : CollectionSelections.segment {0, 1, 2} 3 = ⟨{0, 1, 2}, ∅⟩ := by
    simp [CollectionSelections.segment, sorted_three]
  have r2 : CollectionSelections.segment {2} 1 = ⟨{2}, ∅⟩ := by
    simp [CollectionSelections.segment, single]
  have r0 : CollectionSelections.segment ∅ 0 = ⟨∅, ∅⟩ := by
    simp [CollectionSelections.segment, empty]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4
    simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, assign, sorted_three, single, empty, p02,
      Split.choices, Split.add, guard]
  all_goals simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy,
    Search.stop, atField, field, allGroups, segments, Search.index, s0, s2, s3, r2, r0]

/-- **The set words the receiving program reads for the 9 descendants** (`operand_descendants`),
in the order of the source words `(choose 0 0 1 1)` … `(choose 2 2 1 1)`; the digit `2` marks a
member that the first field picks and leaves for the second. -/
theorem operand_set_words :
    Packing.receives .hashSet [.group, .group] {0, 1, 2} [0, 0, 0, 1, 1, 1] = some [∅, {0, 1, 2}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [1, 0, 1, 1] = some [{0, 2}, {1}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [2, 0, 2, 1, 1, 1] =
        some [{0, 2}, {0, 1, 2}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [0, 1, 0, 1, 1] = some [{1}, {0, 2}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [1, 1, 1] = some [{0, 1, 2}, ∅] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [2, 1, 2, 1, 1] =
        some [{0, 1, 2}, {0, 2}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [0, 2, 0, 1, 1, 1] =
        some [{1}, {0, 1, 2}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [1, 2, 1, 1] = some [{0, 1, 2}, {1}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1, 2} [2, 2, 2, 1, 1, 1] =
        some [{0, 1, 2}, {0, 1, 2}] := by
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have empty : positions (∅ : Pool) = [] := by simp [positions]
  have p02 : positions ({0, 2} : Pool) = [0, 2] := by simp [positions, Finset.sort_insert]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, assign, sorted_three, p02, single, empty, Split.choices,
      Split.add, Split.action, guard]

/-- **Member fields do not fit the expansion**, a counterfactual case of the member-field
condition. No declaration pairs member fields with a folding reception: `declaredFields` reads a
field as a member only under a reception without an algebra. Paired with the folding bag here, the
forward selection's `y` would receive the two positions `{1, 2}` that come from `B`, and the
carried derivation is not valid. Under the declared reception without an algebra, `B`'s image
`Items(A, Done)` is one member, and the member fields fit (the last conjunct). -/
theorem members_refused :
    (observe .hashBag [.member, .member] forward).Valid ∧
      ¬ (expansion .hashBag).Fits (observe .hashBag [.member, .member] forward) ∧
      ¬ ((observe .hashBag [.member, .member] forward).along (expansion .hashBag).image).Valid ∧
      (ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates (expandAs .hashBag)) (two .hashBag)
          [constant "A", constant "B"] ⟨"Items", .hashBag, none⟩).image {1} = {1} := by
  have valid : (observe .hashBag [.member, .member] forward).Valid := by
    rw [observe_valid_iff]
    simp [Aligns, allGroups, groups, Split.covers, forward]
  have refused : ¬ (expansion .hashBag).Fits (observe .hashBag [.member, .member] forward) := by
    rintro ⟨fits, -⟩
    have h := fits _ (List.mem_singleton_self _)
    simp only [Site.Fits, forward] at h
    obtain ⟨-, second⟩ := List.forall₂_cons.mp h
    exact absurd ((List.forall₂_cons.mp second).1 rfl) (by decide +kernel)
  refine ⟨valid, refused, fun carried => refused ?_, by decide +kernel⟩
  exact (OccurrenceMap.along_valid_iff (OccurrenceMap.placed_of_places fun k hk => by
    have : k = .hashBag := by simpa [observe, Derivation.kinds, Derivation.kindsAll] using hk
    exact this ▸ (places_decisive .hashBag).1) valid).mp carried

/-- The empty occurrence map: no contribution at all. -/
def empty : OccurrenceMap := ⟨∅, id, id⟩

/-- **The empty map erases every contribution.** Member fields cannot be carried along it; group
fields are carried to the empty collection, whose fields are all empty. -/
theorem empty_erases (kind : CollType) :
    ¬ empty.Fits (observe kind [.member, .member] forward) ∧
      (observe kind [.group, .group] forward).along empty.image =
        .step [] ∅ [⟨kind, ∅, [], [.group, .group], [⟨∅, ∅⟩, ⟨∅, ∅⟩]⟩] [] := by
  refine ⟨?_, by cases kind <;> decide +kernel⟩
  rintro ⟨fits, -⟩
  have h := fits _ (List.mem_singleton_self _)
  simp only [Site.Fits, forward] at h
  exact absurd ((List.forall₂_cons.mp h).1 rfl) (by decide +kernel)

/-! ## The square -/

section Square

open Mettapedia.GSLT.Control (SyntaxAction)

/-- Identifying `B` with `A` in an application keeps its arguments in order. -/
def identifyArguments : OccurrenceMap :=
  ofAction (SyntaxAction.templates identify) pairOf [constant "B", constant "A"] arguments

/-- Packing then identifying: `Pair(B, A)` packs into `Items` of `kind`, whose positions then
identify. -/
def packThenIdentify (kind : CollType) (g : Pool) : Pool :=
  (identification kind).image ((packed kind [constant "B", constant "A"]).image g)

/-- Identifying then packing: `Pair(A, A)` packs into `Items` of `kind`. -/
def identifyThenPack (kind : CollType) (g : Pool) : Pool :=
  (packed kind [constant "A", constant "A"]).image (identifyArguments.image g)

/-- The exchange of the two positions of a collection of two. -/
def exchange (q : ℕ) : ℕ := if q = 0 then 1 else if q = 1 then 0 else q

/-- The exchange is an involution. -/
theorem exchange_exchange (q : ℕ) : exchange (exchange q) = q := by
  rcases q with _ | _ | q <;> simp [exchange]

/-- **A rival placement**: the expansion's contributions in a bag, with the positions `0` and `1`
exchanged, so that the copy of `A` that comes from `B` takes the place of `A`. -/
def rival : OccurrenceMap :=
  ⟨(expansion .hashBag).live, (expansion .hashBag).origin, exchange ∘ (expansion .hashBag).position⟩

/-- **A map whose origins are constant**: the expansion's contributions at the expansion's
positions, all coming from `A`. -/
def originless : OccurrenceMap :=
  ⟨(expansion .hashBag).live, fun _ => 0, (expansion .hashBag).position⟩

/-- The rival placement keeps contributions apart. -/
theorem rival_apart : Set.InjOn rival.position rival.live := by
  intro c hc c' hc' e
  revert c c'
  decide +kernel

/-- The originless map keeps contributions apart. -/
theorem originless_apart : Set.InjOn originless.position originless.live := by
  intro c hc c' hc' e
  revert c c'
  decide +kernel

/-- The empty map keeps its no contributions apart. -/
theorem empty_apart : Set.InjOn empty.position empty.live := by
  intro c hc
  simp [empty] at hc

/-- **The controls' images, read occurrence by occurrence.** The empty map gives no occurrence a
position; the rival placement gives `A` the position `1` and `B` the positions `0, 2`; the
originless map gives `A` all three positions and `B` none. -/
theorem controls_read :
    empty.image = readImage [∅, ∅] ∧ rival.image = readImage [{1}, {0, 2}] ∧
      originless.image = readImage [{0, 1, 2}, ∅] := by
  have maps : empty.Maps (Finset.range 2) ∧ rival.Maps (Finset.range 2) ∧
      originless.Maps (Finset.range 2) := by
    unfold OccurrenceMap.Maps
    decide +kernel
  have singles : (List.range 2).map (fun i => empty.image {i}) = [∅, ∅] ∧
      (List.range 2).map (fun i => rival.image {i}) = [{1}, {0, 2}] ∧
      (List.range 2).map (fun i => originless.image {i}) = [{0, 1, 2}, ∅] := by
    decide +kernel
  exact ⟨singles.1 ▸ OccurrenceMap.image_eq_readImage maps.1,
    singles.2.1 ▸ OccurrenceMap.image_eq_readImage maps.2.1,
    singles.2.2 ▸ OccurrenceMap.image_eq_readImage maps.2.2⟩

/-- **The square, position by position.** On a bag, packing `Pair(B, A)` and then identifying
gives `Observe`'s `x` (the argument `B`) position `1`, while identifying and then packing gives it
position `0`: the selections read by `[0,1,1]` and by `[1,0,1]`. On every part of the arguments
the two routes differ by exchanging the two positions, which hold the same member `A`. On a set
and on a vector the two routes agree. -/
theorem square :
    packThenIdentify .hashBag {0} = {1} ∧ packThenIdentify .hashBag {1} = {0} ∧
    identifyThenPack .hashBag {0} = {0} ∧ identifyThenPack .hashBag {1} = {1} ∧
    (∀ g ∈ ({0, 1} : Pool).powerset,
      packThenIdentify .hashBag g = (identifyThenPack .hashBag g).image exchange) ∧
    (∀ g ∈ ({0, 1} : Pool).powerset, packThenIdentify .hashSet g = identifyThenPack .hashSet g) ∧
    (∀ g ∈ ({0, 1} : Pool).powerset, packThenIdentify .vec g = identifyThenPack .vec g) := by
  decide +kernel

theorem routes_maps :
    (packed .hashBag [constant "B", constant "A"]).Maps {0, 1} ∧
      identifyArguments.Maps {0, 1} := by
  constructor <;> intro c hc <;> revert c <;> decide +kernel

/-- On every pool the two routes differ by the exchange. -/
theorem routes_exchange (g : Pool) :
    packThenIdentify .hashBag g = (identifyThenPack .hashBag g).image exchange := by
  have first : packThenIdentify .hashBag g = packThenIdentify .hashBag (g ∩ {0, 1}) := by
    unfold packThenIdentify
    rw [OccurrenceMap.image_inter routes_maps.1 g]
  have second : identifyThenPack .hashBag g = identifyThenPack .hashBag (g ∩ {0, 1}) := by
    unfold identifyThenPack
    rw [OccurrenceMap.image_inter routes_maps.2 g]
  rw [first, second]
  exact square.2.2.2.2.1 _ (Finset.mem_powerset.mpr Finset.inter_subset_right)

/-- **The exchange fixes the members**: after the identification both positions hold `A`. -/
theorem exchange_fixes_members (g : Pool) :
    OccurrenceMap.held (identifiedMembers.getD · absent) (g.image exchange) =
      OccurrenceMap.held (identifiedMembers.getD · absent) g := by
  refine OccurrenceMap.held_image (fun a b e => ?_) (fun q => ?_) g
  · rw [← exchange_exchange a, e, exchange_exchange]
  · unfold exchange
    have members : identifiedMembers = [constant "A", constant "A"] := by decide +kernel
    rw [members]
    split_ifs with h0 h1
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rfl

/-- Two routes whose images differ by `σ` carry every derivation to derivations that differ
by `σ`. -/
theorem along_rename {F G : Pool → Pool} (σ : ℕ → ℕ) (h : ∀ g, G g = (F g).image σ)
    (t : Derivation) : t.along G = (t.along F).along (Finset.image σ) := by
  rw [Derivation.along_along]
  congr 1
  funext g
  exact h g

/-- **The square on derivations.** Along the bag, every carried derivation of one route is the
other's with its positions exchanged. -/
theorem square_derivations (t : Derivation) :
    t.along (packThenIdentify .hashBag) =
      (t.along (identifyThenPack .hashBag)).along (Finset.image exchange) :=
  along_rename exchange routes_exchange t

/-- **The exchange relates the two routes of the bag square.** It carries every derivation of one
route to the other's, with positions exchanged (`square_derivations`); it is an involution, so it
carries the second route's derivation back to the first's; and it fixes the members, both
positions holding `A` (`exchange_fixes_members`): the two carried derivations replay to the same
endpoint and differ only in provenance (`square_obstruction`). -/
theorem square_two_cell :
    (∀ t : Derivation, t.along (packThenIdentify .hashBag) =
        (t.along (identifyThenPack .hashBag)).along (Finset.image exchange)) ∧
      (∀ q, exchange (exchange q) = q) ∧
      (∀ t : Derivation, (t.along (packThenIdentify .hashBag)).along (Finset.image exchange) =
        t.along (identifyThenPack .hashBag)) ∧
      ∀ g : Pool, OccurrenceMap.held (identifiedMembers.getD · absent) (g.image exchange) =
        OccurrenceMap.held (identifiedMembers.getD · absent) g := by
  refine ⟨square_derivations, exchange_exchange, fun t => ?_, exchange_fixes_members⟩
  rw [Derivation.along_along]
  congr 1
  funext g
  rw [Function.comp_apply, routes_exchange, Finset.image_image]
  have : exchange ∘ exchange = id := funext exchange_exchange
  rw [this, Finset.image_id]

/-- **The exact obstruction.** On the bag the two routes carry `Observe` to different
derivations, which differ only by the exchange of the two copies of `A`. -/
theorem square_obstruction :
    (observe .hashBag [.group, .group] forward).along (packThenIdentify .hashBag) ≠
      (observe .hashBag [.group, .group] forward).along (identifyThenPack .hashBag) := by
  decide +kernel

/-- **On a set and on a vector the square commutes on derivations**: the two routes carry every
derivation to the same derivation. -/
theorem square_agrees (kind : CollType) (hk : kind ≠ .hashBag) (t : Derivation) :
    t.along (packThenIdentify kind) = t.along (identifyThenPack kind) := by
  have maps : (packed kind [constant "B", constant "A"]).Maps {0, 1} ∧
      identifyArguments.Maps {0, 1} := by
    constructor <;> intro c hc <;> revert c <;> cases kind <;> decide +kernel
  congr 1
  funext g
  have first : packThenIdentify kind g = packThenIdentify kind (g ∩ {0, 1}) := by
    unfold packThenIdentify
    rw [OccurrenceMap.image_inter maps.1 g]
  have second : identifyThenPack kind g = identifyThenPack kind (g ∩ {0, 1}) := by
    unfold identifyThenPack
    rw [OccurrenceMap.image_inter maps.2 g]
  rw [first, second]
  have sub : g ∩ {0, 1} ∈ ({0, 1} : Pool).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  cases kind with
  | hashBag => exact absurd rfl hk
  | hashSet => exact square.2.2.2.2.2.1 _ sub
  | vec => exact square.2.2.2.2.2.2 _ sub

end Square

/-! ## When the square commutes -/

section Stable

open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (lexLe lexLe_refl lexLe_trans lexLe_antisymm
  lexLe_total)
open CollectionSelections.StableOrder

/-- Keys of members, linearly ordered by `lexLe`. -/
def Key : Type := List ℕ

instance : LinearOrder Key where
  le a b := lexLe a b = true
  le_refl := lexLe_refl
  le_trans a b c := lexLe_trans a b c
  le_antisymm a b := lexLe_antisymm a b
  le_total a b := lexLe_total a b
  toDecidableLE a b := inferInstanceAs (Decidable (lexLe a b = true))

/-- A key function, read as linearly ordered keys. -/
def keyOf (key : ℕ → List ℕ) : ℕ → Key := key

/-- Insertion sort by keys ranks the occurrences by key, ties by their previous order. -/
theorem rank_insertion (key : ℕ → Key) {xs : List ℕ} (nd : xs.Nodup) :
    Ranked xs.toFinset key (number xs) (number (xs.insertionSort fun i j => key i ≤ key j)) := by
  let r : ℕ → ℕ → Prop := fun i j => key i ≤ key j
  have : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h g => le_trans h g⟩
  let ys := xs.insertionSort r
  have perm : ys.Perm xs := List.perm_insertionSort r xs
  have sorted : ys.Pairwise r := List.pairwise_insertionSort r xs
  have nd' : ys.Nodup := perm.nodup_iff.mpr nd
  have keep {a b : ℕ} (h : List.Sublist [a, b] xs) (le : key a ≤ key b) :
      number ys a < number ys b :=
    lt_of_sublist nd' (List.pair_sublist_insertionSort (r := r) le h)
  have compare {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (lt : key a < key b) :
      number ys a < number ys b := by
    rcases lt_trichotomy (number ys a) (number ys b) with h | h | h
    · exact h
    · have same := (number_dense nd').1 (List.mem_toFinset.mpr (perm.mem_iff.mpr ha))
        (List.mem_toFinset.mpr (perm.mem_iff.mpr hb)) h
      exact (lt.ne (congrArg key same)).elim
    · have wrong := sublist_of_lt (perm.mem_iff.mpr hb) (perm.mem_iff.mpr ha) h
      exact (lt.not_ge (sorted.forall_sublist wrong)).elim
  intro i hi j hj
  have a := List.mem_toFinset.mp hi
  have b := List.mem_toFinset.mp hj
  constructor
  · intro lt
    have le := sorted.forall_sublist (sublist_of_lt (perm.mem_iff.mpr a) (perm.mem_iff.mpr b) lt)
    rcases le.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ⟨h, lt_of_not_ge ?_⟩
      intro back
      rcases back.lt_or_eq with rev | eq
      · exact lt.not_ge (keep (sublist_of_lt b a rev) h.ge).le
      · have same : j = i := (number_dense nd).1 hj hi eq
        exact (lt.ne (congrArg (number ys) same.symm))
  · rintro (lt | ⟨eq, lt⟩)
    · exact compare a b lt
    · exact keep (sublist_of_lt a b lt) eq.le

theorem bagOrder_eq (key : ℕ → List ℕ) (n : ℕ) :
    bagOrder key n = (List.range n).insertionSort fun i j => keyOf key i ≤ keyOf key j := by
  have h := sortBy_eq (fun i j => keyOf key i ≤ keyOf key j) (List.range n)
  unfold bagOrder
  rw [← h]
  rfl

/-- **The receiving bag placement is the stable sort**: it ranks the occurrences by their keys,
ties in source order. -/
theorem bag_ranked (key : ℕ → List ℕ) (n : ℕ) :
    Ranked (Finset.range n) (keyOf key) id (placement .hashBag key n).position := by
  have positions_range : positions (Finset.range n) = List.range n := Finset.sort_range n
  have nd : (positions (Finset.range n)).Nodup := Finset.sort_nodup ..
  have r := rank_insertion (keyOf key) nd
  rw [show (positions (Finset.range n)).toFinset = Finset.range n by
    rw [positions_range]; ext k; simp] at r
  intro i hi j hj
  change (bagOrder key n).idxOf i < (bagOrder key n).idxOf j ↔ _
  rw [bagOrder_eq, ← positions_range]
  refine (r i hi j hj).trans ?_
  rw [number_original hi hj]
  rfl

theorem bag_dense (key : ℕ → List ℕ) (n : ℕ) :
    Dense (Finset.range n) (placement .hashBag key n).position := by
  have full := number_dense ((bagOrder_perm key n).nodup_iff.mpr List.nodup_range)
  rw [bagOrder_finset] at full
  exact full

/-- **When the square commutes, by positions.** In a bag of `n` occurrences, placing the members
by keys `first`, then placing the result again by keys `second` read at the placed positions, puts
every occurrence where placing directly by the composite keys does, exactly when no two
occurrences that the second keys tie were placed by the first keys against their source order.
This is `StableOrder.direct_iff` applied to the bag placement (`bag_ranked`, `bag_dense`), for the
positions `Finset.range n`; `square_words_iff` states the square for proof words on any pool. -/
theorem square_iff (first second : ℕ → List ℕ) (n : ℕ) :
    Set.EqOn ((placement .hashBag second n).position ∘ (placement .hashBag first n).position)
        (placement .hashBag (second ∘ (placement .hashBag first n).position) n).position
        ↑(Finset.range n) ↔
      NoInversion (Finset.range n) (keyOf first)
        (keyOf (second ∘ (placement .hashBag first n).position)) := by
  have dense := bag_dense first n
  have onto : (Finset.range n).image (placement .hashBag first n).position = Finset.range n := by
    rw [dense.2, Finset.card_range]
  have into (i : ℕ) (hi : i ∈ Finset.range n) :
      (placement .hashBag first n).position i ∈ Finset.range n :=
    onto ▸ Finset.mem_image_of_mem _ hi
  have two : Ranked (Finset.range n) (keyOf (second ∘ (placement .hashBag first n).position))
      (placement .hashBag first n).position
      ((placement .hashBag second n).position ∘ (placement .hashBag first n).position) :=
    fun i hi j hj => bag_ranked second n _ (into i hi) _ (into j hj)
  have later : Dense ((Finset.range n).image (placement .hashBag first n).position)
      (placement .hashBag second n).position := by
    rw [onto]
    exact bag_dense second n
  exact direct_iff (bag_ranked first n) two (bag_ranked _ n) (dense.comp later) (bag_dense _ n)

/-- **The square commutes when the later stage keeps the members apart.** -/
theorem square_of_injOn (first second : ℕ → List ℕ) (n : ℕ)
    (apart : Set.InjOn (second ∘ (placement .hashBag first n).position) ↑(Finset.range n)) :
    Set.EqOn ((placement .hashBag second n).position ∘ (placement .hashBag first n).position)
      (placement .hashBag (second ∘ (placement .hashBag first n).position) n).position
      ↑(Finset.range n) :=
  (square_iff first second n).mpr fun _ hi _ hj lt tie => absurd (apart hi hj tie) lt.ne

/-- **The square fails at a pair that the first stage inverts and the later stage ties.** -/
theorem square_fails (first second : ℕ → List ℕ) (n : ℕ) {i j : ℕ} (hi : i ∈ Finset.range n)
    (hj : j ∈ Finset.range n) (lt : i < j)
    (tie : second ((placement .hashBag first n).position i) =
      second ((placement .hashBag first n).position j))
    (reversed : keyOf first j < keyOf first i) :
    ¬ Set.EqOn ((placement .hashBag second n).position ∘ (placement .hashBag first n).position)
      (placement .hashBag (second ∘ (placement .hashBag first n).position) n).position
      ↑(Finset.range n) := fun h =>
  absurd ((square_iff first second n).mp h i hi j hj lt tie) (not_le.mpr reversed)

/-- **The receiving bag placement is the stable placement** `StableOrder.plan` on every
occurrence: both rank the occurrences by their keys, ties in source order, and both are dense. -/
theorem placement_eq_plan (key : ℕ → List ℕ) (n : ℕ) :
    Set.EqOn (placement .hashBag key n).position (plan (Finset.range n) (keyOf key)).position
      ↑(Finset.range n) :=
  (direct_iff (first := fun _ : ℕ => ()) (fun _ _ _ _ => by simp) (bag_ranked key n)
    (rank_initial _ _) (bag_dense key n) (plan_dense _ _)).mpr fun _ _ _ _ _ _ => le_rfl

/-- The receiving bag placement translates every proof word as the stable placement does. -/
theorem placement_translate (key : ℕ → List ℕ) (n : ℕ) (closed : Bool) (fs : List Field)
    (ds : Word) :
    (placement .hashBag key n).translate .hashBag closed fs (Finset.range n) ds =
      (plan (Finset.range n) (keyOf key)).translate .hashBag closed fs (Finset.range n) ds :=
  (addresses_iff (bag_dense key n) (plan_dense _ _)).mpr (placement_eq_plan key n) closed fs ds

/-- **When the square commutes, for proof words on any pool.** Translating every proof word of a
pool along the stable placement by keys `first`, then along the stable placement of its image by
keys `second`, agrees with translating it along the stable placement by the composite keys exactly
when no two occurrences that the composite keys tie were placed by `first` against their source
order. This is `StableOrder.compose_iff` at the keys of members; on `Finset.range n` the receiving
bag placement is that stable placement (`placement_translate`). -/
theorem square_words_iff (p : Pool) (first second : ℕ → Key) :
    (∀ closed fs ds,
      ((plan p first).translate .hashBag closed fs p ds).bind
          ((plan ((plan p first).pool p) second).translate .hashBag closed fs
            ((plan p first).pool p)) =
        (plan p (second ∘ (plan p first).position)).translate .hashBag closed fs p ds) ↔
      NoInversion p first (second ∘ (plan p first).position) :=
  compose_iff p first second

/-- A later stage that keeps the first stage's members apart ties no pair. -/
theorem noInversion_of_injOn {p : Pool} {first second : ℕ → Key}
    (inj : Set.InjOn second ↑((plan p first).pool p)) :
    NoInversion p first (second ∘ (plan p first).position) := by
  intro i hi j hj lt tie
  have same := inj (Finset.mem_coe.mpr ((plan p first).into hi))
    (Finset.mem_coe.mpr ((plan p first).into hj)) tie
  exact absurd ((plan_dense p first).1 hi hj same) (Nat.ne_of_lt lt)

/-- **The word square commutes when the later stage keeps the members apart.** -/
theorem square_words_of_injOn {p : Pool} {first second : ℕ → Key}
    (inj : Set.InjOn second ↑((plan p first).pool p)) (closed : Bool) (fs : List Field)
    (ds : Word) :
    ((plan p first).translate .hashBag closed fs p ds).bind
        ((plan ((plan p first).pool p) second).translate .hashBag closed fs
          ((plan p first).pool p)) =
      (plan p (second ∘ (plan p first).position)).translate .hashBag closed fs p ds :=
  (square_words_iff p first second).mpr (noInversion_of_injOn inj) closed fs ds

/-- **The word square fails at a pair that the first stage inverts and the later stage ties**:
some proof word is translated differently stage by stage and along the composite. -/
theorem square_words_fails {p : Pool} {first second : ℕ → Key} {i j : ℕ} (hi : i ∈ p)
    (hj : j ∈ p) (lt : i < j)
    (tie : second ((plan p first).position i) = second ((plan p first).position j))
    (reversed : first j < first i) :
    ¬ ∀ closed fs ds,
      ((plan p first).translate .hashBag closed fs p ds).bind
          ((plan ((plan p first).pool p) second).translate .hashBag closed fs
            ((plan p first).pool p)) =
        (plan p (second ∘ (plan p first).position)).translate .hashBag closed fs p ds := fun h =>
  absurd ((square_words_iff p first second).mp h i hi j hj lt tie) (not_le.mpr reversed)

/-- The keys of members, as a collection with no binders around it reads them. -/
def keys (members : List Pattern) (c : ℕ) : List ℕ := ckey 0 0 (members.getD c absent)

/-- **The decisive square, by the condition.** Packing `Pair(B, A)` places `B` after `A`, against
source order, and the identification ties them: the square fails (`square_fails`), as
`square_obstruction` shows on `Observe`. Packing `Pair(A, B)` inverts nothing, so the square
commutes, on every part of the arguments. The routes are those of `square`: the packing places by
the keys of its members, and the identification by the keys of the identified members read at
the packed positions. -/
theorem square_condition :
    (∀ i ∈ ({0, 1} : Pool), (packed .hashBag [constant "B", constant "A"]).position i =
        (placement .hashBag (keys [constant "B", constant "A"]) 2).position i) ∧
      (∀ i ∈ ({0, 1} : Pool), (identification .hashBag).position i =
        (placement .hashBag (keys [constant "A", constant "A"]) 2).position i) ∧
      ¬ NoInversion (Finset.range 2) (keyOf (keys [constant "B", constant "A"]))
        (keyOf (keys [constant "A", constant "A"] ∘
          (placement .hashBag (keys [constant "B", constant "A"]) 2).position)) ∧
      NoInversion (Finset.range 2) (keyOf (keys [constant "A", constant "B"]))
        (keyOf (keys [constant "A", constant "A"] ∘
          (placement .hashBag (keys [constant "A", constant "B"]) 2).position)) ∧
      ∀ g ∈ ({0, 1} : Pool).powerset,
        (identification .hashBag).image ((packed .hashBag [constant "A", constant "B"]).image g) =
          (packed .hashBag [constant "A", constant "A"]).image
            ((ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates identify) pairOf
              [constant "A", constant "B"] arguments).image g) := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_, ?_, by decide +kernel⟩
  · have := h 0 (by decide) 1 (by decide) (by decide) (by decide +kernel)
    revert this
    decide +kernel
  · intro i hi j hj lt _
    revert i j
    decide +kernel

end Stable

/-! ## Acceptance by the target checkers -/

section Acceptance

open _root_.CategoryTheory
open Mettapedia.GSLT.Control (SyntaxAction)
open CollectionSelections.Descent (Alignment Matching)
open AuthoredCompilation.Family (Stage)
open AuthoredCompilation.Family.MapReplay.Checked (Reading Related push pushed)
open AuthoredCompilation.Family.Conversion (supported Observed)
open AuthoredStages.Interpretations (Object Evidence replayed send sent boundaries)
open AuthoredStages.Structural (Event)
open CollectionSelections.Descent.Alignment.Templates.Events (Projects projects_iff)

/-- The positions of a pool. -/
abbrev Slot (p : Pool) := {x // x ∈ p}

/-- Proofs at the occurrences of a collection, each at its own position. -/
def atOccurrences {p : Pool} {E : Type} (child : Slot p → E) : Matching (Slot p) (Slot p) E :=
  ⟨Equiv.refl _, child⟩

namespace OccurrenceMap

variable (φ : OccurrenceMap)

/-- **The origin relation as an alignment**: each contribution pairs the occurrence it comes from
with the position the receiving collection gives it. -/
def alignment {p : Pool} (maps : φ.Maps p) :
    Alignment (Slot p) (Slot p) (Slot φ.pool) (Slot φ.pool) where
  Use := Slot φ.live
  pat c := ⟨φ.origin c, maps c c.2⟩
  subj c := ⟨φ.origin c, maps c c.2⟩
  left c := ⟨φ.position c, Finset.mem_image_of_mem _ c.2⟩
  right c := ⟨φ.position c, Finset.mem_image_of_mem _ c.2⟩
  patterns := fun ⟨q, hq⟩ => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨⟨c, hc⟩, rfl⟩
  subjects := fun ⟨q, hq⟩ => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨⟨c, hc⟩, rfl⟩

variable {φ}

/-- **The origin relation fits a transport exactly when contributions placed together agree**:
the alignment always keeps the source positions and the receiving permutation, so only the
agreement of proofs that meet remains. -/
theorem fits_iff {A C : Type} (see : A → C) {p : Pool} (maps : φ.Maps p) (child : Slot p → A) :
    (φ.alignment maps).Fits see (atOccurrences child) ↔
      ∀ c (hc : c ∈ φ.live) c' (hc' : c' ∈ φ.live), φ.position c = φ.position c' →
        see (child ⟨φ.origin c, maps c hc⟩) = see (child ⟨φ.origin c', maps c' hc'⟩) := by
  constructor
  · rintro ⟨-, -, agree⟩ c hc c' hc' e
    exact agree ⟨c, hc⟩ ⟨c', hc'⟩ (Subtype.ext e)
  · intro h
    exact ⟨fun _ => rfl, fun _ _ => Iff.rfl,
      fun x y e => h x.1 x.2 y.1 y.2 (congrArg Subtype.val e)⟩

/-- **Consecutive origin relations always join**: what the first places at a position is what the
second reads there. -/
theorem alignment_joins {ψ : OccurrenceMap} {p : Pool} (maps : φ.Maps p) (next : ψ.Maps φ.pool) :
    (φ.alignment maps).Joins (ψ.alignment next) :=
  fun _ _ e => e

/-- **Acceptance of the origin relation**, for a transport of proofs whose relation is read through
a carried proof: receiving proofs, one at each receiving position and each related to the proof at
the origin of every contribution placed there, exist exactly when the carried proofs of
contributions placed together agree. -/
theorem sends_iff {A B C : Type} {R : A → B → Prop} (carry : A → B) (see : B → C)
    (law : ∀ x y, R x y ↔ see (carry x) = see y) {p : Pool} (maps : φ.Maps p)
    (child : Slot p → A) :
    (∃ v, (φ.alignment maps).Sends R (atOccurrences child) v) ↔
      ∀ c (hc : c ∈ φ.live) c' (hc' : c' ∈ φ.live), φ.position c = φ.position c' →
        see (carry (child ⟨φ.origin c, maps c hc⟩)) =
          see (carry (child ⟨φ.origin c', maps c' hc'⟩)) := by
  rw [Alignment.exists_iff _ carry see law, fits_iff]
  rfl

end OccurrenceMap

/-- **The occurrence map of a stage arrow** at a term with template `t` and members `σ`, received
by a collection of `r`: the arrow renames symbols (`SyntaxAction.symbolic`). -/
def ofArrow {X Y : Stage} (a : X ⟶ Y) (t : Pattern) (σ : List Pattern) (r : Reception) :
    OccurrenceMap :=
  ofAction (SyntaxAction.symbolic a.syntaxMap.symbols) t σ r

/-- **The occurrence map of an authored interpretation**: its action on terms is a template action
(`naturalAction`), which interprets operations by expressions, renames symbols and permutes
fields. -/
def ofInterpretation {X Y : Object} (a : X ⟶ Y) (t : Pattern) (σ : List Pattern)
    (r : Reception) : OccurrenceMap :=
  ofAction (AuthoredStages.Signature.naturalAction a.property) t σ r

/-- An authored interpretation that interprets `B` by `Items(A, Done)` has the occurrence map of
the expansion. -/
theorem ofInterpretation_expansion {X Y : Object} (a : X ⟶ Y) (kind : CollType)
    (same : a.val.term = Mettapedia.GSLT.Control.OperatorTemplates.term (expandAs kind)) :
    ofInterpretation a (two kind) [constant "A", constant "B"] (items kind) = expansion kind :=
  ofAction_congr _ _ same _ _ _

/-- **A stage arrow keeps the shape of every term.** It renames symbols: an application stays an
application with as many arguments, a collection a collection of its kind and length. -/
theorem stage_keeps_shape {X Y : Stage} (f : X ⟶ Y) :
    (∀ c args, ∃ c', f.syntaxMap.term (.apply c args) = .apply c' (args.map f.syntaxMap.term)) ∧
      ∀ k xs rest, f.syntaxMap.term (.collection k xs rest) =
        .collection k (xs.map f.syntaxMap.term) rest :=
  ⟨fun c args => ⟨f.syntaxMap.symbols.constructor c, by
      simp [LanguageDef.SchematicTransport.PresentationMap.term, LanguageDef.mapPattern,
        LanguageDef.mapPatternList_eq_map]⟩,
    fun k xs rest => by simp [LanguageDef.SchematicTransport.PresentationMap.term,
      LanguageDef.mapPattern, LanguageDef.mapPatternList_eq_map]⟩

/-- The shape of a term: the term with its constructor names forgotten. It keeps variables,
binders, collection kinds and the number and order of arguments and members. -/
def skeleton : Pattern → Pattern := LanguageDef.mapPattern ⟨id, fun _ => "", id, id, id⟩

/-- Renaming reads only the constructor names. -/
theorem mapPattern_congr {a b : LanguageDef.LanguageDefSymbolMap}
    (h : a.constructor = b.constructor) (t : Pattern) :
    LanguageDef.mapPattern a t = LanguageDef.mapPattern b t := by
  induction t using Pattern.inductionOn with
  | hbvar index => simp [LanguageDef.mapPattern]
  | hfvar name => simp [LanguageDef.mapPattern]
  | happly c args ih =>
    simp only [LanguageDef.mapPattern, LanguageDef.mapPatternList_eq_map, h]
    congr 1
    exact List.map_congr_left ih
  | hlambda binder body ih =>
    simp only [LanguageDef.mapPattern]
    rw [ih]
  | hmultiLambda arity binders body ih =>
    simp only [LanguageDef.mapPattern]
    rw [ih]
  | hsubst body replacement ih ih' =>
    simp only [LanguageDef.mapPattern]
    rw [ih, ih']
  | hcollection k xs rest ih =>
    simp only [LanguageDef.mapPattern, LanguageDef.mapPatternList_eq_map]
    congr 1
    exact List.map_congr_left ih

/-- A renaming keeps the shape. -/
theorem skeleton_map (s : LanguageDef.LanguageDefSymbolMap) (t : Pattern) :
    skeleton (LanguageDef.mapPattern s t) = skeleton t := by
  unfold skeleton
  rw [← LanguageDef.mapPattern_comp]
  apply mapPattern_congr
  rfl

/-- **Checked records keep the shape of their subjects.** A stage arrow renames symbols
(`stage_keeps_shape`), and a record related along it to a record about `s` is about the renamed
`s` (the input clause of `Related`). -/
theorem stage_keeps_skeleton {X Y : Stage} (f : X ⟶ Y) {x : Reading X} {y : Reading Y}
    (related : Related f x y) : skeleton y.input = skeleton x.input := by
  rw [related.2.1]
  exact skeleton_map _ _

/-- **Checked records cannot follow a map that changes the shape of a term**: along every stage
arrow, no record related to a record about `s` is about a term of another shape. -/
theorem stage_cannot_expand {X Y : Stage} (f : X ⟶ Y) {x : Reading X} {y : Reading Y}
    (related : Related f x y) {s t : Pattern} (hx : x.input = s)
    (changed : skeleton t ≠ skeleton s) : y.input ≠ t := fun hy =>
  changed (hy ▸ hx ▸ stage_keeps_skeleton f related)

/-- The expansion changes the number of members, and every packing turns an application into a
collection: checked records follow neither (`stage_cannot_expand`). -/
theorem decisive_change_shape :
    skeleton (.apply "Expose" [itemsOf .hashBag [constant "A", constant "A", constant "Done"]]) ≠
        skeleton (.apply "Expose" [itemsOf .hashBag [constant "A", constant "B"]]) ∧
      ∀ k xs, skeleton (.apply "Expose" [itemsOf k xs]) ≠
        skeleton (.apply "Expose" [.apply "Pair" [constant "B", constant "A"]]) := by
  refine ⟨by decide +kernel, fun k xs => ?_⟩
  simp [skeleton, LanguageDef.mapPattern, LanguageDef.mapPatternList_eq_map, itemsOf, constant]

namespace OccurrenceMap

variable {φ : OccurrenceMap}

/-- **A merge refuses proofs that disagree.** If two contributions land at one position and the
proofs at their origins differ after transport, no receiving proofs exist. -/
theorem merge_refused {A B C : Type} {R : A → B → Prop} (carry : A → B) (see : B → C)
    (law : ∀ x y, R x y ↔ see (carry x) = see y) {p : Pool} (maps : φ.Maps p)
    (child : Slot p → A) {c c' : ℕ} (hc : c ∈ φ.live) (hc' : c' ∈ φ.live)
    (merged : φ.position c = φ.position c') {a a' : Slot p} (ha : φ.origin c = a.val)
    (ha' : φ.origin c' = a'.val) (differ : see (carry (child a)) ≠ see (carry (child a'))) :
    ¬ ∃ v, (φ.alignment maps).Sends R (atOccurrences child) v := fun h => differ (by
  have agree := (sends_iff carry see law maps child).mp h c hc c' hc' merged
  have e : (⟨φ.origin c, maps c hc⟩ : Slot p) = a := Subtype.ext ha
  have e' : (⟨φ.origin c', maps c' hc'⟩ : Slot p) = a' := Subtype.ext ha'
  rwa [e, e'] at agree)

/-- **A map that keeps contributions apart refuses no proofs.** -/
theorem apart_accepted {A B C : Type} {R : A → B → Prop} (carry : A → B) (see : B → C)
    (law : ∀ x y, R x y ↔ see (carry x) = see y) {p : Pool} (maps : φ.Maps p)
    (apart : Set.InjOn φ.position φ.live) (child : Slot p → A) :
    ∃ v, (φ.alignment maps).Sends R (atOccurrences child) v :=
  (sends_iff carry see law maps child).mpr fun c hc c' hc' e => by
    obtain rfl := apart hc hc' e
    rfl

end OccurrenceMap

/-- **A set refuses a merge whose proofs disagree.** After `B ↦ A` a set puts the contributions of
both occurrences at one position, so proofs that differ at the two occurrences have no receiving
proof, whatever the transport; the bag keeps one position for each and refuses none. -/
theorem set_merge_refused {A B C : Type} {R : A → B → Prop} (carry : A → B) (see : B → C)
    (law : ∀ x y, R x y ↔ see (carry x) = see y) :
    (∀ child : Slot (Finset.range (SyntaxAction.Occurrences.live (two .hashSet)).length) → A,
      see (carry (child ⟨0, by decide +kernel⟩)) ≠ see (carry (child ⟨1, by decide +kernel⟩)) →
      ¬ ∃ v, ((identification .hashSet).alignment (ofAction_maps _ _ _ _)).Sends R
        (atOccurrences child) v) ∧
    ∀ child : Slot (Finset.range (SyntaxAction.Occurrences.live (two .hashBag)).length) → A,
      ∃ v, ((identification .hashBag).alignment (ofAction_maps _ _ _ _)).Sends R
        (atOccurrences child) v := by
  exact ⟨fun child differ => OccurrenceMap.merge_refused carry see law _ child
    (c := 0) (c' := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) differ,
    fun child => OccurrenceMap.apart_accepted carry see law _
      (fun c hc c' hc' e => ofAction_apart _ _ _ (r := items .hashBag) (by decide) hc hc' e) child⟩

end Acceptance

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Descent
