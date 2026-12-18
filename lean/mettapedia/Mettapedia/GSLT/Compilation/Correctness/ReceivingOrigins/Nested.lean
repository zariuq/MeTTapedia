module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Pack

/-!
# Source derivations and their target derivations

A source derivation applies a rule whose collection site binds the fields of its pattern to source
arguments (`Occurrence`); each premise is tied to the field whose argument is its subject, as a
congruence such as `InP0 : if S ~> U then P(S,y) ~> P(U,y)` ties its premise to `S` (`Source`).

**The translation** (`target`) reads every step as a bag, in the receiving order of the outermost
application: the occurrences of a step are the outermost step's occurrences of its fields. Each
target step takes its fields from its occurrence, the members its fields receive from the
outermost application's declared contributions, and its word from the receiving placement
(`address`); each premise is tied to its parent's group of its field. Every premise is translated,
so a derivation whose premises and named fields differ in number has no carrying translation.

* `target_carries`: **the translated derivation carries**, at every depth, whenever every member
  field receives one position and each premise sits at a field of its step (`fine`). The proof is
  by induction on the source derivation; at each step the word is the only one that reads the
  groups of its fields (`Packing.receives_iff`).

The bag reading is the reception's own when the outermost reception is a folding bag; for the
well-formed derivations of that case (`NestedWords`), `fine` is exactly the condition for a
carrying target derivation to exist, and every nested word is the word of the premise's own
occurrence; for checked rule applications every step fits (`MatchingFits`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex (Order)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex.Contributions (over)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing (partition address)

/-- **A source derivation**: a rule application whose collection site binds its fields to source
arguments, and its premises, each tied to the field whose argument is its subject. -/
inductive Source where
  | step (occurrence : Occurrence) (places : List ℕ) (premises : List Source)

namespace Source

theorem inductionOn {motive : Source → Prop}
    (step : ∀ occurrence places premises, (∀ q ∈ premises, motive q) →
      motive (.step occurrence places premises)) : ∀ t : Source, motive t
  | .step occurrence places premises =>
    step occurrence places premises fun q _ => inductionOn step q
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹q ∈ premises›
  simp_wf
  omega

end Source

/-- Each member field receives one position. -/
def memberFits (fields : List Field) (groups : List Pool) : Bool :=
  fields.length == groups.length && (fields.zip groups).all fun f => f.1 != .member || f.2.card == 1

theorem memberFits_iff {fields : List Field} {groups : List Pool} :
    memberFits fields groups = true ↔
      List.Forall₂ (fun f (g : Pool) => f = .member → g.card = 1) fields groups := by
  rw [List.forall₂_iff_zip]
  simp only [memberFits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine and_congr_right fun _ => ⟨fun h {f g} hz member => ?_, fun h f hz => ?_⟩
  · rcases h (f, g) hz with no | one
    · exact absurd member no
    · exact one
  · by_cases member : f.1 = .member
    · exact .inr (h hz member)
    · exact .inl member

variable (T : Table) (root : Occurrence)

/-- The receiving positions of the outermost application. -/
abbrev size : ℕ := (root.sizes T).sum

/-- Its receiving order. -/
abbrev order : List ℕ := bagOrder (root.key T) (size T root)

/-- Its receiving placement. -/
abbrev place : Placement := placement .hashBag (root.key T) (size T root)

/-- The member each of its occurrences contributes. -/
def member (k : ℕ) : Pattern := (root.members T).getD k absent

/-- The field of a step to which an occurrence belongs: the step's occurrences start at `lo`. -/
def origin (o : Occurrence) (lo k : ℕ) : ℕ := fieldOf (o.sizes T) (k - lo)

/-- The occurrences of field `i` of a step. -/
def part (w : Pool) (o : Occurrence) (lo i : ℕ) : Pool := w.filter fun k => origin T o lo k = i

mutual

/-- **The target derivation of a source derivation** whose occurrences are the outermost step's
occurrences `w`, the first at `lo`. -/
def target (w : Pool) (lo : ℕ) : Source → Derivations.Tree Pattern
  | .step o places premises =>
    .step o.fields
      ((List.range (o.sizes T).length).map fun j => (part T w o lo j).val.map (member T root))
      (address .hashBag (place T root) w (origin T o lo) (List.range (o.sizes T).length)
        ((order T root).filter (· ∈ w)) o.fields)
      places (targetAll w lo o places premises)
termination_by structural t => t

/-- The premises, each on its field's occurrences. Every premise is translated: one beyond the
named fields is read at field `0`, and the derivation then has more premises than named fields,
which carrying rejects. -/
def targetAll (w : Pool) (lo : ℕ) (o : Occurrence) :
    List ℕ → List Source → List (Derivations.Tree Pattern)
  | is, q :: qs =>
    target (part T w o lo (is.headD 0)) (lo + ((o.sizes T).take (is.headD 0)).sum) q ::
      targetAll w lo o is.tail qs
  | _, [] => []
termination_by structural _ qs => qs

end

mutual

/-- **When the translation applies**: the fields of each step cover its occurrences, each member
field receives one position, and each premise sits at a field of its step. -/
def fine (w : Pool) (lo : ℕ) : Source → Bool
  | .step o places premises =>
    decide (∀ k ∈ w, origin T o lo k < (o.sizes T).length) &&
      memberFits o.fields
        (partition (place T root) w (origin T o lo) (List.range (o.sizes T).length)) &&
      fineAll w lo o places premises
termination_by structural t => t

def fineAll (w : Pool) (lo : ℕ) (o : Occurrence) : List ℕ → List Source → Bool
  | i :: is, q :: qs =>
    decide (i < (o.sizes T).length) && fine (part T w o lo i) (lo + ((o.sizes T).take i).sum) q &&
      fineAll w lo o is qs
  | [], [] => true
  | _, _ => false
termination_by structural _ qs => qs

end

/-! ## The translated derivation carries -/

theorem order_nodup : (order T root).Nodup := (bagOrder_perm _ _).nodup_iff.mpr List.nodup_range

theorem place_pool (s : Pool) : (place T root).pool s = s.image (place T root).position := by
  change s.image _ ∪ ∅ = _
  rw [Finset.union_empty]

/-- **The translated derivation carries**, on the receiving positions of its occurrences. -/
theorem target_carries : ∀ (t : Source) (w : Pool) (lo : ℕ), w ⊆ Finset.range (size T root) →
    fine T root w lo t = true →
    Derivations.carries .hashBag (Stages.atPosition T root) ((place T root).pool w)
      (target T root w lo t) = true := by
  intro t
  induction t using Source.inductionOn with
  | step o places premises ih =>
    intro w lo sub h
    simp only [fine, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨covered, fits⟩, rest⟩ := h
    have overEq : over w (origin T o lo) (List.range (o.sizes T).length).toFinset = w := by
      ext k
      simp only [over, Finset.mem_filter, List.mem_toFinset, List.mem_range]
      exact ⟨And.left, fun hk => ⟨hk, covered k hk⟩⟩
    have fit : (place T root).Fits .hashBag true w := by
      have whole := (Reindex.bag_order (closed := true) (order T root) (order_nodup T root)).2
      rw [bagOrder_finset] at whole
      exact whole.smaller sub
    have ordered : Order (place T root) w ((order T root).filter (· ∈ w)) := by
      constructor
      · ext k
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · exact And.right
        · intro hk
          refine ⟨?_, hk⟩
          rw [(bagOrder_perm _ _).mem_iff, List.mem_range]
          exact Finset.mem_range.mp (sub hk)
      · have base : ((order T root).map (place T root).position).Pairwise (· ≤ ·) := by
          change ((order T root).map (StableOrder.number (order T root))).Pairwise (· ≤ ·)
          rw [StableOrder.ordinals (order_nodup T root)]
          exact List.pairwise_lt_range.imp le_of_lt
        exact base.sublist (List.filter_sublist.map _)
    have read : Packing.receives .hashBag o.fields ((place T root).pool w)
        (address .hashBag (place T root) w (origin T o lo) (List.range (o.sizes T).length)
          ((order T root).filter (· ∈ w)) o.fields) =
        some (partition (place T root) w (origin T o lo) (List.range (o.sizes T).length)) := by
      have h := (Packing.receives_iff (k := .hashBag) (gs := o.fields) (m := place T root) (w := w)
        (origin := origin T o lo) (slots := List.range (o.sizes T).length)
        (order := (order T root).filter (· ∈ w))
        (ds := address .hashBag (place T root) w (origin T o lo) (List.range (o.sizes T).length)
          ((order T root).filter (· ∈ w)) o.fields)
        List.pairwise_lt_range (fun v => absurd v (by decide))
        (fun _ => by rw [overEq]; exact ordered) (by rw [overEq]; exact fit)).mpr
        ⟨memberFits_iff.mp fits, rfl⟩
      rw [overEq] at h
      exact h
    have members : (partition (place T root) w (origin T o lo)
        (List.range (o.sizes T).length)).map (fun g => g.val.map (Stages.atPosition T root)) =
        (List.range (o.sizes T).length).map fun j => (part T w o lo j).val.map (member T root) := by
      unfold partition
      rw [List.map_map]
      refine List.map_congr_left fun j _ => ?_
      exact Pack.values_at_ranks (root.key T) (size T root) (member T root) (part T w o lo j)
        ((Finset.filter_subset _ _).trans sub)
    have kids : ∀ (is : List ℕ) (qs : List Source), (∀ q ∈ qs, q ∈ premises) →
        fineAll T root w lo o is qs = true →
        Derivations.carriesAll .hashBag (Stages.atPosition T root)
          (partition (place T root) w (origin T o lo) (List.range (o.sizes T).length)) is
          (targetAll T root w lo o is qs) = true := by
      intro is
      induction is with
      | nil =>
        intro qs _ h
        cases qs with
        | nil => rfl
        | cons q qs => simp [fineAll] at h
      | cons i is ihs =>
        intro qs within h
        cases qs with
        | nil => simp [fineAll] at h
        | cons q qs =>
          simp only [fineAll, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨lt, fq⟩, frest⟩ := h
          simp only [targetAll, List.headD_cons, List.tail_cons, Derivations.carriesAll,
            Bool.and_eq_true]
          refine ⟨?_, ihs qs (fun q' hq' => within q' (List.mem_cons_of_mem _ hq')) frest⟩
          have get : (partition (place T root) w (origin T o lo)
              (List.range (o.sizes T).length))[i]? =
              some ((part T w o lo i).image (place T root).position) := by
            unfold partition
            rw [List.getElem?_map, List.getElem?_range lt]
            rfl
          rw [get, ← place_pool]
          exact ih q (within q List.mem_cons_self) (part T w o lo i) _
            ((Finset.filter_subset _ _).trans sub) fq
    simp only [target, Derivations.carries, read, members, decide_true, Bool.true_and]
    exact kids places premises (fun _ hq => hq) rest

/-- **A source derivation from the outermost application carries**, on the whole receiving pool. -/
theorem root_carries (t : Source) (h : fine T root (Finset.range (size T root)) 0 t = true) :
    Derivations.carries .hashBag (Stages.atPosition T root) (Finset.range (size T root))
      (target T root (Finset.range (size T root)) 0 t) = true := by
  have whole := target_carries T root t (Finset.range (size T root)) 0 (Finset.Subset.refl _) h
  rwa [place_pool, show (Finset.range (size T root)).image (place T root).position =
    Finset.range (size T root) from ranks_image _ _] at whole

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested
