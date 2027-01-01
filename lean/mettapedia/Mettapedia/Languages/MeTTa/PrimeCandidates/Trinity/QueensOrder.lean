module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens
public import Mettapedia.Languages.MeTTa.Relay.OpenBag
public import Mettapedia.Languages.MeTTa.Relay.RequestRanks

/-!
# Changing the order of the offered columns

A bag observer can ask both for answers and for unsolved guards. We
characterize the changes of menu invisible to all these observations.
A completed derivation can travel by its rank among equal boards.
An ordered client may already have seen a prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens

open Mettapedia.Algorithms.NQueensSummary
open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers
open MaterialOccurrence (Position)

variable {cs ds : List Int} {xs : Board} {k : Nat}

/-- The projection is taken after executing up to the first missing
guard on every branch. A waiting question includes the placed suffix. -/
def observe (w : Known Reply) (p : Search Board) : Multiset (Board ⊕ Query) :=
  (run w p).map OpenBag.project

theorem offers (w : Known Reply) (f : Int → Search Board) (cols : List Int) :
    observe w (continueWith f (pick cols)) =
      (cols : Multiset Int).bind (fun c => observe w (f c)) := by
  induction cols with
  | nil => simp [pick, continueWith, observe, run]
  | cons c cs ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, ← ih]
    simp [observe, pick, continueWith, run]

private theorem ask_congr (w : Known Reply) (q : Query) (f g : Reply q → Search Board)
    (h : ∀ a, observe w (f a) = observe w (g a)) :
    observe w (.ask q f) = observe w (.ask q g) := by
  cases e : w q with
  | none => simp [observe, run, e, OpenBag.project]
  | some a => simpa only [observe, run, e] using h a

theorem open_perm (h : cs.Perm ds) (w : Known Reply) (k : Nat) (xs : Board) :
    observe w (place cs k xs) = observe w (place ds k xs) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [place, place, offers, offers, Multiset.coe_eq_coe.mpr h]
    apply Multiset.bind_congr
    intro c _
    refine ask_congr w (c, xs) _ _ ?_
    intro a
    change Decidable (ScanSafe c xs 1) at a
    cases a with
    | isTrue _ => exact ih _
    | isFalse _ => rfl

theorem all_wait (cols : List Int) :
    observe (fun _ => none) (place cols 1 []) =
      (cols : Multiset Int).map (fun c => Sum.inr (c, [])) := by
  rw [place, offers]
  simp [observe, run, OpenBag.project]

/-- It suffices to leave the very first guard unanswered everywhere.
That single experiment separates any two different bags of offers. -/
theorem open_iff :
    (∀ w k xs, observe w (place cs k xs) = observe w (place ds k xs)) ↔ cs.Perm ds := by
  refine ⟨fun h => ?_, fun h => open_perm h⟩
  have eq := h (fun _ => none) 1 []
  rw [all_wait, all_wait] at eq
  have inj : Function.Injective (fun c : Int => (Sum.inr (c, []) : Board ⊕ Query)) := by
    intro a b same
    simpa using same
  exact Multiset.coe_eq_coe.mp (Multiset.map_injective inj eq)

/-- Each side keeps its own continuations. No equality between functions
and no reconstruction of continuations from a bag is required. -/
theorem after_reorder (h : cs.Perm ds) {w v : Known Reply} (more : Refines w v)
    (k : Nat) (xs : Board) :
    ((run w (place cs k xs)).bind (wake v)).map OpenBag.project =
      observe v (place ds k xs) := by
  rw [RetainedAnswers.resume _ (more.preserves _)]
  exact open_perm h v k xs

abbrev stream (cols : List Int) (k : Nat) (xs : Board) :=
  values scanning (place cols k xs)

theorem stream_perm (h : cs.Perm ds) (k : Nat) (xs : Board) :
    (stream cs k xs).Perm (stream ds k xs) := by
  unfold stream
  rw [operational, operational]
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [enumerateScan, enumerateScan]
    exact (h.filter (fun q => scanGuard q xs 1)).flatMap (fun q _ => ih (q :: xs))

def atBoard (P : Board → Type) (b : Board) :
    P b ≃ {r : Sigma P // r.1 = b} where
  toFun r := ⟨⟨b, r⟩, rfl⟩
  invFun := by rintro ⟨⟨_, r⟩, rfl⟩; exact r
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, r⟩, rfl⟩; rfl

def asPosition (rows : List Board) (b : Board) :
    {i : Fin rows.length // rows.get i = b} ≃ Position b rows where
  toFun i := ⟨i.val.val, List.getElem?_eq_some_iff.mpr ⟨i.val.isLt, i.property⟩⟩
  invFun i :=
    let h := List.getElem?_eq_some_iff.mp i.property
    ⟨⟨i.val, h.choose⟩, h.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restrict the ordered comparison to the fiber over a single board.
The inverse consumes a derivation and recovers its exact answer index. -/
noncomputable def atOutput (cs : List Int) (k : Nat) (xs ys : Board) :
    Position ys (stream cs k xs) ≃ Route cs k xs ys :=
  let e := Equiv.ofBijective _ (routeAt_bijective cs k xs)
  let fixed : {i : Fin (stream cs k xs).length // (stream cs k xs).get i = ys} ≃
      {r : Sigma (Route cs k xs) // r.1 = ys} :=
    e.subtypeEquiv (fun i => (congrArg (· = ys) (routeAt_board cs k xs i).symm).to_iff)
  (asPosition _ ys).symm.trans (fixed.trans (atBoard _ ys).symm)

section
-- Use the same equality decision as the generic occurrence ranking.
local instance : BEq Board := instBEqOfDecidableEq

/-- Count a board with its multiplicity. Fixing the output index lets
us restrict the position-to-proof bijection to just this board. -/
noncomputable def routeNumber (cols : List Int) (k : Nat) (xs b : Board) :
    Route cols k xs b ≃ Fin ((stream cols k xs).count b) :=
  (atOutput cols k xs b).symm.trans (RequestPaths.Rank.rank b _)

/-- A test for a fixed call, including duplicates. A permutation of
the offered columns is sufficient, but a rejected column might also
disappear without changing any of the completed derivations. -/
theorem transport_iff :
    (∀ b, Nonempty (Route cs k xs b ≃ Route ds k xs b)) ↔
      (stream cs k xs).Perm (stream ds k xs) := by
  rw [List.perm_iff_count]
  apply forall_congr'
  intro b
  let l := routeNumber cs k xs b
  let r := routeNumber ds k xs b
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr (l.symm.trans (e.trans r))
  · intro h
    exact ⟨l.trans ((finCongr h).trans r.symm)⟩

end

/-- A prefix already published must remain in place. Then the remaining
work can change order without losing or repeating any output occurrence. -/
theorem continue_iff (h : cs.Perm ds) {shown left : List Board}
    (sent : stream cs k xs = shown ++ left) :
    (∃ rest, stream ds k xs = shown ++ rest ∧ rest.Perm left) ↔
      (stream ds k xs).take shown.length = shown := by
  constructor
  · rintro ⟨rest, eq, _⟩
    rw [eq, List.take_left]
  · intro same
    have split := List.take_append_drop shown.length (stream ds k xs)
    rw [same] at split
    refine ⟨_, split.symm, (List.perm_append_left_iff shown).mp ?_⟩
    rw [split, ← sent]
    exact (stream_perm h k xs).symm

theorem visible_first :
    let cs : List Int := [1,3]
    let ds : List Int := [3,1]
    (∀ w k xs, observe w (place cs k xs) = observe w (place ds k xs)) ∧
      (∀ b, Nonempty (Route cs 1 [] b ≃ Route ds 1 [] b)) ∧
      (stream cs 1 []).take 1 ≠ (stream ds 1 []).take 1 := by
  intro cs ds
  have h : cs.Perm ds := List.Perm.swap _ _ _
  exact ⟨open_perm h, transport_iff.mpr (stream_perm h 1 []), by decide⟩

namespace Natural

open Mettapedia.TypeTheory.MaterialSets.Hypersets

noncomputable section

variable {D E F : PresentedType Nat} {us vs ws start stop : List Nat} {n : Nat}

-- Use the equality test of the generic reply ranking on this carrier.
local instance : BEq Nat := instBEqOfDecidableEq

/-- Among offers of the same column, count only the earlier copies
of this column. The presentation may change between calls. -/
def occurrenceRank (D : PresentedType Nat) (q : Nat) (us : List Nat) :
    Occurs D q us ≃ Fin (us.count q) :=
  (MaterialOccurrence.occurrence D q us).trans (RequestPaths.Rank.rank q us)

def Route.labels : {n : Nat} → {start stop : List Nat} →
    Route D us n start stop → List (Nat × Nat)
  | _, _, _, .finish => []
  | _, _, _, @Route.put _ _ _ q _ _ c _ next =>
    (q, (occurrenceRank D q us c).val) :: next.labels

theorem labels_injective :
    Function.Injective (Route.labels (D := D) (us := us) (n := n) (start := start) (stop := stop)) := by
  intro t
  induction t with
  | finish => intro u _; cases u; rfl
  | @put k q xs ys c clear next ih =>
    intro u same
    cases u with
    | @put _ q' _ _ c' clear' next' =>
      obtain ⟨first, tail⟩ := List.cons.inj same
      obtain rfl : q = q' := congrArg Prod.fst first
      obtain rfl : c = c' := (occurrenceRank D q us).injective (Fin.ext (congrArg Prod.snd first))
      obtain rfl := Subsingleton.elim clear clear'
      rw [ih tail]

/-- Every saved step needs its own rank in the receiving menu. A change
to other columns is immaterial for this particular derivation. -/
theorem transfer_iff (E : PresentedType Nat) (vs : List Nat) (t : Route D us n start stop) :
    (∃ u : Route E vs n start stop, u.labels = t.labels) ↔
      ∀ p ∈ t.labels, p.2 < vs.count p.1 := by
  induction t with
  | finish =>
    constructor
    · intro _ _ h
      cases h
    · exact fun _ => ⟨.finish, rfl⟩
  | @put k q xs ys c clear next ih =>
    rw [Route.labels, List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨u, same⟩
      cases u with
      | @put _ q' _ _ c' _ next' =>
        obtain ⟨first, tail⟩ := List.cons.inj same
        obtain rfl : q' = q := congrArg Prod.fst first
        rw [← first]
        exact ⟨(occurrenceRank E q' vs c').isLt, next', tail⟩
    · rintro ⟨enough, u, same⟩
      let i : Fin (vs.count q) := ⟨_, enough⟩
      refine ⟨.put ((occurrenceRank E q vs).symm i) clear u, ?_⟩
      simp only [Route.labels, Equiv.apply_symm_apply, same, i]

theorem rank_bound (t : Route D us n start stop) : ∀ p ∈ t.labels, p.2 < us.count p.1 :=
  (transfer_iff D us t).mp ⟨t, rfl⟩

theorem perm_transfer (h : us.Perm vs) (E : PresentedType Nat) (t : Route D us n start stop) :
    ∃ u : Route E vs n start stop, u.labels = t.labels := by
  rw [transfer_iff]
  intro p hp
  rw [← h.count_eq]
  exact rank_bound t p hp

/-- The receiving interpretation has its own occurrence trees.
The selected column and its rank determine the new witness. -/
def reorder (D E : PresentedType Nat) (h : us.Perm vs) (n : Nat) (xs ys : List Nat) :
    Route D us n xs ys ≃ Route E vs n xs ys where
  toFun t := (perm_transfer h E t).choose
  invFun u := (perm_transfer h.symm D u).choose
  left_inv t := labels_injective
    ((perm_transfer h.symm D _).choose_spec.trans (perm_transfer h E t).choose_spec)
  right_inv u := labels_injective
    ((perm_transfer h E _).choose_spec.trans (perm_transfer h.symm D u).choose_spec)

theorem reorder_labels (h : us.Perm vs) (E : PresentedType Nat) (t : Route D us n start stop) :
    (reorder D E h n start stop t).labels = t.labels := (perm_transfer h E t).choose_spec

/-- Moving through an intermediate presentation yields the same proof
as moving directly, including when a board has several derivations. -/
theorem through (a : us.Perm vs) (b : vs.Perm ws) (t : Route D us n start stop) :
    reorder E F b n start stop (reorder D E a n start stop t) =
      reorder D F (a.trans b) n start stop t := by
  apply labels_injective
  rw [reorder_labels, reorder_labels, reorder_labels]

/-- Membership of the column by itself is insufficient. -/
theorem missing_copy (D E : PresentedType Nat) :
    ∃ t : Route D [1,1,3] 1 [] [1],
      (∃ u : Route E [3,1,1] 1 [] [1], u.labels = t.labels) ∧
      ¬ ∃ u : Route E [3,1] 1 [] [1], u.labels = t.labels := by
  let i : Fin ([1,1,3].count (1 : Nat)) := ⟨1, by decide⟩
  let c := (occurrenceRank D 1 [1,1,3]).symm i
  refine ⟨.put c (.noRows 1) .finish, ?_⟩
  rw [transfer_iff, transfer_iff]
  simp only [Route.labels, c, Equiv.apply_symm_apply, i, List.forall_mem_cons]
  decide

end

end Natural

#print axioms Natural.transfer_iff
#print axioms Natural.through
#print axioms Natural.missing_copy
#print axioms open_iff
#print axioms after_reorder
#print axioms transport_iff
#print axioms continue_iff
#print axioms visible_first

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens
