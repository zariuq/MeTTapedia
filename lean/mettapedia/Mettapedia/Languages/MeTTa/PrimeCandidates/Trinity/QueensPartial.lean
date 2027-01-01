module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensObservations
public import Mettapedia.Languages.MeTTa.Relay.DemandRevision

/-!
# The three readings while guards are unanswered

The set description uses pairwise separation and the domain of the
reply table. A board can be delivered only when every move had a reply.
A question can be asked at a shorter such prefix, before testing the
proposed square. In particular a pending proposal need not be legal.

The typed computation retains the indexed route at each return and
the typed continuation at each wait. Its erasure agrees with the bag
read from a compact computation under an earlier table. Only the final
projection to the set forgets repeated occurrences.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Partial

open Mettapedia.Algorithms.NQueensSummary
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers
open Natural (decisions)
open Natural.Recorded (Table compact)

variable {cs : List Int} {xs b : Board} {k : Nat} {w : Known Reply}

/-- In chronological order, which guards have a supplied reply?
This test inspects no attack witness or solver transition. -/
def supplied (w : Known Reply) : Board → Board → Prop
  | _, [] => True
  | xs, c :: more => w (c, xs) ≠ none ∧ supplied w (c :: xs) more

/-- A geometric extension of exactly `k` rows, all covered by the table. -/
def reached (w : Known Reply) (cs : List Int) (k : Nat) (xs b : Board) : Prop :=
  Separated b ∧ ∃ more : Board, more.length = k ∧ (∀ c ∈ more, c ∈ cs) ∧
    b = more.reverse ++ xs ∧ supplied w xs more

theorem reached_zero :
    reached w cs 0 xs b ↔ Separated xs ∧ b = xs := by
  simp [reached, supplied]
  grind

theorem reached_succ :
    reached w cs (k+1) xs b ↔ ∃ c ∈ cs, w (c, xs) ≠ none ∧
      ScanSafe c xs 1 ∧ reached w cs k (c :: xs) b := by
  constructor
  · rintro ⟨sep, _ | ⟨c, more⟩, len, sub, eq, replies⟩
    · simp at len
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp sub
    have safe := (separated_cons_iff _ _).mp
      (suffix_safe more.reverse (xs := c :: xs) (eq ▸ sep))
    exact ⟨c, here, replies.1, safe.1, sep, more, by simpa using len, rest, eq, replies.2⟩
  · rintro ⟨c, here, known, _, sep, more, len, sub, eq, replies⟩
    exact ⟨sep, c :: more, by simp [len], List.forall_mem_cons.mpr ⟨here, sub⟩,
      by simpa using eq, known, replies⟩

def possible (w : Known Reply) (cs : List Int) (k : Nat) (xs : Board) : Set (Board ⊕ Query) :=
  {o | match o with
    | .inl b => reached w cs k xs b
    | .inr (c, ys) => c ∈ cs ∧ w (c, ys) = none ∧ ∃ d < k, reached w cs d xs ys}

private theorem next (o : Board ⊕ Query) (initial : Separated xs) :
    o ∈ possible w cs (k+1) xs ↔
      ∃ c ∈ cs, (w (c, xs) = none ∧ o = .inr (c, xs)) ∨
        (w (c, xs) ≠ none ∧ ScanSafe c xs 1 ∧ o ∈ possible w cs k (c :: xs)) := by
  rcases o with b | ⟨q, ys⟩
  · simpa [possible] using
      (reached_succ (w := w) (cs := cs) (k := k) (xs := xs) (b := b))
  · change (q ∈ cs ∧ w (q, ys) = none ∧ ∃ d < k+1, reached w cs d xs ys) ↔ _
    constructor
    · rintro ⟨offered, missing, _ | d, lt, path⟩
      · obtain ⟨_, rfl⟩ := reached_zero.mp path
        exact ⟨q, offered, .inl ⟨missing, rfl⟩⟩
      · obtain ⟨c, here, known, safe, rest⟩ := reached_succ.mp path
        exact ⟨c, here, .inr ⟨known, safe, offered, missing, d, Nat.lt_of_succ_lt_succ lt, rest⟩⟩
    · rintro ⟨c, here, ⟨missing, eq⟩ | ⟨known, safe, later⟩⟩
      · cases eq
        exact ⟨here, missing, 0, Nat.zero_lt_succ _, reached_zero.mpr ⟨initial, rfl⟩⟩
      · obtain ⟨offered, missing, d, lt, rest⟩ := later
        exact ⟨offered, missing, d+1, Nat.succ_lt_succ lt,
          reached_succ.mpr ⟨c, here, known, safe, rest⟩⟩

/-- Membership in the actual partial execution, even when every
guard on the next row will eventually reject. -/
theorem membership (w : Known Reply) (o : Board ⊕ Query) (initial : Separated xs) :
    o ∈ observe w (place cs k xs) ↔ o ∈ possible w cs k xs := by
  induction k generalizing xs with
  | zero =>
    rcases o with b | ⟨q, ys⟩ <;>
      simp [place, observe, run, OpenBag.project, possible, reached_zero, initial]
  | succ k ih =>
    rw [place, offers, Multiset.mem_bind, next o initial]
    simp only [Multiset.mem_coe]
    apply exists_congr
    intro c
    apply and_congr_right
    intro _
    cases e : w (c, xs) with
    | none => simp [observe, run, e, OpenBag.project]
    | some a =>
      change Decidable (ScanSafe c xs 1) at a
      cases a with
      | isFalse no => simp [observe, run, e, no]
      | isTrue yes =>
        have valid := (separated_cons_iff c xs).mpr ⟨yes, initial⟩
        simpa [observe, run, e, yes] using ih valid

abbrev Request := Call × Table
abbrev Evidence := Σ c : Call, Multiset (Branch Query Reply (Derivation c))

def derive (s : Request) : Evidence :=
  let c := s.1
  ⟨c, run (decisions s.2)
    (certify _ (place c.columns c.remaining c.board) (proveAll c.columns c.remaining c.board))⟩

def erase (ev : Evidence) : Multiset (Board ⊕ Query) :=
  (ev.2.map OpenBag.project).map (Sum.map Sigma.fst id)

theorem erasure (s : Request) :
    erase (derive s) = observe (decisions s.2) (place s.1.columns s.1.remaining s.1.board) :=
  OpenBag.forget_reasons _ _ _

/-- Any previous reply table supplies a compact record. No recertification
of a machine execution is involved in this mathematical comparison. -/
theorem revised (old : Table) (s : Request) :
    RequestFrontier.Saved.view s.2
        (compact old (place s.1.columns s.1.remaining s.1.board)) = erase (derive s) := by
  rw [erasure, Natural.Recorded.read]

def support (ev : Evidence) : Set (Board ⊕ Query) := {o | o ∈ erase ev}

def geometry (s : Request) : Set (Board ⊕ Query) :=
  possible (decisions s.2) s.1.columns s.1.remaining s.1.board

theorem agree (s : Request) : support (derive s) = geometry s := by
  ext o
  change o ∈ erase (derive s) ↔ _
  rw [erasure]
  exact membership _ _ s.1.valid

def comparison : Comparison.{0, 0, 0} Closed :=
  triangleOfThree derive support geometry agree

/-! ## Constructing later rows only after a guard has replied -/

private theorem pick_then (f : Int → Search Board) (g : Board → Search Board)
    (cols : List Int) : continueWith g (continueWith f (pick cols)) =
      continueWith (fun c => continueWith g (f c)) (pick cols) := by
  induction cols with
  | nil => rfl
  | cons c cols ih => simp only [pick, continueWith, ih]

/-- Splitting at any row preserves the entire request program. In
particular, the unentered suffix stays underneath every reply binder. -/
theorem split (cs : List Int) (n k : Nat) (xs : Board) :
    place cs (n+k) xs = continueWith (place cs k) (place cs n xs) := by
  induction n generalizing xs with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, place, place, pick_then]
    apply congrArg (fun f => continueWith f (pick cs))
    funext c
    rw [continueWith]
    apply congrArg (Program.ask (c,xs))
    funext a
    change Decidable (ScanSafe c xs 1) at a
    cases a with
    | isFalse => rfl
    | isTrue => exact ih _

/-- Finish a prefix, build the suffix at the boards that returned,
and keep that same suffix in every wait. A later extension can wake
all the remaining guards without running the earlier answers again. -/
theorem staged {later : Known Reply} (extra : Refines w later)
    (cs : List Int) (n k : Nat) (xs : Board) :
    ((run w (place cs n xs)).bind (sequence w (place cs k))).bind (wake later) =
      run later (place cs (n+k) xs) := by
  rw [← run_continue, ← split]
  exact RetainedAnswers.resume _ (extra.preserves _)

/-! ## Which changes preserve a staged search in order? -/

variable {v : Known Reply}

/-- Every answered offer from a reachable prefix still has a decision.
The offered square itself can be under attack. Only the earlier queens
must be separated. No condition is imposed below an unanswered guard. -/
def Covered (w v : Known Reply) (cs : List Int) (k : Nat) (xs : Board) : Prop :=
  ∀ d < k, ∀ b, reached w cs d xs b → ∀ c ∈ cs, w (c,b) ≠ none → v (c,b) ≠ none

private theorem covered_succ (initial : Separated xs) :
    Covered w v cs (k+1) xs ↔ ∀ c ∈ cs, w (c,xs) ≠ none →
      v (c,xs) ≠ none ∧ (ScanSafe c xs 1 → Covered w v cs k (c :: xs)) := by
  constructor
  · intro h c offer known
    refine ⟨h 0 (Nat.zero_lt_succ k) xs (reached_zero.mpr ⟨initial, rfl⟩) c offer known, ?_⟩
    intro safe d lt b path
    exact h (d+1) (Nat.succ_lt_succ lt) b
      (reached_succ.mpr ⟨c, offer, known, safe, path⟩)
  · intro h d lt b path c offer known
    cases d with
    | zero =>
      obtain ⟨_, rfl⟩ := reached_zero.mp path
      exact (h c offer known).1
    | succ d =>
      obtain ⟨a, picked, seen, safe, rest⟩ := reached_succ.mp path
      exact (h a picked seen).2 safe d (Nat.lt_of_succ_lt_succ lt) b rest c offer known

private theorem preserve_pick (g : Int → Search Board) (cols : List Int) :
    Preserves w v (continueWith g (pick cols)) ↔ ∀ c ∈ cols, Preserves w v (g c) := by
  induction cols with
  | nil => simp [pick, continueWith, Preserves]
  | cons c cols ih => simp [pick, continueWith, Preserves, ih]

private theorem still_decided (u : Query) (a : Reply u) :
    v u = some a ↔ v u ≠ none := by
  cases v u with
  | none => simp
  | some b => simp [Subsingleton.elim b a]

/-- The set test on prefixes is equivalent to preserving precisely the
reads used by the operational search, including its failed leaves. -/
theorem preserves_iff (initial : Separated xs) :
    Preserves w v (place cs k xs) ↔ Covered w v cs k xs := by
  induction k generalizing xs with
  | zero => simp [place, Preserves, Covered]
  | succ k ih =>
    rw [covered_succ initial, place, preserve_pick]
    apply forall_congr'
    intro c
    apply forall_congr'
    intro _
    cases reply : w (c,xs) with
    | none => simp [Preserves, reply]
    | some a =>
      change Decidable (ScanSafe c xs 1) at a
      cases a with
      | isFalse no => simp [Preserves, reply, no, still_decided]
      | isTrue yes =>
        have valid := (separated_cons_iff c xs).mpr ⟨yes, initial⟩
        simp [Preserves, reply, yes, still_decided, ih valid]

open RequestFrontier DemandRevision

/-- Stage the suffix at every ready board and under each remaining
reply binder. The geometric test and a fresh run characterize resumption
of this particular tree. All boards already shown keep their order. -/
theorem ordered {n : Nat} {first saved next : Tree Query Reply Board}
    (initial : Separated xs) (start : Runs w [] (place cs n xs) first)
    (stages : Deliver w (place cs k) first saved) :
    Resumes v saved next ↔ Covered w v cs (n+k) xs ∧
      Runs v [] (place cs (n+k) xs) next ∧
      Frontier.available saved <+: Frontier.available next := by
  have whole := (deliver_iff start _).mp stages
  rw [← split] at whole
  constructor
  · intro resume
    obtain ⟨_, keep, fresh⟩ := whole.replay_iff.mp resume
    exact ⟨(preserves_iff initial).mp keep, fresh, Frontier.grows resume⟩
  · rintro ⟨cover, fresh, _⟩
    exact whole.replay_iff.mpr ⟨by simp [Current], (preserves_iff initial).mpr cover, fresh⟩

/-- Withdraw the rejection of a repeated column. The very same edit is
harmless while the first row is waiting and decisive after it clears. -/
theorem withdraw_rejection (w : Known Reply) (answered : w (1,[1]) ≠ none) :
    let later : Known Reply := fun u => if u = (1,[1]) then none else w u
    Covered w later [1] 2 [] ↔ w (1,[]) = none := by
  intro later
  have root : Separated [] := by simp [Separated]
  have first : Separated [1] := by simp [Separated]
  rw [covered_succ root]
  constructor
  · intro h
    by_contra known
    have child := (h 1 (by simp) known).2 (by simp [ScanSafe])
    have retained := ((covered_succ first).mp child 1 (by simp) answered).1
    exact retained (by simp [later])
  · intro missing c offer
    obtain rfl : c = 1 := by simpa using offer
    exact fun h => (h missing).elim

/-! ## When is a set enough for this observation? -/

/-- Every answer, and even every unanswered proposal, contains the
entire earlier board. Read the proposal as one more row for this test
only. This says nothing about whether that square is safe. -/
def history : Board ⊕ Query → Board
  | .inl b => b
  | .inr (c, ys) => c :: ys

private theorem suffix {o : Board ⊕ Query} (h : o ∈ possible w cs k xs) :
    xs <:+ history o := by
  rcases o with b | ⟨c, ys⟩
  · obtain ⟨_, more, _, _, eq, _⟩ := h
    exact ⟨more.reverse, eq.symm⟩
  · obtain ⟨_, _, d, _, _, more, _, _, eq, _⟩ := h
    exact ⟨c :: more.reverse, congrArg (List.cons c) eq.symm⟩

private theorem under_offer {o : Board ⊕ Query} {c : Int} (initial : Separated xs)
    (h : o ∈ observe w (Frontier.guard cs k xs c)) :
    c :: xs <:+ history o := by
  cases e : w (c, xs) with
  | none =>
    simp [Frontier.guard, observe, run, e, OpenBag.project] at h
    subst o
    exact ⟨[], rfl⟩
  | some a =>
    change Decidable (ScanSafe c xs 1) at a
    cases a with
    | isFalse no => simp [Frontier.guard, observe, run, e] at h
    | isTrue yes =>
      apply suffix
      apply (membership w o ((separated_cons_iff c xs).mpr ⟨yes, initial⟩)).mp
      simpa only [Frontier.guard, observe, run, e] using h

private theorem same_offer {o : Board ⊕ Query} {c d : Int} (initial : Separated xs)
    (hc : o ∈ observe w (Frontier.guard cs k xs c))
    (hd : o ∈ observe w (Frontier.guard cs k xs d)) : c = d := by
  have a := under_offer initial hc
  have b := under_offer initial hd
  rcases List.suffix_or_suffix_of_suffix a b with le | ge
  · exact (List.cons.inj (le.eq_of_length rfl)).1
  · exact (List.cons.inj (ge.eq_of_length rfl)).1.symm

theorem once (distinct : cs.Nodup) (initial : Separated xs) (w : Known Reply) (k : Nat) :
    (observe w (place cs k xs)).Nodup := by
  induction k generalizing xs with
  | zero => simp [place, observe, run]
  | succ k ih =>
    rw [place, offers, Multiset.nodup_bind]
    constructor
    · intro c _
      cases e : w (c, xs) with
      | none => simp [observe, run, e]
      | some a =>
        change Decidable (ScanSafe c xs 1) at a
        cases a with
        | isFalse no => simp [observe, run, e]
        | isTrue yes =>
          simpa only [observe, run, e] using ih ((separated_cons_iff c xs).mpr ⟨yes, initial⟩)
    · refine ⟨cs, rfl, List.Pairwise.imp ?_ distinct⟩
      intro c d different
      apply Multiset.disjoint_left.mpr
      intro o hc hd
      exact different (same_offer (k := k) (cs := cs) (w := w) (c := c) (d := d) initial hc hd)

/-- Counting each element of the set once works for all partial tables
and calls exactly when the menu has no repeated offers. One completely
unanswered row detects a repeat. -/
theorem once_iff :
    (∀ (w : Known Reply) k xs, Separated xs → (observe w (place cs k xs)).Nodup) ↔
      cs.Nodup := by
  refine ⟨fun h => ?_, fun unique w k xs valid => once unique valid w k⟩
  have root := h (fun _ => none) 1 [] (by simp [Separated])
  rw [all_wait] at root
  exact Multiset.coe_nodup.mp (Multiset.Nodup.of_map _ root)

/-- Multiply the numbers of ways to select the newly proposed columns,
including the last unanswered one. The initial board was supplied. -/
def weight (cs : List Int) (xs : Board) (o : Board ⊕ Query) : Nat :=
  (((history o).reverse.drop xs.length).map (fun c => cs.count c)).prod

private theorem after_suffix (more xs : Board) :
    (more ++ xs).reverse.drop xs.length = more.reverse := by
  rw [List.reverse_append, List.drop_left' (by simp)]

private theorem no_moves {o : Board ⊕ Query} (h : history o = xs) :
    weight cs xs o = 1 := by
  rw [weight, h, List.drop_eq_nil_of_le (by simp)]
  rfl

private theorem factor {o : Board ⊕ Query} {c : Int} (h : c :: xs <:+ history o) :
    weight cs xs o = cs.count c * weight cs (c :: xs) o := by
  obtain ⟨more, eq⟩ := h
  rw [weight, weight, ← eq, after_suffix more (c :: xs)]
  have split : more ++ c :: xs = (more ++ [c]) ++ xs := by simp
  rw [split, after_suffix]
  simp

private theorem count_at (cols : List Int) (f : Int → Multiset (Board ⊕ Query))
    (o : Board ⊕ Query) (c : Int) (only : ∀ d, o ∈ f d → d = c) :
    ((cols : Multiset Int).bind f).count o = cols.count c * (f c).count o := by
  induction cols with
  | nil => simp
  | cons d others ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, Multiset.count_add, ih]
    by_cases same : d = c
    · subst d
      simp [Nat.succ_mul, Nat.add_comm]
    · have miss := Multiset.count_eq_zero_of_notMem (fun h => same (only d h))
      simp [same, miss]

theorem copies {o : Board ⊕ Query} (initial : Separated xs)
    (seen : o ∈ observe w (place cs k xs)) :
    (observe w (place cs k xs)).count o = weight cs xs o := by
  induction k generalizing xs with
  | zero =>
    simp [place, observe, run, OpenBag.project] at seen
    subst o
    rw [no_moves (xs := xs) (o := .inl xs) rfl]
    simp [place, observe, run, OpenBag.project]
  | succ k ih =>
    have expand : observe w (place cs (k+1) xs) =
        (cs : Multiset Int).bind (fun c => observe w (Frontier.guard cs k xs c)) := by
      rw [place, offers]
      rfl
    rw [expand] at seen ⊢
    obtain ⟨c, _, found⟩ := Multiset.mem_bind.mp seen
    rw [count_at _ _ _ c (fun _ hd => same_offer initial hd found),
      factor (under_offer initial found)]
    apply congrArg (cs.count c * ·)
    cases e : w (c, xs) with
    | none =>
      simp [Frontier.guard, observe, run, e, OpenBag.project] at found
      subst o
      rw [no_moves (xs := c :: xs) (o := .inr (c, xs)) rfl]
      simp [Frontier.guard, observe, run, e, OpenBag.project]
    | some a =>
      change Decidable (ScanSafe c xs 1) at a
      cases a with
      | isFalse no => simp [Frontier.guard, observe, run, e] at found
      | isTrue yes =>
        have valid := (separated_cons_iff c xs).mpr ⟨yes, initial⟩
        have next : o ∈ observe w (place cs k (c :: xs)) := by
          simpa only [Frontier.guard, observe, run, e] using found
        simpa only [Frontier.guard, observe, run, e] using ih valid next

private theorem expanded_count {α : Type} [DecidableEq α] (f : α → Nat) (s : Multiset α) (a : α) :
    (s.bind fun x => Multiset.replicate (f x) x).count a = s.count a * f a := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, Multiset.count_replicate, Multiset.count_cons]
    by_cases e : x = a
    · subst x
      simp [Nat.succ_mul, Nat.add_comm]
    · simp [e, Ne.symm e]

/-- With a fixed pure guard table, run one branch per distinct column.
The output history determines every multiplicity, even for partial
boards. No order or identity of individual proofs is asserted. -/
theorem weighted (initial : Separated xs) (w : Known Reply) (cs : List Int) (k : Nat) :
    observe w (place cs k xs) =
      (observe w (place cs.dedup k xs)).bind (fun o => Multiset.replicate (weight cs xs o) o) := by
  ext o
  rw [expanded_count]
  have same : o ∈ observe w (place cs.dedup k xs) ↔ o ∈ observe w (place cs k xs) := by
    rw [membership _ _ initial, membership _ _ initial]
    rcases o with b | ⟨c, ys⟩ <;> simp [possible, reached]
  by_cases seen : o ∈ observe w (place cs k xs)
  · rw [copies initial seen, Multiset.count_eq_one_of_mem
      (once (List.nodup_dedup _) initial w k) (same.mpr seen), one_mul]
  · rw [Multiset.count_eq_zero_of_notMem seen,
      Multiset.count_eq_zero_of_notMem (mt same.mp seen), zero_mul]

/-- The diagonal attack is real, but is still a question when the
table is empty. Excluding illegal *proposals* would lose a wait. -/
theorem waiting_attack :
    let w : Known Reply := fun _ => none
    Sum.inr (1,[2]) ∈ possible w [1] 1 [2] ∧
      Sum.inl [1,2] ∉ possible w [1] 1 [2] := by
  intro w
  have valid : Separated [2] := by simp [Separated]
  rw [← membership _ _ valid, ← membership _ _ valid]
  simp [w, place, pick, continueWith, observe, run, OpenBag.project]

#print axioms reached_succ
#print axioms membership
#print axioms revised
#print axioms agree
#print axioms staged
#print axioms preserves_iff
#print axioms ordered
#print axioms withdraw_rejection
#print axioms once_iff
#print axioms copies
#print axioms weighted
#print axioms waiting_attack

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Partial
