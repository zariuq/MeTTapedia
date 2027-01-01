module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensRows
public import Mettapedia.GSLT.Coordination.Notification.Activation

/-!
# Which open questions must a queens search watch?

The observer asks whether any complete board is available. The keys
are squares with their previous boards. Each location can be revised
independently, but a reply must be evidence for its own square.

Of the questions that are already pending, exactly those with some
feasible geometric completion need a subscription. This concerns
waking a blocked observer. Inspecting the ordered prefix, displaying
the questions, or acting on an earlier answer are different operations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Partial.Wake

open Mettapedia.Algorithms.NQueensSummary (Separated)
open Mettapedia.GSLT.Coordination.Notification Alternatives
open Natural (GuardEvidence decisions)
open Natural.Recorded (Table)

/-- Moves are in chronological order. No particular column numbering
or enumeration order is required for the geometric calculation. -/
structure Plan (p : Call) where
  moves : Board
  size : moves.length = p.remaining
  offered : ∀ c ∈ moves, c ∈ p.columns
  safe : Separated (moves.reverse ++ p.board)

def keys (xs : Board) : Board → Finset Query
  | [] => ∅
  | c :: tail => insert (c, xs) (keys (c :: xs) tail)

def tests : Tests (fun q => Option (GuardEvidence q)) Plan where
  needs p a := keys p.board a.moves
  accepts _ _ _ e := e ≠ none

private theorem answered (w : Table) (q : Query) :
    decisions w q ≠ none ↔ w q ≠ none := by simp [decisions]

theorem pass_iff (p : Call) (a : Plan p) (w : Table) :
    Pass tests p a w ↔ supplied (decisions w) p.board a.moves := by
  suffices ∀ xs moves, (∀ q ∈ keys xs moves, w q ≠ none) ↔
      supplied (decisions w) xs moves from this _ _
  intro xs moves
  induction moves generalizing xs with
  | nil => simp [keys, supplied]
  | cons c tail ih =>
    simp only [keys, Finset.forall_mem_insert, supplied, answered, ih]

theorem enabled_iff (initial w : Table) (p : Call) :
    (system tests initial).enabled p w ↔ ∃ b, Sum.inl b ∈ geometry (p, w) := by
  change (∃ a : Plan p, Pass tests p a w) ↔
    ∃ b, reached (decisions w) p.columns p.remaining p.board b
  constructor
  · rintro ⟨a, h⟩
    exact ⟨_, a.safe, a.moves, a.size, a.offered, rfl, (pass_iff ..).mp h⟩
  · rintro ⟨_, safe, moves, len, cols, rfl, known⟩
    exact ⟨⟨moves, len, cols, safe⟩, (pass_iff ..).mpr known⟩

/-- A wake for a board computed after repairing a previously saved tree
has the same target as one for a board carrying an indexed derivation. -/
theorem readers (initial w old : Table) (p : Call) :
    ((system tests initial).enabled p w ↔ ∃ b, Sum.inl b ∈ Rows.answers old (p, w)) ∧
    ((system tests initial).enabled p w ↔ ∃ b, Sum.inl b ∈ support (derive (p, w))) := by
  rw [enabled_iff, agree]
  have h := (Rows.comparison old (p, w)).2
  rw [← h]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A plan with a negative integer column may have no evidence in
the natural-number presentation. Require evidence only at its keys. -/
def Feasible {p : Call} (a : Plan p) : Prop :=
  ∀ q ∈ keys p.board a.moves, Nonempty (GuardEvidence q)

theorem feasible_iff (p : Call) (a : Plan p) :
    Feasible a ↔ ∃ w, Pass tests p a w := by
  classical
  constructor
  · intro h
    let w : Table := fun q =>
      if k : q ∈ keys p.board a.moves then some (Classical.choice (h q k)) else none
    refine ⟨w, ?_⟩
    change ∀ q ∈ keys p.board a.moves, w q ≠ none
    intro q k
    simp [w, k]
  · rintro ⟨w, pass⟩ q used
    have h : w q ≠ none := pass q used
    obtain ⟨e, _⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨e⟩

theorem dead_iff (p : Call) (w : Table) :
    (system tests w).Dead p w ↔ ¬ ∃ a : Plan p, Feasible a := by
  simp only [Alternatives.dead_iff, feasible_iff, not_exists]

def first (w : Table) (xs : Board) : Board → Option Query
  | [] => none
  | c :: tail => if (w (c, xs)).isSome then first w (c :: xs) tail else some (c, xs)

private theorem ready (w : Table) (xs moves : Board) :
    first w xs moves = none ↔ supplied (decisions w) xs moves := by
  induction moves generalizing xs with
  | nil => simp [first, supplied]
  | cons c tail ih =>
    simp only [first, supplied, answered]
    cases h : w (c,xs) <;> simp [ih]

private theorem used_iff (q : Query) (xs moves : Board) :
    q ∈ keys xs moves ↔
      ∃ pre post, moves = pre ++ q.1 :: post ∧ q.2 = pre.reverse ++ xs := by
  induction moves generalizing xs with
  | nil => simp [keys]
  | cons c tail ih =>
    rw [keys, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨pre, post, h, board⟩)
      · exact ⟨[], tail, rfl, rfl⟩
      · exact ⟨c :: pre, post, congrArg (c :: ·) h, by simpa using board⟩
    · rintro ⟨_ | ⟨d, pre⟩, post, h, board⟩
      · exact .inl (Prod.ext (List.cons.inj h).1.symm board)
      · obtain ⟨rfl, e⟩ := List.cons.inj h
        exact .inr ⟨pre, post, e, by simpa using board⟩

private theorem first_missing {w : Table} {xs moves : Board} {q : Query}
    (h : first w xs moves = some q) : q ∈ keys xs moves ∧ w q = none := by
  induction moves generalizing xs with
  | nil => simp [first] at h
  | cons c tail ih =>
    rw [keys, Finset.mem_insert]
    rw [first] at h
    split at h
    · obtain ⟨there, off⟩ := ih h
      exact ⟨.inr there, off⟩
    · have eq := Option.some.inj h
      subst q
      exact ⟨.inl rfl, by simpa using ‹¬ (w (c, xs)).isSome = true›⟩

private theorem first_at (w : Table) (xs pre post : Board) (c : Int) :
    first w xs (pre ++ c :: post) = some (c, pre.reverse ++ xs) ↔
      supplied (decisions w) xs pre ∧ w (c, pre.reverse ++ xs) = none := by
  induction pre generalizing xs with
  | nil =>
    cases h : w (c,xs) with
    | none => simp [first, supplied, h]
    | some x =>
      exact iff_of_false (fun on => Option.some_ne_none x (h.symm.trans (first_missing on).2))
        (fun off => Option.some_ne_none x (h.symm.trans off.2))
  | cons d pre ih =>
    simp only [List.cons_append, List.reverse_cons, List.append_assoc,
      first, supplied, answered]
    cases h : w (d,xs) with
    | some x =>
      simp [ih]
      intro _
      exact Iff.of_eq (congrArg (fun ys => w (c, ys) = none) (by simp))
    | none =>
      have diff : xs ≠ pre.reverse ++ d :: xs := by
        intro eq
        have len := congrArg List.length eq
        simp at len
        omega
      simp [diff]

/-- On a completion there is just one possible outstanding request.
Earlier moves have replies. The board in the key fixes the prefix. -/
theorem first_iff (w : Table) (p : Call) (a : Plan p) (q : Query) :
    first w p.board a.moves = some q ↔
      q ∈ keys p.board a.moves ∧ Sum.inr q ∈ geometry (p, w) := by
  obtain ⟨c, ys⟩ := q
  by_cases used : (c,ys) ∈ keys p.board a.moves
  · obtain ⟨pre, post, e, b⟩ := (used_iff _ _ _).mp used
    change a.moves = pre ++ c :: post at e
    change ys = pre.reverse ++ p.board at b
    subst ys
    rw [e, first_at, and_iff_right (e ▸ used : (c, pre.reverse ++ p.board) ∈
      keys p.board (pre ++ c :: post))]
    change _ ↔ c ∈ p.columns ∧ decisions w _ = none ∧ ∃ d < p.remaining,
      reached (decisions w) p.columns d p.board (pre.reverse ++ p.board)
    constructor
    · rintro ⟨known, missing⟩
      have valid := a.safe
      rw [e, List.reverse_append, List.append_assoc] at valid
      refine ⟨a.offered c (by simp [e]), by simp [decisions, missing],
        pre.length, ?_, suffix_safe _ valid, pre, rfl, ?_, rfl, known⟩
      · have len := a.size
        rw [e, List.length_append, List.length_cons] at len
        omega
      · exact fun d hd => a.offered d (by simp [e, hd])
    · rintro ⟨_, off, _, _, _, other, _, _, same, known⟩
      have eq := List.append_cancel_right same
      have agree := congrArg List.reverse eq
      simp only [List.reverse_reverse] at agree
      exact ⟨agree.symm ▸ known, by simpa [decisions] using off⟩
  · exact iff_of_false (fun h => used (first_missing h).1) (fun h => used h.1)

/-- A subscriber restricted to the current questions may inspect
an old saved search, provided it has been repaired. -/
def pending (old w : Table) (p : Call) : Set Query :=
  {q | Sum.inr q ∈ Rows.answers old (p, w)}

def useful (w : Table) (p : Call) : Set Query :=
  {q | ∃ a : Plan p, Feasible a ∧ first w p.board a.moves = some q}

theorem outstanding (old w : Table) (p : Call) (q : Query) :
    q ∈ pending old w p ↔ Sum.inr q ∈ geometry (p, w) :=
  Set.ext_iff.mp (Rows.comparison old (p, w)).2 _

/-- Pending keys need a subscription exactly when they occur on a
feasible completion. This characterization uses geometry and the
domain of the evidence table, without scheduling a search. -/
theorem useful_iff (old w : Table) (p : Call) (q : Query) :
    q ∈ useful w p ↔ q ∈ pending old w p ∧
      ∃ a : Plan p, Feasible a ∧ q ∈ keys p.board a.moves := by
  rw [outstanding]
  constructor
  · rintro ⟨a, ok, h⟩
    have both := (first_iff ..).mp h
    exact ⟨both.2, a, ok, both.1⟩
  · rintro ⟨on, a, ok, used⟩
    exact ⟨a, ok, (first_iff ..).mpr ⟨used, on⟩⟩

/-- No calculation of future positions is needed for the conservative
policy of watching all pending questions. A smaller policy can remove
any that admit no completion. -/
theorem sufficient (old w : Table) (p : Call)
    (blocked : ¬ ∃ b, Sum.inl b ∈ Rows.answers old (p, w)) {watch : Set Query}
    (keep : useful w p ⊆ watch) : ¬ MayMiss tests p w watch := by
  apply (safe_iff ..).mpr
  rintro a feasible
  have off : first w p.board a.moves ≠ none := by
    intro on
    exact blocked ((readers w w old p).1.mp
      ⟨a, (pass_iff ..).mpr ((ready ..).mp on)⟩)
  obtain ⟨q, h⟩ := Option.ne_none_iff_exists'.mp off
  obtain ⟨belongs, missing⟩ := first_missing h
  exact ⟨q, belongs, keep ⟨a, (feasible_iff ..).mpr feasible, h⟩, fun present => present missing⟩

/-- Least among subscriptions to the questions already asked. When
a useful key is omitted, there is a finite sequence of edits at
unwatched keys which produces an answer. -/
theorem least (old w : Table) (p : Call)
    (blocked : ¬ ∃ b, Sum.inl b ∈ Rows.answers old (p, w)) {watch : Set Query}
    (asked : watch ⊆ pending old w p) :
    ¬ MayMiss tests p w watch ↔ useful w p ⊆ watch := by
  refine ⟨?_, sufficient old w p blocked⟩
  rintro safe q ⟨a, feasible, firstQ⟩
  obtain ⟨u, onPath, heard, _⟩ := (safe_iff ..).mp safe a ((feasible_iff ..).mp feasible)
  have firstU := (first_iff w p a u).mpr
    ⟨onPath, (outstanding ..).mp (asked heard)⟩
  exact Option.some.inj (firstU.symm.trans firstQ) ▸ heard

/-! ## Selecting listeners with the occupied-line sets -/

open Mettapedia.Algorithms.NQueensSummary (ScanSafe separated_cons_iff)
open Mettapedia.Algorithms.NQueensSummary.Masks (columns pack extendable from_board)

private theorem has_evidence (c : Int) (xs : Board) (pos : 1 ≤ c)
    (prior : ∀ i ∈ xs, 1 ≤ i) : Nonempty (GuardEvidence (c, xs)) := by
  have eq : Natural.widen (xs.map Int.toNat) = xs := by
    unfold Natural.widen
    rw [List.map_map]
    exact List.map_congr_left (g := fun x => x) (fun i hi => by
      have := prior i hi
      simp only [Function.comp_apply]
      omega) |>.trans (List.map_id _)
  let ys := xs.map Int.toNat
  have existsProof : Nonempty (GuardEvidence (c.toNat, Natural.widen ys)) := by
    by_cases h : ScanSafe (c.toNat : Int) (Natural.widen ys) 1
    · obtain ⟨p⟩ := (Natural.clear_iff (xs := ys) (q := c.toNat) (d := 1)).mpr h
      exact ⟨.clear p⟩
    · obtain ⟨p⟩ := (Natural.clash_iff (xs := ys) (q := c.toNat) (d := 1)).mpr h
      exact ⟨.clash p⟩
  have same : (c.toNat : Int) = c := by omega
  rwa [same, show Natural.widen ys = xs from eq] at existsProof

theorem positive_feasible {p : Call} (menu : ∀ c ∈ p.columns, 1 ≤ c)
    (prior : ∀ c ∈ p.board, 1 ≤ c) (a : Plan p) : Feasible a := by
  rintro ⟨c, xs⟩ used
  obtain ⟨pre, post, e, eq⟩ := (used_iff _ _ _).mp used
  change a.moves = pre ++ c :: post at e
  change xs = pre.reverse ++ p.board at eq
  apply has_evidence c xs (menu c (a.offered c (by simp [e])))
  intro d hd
  rw [eq, List.mem_append, List.mem_reverse] at hd
  exact hd.elim (fun h => menu d (a.offered d (by simp [e, h]))) (prior d)

def rest (p : Call) (xs : Board) : Nat := p.board.length + p.remaining - (xs.length + 1)

/-- The board in a pending key fixes the prefix, so geometric
extendibility can be decided just on the remaining rows. -/
theorem continuation {p : Call} {w old : Table} {c : Int} {xs : Board}
    (asked : (c, xs) ∈ pending old w p) :
    (∃ a : Plan p, (c, xs) ∈ keys p.board a.moves) ↔
      ScanSafe c xs 1 ∧ ∃ b, b ∈ completions p.columns (rest p xs) (c :: xs) := by
  obtain ⟨offered, _, d, room, _, prefixMoves, length, sub, board, _⟩ :=
    (show c ∈ p.columns ∧ decisions w (c, xs) = none ∧
        ∃ d < p.remaining, reached (decisions w) p.columns d p.board xs
     from (outstanding ..).mp asked)
  constructor
  · rintro ⟨a, key⟩
    obtain ⟨pre, post, e, eq⟩ := (used_iff _ _ _).mp key
    change a.moves = pre ++ c :: post at e
    change xs = pre.reverse ++ p.board at eq
    have safe : Separated (post.reverse ++ c :: xs) := by
      simpa [e, eq] using a.safe
    refine ⟨((separated_cons_iff c xs).mp (suffix_safe post.reverse safe)).1,
      _, safe, post, ?_, ?_, rfl⟩
    · have l := a.size
      rw [e, List.length_append, List.length_cons] at l
      simp only [rest, eq, List.length_append, List.length_reverse]
      omega
    · exact fun i hi => a.offered i (by simp [e, hi])
  · rintro ⟨_, _, legal, post, len, allowed, rfl⟩
    have size : (prefixMoves ++ c :: post).length = p.remaining := by
      simp only [rest, board, List.length_append, List.length_reverse] at len
      rw [List.length_append, List.length_cons]
      omega
    have hp : ∀ i ∈ prefixMoves ++ c :: post, i ∈ p.columns := by
      intro i h
      rw [List.mem_append, List.mem_cons] at h
      rcases h with earlier | rfl | later
      · exact sub i earlier
      · exact offered
      · exact allowed i later
    refine ⟨⟨prefixMoves ++ c :: post, size, hp, ?_⟩,
      (used_iff ..).mpr ⟨prefixMoves, post, rfl, board⟩⟩
    simpa [board] using legal

/-- For positive columns, the direct clash check and the bit search
compute exactly the least pending subscription for existence. The
saved search still owns the ordered results and their proofs. -/
theorem by_masks {p : Call} {w old : Table} {c : Int} {xs : Board}
    (menu : ∀ i ∈ p.columns, 1 ≤ i) (prior : ∀ i ∈ p.board, 1 ≤ i)
    (asked : (c, xs) ∈ pending old w p) :
    (c, xs) ∈ useful w p ↔ ScanSafe c xs 1 ∧
      extendable (columns p.columns) (c :: xs).length (rest p xs)
        (pack ((c :: xs).length + rest p xs) (c :: xs)) = true := by
  obtain ⟨here, _, d, _, sep, pre, _, sub, eq, _⟩ :=
    (show c ∈ p.columns ∧ decisions w (c, xs) = none ∧
        ∃ d < p.remaining, reached (decisions w) p.columns d p.board xs
     from (outstanding ..).mp asked)
  have pos : ∀ i ∈ c :: xs, 1 ≤ i := by
    rw [List.forall_mem_cons]
    refine ⟨menu c here, ?_⟩
    intro i hi
    rw [eq, List.mem_append, List.mem_reverse] at hi
    exact hi.elim (fun h => menu i (sub i h)) (prior i)
  rw [useful_iff old, and_iff_right asked, from_board menu pos]
  simp only [positive_feasible menu prior, true_and]
  rw [continuation asked]
  apply and_congr_right
  intro clear
  apply exists_congr
  intro b
  rw [← Queens.membership (xs := c :: xs) ((separated_cons_iff ..).mpr ⟨clear, sep⟩), operational]

#print axioms positive_feasible
#print axioms continuation
#print axioms by_masks

namespace Office

open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers
open Mettapedia.Algorithms.NQueensSummary (separated_cons_iff)

def call : Call := ⟨[1, 4], 1, [2], by simp [Separated]⟩
def attack : GuardEvidence (1, [2]) := .clash (.down (q := 1) (xs := []))
def clear : GuardEvidence (4, [2]) :=
  .clear (q := 4) (xs := [2]) (.pass (.after 2 1) (.after 3 0) (.after 2 2) (.noRows 2))

def empty : Table := fun _ => none
def later : Table := learn empty (4,[2]) clear
def both : Table := learn later (1,[2]) attack

private theorem legal : Separated [4,2] := by
  refine (separated_cons_iff ..).mpr ⟨?_, call.valid⟩
  exact (Natural.clear_iff (xs := [2]) (q := 4) (d := 1)).mp
    ⟨.pass (.after 2 1) (.after 3 0) (.after 2 2) (.noRows 2)⟩

private def solution : Plan call :=
  ⟨[4], rfl, by simp [call], legal⟩

private theorem only (a : Plan call) : a.moves = [4] := by
  obtain ⟨m, len, offered, safe⟩ := a
  change m.length = 1 at len
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp len
  have column := offered c (by simp)
  have choices : c = 1 ∨ c = 4 := by simpa [call] using column
  rcases choices with h | h
  · subst c
    have impossible := (Natural.clash_iff (xs := [2]) (q := 1) (d := 1)).mp
      ⟨.down (q := 1) (xs := [])⟩
    exact (impossible ((separated_cons_iff 1 [2]).mp safe).1).elim
  · subst c
    rfl

/-- Two offers are waiting. Only column four can produce a board. -/
theorem subscribers :
    (1,[2]) ∈ pending empty empty call ∧ useful empty call = {(4,[2])} := by
  constructor
  · apply (outstanding ..).mpr
    exact ⟨by simp [call], rfl, 0, Nat.zero_lt_succ _, reached_zero.mpr ⟨call.valid, rfl⟩⟩
  · ext q
    constructor
    · rintro ⟨a, _, h⟩
      rw [only] at h
      exact (Option.some.inj (show some (4, [2]) = some q from h)).symm
    · rintro (rfl : q = (4, [2]))
      refine ⟨solution, ?_, rfl⟩
      intro u hu
      have eq : u = (4, [2]) := by simpa [keys, solution, call] using hu
      subst u
      exact ⟨clear⟩

def shown (w : Table) :=
  Frontier.available (Rows.read call.columns 1 [] (Rows.start call.columns w 1 call.board))

/-- The later reply suffices to obtain a board. An ordered client
needs the earlier rejection too. -/
theorem ordered_wait :
    (system tests empty).enabled call later ∧ shown later = [] ∧ shown both = [[4,2]] := by
  refine ⟨⟨solution, (pass_iff ..).mpr ?_⟩, ?_, ?_⟩
  · exact ⟨(answered ..).mpr (by simp [later, learn, call]), by simp [supplied]⟩
  · rfl
  · rfl

end Office

#print axioms Office.subscribers
#print axioms Office.ordered_wait

#print axioms readers
#print axioms dead_iff
#print axioms useful_iff
#print axioms least

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Partial.Wake
