module

public import Mettapedia.Algorithms.NQueensMasks
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Triangle
public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.Languages.MeTTa.Relay.RequestPaths
public import Mettapedia.Languages.MeTTa.Relay.MaterialOccurrence

/-!
# The queens search, its placement derivations and its set of boards

A clause-order reading of `let q = pick(n)` binds one occurrence of a
column throughout the guard and recursive call. Distance starts at one
and the head of the board is the most recently placed queen.

The request language supplies choice, scoped continuation, evidence for
each return and a frontier on which a guard may still be unanswered.
The spatial specification uses the separation of pairs of rows.
Different calls may have the same set of boards (`loses`). Within one
call, answer positions and derivations correspond (`routeAt_bijective`).
Forgetting the route is invertible exactly when the output has no
repetitions (`forgetRoute_iff`). Every standard size meets this test.

The comparison concerns the finite clause-order fragment with exact
integer arithmetic. Suspension is at guard boundaries. Changing the
meaning of a guard or observing its cost requires further hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens

open Mettapedia.Algorithms NQueensSummary
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.Languages.MeTTa.Relay Handler AllResults RequestPaths

abbrev Board := List Int

/-- Two clauses for `pick`. Even zero would give one answer if demanded. -/
def countdown : Nat → List Int
  | 0 => [0]
  | 1 => [1]
  | n + 2 => (n + 2 : Nat) :: countdown (n + 1)

theorem countdown_eq (n : Nat) : countdown (n + 1) = columnsFor (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countdown, ih]
    simp [columnsFor, List.range_succ, Nat.cast_add, add_assoc]

/-- The three comparisons in the recursive clause of `safe`. -/
def clear (q : Int) : Board → Nat → Bool
  | [], _ => true
  | r :: rest, d =>
    if q == r || q == r + d || q == r - d then false
    else clear q rest (d + 1)

/-- The query is absent from the finite set of keys produced by the
bound head and distance at every recursive call. -/
theorem clear_iff (q : Int) (xs : Board) (d : Nat) :
    clear q xs d = true ↔ q ∉ Masks.attacked xs d := by
  induction xs generalizing d with
  | nil => simp [clear, Masks.attacked, FiniteScan.keys]
  | cons r rs ih =>
    change _ ↔ q ∉ Masks.threats r d ∪ Masks.attacked rs (d+1)
    simp [clear, ih, Masks.threats, and_assoc]

abbrev Query := Int × Board
abbrev Reply (u : Query) := Decidable (ScanSafe u.1 u.2 1)
abbrev Search (A : Type) := Program Query Reply A

/-- Call the recursive guard. -/
@[instance_reducible] def scanning (u : Query) : Reply u :=
  let law := (clear_iff u.1 u.2 1).trans (Masks.clear_iff_safe _ _ _)
  if h : clear u.1 u.2 1 then isTrue (law.mp h) else isFalse (mt law.mpr h)

/-- Decide the same request by membership in the three occupied sets. -/
@[instance_reducible] def indexed (u : Query) : Reply u :=
  if h : AllowedAt u.2.length u.1 (ofPlaced u.2) then
    isTrue ((scanSafe_iff_summary _ _).mpr h)
  else isFalse (mt (scanSafe_iff_summary _ _).mp h)

/-- One bad diagonal, including a negative difference key. -/
theorem missed_diagonal :
    (if (1 : Int) == 2 || (1 : Int) == 2 + 1 then false else true) = true ∧
      clear 1 [2] 1 = false := by decide

def pick : List Int → Search Int
  | [] => .fail
  | c :: cs => .choose (.ret c) (pick cs)

/-- The same bound candidate is tested and placed. A missing reply
leaves this continuation waiting. -/
def place (cs : List Int) : Nat → Board → Search Board
  | 0, xs => .ret xs
  | k + 1, xs =>
    continueWith (fun c => .ask (c, xs) fun
      | .isFalse _ => .fail
      | .isTrue _ => place cs k (c :: xs)) (pick cs)

def values {A : Type} (answer : ∀ u, Reply u) (p : Search A) : List A :=
  (table (fun u => [answer u]) p).map Prod.snd

private theorem let_pick {A : Type} (answer : ∀ u, Reply u)
    (f : Int → Search A) (cs : List Int) :
    values answer (continueWith f (pick cs)) =
      cs.flatMap (fun c => values answer (f c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [values, pick, continueWith, table, List.map_append, List.flatMap_cons] at *
    rw [ih]

private theorem at_guard {A : Type} (answer : ∀ u, Reply u)
    (u : Query) (k : Reply u → Search A) :
    values answer (.ask u k) = values answer (k (answer u)) := by
  simp [values, table, List.map_map, Function.comp_def, record]

private theorem filter_bind {A B : Type} (cs : List A) (p : A → Bool) (f : A → List B) :
    cs.flatMap (fun c => if p c then f c else []) = (cs.filter p).flatMap f := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases h : p c <;> simp [h, ih]

/-- A handler can use the scan, the maintained sets, or any other
decision for the indicated question. The complete ordered list agrees. -/
theorem operational (answer : ∀ u, Reply u) (cs : List Int) (k : Nat) (xs : Board) :
    values answer (place cs k xs) = enumerateScan cs k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [place, let_pick, enumerateScan, scanChoices, ← filter_bind]
    apply List.flatMap_congr
    intro c _
    rw [at_guard, scanGuard_eq_decide]
    by_cases h : ScanSafe c xs 1
    · rw [Subsingleton.elim (answer (c, xs)) (isTrue h), ite_eq_left (by simp [h])]
      exact ih _
    · rw [Subsingleton.elim (answer (c, xs)) (isFalse h), ite_eq_right (by simp [h])]
      rfl


/-- A proof records a position in the offered columns at each step.
Its tail must start in the extended board. -/
inductive Route (cs : List Int) : Nat → Board → Board → Type
  | done {xs} : Route cs 0 xs xs
  | put {k xs b} (i : Fin cs.length) (ok : AllowedAt xs.length (cs.get i) (ofPlaced xs))
      (rest : Route cs k (cs.get i :: xs) b) : Route cs (k+1) xs b

variable {cs : List Int} {k : Nat} {xs b : Board}

def Route.choices : {k : Nat} → {xs b : Board} → Route cs k xs b → List Nat
  | _, _, _, .done => []
  | _, _, _, .put i _ rest => i.val :: rest.choices

def pickReasons {A : Type} {P : A → Type} (f : Int → Search A) :
    (columns : List Int) → ((i : Fin columns.length) → Reasons P (f (columns.get i))) →
      Reasons P (continueWith f (pick columns))
  | [], _ => ()
  | c :: tail, h =>
    (h ⟨0, by simp⟩, pickReasons f tail (fun i => h i.succ))

/-- The extra continuation transports each child's evidence to the parent
without identifying different occurrences of the same column. -/
def reasonsFrom (cs : List Int) {P : Board → Type} :
    (k : Nat) → (xs : Board) → (∀ b, Route cs k xs b → P b) →
      Reasons P (place cs k xs)
  | 0, xs, finish => finish xs .done
  | k+1, xs, finish =>
    pickReasons (P := P) (fun c => .ask (c, xs) fun
      | .isFalse _ => .fail
      | .isTrue _ => place cs k (c :: xs)) cs (fun i => fun
        | .isFalse _ => ()
        | .isTrue ok => reasonsFrom cs k (cs.get i :: xs) fun b next =>
            finish b (.put i ((scanSafe_iff_summary _ _).mp ok) next))

def proveAll (cs : List Int) (k : Nat) (xs : Board) :
    Reasons (Route cs k xs) (place cs k xs) :=
  reasonsFrom cs k xs (fun _ path => path)

def typed (cs : List Int) (k : Nat) (xs : Board) : List (Sigma (Route cs k xs)) :=
  values indexed (certify _ (place cs k xs) (proveAll cs k xs))

/-- The two handlers may inspect the board differently. Erasing the
placement derivations preserves the original answers in order. -/
theorem erasure (cs : List Int) (k : Nat) (xs : Board) :
    (typed cs k xs).map Sigma.fst = values scanning (place cs k xs) := by
  rw [operational, ← operational indexed]
  have h := certified (fun u => [indexed u]) (place cs k xs) (proveAll cs k xs)
  simpa only [typed, values, List.map_map, Function.comp_def] using
    congrArg (List.map Prod.snd) h

/-- The order on the bound variable is the order of its occurrences. -/
private theorem pick_branches {A : Type} {P : A → Type} (f : Int → Search A)
    (columns : List Int) (why : (i : Fin columns.length) → Reasons P (f (columns.get i))) :
    values indexed (certify P (continueWith f (pick columns)) (pickReasons f columns why)) =
      (List.finRange columns.length).flatMap
        (fun i => values indexed (certify P (f (columns.get i)) (why i))) := by
  induction columns with
  | nil => rfl
  | cons c cs ih =>
    have cons : List.finRange (c :: cs).length =
        ⟨0, by simp⟩ :: (List.finRange cs.length).map Fin.succ :=
      List.finRange_succ
    rw [cons, List.flatMap_cons, List.flatMap_map]
    simp only [values, pick, continueWith, pickReasons, certify, table, List.map_append] at *
    exact congrArg (_ ++ ·) (ih (fun i => why i.succ))

private def results {P : Board → Type} (finish : ∀ b, Route cs k xs b → P b) :
    List (Sigma P) :=
  values indexed (certify P (place cs k xs) (reasonsFrom cs k xs finish))

private def branch {P : Board → Type} (finish : ∀ b, Route cs (k+1) xs b → P b)
    (i : Fin cs.length) : List (Sigma P) :=
  if h : AllowedAt xs.length (cs.get i) (ofPlaced xs) then
    results (fun b (r : Route cs k (cs.get i :: xs) b) => finish b (.put i h r))
  else []

private theorem split_results {P : Board → Type} (finish : ∀ b, Route cs (k+1) xs b → P b) :
    results finish = (List.finRange cs.length).flatMap (branch finish) := by
  simp only [results, reasonsFrom, place]
  erw [pick_branches]
  apply List.flatMap_congr
  intro i _
  erw [certify, at_guard]
  unfold branch
  split
  · rename_i h
    erw [Subsingleton.elim (indexed (cs.get i, xs)) (isTrue ((scanSafe_iff_summary _ _).mpr h))]
    rfl
  · rename_i h
    erw [Subsingleton.elim (indexed (cs.get i, xs)) (isFalse (mt (scanSafe_iff_summary _ _).mp h))]
    rfl

private theorem found {P : Board → Type} (r : Route cs k xs b)
    (finish : ∀ b, Route cs k xs b → P b) :
    ⟨b, finish b r⟩ ∈ results finish := by
  induction r with
  | done => exact List.mem_singleton_self _
  | @put k xs b i legal tail ih =>
    rw [split_results, List.mem_flatMap]
    refine ⟨i, List.mem_finRange _, ?_⟩
    rw [branch, dite_eq_left legal]
    exact ih fun b r => finish b (.put i legal r)

/-- Every derivation, even a later choice of the same column, is returned. -/
theorem covered (r : Route cs k xs b) : ⟨b, r⟩ ∈ typed cs k xs :=
  found r (fun _ x => x)

private theorem unique_results {P : Board → Type}
    (finish : ∀ b, Route cs k xs b → P b) (inj : ∀ b, Function.Injective (finish b)) :
    (∀ b y, ⟨b, y⟩ ∈ results finish → ∃ r, finish b r = y) ∧
      (results finish).Nodup := by
  induction k generalizing xs with
  | zero =>
    have base : results finish = [⟨xs, finish xs .done⟩] := rfl
    rw [base]
    constructor
    · intro b y h
      cases List.mem_singleton.mp h
      exact ⟨.done, rfl⟩
    · exact List.nodup_singleton _
  | succ k ih =>
    have per (i : Fin cs.length) :
        (∀ b y, ⟨b, y⟩ ∈ branch finish i → ∃ h r, finish b (.put i h r) = y) ∧
          (branch finish i).Nodup := by
      unfold branch
      split
      · rename_i h
        obtain ⟨inv, nd⟩ := ih (xs := cs.get i :: xs)
          (fun b r => finish b (.put i h r)) (fun b _ _ e => by cases inj b e; rfl)
        exact ⟨fun b y hy => ⟨h, inv b y hy⟩, nd⟩
      · simp
    rw [split_results, List.nodup_flatMap]
    refine ⟨?_, fun i _ => (per i).2, List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
    · intro b y hy
      obtain ⟨i, _, found⟩ := List.mem_flatMap.mp hy
      obtain ⟨h,r,e⟩ := (per i).1 b y found
      exact ⟨.put i h r, e⟩
    · intro i j ne
      apply List.disjoint_left.mpr
      rintro ⟨b,y⟩ left right
      obtain ⟨_,_,e⟩ := (per i).1 b y left
      obtain ⟨_,_,f⟩ := (per j).1 b y right
      cases inj b (e.trans f.symm)
      exact ne rfl

/-- Each placement history occurs once, including when several produce
the same final board. -/
theorem once_per_route (cs : List Int) (k : Nat) (xs : Board) :
    (typed cs k xs).Nodup :=
  (unique_results (fun _ (r : Route cs k xs _) => r) (fun _ => Function.injective_id)).2

/-- The order-preserving projection from answer positions to proofs.
No choice of a representative is needed when two boards are equal. -/
def routeAt (cs : List Int) (k : Nat) (xs : Board)
    (i : Fin (values scanning (place cs k xs)).length) : Sigma (Route cs k xs) :=
  (typed cs k xs).get (Fin.cast (by simp [← erasure]) i)

theorem routeAt_board (cs : List Int) (k : Nat) (xs : Board)
    (i : Fin (values scanning (place cs k xs)).length) :
    (routeAt cs k xs i).1 = (values scanning (place cs k xs)).get i := by
  unfold routeAt
  have eq := erasure cs k xs
  have enough : i.val < ((typed cs k xs).map Sigma.fst).length := by rw [eq]; exact i.isLt
  have here := List.getElem_map Sigma.fst (l := typed cs k xs) (h := enough)
  have read : ((typed cs k xs).map Sigma.fst)[i.val]'enough =
      (values scanning (place cs k xs)).get i := by simp only [eq, List.get_eq_getElem]
  exact here.symm.trans read

theorem routeAt_bijective (cs : List Int) (k : Nat) (xs : Board) :
    Function.Bijective (routeAt cs k xs) := by
  constructor
  · intro i j h
    exact Fin.ext (congrArg (@Fin.val (typed cs k xs).length)
      ((once_per_route cs k xs).get_inj_iff.mp h))
  · rintro ⟨b, r⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (covered r)
    exact ⟨Fin.cast (by simp [← erasure]) i, hi⟩

/-- A legal completion retains the supplied suffix. Only new rows are
restricted to the candidate columns. -/
def completions (cs : List Int) (k : Nat) (xs : Board) : Set Board :=
  {b | Separated b ∧ ∃ more : Board, more.length = k ∧
    (∀ c ∈ more, c ∈ cs) ∧ b = more.reverse ++ xs}

theorem Route.sound (r : Route cs k xs b) (initial : Separated xs) :
    b ∈ completions cs k xs := by
  induction r with
  | done => exact ⟨initial, [], rfl, by simp, rfl⟩
  | @put k xs b i legal _ ih =>
    have next := (separated_cons_iff _ _).mpr
      ⟨(scanSafe_iff_summary _ _).mpr legal, initial⟩
    obtain ⟨sep, more, len, sub, endAt⟩ := ih next
    exact ⟨sep, cs.get i :: more, by simp [len], List.forall_mem_cons.mpr
      ⟨List.get_mem _ _, sub⟩, by simpa using endAt⟩

theorem suffix_safe (ys : Board) {xs : Board}
    (h : Separated (ys ++ xs)) : Separated xs := by
  induction ys with
  | nil => exact h
  | cons c ys ih => exact ih ((separated_cons_iff _ _).mp h).2

/-- Decompose the independently stated row-pair constraints to obtain a
witness of each safe placement. -/
theorem completeness (legal : b ∈ completions cs k xs) : Nonempty (Route cs k xs b) := by
  induction k generalizing xs with
  | zero =>
    obtain ⟨_, more, len, _, rfl⟩ := legal
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨.done⟩
  | succ k ih =>
    obtain ⟨sep, _ | ⟨c, more⟩, len, sub, eq⟩ := legal
    · simp at len
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp sub
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp here
    have allowed := (separated_cons_iff _ _).mp
      (suffix_safe more.reverse (xs := cs.get i :: xs) (eq ▸ sep))
    obtain ⟨r⟩ := ih (xs := cs.get i :: xs) ⟨sep, more, by simpa using len, rest, eq⟩
    exact ⟨.put i ((scanSafe_iff_summary _ _).mp allowed.1) r⟩

theorem membership (initial : Separated xs) :
    b ∈ values scanning (place cs k xs) ↔ b ∈ completions cs k xs := by
  rw [← erasure, List.mem_map]
  constructor
  · rintro ⟨⟨board, r⟩, _, rfl⟩
    exact r.sound initial
  · intro h
    obtain ⟨r⟩ := completeness h
    exact ⟨⟨b, r⟩, covered r, rfl⟩

/-- A closed call. The initial board can be partial, and candidate
columns need neither be ordered mathematically nor distinct. -/
structure Call where
  columns : List Int
  remaining : Nat
  board : Board
  valid : Separated board

abbrev Proofs := Σ p : Call, List (Sigma (Route p.columns p.remaining p.board))

def derive (p : Call) : Proofs :=
  ⟨p, typed p.columns p.remaining p.board⟩

def support (ps : Proofs) : Set Board :=
  {b | ∃ t ∈ ps.2, t.1 = b}

def geometry (p : Call) : Set Board :=
  completions p.columns p.remaining p.board

theorem agree (p : Call) : support (derive p) = geometry p := by
  ext b
  rw [geometry, ← membership p.valid, ← erasure, List.mem_map]
  rfl

def comparison : Comparison.{0, 0, 0} Closed :=
  triangleOfThree derive support geometry agree

def oneRow (cs : List Int) : Call := ⟨cs, 1, [], by simp [Separated]⟩

/-- Two occurrences with one output. Their proofs carry different
positions in the candidate list. -/
theorem duplicate :
    (typed [1, 1] 1 []).map (fun r => (r.1, r.2.choices)) =
      [([1],[0]), ([1],[1])] := by decide +kernel

theorem loses : comparison.LosesProgramInformation := by
  apply triangleOfThree_loses derive support geometry agree
    (left := oneRow [1]) (right := oneRow [1, 1])
  · intro h
    have := congrArg Call.columns h
    contradiction
  · ext b
    simp [geometry, completions, oneRow]

/-- For size zero the base clause fires without requesting columns. -/
def start (n : Nat) : Call := ⟨countdown n, n, [], by simp [Separated]⟩

theorem mask_order (n : Nat) :
    (derive (start n)).2.map Sigma.fst =
      Masks.search n (columnsFor n) n [] ⟨0, 0, 0⟩ := by
  change (typed (countdown n) n []).map Sigma.fst = _
  rw [erasure, operational, Masks.all_boards]
  cases n with
  | zero => rfl
  | succ n => rw [countdown_eq]

theorem standard (n : Nat) : geometry (start n) = solutions n := by
  rw [← agree]
  ext b
  change (∃ t ∈ (derive (start n)).2, t.1 = b) ↔ _
  rw [← List.mem_map (f := Sigma.fst), mask_order]
  exact (Masks.exactly_once n).2 b

theorem eight : (derive (start 8)).2.length = 92 := by
  rw [← List.length_map (f := Sigma.fst), mask_order, Masks.eight]

/-! ## When the board itself identifies the derivation -/

def answers (p : Call) := values scanning (place p.columns p.remaining p.board)

abbrev Derivation (p : Call) := Sigma (Route p.columns p.remaining p.board)

def forgetRoute (p : Call) (x : Derivation p) : ↥(geometry p) :=
  ⟨x.1, x.2.sound p.valid⟩

/-- The criterion is uniqueness of the returned boards. A repeated
candidate eliminated by every guard need not prevent exactness. -/
theorem forgetRoute_iff (p : Call) :
    Function.Bijective (forgetRoute p) ↔ (answers p).Nodup := by
  rw [List.nodup_iff_injective_get]
  have atRow := routeAt_board p.columns p.remaining p.board
  obtain ⟨inj, onto⟩ := routeAt_bijective p.columns p.remaining p.board
  constructor
  · intro h i j eq
    apply inj
    apply h.1
    exact Subtype.ext ((atRow i).trans (eq.trans (atRow j).symm))
  · intro noDup
    constructor
    · intro a b eq
      obtain ⟨i, rfl⟩ := onto a
      obtain ⟨j, rfl⟩ := onto b
      have same := congrArg Subtype.val eq
      have ij := noDup ((atRow i).symm.trans (same.trans (atRow j)))
      exact congrArg _ ij
    · rintro ⟨b,h⟩
      obtain ⟨r⟩ := completeness h
      exact ⟨⟨b,r⟩, rfl⟩

open CategoryTheory

/-- For a fixed call, compare answer occurrences with their dependent
proofs and the independently defined legal extensions. -/
noncomputable def occurrenceExact (p : Call) (h : (answers p).Nodup) :
    Exact.{0, 0, 0} Closed where
  program := closedFace (Fin (answers p).length)
  logic := closedFace (Derivation p)
  space := closedFace ↥(geometry p)
  programLogic := (Functor.const Closedᵒᵖ).mapIso
    (Equiv.ofBijective _ (routeAt_bijective p.columns p.remaining p.board)).toIso
  logicSpace := (Functor.const Closedᵒᵖ).mapIso
    (Equiv.ofBijective _ ((forgetRoute_iff p).mpr h)).toIso

/-- The composite sends a position to its actual answer, even when
another bijection would enumerate the same set. -/
theorem exact_at (p : Call) (h : (answers p).Nodup) (i : Fin (answers p).length) :
    ((occurrenceExact p h).programSpace.hom.app
      (Opposite.op (Discrete.mk PUnit.unit)) i : ↥(geometry p)).val = (answers p).get i :=
  routeAt_board _ _ _ i

theorem standard_once (n : Nat) : (answers (start n)).Nodup := by
  have order := mask_order n
  change (typed (countdown n) n []).map Sigma.fst = _ at order
  rw [erasure] at order
  rw [show answers (start n) = _ from order]
  exact (Masks.exactly_once n).1

/-- By `standard` the space here is the set of geometric solutions. -/
noncomputable def queensExact (n : Nat) : Exact.{0, 0, 0} Closed :=
  occurrenceExact (start n) (standard_once n)

/-- Reversing the choices at *each* row reverses the complete
depth-first stream. The order of rows inside a board is unchanged.
This holds even with repeated offers and failing branches. -/
theorem reverse_offers (answer : ∀ u, Reply u) (cs : List Int) (k : Nat) (xs : Board) :
    values answer (place cs.reverse k xs) = (values answer (place cs k xs)).reverse := by
  rw [operational, operational]
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    simp only [enumerateScan, scanChoices, List.filter_reverse, List.reverse_flatMap]
    exact List.flatMap_congr fun c _ => ih (c :: xs)

/-- Opposite order to the written clauses of pick. At size zero,
place returns before consulting the menu. -/
def reverseStart (n : Nat) : Call := { start n with columns := (countdown n).reverse }

theorem reverse_standard (n : Nat) :
    answers (reverseStart n) = (answers (start n)).reverse ∧
    geometry (reverseStart n) = solutions n ∧ (answers (reverseStart n)).Nodup := by
  have order : answers (reverseStart n) = (answers (start n)).reverse :=
    reverse_offers scanning (countdown n) n []
  refine ⟨order, ?_, by rw [order, List.nodup_reverse]; exact standard_once n⟩
  rw [← standard]
  simp [geometry, completions, reverseStart, start]

noncomputable def reverseExact (n : Nat) : Exact.{0, 0, 0} Closed :=
  occurrenceExact (reverseStart n) (reverse_standard n).2.2

#print axioms reverse_offers
#print axioms reverse_standard
#print axioms reverseExact

theorem duplicate_not_exact : ¬ Function.Bijective (forgetRoute (oneRow [1,1])) := by
  rw [forgetRoute_iff]
  change ¬ [[(1 : Int)], [1]].Nodup
  decide

/-- Repeating a rejected candidate can leave an exact, nonempty answer. -/
theorem duplicate_rejected :
    let p : Call := ⟨[1, 1, 3], 1, [1], by simp [Separated]⟩
    Function.Bijective (forgetRoute p) ∧ answers p = [[3, 1]] := by
  intro p
  rw [forgetRoute_iff, show answers p = [[3, 1]] from rfl]
  exact ⟨List.nodup_singleton _, rfl⟩

/-- A call starting with an illegal suffix cannot unconditionally claim
to enumerate geometrically separated boards. -/
theorem invalid_start :
    [1,1] ∈ values scanning (place [] 0 [1,1]) ∧
    [1,1] ∉ completions [] 0 [1,1] := by
  refine ⟨List.mem_singleton_self _, fun h => ?_⟩
  exact ((separated_cons_iff 1 [1]).mp h.1).1.1 rfl

/-! ## Missing guards -/

open RequestFrontier

/-- An unanswered guard prevents final readout. Once all the replies
are in, the two sides of a choice are read in clause order. -/
def finished {A : Type} : Tree Query Reply A → Option (List A)
  | .answer a _ => some [a]
  | .noneLeft _ => some []
  | .wait .. => none
  | .both l r => List.append <$> finished l <*> finished r

def full : Known Reply := fun u => some (indexed u)

private theorem readout {A : Type} {p : Search A} {t : Tree Query Reply A} {r : Reads Reply}
    (h : Runs full r p t) : finished t = some (values indexed p) := by
  induction h with
  | done | failed => rfl
  | fork _ _ l r => simp [finished, l, r, values, table]
  | stop h => simp [full] at h
  | reply h _ ih =>
    obtain rfl := Option.some.inj h
    rw [at_guard]
    exact ih

/-- All supplied answers decided their precise guard. A partial run
can therefore finish by consulting the sets, even if its earlier
answers used the scan. Any such resumption preserves both occurrence
order and the erasure of the placement evidence. -/
theorem resume {known : Known Reply} {saved : Tree Query Reply Board}
    (h : Runs known [] (place cs k xs) saved) :
    (∃ next, Resumes full saved next) ∧
      ∀ next, Resumes full saved next →
        finished next = some ((typed cs k xs).map Sigma.fst) := by
  have extendsKnown : RetainedAnswers.Refines known full :=
    fun u reply _ => congrArg some (Subsingleton.elim (indexed u) reply)
  constructor
  · obtain ⟨next, hn⟩ := realizes full [] (place cs k xs)
    exact ⟨next, h.replay_iff.mpr ⟨by simp [Current], extendsKnown.preserves _, hn⟩⟩
  · intro next hn
    rw [readout (h.replay_iff.mp hn).2.2, erasure, operational, operational]

/-- A missing decision at the first row leaves both branches pending.
Their equal board answers are still two occurrences on resumption. -/
theorem suspended_pair :
    ∃ t, Runs (fun _ => none) [] (place [1,1] 1 []) t ∧ finished t = none ∧
      (∃ next, Resumes full t next) ∧
      ∀ next, Resumes full t next → finished next = some [[1],[1]] := by
  have pause : ∃ t, Runs (fun _ => none) [] (place [1,1] 1 []) t ∧ finished t = none :=
    ⟨_, .fork (.stop rfl) (.fork (.stop rfl) .failed), rfl⟩
  obtain ⟨t, h, pending⟩ := pause
  obtain ⟨wakes, exactRows⟩ := resume h
  refine ⟨t, h, pending, wakes, fun next hn => ?_⟩
  rw [exactRows next hn, erasure, operational]
  rfl

/-- Repeating a rejected candidate can preserve the entire final answer
and change the open state. With only 3 decided, one, two or any number
of copies of 1 still have to be answered. No further board is published. -/
theorem rejected_pending (n : Nat) :
    let known : Known Reply := fun u => if u.1 = 3 then some (indexed u) else none
    let rows := RetainedAnswers.run known (place (List.replicate n 1 ++ [3]) 1 [1])
    RetainedAnswers.ready rows = {[3,1]} ∧ (RetainedAnswers.pending rows).card = n ∧
    rows.bind (RetainedAnswers.wake full) = {.answer [3,1]} := by
  intro known
  let rows := fun n => RetainedAnswers.run known (place (List.replicate n 1 ++ [3]) 1 [1])
  change RetainedAnswers.ready (rows n) = _ ∧ (RetainedAnswers.pending (rows n)).card = n ∧
    (rows n).bind _ = _
  induction n with
  | zero =>
    have base : rows 0 =
        ({.answer [3,1]} : Multiset (RetainedAnswers.Branch Query Reply Board)) := by
      change ({.answer [3,1]} : Multiset (RetainedAnswers.Branch Query Reply Board)) + 0 = _
      exact add_zero _
    simp [base, RetainedAnswers.ready, RetainedAnswers.pending, RetainedAnswers.wake]
  | succ n ih =>
    let w : RetainedAnswers.Branch Query Reply Board :=
      .wait (1, [1]) fun
        | .isFalse _ => .fail
        | .isTrue _ => .ret [1,1]
    have step : rows (n+1) = {w} + rows n := by
      dsimp only [rows]
      rw [List.replicate_succ, List.cons_append]
      simp only [place, pick, continueWith, RetainedAnswers.run]
      congr 1
      simp only [known, show ¬ (1 : Int) = 3 by decide, ite_false]
      congr 2
      funext a
      rw [Subsingleton.elim a (indexed (1, [1]))]
      rfl
    have rejected : RetainedAnswers.wake full w = 0 := by rfl
    obtain ⟨answers, pending, more⟩ := ih
    rw [step, Multiset.add_bind, Multiset.singleton_bind, rejected, zero_add, more]
    simp [RetainedAnswers.ready, RetainedAnswers.pending, w] at answers pending ⊢
    exact ⟨answers, by omega⟩

/-! ## Positive gaps over natural columns -/

namespace Natural

open Mettapedia.TypeTheory.MaterialSets.Hypersets

abbrev widen (xs : List Nat) : Board := List.map (fun x : Nat => (x : Int)) xs

/-- Two unequal endpoints determine a unique direction and positive gap. -/
inductive Apart : Nat → Nat → Type
  | before (a gap : Nat) : Apart a (a + gap.succ)
  | after (a gap : Nat) : Apart (a + gap.succ) a

variable {x y q d : Nat} {cs xs ys : List Nat}

theorem apart_iff : Nonempty (Apart x y) ↔ x ≠ y := by
  constructor
  · rintro ⟨h⟩
    cases h <;> omega
  · intro neq
    by_cases h : x < y
    · have hgap (g : Nat) (he : y = x + g.succ) : Nonempty (Apart x y) :=
        he ▸ ⟨.before x g⟩
      exact hgap (y - x - 1) (by omega)
    · have hgap (g : Nat) (he : x = y + g.succ) : Nonempty (Apart x y) :=
        he ▸ ⟨.after y g⟩
      exact hgap (x - y - 1) (by omega)

instance : Subsingleton (Apart x y) where
  allEq a b := by
    have same {i j : Nat} (u : Apart i j) {i' j' : Nat} (v : Apart i' j')
        (hi : i = i') (hj : j = j') : HEq u v := by
      cases u with
      | before a g =>
        cases v with
        | before b h =>
          obtain rfl := hi
          obtain rfl : g = h := by omega
          rfl
        | after => omega
      | after a g =>
        cases v with
        | before => omega
        | after b h =>
          obtain rfl := hj
          obtain rfl : g = h := by omega
          rfl
    exact eq_of_heq (same a b rfl rfl)

inductive Clear (q : Nat) : Nat → List Nat → Type
  | noRows (d : Nat) : Clear q d []
  | pass {d r : Nat} {xs : List Nat} : Apart q r → Apart q (r+d) → Apart (q+d) r →
      Clear q (d+1) xs → Clear q d (r :: xs)

instance : Subsingleton (Clear q d xs) where
  allEq a b := by
    induction a with
    | noRows => cases b; rfl
    | pass _ _ _ _ ih =>
      cases b
      congr 1
      all_goals first | apply Subsingleton.elim | apply ih

/-- Writing the downward test as q+d ≠ r avoids truncated subtraction. -/
theorem clear_iff : Nonempty (Clear q d xs) ↔ ScanSafe q (widen xs) d := by
  induction xs generalizing d with
  | nil => exact ⟨fun _ => trivial, fun _ => ⟨.noRows d⟩⟩
  | cons r xs ih =>
    change _ ↔ ScanSafe q ((r : Int) :: widen xs) d
    rw [ScanSafe]
    constructor
    · rintro ⟨h⟩
      cases h with
      | pass c u l t =>
        have column := apart_iff.mp ⟨c⟩
        have rising := apart_iff.mp ⟨u⟩
        have falling := apart_iff.mp ⟨l⟩
        exact ⟨by omega, by omega, by omega, (ih (d := d+1)).mp ⟨t⟩⟩
    · rintro ⟨c,u,l,t⟩
      obtain ⟨h⟩ := (ih (d := d+1)).mpr t
      obtain ⟨a⟩ := apart_iff.mpr (show q ≠ r by omega)
      obtain ⟨b⟩ := apart_iff.mpr (show q ≠ r+d by omega)
      obtain ⟨e⟩ := apart_iff.mpr (show q+d ≠ r by omega)
      exact ⟨.pass a b e h⟩

noncomputable section

variable {D : PresentedType Nat}

/-- Reuse the family derived from the two occurrence constructors. -/
abbrev Occurs (D : PresentedType Nat) (q : Nat) (cs : List Nat) := MaterialOccurrence.Tree D q cs

def position (e : Occurs D q cs) : Fin (widen cs).length :=
  let p := MaterialOccurrence.occurrence D q cs e
  ⟨p.val, by
    obtain ⟨i, _⟩ := List.getElem?_eq_some_iff.mp p.property
    simpa [widen] using i⟩

theorem at_position (e : Occurs D q cs) : (widen cs).get (position e) = (q : Int) := by
  obtain ⟨i, hi⟩ := List.getElem?_eq_some_iff.mp
    (MaterialOccurrence.occurrence D q cs e).property
  exact (List.getElem_map (fun x : Nat => (x : Int)) (l := cs) (h := by simpa using i)).trans
    (congrArg (fun x : Nat => (x : Int)) hi)

/-- An alternative reading of a chosen occurrence uses the graph
of the column list in the material interpretation. -/
theorem graph_iff (e : Occurs D q cs) (y : Nat) :
    HSet.kpair (NaturalOrdinalModel.ordinal (position e).val) (D.value y) ∈ D.positions cs ↔
      q = y := by
  rw [D.position_iff]
  change cs[(MaterialOccurrence.occurrence D q cs e).val]? = some y ↔ _
  rw [(MaterialOccurrence.occurrence D q cs e).property, Option.some.injEq]

private theorem recover (D : PresentedType Nat) (cs : List Nat) (i : Fin (widen cs).length) :
    ∃ q, ∃ p : Occurs D q cs, position p = i := by
  have bound : i.val < cs.length := by simpa [widen] using i.isLt
  let e : MaterialOccurrence.Position cs[i.val] cs := ⟨i.val, List.getElem?_eq_getElem bound⟩
  refine ⟨cs[i.val], (MaterialOccurrence.occurrence D _ _).symm e, Fin.ext ?_⟩
  exact congrArg (fun p : MaterialOccurrence.Position cs[i.val] cs => p.val)
    ((MaterialOccurrence.occurrence D _ _).apply_symm_apply e)

private theorem position_inj (a b : Occurs D q cs) (e : position a = position b) : a = b :=
  (MaterialOccurrence.occurrence D q cs).injective
    (Subtype.ext (congrArg Fin.val e))

/-- The selected occurrence supplies the column of the next board.
The positive-gap hypotheses, including their directions, are data. -/
inductive Route (D : PresentedType Nat) (cs : List Nat) : Nat → List Nat → List Nat → Type
  | finish {xs : List Nat} : Route D cs 0 xs xs
  | put {k q : Nat} {xs ys : List Nat} : Occurs D q cs → Clear q 1 xs →
      Route D cs k (q :: xs) ys → Route D cs (k+1) xs ys

def Route.choices : {k : Nat} → {xs ys : List Nat} → Route D cs k xs ys → List Nat
  | _, _, _, .finish => []
  | _, _, _, .put e _ r => (position e).val :: r.choices

private theorem choices_inj (a b : Route D cs k xs ys) (h : a.choices = b.choices) :
    a = b := by
  induction a with
  | finish => cases b; rfl
  | @put k q xs ys p ok r ih =>
    cases b with
    | @put _ q' _ _ p' ok' r' =>
      obtain ⟨index, tail⟩ := List.cons.inj h
      have ei : position p = position p' := Fin.ext index
      have agree := (at_position p).symm.trans ((congrArg (widen cs).get ei).trans (at_position p'))
      obtain rfl : q = q' := by exact_mod_cast agree
      obtain rfl := position_inj p p' ei
      obtain rfl := Subsingleton.elim ok ok'
      rw [ih r' tail]

/-- Reindex the continuation at the column selected by its position. -/
def placeAt {c : Int} (i : Fin (widen cs).length) (eq : (widen cs).get i = c)
    (ok : AllowedAt (widen xs).length c (ofPlaced (widen xs)))
    (r : Queens.Route (widen cs) k (c :: widen xs) (widen ys)) :
    Queens.Route (widen cs) (k+1) (widen xs) (widen ys) := by
  subst c
  exact .put i ok r

private theorem placeAt_choices {c : Int} (i : Fin (widen cs).length) (eq : (widen cs).get i = c)
    (ok : AllowedAt (widen xs).length c (ofPlaced (widen xs)))
    (r : Queens.Route (widen cs) k (c :: widen xs) (widen ys)) :
    (placeAt i eq ok r).choices = i.val :: r.choices := by
  subst c
  rfl

def translate : {k : Nat} → {xs ys : List Nat} → Route D cs k xs ys →
    Queens.Route (widen cs) k (widen xs) (widen ys)
  | _, _, _, .finish => .done
  | _, _, _, .put e h r => placeAt (position e) (at_position e)
      ((scanSafe_iff_summary _ _).mp (clear_iff.mp ⟨h⟩)) (translate r)

theorem choices (r : Route D cs k xs ys) : (translate r).choices = r.choices := by
  induction r with
  | finish => rfl
  | put e h r ih => rw [translate, placeAt_choices, ih]; rfl

private theorem signed_choices_inj {cs : List Int} {xs ys : Board}
    (a b : Queens.Route cs k xs ys) (h : a.choices = b.choices) : a = b := by
  induction a with
  | done => cases b; rfl
  | put i ok _ ih =>
    cases b with
    | put j _ r =>
      obtain ⟨index, tail⟩ := List.cons.inj h
      obtain rfl : i = j := Fin.ext index
      rw [ih r tail]

private theorem recover_choices (D : PresentedType Nat) {a b : Board}
    (r : Queens.Route (widen cs) k a b) (ha : a = widen xs) (hb : b = widen ys) :
    ∃ t : Route D cs k xs ys, t.choices = r.choices := by
  induction r generalizing xs with
  | @done a =>
    have inj : Function.Injective widen := by
      exact (List.map_injective_iff (f := fun x : Nat => (x : Int))).mpr Nat.cast_injective
    obtain rfl := inj (ha.symm.trans hb)
    exact ⟨.finish, rfl⟩
  | @put k a b i ok _ ih =>
    subst a
    obtain ⟨q, e, rfl⟩ := recover D cs i
    have safe := (scanSafe_iff_summary _ _).mpr ok
    rw [at_position e] at safe
    obtain ⟨g⟩ := clear_iff.mpr safe
    obtain ⟨next,h⟩ := ih (xs := q :: xs) (by rw [at_position e]; rfl) hb
    exact ⟨.put e g next, congrArg ((position e).val :: ·) h⟩

/-- Each column occurrence is retained at the original depth and both
endpoints are fixed. The inverse recovers the direction and width of
every positive gap. -/
def routes (D : PresentedType Nat) (cs : List Nat) (k : Nat) (xs ys : List Nat) :
    Route D cs k xs ys ≃ Queens.Route (widen cs) k (widen xs) (widen ys) :=
  Equiv.ofBijective translate (by
    constructor
    · intro a b e
      apply choices_inj
      rw [← choices, ← choices, e]
    · intro r
      obtain ⟨t,h⟩ := recover_choices D r rfl rfl
      exact ⟨t, signed_choices_inj _ _ ((choices t).trans h)⟩)

theorem choices_eq (t : Route D cs k xs ys) :
    (routes D cs k xs ys t).choices = t.choices := choices t

theorem reflects_choices (D : PresentedType Nat)
    (r : Queens.Route (widen cs) k (widen xs) (widen ys)) :
    ((routes D cs k xs ys).symm r).choices = r.choices := by
  rw [← choices_eq, Equiv.apply_symm_apply]

theorem accepted_iff (D : PresentedType Nat) (initial : Separated (widen xs)) :
    Nonempty (Route D cs k xs ys) ↔ widen ys ∈ completions (widen cs) k (widen xs) := by
  rw [Equiv.nonempty_congr (routes D cs k xs ys)]
  exact ⟨fun ⟨r⟩ => r.sound initial, completeness⟩

/-- Positive columns in the order of the countdown. -/
def columns (n : Nat) : List Nat := ((List.range n).map Nat.succ).reverse

theorem widen_columns (n : Nat) : widen (columns n) = columnsFor n := by
  simp [widen, columns, columnsFor, List.map_reverse, List.map_map, Function.comp_def]

theorem countdown_position {n : Nat} (e : Occurs D q (columns n)) :
    (position e).val = n - q := by
  change (MaterialOccurrence.occurrence D q (columns n) e).val = _
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp
    (MaterialOccurrence.occurrence D q (columns n) e).property
  have column (i : Nat) (h : i < (columns n).length) : i = n - (columns n)[i] := by
    simp only [columns, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_reverse, List.length_map, List.length_range] at h ⊢
    omega
  simpa only [value] using column _ bound

/-- The order on the route is the reverse of the new cells on the board. -/
theorem readback {n : Nat} (r : Route D (columns n) k xs ys) :
    xs.reverse.map (n - ·) ++ r.choices = ys.reverse.map (n - ·) := by
  induction r with
  | finish => simp [Route.choices]
  | put e _ _ ih =>
    rw [Route.choices, countdown_position]
    simp only [List.reverse_cons, List.map_append, List.map_singleton] at *
    simpa [List.append_assoc] using ih

theorem review_iff (D : PresentedType Nat) (n : Nat) (ys : List Nat) :
    Nonempty (Route D (columns n) n [] ys) ↔ widen ys ∈ solutions n := by
  have empty : Separated (widen []) := by simp [Separated, widen]
  rw [accepted_iff D empty, ← membership empty, operational, widen_columns]
  exact search_iff n _

/-- The diagonal signs reject opposite attacks. Natural subtraction
would incorrectly reject the safe zero column at distance two. -/
theorem signs :
    ¬ Nonempty (Clear 1 1 [2]) ∧ ¬ Nonempty (Clear 2 1 [1]) ∧
    Nonempty (Clear 0 2 [1]) ∧ (1 - 2 : Nat) = 0 := by
  simp only [clear_iff]
  decide

end

end Natural

#print axioms operational
#print axioms routeAt_board
#print axioms routeAt_bijective
#print axioms agree
#print axioms mask_order
#print axioms standard
#print axioms eight
#print axioms forgetRoute_iff
#print axioms exact_at
#print axioms queensExact
#print axioms duplicate_not_exact
#print axioms duplicate_rejected
#print axioms invalid_start
#print axioms loses
#print axioms duplicate
#print axioms resume
#print axioms suspended_pair
#print axioms rejected_pending
#print axioms Natural.clear_iff
#print axioms Natural.graph_iff
#print axioms Natural.routes
#print axioms Natural.choices_eq
#print axioms Natural.reflects_choices
#print axioms Natural.review_iff
#print axioms Natural.readback
#print axioms Natural.signs

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens
