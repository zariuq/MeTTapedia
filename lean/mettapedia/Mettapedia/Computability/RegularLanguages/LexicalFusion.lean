module

public import Mettapedia.Computability.RegularLanguages.LexicalRecognition

/-!
# Fused lexical selection, successor chains and block composition

A report contains the first accepting endpoint in the ranked input
and the surviving edges. Empty decoding at that endpoint does not
promote the next endpoint. The streaming algorithm scans forward and
lets a later, longer match replace earlier offers of the same kind.
It keeps no history of discarded acceptances.

Equality with the uncompressed specification is literal list equality,
so ordering, payloads and multiplicity at distinct kinds are preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Reports

universe u v
variable {α : Type u} {κ : Type v}

universe w
variable {β : Type w}

structure Report (β : Type w) where
  primary : Option ℕ
  choices : List β

namespace Report

def empty : Report β := ⟨none,[]⟩

variable [DecidableEq κ] (key : β → κ)

def combine (x y : Report β) : Report β :=
  ⟨x.primary.or y.primary, merge key x.choices y.choices⟩

@[simp] theorem combine_empty (x : Report β) : combine key x empty = x := by
  cases x with
  | mk p xs => cases p <;> simp [combine,empty]

@[simp] theorem empty_combine (x : Report β) : combine key empty x = x := by
  cases x; simp [combine,empty]

theorem combine_assoc (x y z : Report β) :
    combine key (combine key x y) z = combine key x (combine key y z) := by
  unfold combine
  simp only [merge_assoc]
  cases x.primary <;> rfl

variable (decode : LexerMatch → List β)

def ranked (events : List LexerMatch) : Report β :=
  ⟨events.head?.map LexerMatch.length,select key (events.flatMap decode)⟩

@[simp] theorem ranked_nil : ranked key decode [] = empty := rfl

theorem ranked_append (xs ys : List LexerMatch) :
    ranked key decode (xs ++ ys) =
      combine key (ranked key decode xs) (ranked key decode ys) := by
  simp only [ranked,combine,List.flatMap_append,select_append]
  cases xs <;> rfl

end Report

namespace Recognizer
open Report

variable (R : Recognizer α) [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β)

theorem history_none (n : ℕ) (xs : List α) : R.history none n xs = [] := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    change R.history none (n+1) xs ++ R.batch none (n+1) = []
    simp [ih,batch]

def fused (s : R.State) (n : ℕ) (prior : Report β) : List α → Report β
  | [] => prior
  | a :: xs =>
    match R.advance s a with
    | none => prior
    | some t =>
      let recent := ranked key decode (R.batch (some t) (n+1))
      fused (some t) (n+1) (combine key recent prior) xs

theorem fusion (s : R.State) (n : ℕ) (prior : Report β) (xs : List α) :
    R.fused key decode s n prior xs =
      combine key (ranked key decode (R.history s n xs)) prior := by
  induction xs generalizing s n prior with
  | nil => simp [fused,history]
  | cons a xs ih =>
    rw [fused,history]
    cases h : R.advance s a with
    | none => simp [history_none,batch]
    | some t => simp only [ih,ranked_append,combine_assoc]

theorem fused_append (s : R.State) (n : ℕ) (prior : Report β) (xs ys : List α) :
    R.fused key decode s n prior (xs ++ ys) =
      R.fused key decode (R.run s xs) (n + xs.length) (R.fused key decode s n prior xs) ys := by
  simp only [fusion,history_append,ranked_append,combine_assoc]

def report (xs : List α) : Report β := R.fused key decode R.initial 0 empty xs

theorem report_eq (xs : List α) :
    R.report key decode xs = ranked key decode (R.history R.initial 0 xs) := by
  rw [report,fusion,combine_empty]

theorem exact_first (xs : List α) (t : β) :
    t ∈ (R.report key decode xs).choices ↔
      First key t ((R.history R.initial 0 xs).flatMap decode) := by
  rw [report_eq]
  exact mem_select _

theorem no_duplicate_kinds (xs : List α) :
    ((R.report key decode xs).choices.map key).Nodup := by
  rw [report_eq]
  exact distinct _ _

theorem preserves_order (xs : List α) :
    List.Sublist (R.report key decode xs).choices ((R.history R.initial 0 xs).flatMap decode) := by
  rw [report_eq]
  exact sublist _ _

section Policy

variable {R : Recognizer α} {rules : List (LexerRule α)}

/-- This decoder keeps exactly the input match and its authored index. -/
def singleton (m : LexerMatch) : List LexerMatch := [m]

@[simp] theorem flat_singleton (xs : List LexerMatch) : xs.flatMap singleton = xs := by
  induction xs <;> simp_all [singleton]

theorem Recognizes.primary (ok : R.Recognizes rules) (xs : List α) :
    (R.report key decode xs).primary = (lexOne rules xs).map LexerMatch.length := by
  rw [report_eq,ranked,ok.head]

theorem Recognizes.decision (ok : R.Recognizes rules) (kind : ℕ → κ) (xs : List α)
    (m : LexerMatch) :
    m ∈ (R.report (code kind) singleton xs).choices ↔ Wins rules kind xs m := by
  rw [report_eq,ranked,flat_singleton]
  exact ok.selected_iff _ _ _

theorem Recognizes.definitions (ok : R.Recognizes rules) (xs : List α) (m : LexerMatch) :
    m ∈ (R.report LexerMatch.ruleIndex singleton xs).choices ↔ m ∈ lexerCandidates rules xs := by
  rw [report_eq,ranked,flat_singleton]
  exact ok.per_definition _ _

theorem Recognizes.ordered_ties (ok : R.Recognizes rules) (xs : List α) :
    (R.report (fun _ => ()) singleton xs).choices = (lexOne rules xs).toList := by
  rw [report_eq,ranked,flat_singleton]
  exact ok.single_group _

theorem Recognizes.chosen (ok : R.Recognizes rules) (kind : ℕ → κ) (xs : List α) :
    (R.report (code kind) singleton xs).choices.head? = lexOne rules xs := by
  rw [report_eq,ranked,flat_singleton,head_select,ok.head]

end Policy

end Recognizer

end Reports

/-!
## Incremental winners by moving one definition to the front

Slices arrive in increasing endpoint order. Within each slice the
earlier authored offer has priority. Moving offers to the front from
right to left puts that earlier offer first, with its exact payload.
The previous winner of the same key is removed at each update. The
result agrees as a list with offline selection, even when a slice
contains the same definition several times or decodes to nothing.
-/

section Moves
universe u v w
variable {α : Type u} {κ : Type v} {β : Type w} [DecidableEq κ] (key : β → κ)

def moveToFront (prior : List β) (x : β) :=
  x :: prior.filter (fun y => decide (key y ≠ key x))

theorem move_distinct {prior : List β} (unique : (prior.map key).Nodup) (x : β) :
    ((moveToFront key prior x).map key).Nodup := by
  rw [moveToFront,List.map_cons,List.nodup_cons]
  constructor
  · intro h
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp mem).2 eq
  · have old := List.pairwise_map.mp (show List.Pairwise (· ≠ ·) (prior.map key) from unique)
    exact List.pairwise_map.mpr (old.filter _)

theorem move_singleton (prior : List β) (x : β) :
    moveToFront key prior x = merge key [x] prior := by simp [moveToFront,merge]

theorem select_cons (x : β) (xs : List β) :
    select key (x :: xs) = moveToFront key (select key xs) x := by
  have one : select key [x] = [x] := by simp [select,visit]
  rw [move_singleton,← one,← select_append]
  rfl

def acceptSlice (prior slice : List β) := slice.reverse.foldl (moveToFront key) prior

theorem acceptSlice_eq (prior slice : List β) :
    acceptSlice key prior slice = merge key (select key slice) prior := by
  induction slice with
  | nil => simp [acceptSlice,select,visit]
  | cons x xs ih =>
    rw [acceptSlice,List.reverse_cons,List.foldl_append]
    change moveToFront key (acceptSlice key prior xs) x = _
    rw [ih,select_cons,move_singleton,move_singleton,merge_assoc]

theorem fold_slices (prior : List β) (slices : List (List β)) :
    slices.foldl (acceptSlice key) prior =
      merge key (select key slices.reverse.flatten) prior := by
  induction slices generalizing prior with
  | nil => simp [select,visit]
  | cons slice slices ih =>
    rw [List.foldl_cons,ih,acceptSlice_eq,List.reverse_cons,List.flatten_append,
        List.flatten_singleton,select_append,merge_assoc]

theorem forward_eq_offline (slices : List (List β)) :
    slices.foldl (acceptSlice key) [] = select key slices.reverse.flatten := by
  rw [fold_slices,merge_nil]

theorem slice_winners (slices : List (List β)) :
    let winners := slices.foldl (acceptSlice key) []
    (winners.map key).Nodup ∧ ∀ x, x ∈ winners ↔ First key x slices.reverse.flatten := by
  rw [forward_eq_offline]
  exact ⟨distinct _ _,fun _ => mem_select _⟩

/-- Left-to-right updates would reverse the authored priorities and
keep the wrong occurrence of key 1 at the later endpoint. -/
theorem move_direction :
    let slices : List (List (ℕ × ℕ)) := [[(0,7),(1,8)],[(1,10),(2,11),(1,12)]]
    slices.foldl (acceptSlice Prod.fst) [] = [(1,10),(2,11),(0,7)] ∧
    slices.foldl (fun old slice => slice.foldl (moveToFront Prod.fst) old) [] =
      [(1,12),(2,11),(0,7)] := by decide +kernel

namespace Recognizer
open Report

variable (R : Recognizer α) (decode : LexerMatch → List β)

def moveScan (s : R.State) (n : ℕ) (prior : Report β) : List α → Report β
  | [] => prior
  | a :: xs =>
    match R.advance s a with
    | none => prior
    | some t =>
      let slice := R.batch (some t) (n+1)
      let newest := (slice.head?.map LexerMatch.length).or prior.primary
      let winners := acceptSlice key prior.choices (slice.flatMap decode)
      moveScan (some t) (n+1) ⟨newest,winners⟩ xs

theorem moveScan_eq_fused (s : R.State) (n : ℕ) (prior : Report β) (xs : List α) :
    R.moveScan key decode s n prior xs = R.fused key decode s n prior xs := by
  induction xs generalizing s n prior with
  | nil => rfl
  | cons a xs ih =>
    rw [moveScan,fused]
    cases R.advance s a with
    | none => rfl
    | some t =>
      simp only [ih,acceptSlice_eq]
      rfl

theorem moveScan_eq_ranked (xs : List α) :
    R.moveScan key decode R.initial 0 empty xs =
      ranked key decode (R.history R.initial 0 xs) := by
  rw [moveScan_eq_fused,fusion,combine_empty]

theorem Recognizes.move_definitions {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) (xs : List α) (m : LexerMatch) :
    m ∈ (R.moveScan LexerMatch.ruleIndex singleton R.initial 0 empty xs).choices ↔
      m ∈ lexerCandidates rules xs := by
  rw [moveScan_eq_fused]
  exact ok.definitions xs m

end Recognizer
end Moves

/-!
## Lexical survivors, payload provenance and distinct successors

A decoding family can offer no interpretation, one interpretation or
several for an accepting rule. Its order is part of the policy. Definition
identity is distinct from the possibly shared result category. The first
surviving occurrence has its original payload. A successor is visited once
per surviving endpoint and is marked primary only at the longest raw
acceptance, even when that acceptance has no decoded alternatives.
-/

section Survivors

universe u v
variable {α : Type u} {κ : Type v}

universe w
variable {β : Type w}

structure Offer (κ : Type v) (β : Type w) where
  source : LexerMatch
  kind : κ
  payload : β
  deriving DecidableEq, Repr

namespace Offer

def endpoint (x : Offer κ β) : ℕ := x.source.length

abbrev Alternatives (κ : Type v) (β : Type w) := LexerMatch → List (κ × β)

def expand (decode : Alternatives κ β) (m : LexerMatch) : List (Offer κ β) :=
  (decode m).map fun entry => ⟨m,entry.1,entry.2⟩

theorem mem_expand {decode : Alternatives κ β} {m : LexerMatch} {x : Offer κ β} :
    x ∈ expand decode m ↔ x.source = m ∧ (x.kind,x.payload) ∈ decode m := by
  constructor
  · intro h
    obtain ⟨⟨k,p⟩,inside,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,inside⟩
  · rintro ⟨rfl,h⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem ranked {xs : List LexerMatch} (order : xs.Pairwise Before) (decode : Alternatives κ β) :
    (xs.flatMap (expand decode)).Pairwise (fun a b => a.source.Dominates b.source) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro m _
    generalize h : expand decode m = rows
    have same : ∀ t ∈ rows, t.source = m := fun t ht => (mem_expand.mp (h.symm ▸ ht)).1
    clear h
    induction rows with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.pairwise_cons]
      refine ⟨?_,ih fun t ht => same t (.tail _ ht)⟩
      intro y hy
      rw [same x (.head _),same y (.tail _ hy)]
      exact (dominates_iff _ _).mpr (.inl rfl)
  · refine order.imp (fun before a ha b hb => ?_)
    rw [(mem_expand.mp ha).1,(mem_expand.mp hb).1]
    exact (dominates_iff _ _).mpr (.inr before)

theorem first_wins {xs : List (Offer κ β)} {x : Offer κ β}
    (sorted : xs.Pairwise (fun a b => a.source.Dominates b.source))
    (first : First kind x xs) (y : Offer κ β) (mem : y ∈ xs) (same : y.kind = x.kind) :
    x.source.Dominates y.source := by
  obtain ⟨before,after,rfl,fresh⟩ := first
  rcases List.mem_append.mp mem with prior|later
  · exact (fresh (List.mem_map.mpr ⟨y,prior,same⟩)).elim
  · rcases List.mem_cons.mp later with rfl|later
    · exact (dominates_iff _ _).mpr (.inl rfl)
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ later

end Offer

namespace Report

def numbered (r : Report (Offer κ β)) := r.choices.zipIdx

def successors (r : Report (Offer κ β)) :=
  (select Offer.endpoint r.choices).map fun x => (x.endpoint,decide (some x.endpoint = r.primary))

theorem numbered_iff {r : Report (Offer κ β)} {x : Offer κ β} {i : ℕ} :
    (x,i) ∈ r.numbered ↔ r.choices[i]? = some x :=
  List.mem_zipIdx_iff_getElem?

theorem successor_iff {r : Report (Offer κ β)} {n : ℕ} {primary : Bool} :
    (n,primary) ∈ r.successors ↔ n ∈ r.choices.map Offer.endpoint ∧
      primary = decide (some n = r.primary) := by
  constructor
  · intro h
    obtain ⟨x,hit,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨(keys Offer.endpoint).mp (List.mem_map.mpr ⟨x,hit,rfl⟩),rfl⟩
  · rintro ⟨member,rfl⟩
    obtain ⟨x,hit,e⟩ := List.mem_map.mp ((keys Offer.endpoint).mpr member)
    exact List.mem_map.mpr ⟨x,hit,by rw [e]⟩

theorem distinct_successors (r : Report (Offer κ β)) : (r.successors.map Prod.fst).Nodup := by
  rw [successors,List.map_map]
  exact distinct Offer.endpoint _

theorem successor_order {r : Report (Offer κ β)}
    (ranked : r.choices.Pairwise (fun a b => a.source.Dominates b.source)) :
    r.successors.Pairwise (fun a b => b.1 < a.1) := by
  have kept := ranked.sublist (sublist Offer.endpoint r.choices)
  have different := distinct Offer.endpoint r.choices
  rw [List.Nodup,List.pairwise_map] at different
  rw [successors,List.pairwise_map]
  refine (kept.and different).imp (fun h => ?_)
  exact lt_of_le_of_ne h.1.1 (Ne.symm h.2)

end Report

namespace Recognizer
open Offer

variable [DecidableEq κ] {rules : List (LexerRule α)} {R : Recognizer α}
    {decode : Alternatives κ β} {xs : List α} {x : Offer κ β}

def alternatives (R : Recognizer α) (decode : Alternatives κ β) (xs : List α) :=
  R.report Offer.kind (expand decode) xs

omit [DecidableEq κ] in
theorem Recognizes.offered_iff (ok : R.Recognizes rules) :
    x ∈ (R.history R.initial 0 xs).flatMap (expand decode) ↔
      LexerCandidate rules xs x.source ∧ (x.kind,x.payload) ∈ decode x.source := by
  constructor
  · intro h
    obtain ⟨m,hit,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨rfl,payload⟩ := mem_expand.mp mem
    exact ⟨(ok.matches _ _).mp hit,payload⟩
  · rintro ⟨h,mem⟩
    exact List.mem_flatMap.mpr ⟨_,(ok.matches _ _).mpr h,mem_expand.mpr ⟨rfl,mem⟩⟩

theorem Recognizes.origin (ok : R.Recognizes rules) (h : x ∈ (R.alternatives decode xs).choices) :
    LexerCandidate rules xs x.source ∧ (x.kind,x.payload) ∈ decode x.source :=
  ok.offered_iff.mp ((R.preserves_order _ _ _).subset h)

theorem Recognizes.maximal (ok : R.Recognizes rules)
    (h : x ∈ (R.alternatives decode xs).choices) {m : LexerMatch} {p : β}
    (hit : LexerCandidate rules xs m) (offered : (x.kind,p) ∈ decode m) :
    x.source.Dominates m :=
  first_wins (Offer.ranked (R.history_order _ _ _) decode)
    ((R.exact_first _ _ _ _).mp h) ⟨m,x.kind,p⟩ (ok.offered_iff.mpr ⟨hit,offered⟩) rfl

theorem Recognizes.kind_iff (ok : R.Recognizes rules) {k : κ} :
    k ∈ (R.alternatives decode xs).choices.map Offer.kind ↔
      ∃ m p, LexerCandidate rules xs m ∧ (k,p) ∈ decode m := by
  rw [alternatives,report_eq,Report.ranked]
  refine (keys _).trans ?_
  constructor
  · intro h
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨_,_,ok.offered_iff.mp mem⟩
  · rintro ⟨m,p,hit,payload⟩
    exact List.mem_map.mpr ⟨⟨m,k,p⟩,ok.offered_iff.mpr ⟨hit,payload⟩,rfl⟩

theorem ordered_successors (R : Recognizer α) (decode : Alternatives κ β) (xs : List α) :
    (R.alternatives decode xs).successors.Pairwise (fun a b => b.1 < a.1) :=
  Report.successor_order ((Offer.ranked (R.history_order _ _ _) decode).sublist
    (R.preserves_order _ _ _))

end Recognizer

end Survivors

/-!
## Primary successor chains

The endpoint flag is local. A successor remains on the primary chain
only if its parent was already primary. Exactly the prefixes of the
ordered token lengths can receive that flag. Endpoint equality does
not choose between several accepting definitions at the same endpoint.
A decoder that erases the entire first endpoint can lose that chain.
-/

section Chains

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

universe w
variable {β : Type w} [DecidableEq κ]

inductive Chain (R : Recognizer α) (decode : Offer.Alternatives κ β) :
    List α → Bool → List ℕ → Bool → Prop
  | stop (xs : List α) (parent : Bool) : Chain R decode xs parent [] parent
  | next {xs : List α} {parent here last : Bool} {n : ℕ} {ns : List ℕ}
      (successor : (n,here) ∈ (R.alternatives decode xs).successors)
      (rest : Chain R decode (xs.drop n) (parent && here) ns last) :
    Chain R decode xs parent (n :: ns) last

variable {R : Recognizer α} {decode : Offer.Alternatives κ β} {rules : List (LexerRule α)}
    {xs : List α} {ns : List ℕ} {n : ℕ} {parent here last : Bool}

theorem Recognizes.next_position (ok : R.Recognizes rules)
    (successor : (n,here) ∈ (R.alternatives decode xs).successors) :
    0 < n ∧ ∃ m, lexOne rules xs = some m ∧ n ≤ m.length ∧ here = decide (n = m.length) := by
  obtain ⟨hit,flag⟩ := Report.successor_iff.mp successor
  obtain ⟨x,occurs,rfl⟩ := List.mem_map.mp hit
  have candidate := (ok.origin occurs).1
  obtain ⟨m,win,best⟩ := lexOne_complete _ _ _ candidate
  refine ⟨candidate.1,m,win,best.1,?_⟩
  simpa [alternatives,ok.primary,win] using flag

theorem Chain.bounded (ok : R.Recognizes rules) (path : R.Chain decode xs parent ns last) :
    ns.length ≤ ns.sum ∧ ns.sum ≤ xs.length := by
  induction path with
  | stop => simp
  | @next xs _ _ _ n ns step _ ih =>
    obtain ⟨pos,m,win,le,_⟩ := ok.next_position step
    have bound := le.trans (lexOne_bound win)
    rw [List.length_drop] at ih
    rw [List.length_cons,List.sum_cons]
    omega

def lengths (r : TokenizationResult α) := r.tokens.map (fun x => x.text.length)

theorem Chain.primary_iff (ok : R.Recognizes rules)
    (path : R.Chain decode xs parent ns last) (p : ℕ) :
    last = true ↔ parent = true ∧ ns <+: lengths (tokenizeFrom rules p xs) := by
  induction path generalizing p with
  | stop => simp
  | @next xs parent here last n ns step _ ih =>
    obtain ⟨_,m,win,_,flag⟩ := ok.next_position step
    rw [ih (p+m.length),tokenizeFrom_next win]
    simp only [lengths,List.map_cons,List.cons_prefix_cons,
      List.length_take_of_le (lexOne_bound win),flag,Bool.and_eq_true,decide_eq_true_iff]
    by_cases same : n = m.length
    · simp [same]
    · simp [same]

theorem Recognizes.visible_primary (ok : R.Recognizes rules) {m : LexerMatch}
    (win : lexOne rules xs = some m) (visible : decode m ≠ []) :
    (m.length,true) ∈ (R.alternatives decode xs).successors := by
  have h := (ok.head xs).trans win
  obtain ⟨tail,events⟩ := List.head?_eq_some_iff.mp h
  obtain ⟨⟨k,v⟩,more,eq⟩ := List.exists_cons_of_ne_nil visible
  let x : Offer κ β := ⟨m,k,v⟩
  have seen : x ∈ (R.alternatives decode xs).choices := by
    apply (R.exact_first _ _ _ x).mpr
    rw [events,List.flatMap_cons,Offer.expand,eq]
    exact ⟨[],_,rfl,by simp⟩
  rw [Report.successor_iff]
  exact ⟨List.mem_map.mpr ⟨x,seen,rfl⟩,by simp [alternatives,ok.primary,win]⟩

theorem Recognizes.ordered_chain (ok : R.Recognizes rules)
    (visible : ∀ m, decode m ≠ []) (p : ℕ) (xs : List α) :
    R.Chain decode xs true (lengths (tokenizeFrom rules p xs)) true := by
  fun_induction tokenizeFrom rules p xs with
  | case1 | case2 => exact .stop _ _
  | case3 p xs ne m win rest ih =>
    simp only [lengths,List.map_cons,List.length_take_of_le (lexOne_bound win)]
    exact .next (ok.visible_primary win (visible m)) ih

end Recognizer

end Chains

/-!
## Parallel composition of lexical observations

Independent recognition blocks carry a function of their incoming state
and starting position. A later block has priority because its endpoints
are further from the common start of the token. This is different from
lexing the blocks as separate texts. No token-boundary hypothesis is
needed for the state-indexed theorem.
-/

section Blocks

universe u v
variable {α : Type u} {κ : Type v}

universe w
variable {β : Type w}

structure Block (R : Recognizer α) (β : Type w) where
  width : ℕ
  finish : R.State → R.State
  observed : R.State → ℕ → Report β

namespace Block
open Report
variable {R : Recognizer α}

def empty (R : Recognizer α) (β : Type w) : Block R β :=
  ⟨0,id,fun _ _ => Report.empty⟩

variable [DecidableEq κ] (key : β → κ)

def join (x y : Block R β) : Block R β where
  width := x.width + y.width
  finish s := y.finish (x.finish s)
  observed s n := combine key (y.observed (x.finish s) (n+x.width)) (x.observed s n)

theorem associative (x y z : Block R β) :
    join key (join key x y) z = join key x (join key y z) := by
  simp only [join,Nat.add_assoc,combine_assoc]

@[simp] theorem empty_left (x : Block R β) : join key (empty R β) x = x := by
  cases x
  simp [join,empty]

@[simp] theorem empty_right (x : Block R β) : join key x (empty R β) = x := by
  cases x
  simp [join,empty]

variable (R : Recognizer α) (decode : LexerMatch → List β)

def analyze (xs : List α) : Block R β where
  width := xs.length
  finish s := R.run s xs
  observed s n := R.fused key decode s n Report.empty xs

theorem analyze_append (xs ys : List α) :
    analyze key R decode (xs ++ ys) =
      join key (analyze key R decode xs) (analyze key R decode ys) := by
  simp only [analyze,join,List.length_append,Recognizer.run_append,Recognizer.fusion,
    Recognizer.history_append,Report.ranked_append,combine_empty]

theorem resume (xs : List α) (s : R.State) (offset : ℕ) (prior : Report β) :
    R.fused key decode s offset prior xs =
      combine key ((analyze key R decode xs).observed s offset) prior := by
  simp only [analyze,Recognizer.fusion,combine_empty]

/-- Every binary scheduling tree may evaluate its subtrees independently. -/
inductive Partition (α : Type u) where
  | leaf (text : List α)
  | fork (left right : Partition α)

def text : Partition α → List α
  | .leaf xs => xs
  | .fork l r => text l ++ text r

def parallel : Partition α → Block R β
  | .leaf xs => analyze key R decode xs
  | .fork l r => join key (parallel l) (parallel r)

theorem parallel_eq (tree : Partition α) :
    parallel key R decode tree = analyze key R decode (text tree) := by
  induction tree with
  | leaf => rfl
  | fork l r hl hr => rw [parallel,hl,hr,text,analyze_append]

theorem same_text {x y : Partition α} (e : text x = text y) :
    parallel key R decode x = parallel key R decode y := by
  rw [parallel_eq,parallel_eq,e]

theorem parallel_report (tree : Partition α) :
    (parallel key R decode tree).observed R.initial 0 =
      Report.ranked key decode (R.history R.initial 0 (text tree)) := by
  rw [parallel_eq,← R.report_eq key decode]
  rfl

end Block

end Blocks

end Mettapedia.Computability.RegularLanguages.Lexical
