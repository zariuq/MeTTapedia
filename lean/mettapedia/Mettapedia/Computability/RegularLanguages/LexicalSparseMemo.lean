module

public import Mettapedia.Computability.RegularLanguages.LexicalMemo
public import Mathlib.Logic.Relation

/-!
# Sparse memoization of lexical lookahead

Only watched states need to be recorded. An entry certifies a
nonaccepting suffix of one fixed input, starting strictly after the last
accepting endpoint. Missing transitions stop immediately. Restricting
a full memo to the watched rows commutes with scanning, independently
of how those rows were chosen.

For the expansion bound it suffices to hit every nonaccepting cycle
reachable from acceptance. After the last acceptance, each transition
into an unwatched nonaccepting row decreases a bounded rank, and each
watched expansion adds a fresh state-position pair. A final refusal
is paid for by the unconsumed suffix. The bound counts expanded pairs
independently of dictionary and payload costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical.Recognizer.Sparse

open Report Relation
universe u v w
variable {α : Type u} {κ : Type v} {β : Type w}
    (R : Recognizer α) [DecidableEq R.State] (W : Finset R.State)

/-- A missing transition is a stop, never an additional vertex. -/
def Free (s : R.State) := s ≠ none ∧ s ∉ W ∧ R.indices s = []

def Edge (s t : R.State) := Free R W s ∧ Free R W t ∧ ∃ a, R.advance s a = t

def Feedback := ∀ s, ¬ TransGen (Edge R W) s s

/-- Only steps *into* an unwatched, nonaccepting row consume rank.
An accepting or watched row can reset the allowance to its maximum. -/
structure Ranked (rank : R.State → ℕ) (H : ℕ) : Prop where
  bound : ∀ s, rank s ≤ H
  down : ∀ s a, Free R W (R.advance s a) → rank (R.advance s a) < rank s

def freeRows [Fintype R.State] : Finset R.State :=
  Finset.univ.filter fun s => s ≠ none ∧ s ∉ W ∧ R.indices s = []

/-- A forward-closed region containing every accepting row. Requiring
feedback only here leaves arbitrary loops before the first acceptance. -/
structure Region where
  active : R.State → Prop
  accept : ∀ s, R.indices s ≠ [] → active s
  closed : ∀ s a, active s → active (R.advance s a)

def everywhere : Region R where
  active s := s ∈ (Set.univ : Set R.State)
  accept s _ := Set.mem_univ s
  closed s a _ := Set.mem_univ (R.advance s a)

/-- The least such region, including acceptance itself. -/
def afterAcceptance : Region R where
  active s := ∃ q xs, R.indices q ≠ [] ∧ R.run q xs = s
  accept s yes := ⟨s,[],yes,rfl⟩
  closed _ a := by
    rintro ⟨q,xs,yes,rfl⟩
    exact ⟨q,xs ++ [a],yes,run_snoc _ _ _ _⟩

def FeedbackOn (region : Region R) :=
  ∀ s, region.active s → ¬ TransGen (Edge R W) s s

structure RankedOn (region : Region R) (rank : R.State → ℕ) (H : ℕ) : Prop where
  bound : ∀ s, rank s ≤ H
  down : ∀ s a, region.active s → Free R W (R.advance s a) → rank (R.advance s a) < rank s

section
variable {R : Recognizer α} [DecidableEq R.State] {W : Finset R.State}
    {rank : R.State → ℕ} {H : ℕ} {region : Region R}

omit [DecidableEq R.State] in
theorem Ranked.onAll (good : Ranked R W rank H) : RankedOn R W (everywhere R) rank H :=
  ⟨good.bound,fun s a _ => good.down s a⟩

omit [DecidableEq R.State] in
theorem RankedOn.feedback (good : RankedOn R W region rank H) : FeedbackOn R W region := by
  have falls {s t : R.State} (path : TransGen (Edge R W) s t) :
      region.active s → region.active t ∧ rank t < rank s := by
    induction path with
    | single e =>
      obtain ⟨_,free,a,rfl⟩ := e
      exact fun h => ⟨region.closed _ a h,good.down _ a h free⟩
    | tail _ e ih =>
      obtain ⟨_,free,a,rfl⟩ := e
      intro h
      obtain ⟨active,lt⟩ := ih h
      exact ⟨region.closed _ a active,lt_trans (good.down _ a active free) lt⟩
  exact fun _ h loop => lt_irrefl _ (falls loop h).2

omit [DecidableEq R.State] in
theorem Ranked.feedback (good : Ranked R W rank H) : Feedback R W :=
  fun s => good.onAll.feedback s (Set.mem_univ s)

/-- The number of strict descendants gives a rank without choosing a
particular topological sort. The height can be lowered whenever a
smaller ranking is known. -/
theorem feedbackOn_iff [Fintype R.State] :
    FeedbackOn R W region ↔ ∃ rank, RankedOn R W region rank (freeRows R W).card := by
  classical
  refine ⟨fun acyclic => ?_,fun ⟨_,h⟩ => h.feedback⟩
  let reach (s : R.State) := Finset.univ.filter (TransGen (Edge R W) s)
  have mem (s t : R.State) : t ∈ reach s ↔ TransGen (Edge R W) s t := by simp [reach]
  have sub (s : R.State) : reach s ⊆ freeRows R W := by
    intro t h
    have last : Free R W t := by
      cases (mem _ _).mp h with
      | single e | tail _ e => exact e.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,last⟩
  let rank := fun s => if Free R W s then (reach s).card else (freeRows R W).card
  refine ⟨rank,fun s => ?_,fun s a active free => ?_⟩
  · unfold rank
    split
    · exact Finset.card_le_card (sub _)
    · exact le_rfl
  · let t := R.advance s a
    have missing : t ∉ reach t :=
      fun h => acyclic _ (region.closed s a active) ((mem _ _).mp h)
    unfold rank
    rw [ite_eq_left free]
    split
    · rename_i loose
      have edge : Edge R W s t := ⟨loose,free,a,rfl⟩
      apply Finset.card_lt_card
      exact ⟨fun x hx => (mem _ _).mpr (TransGen.head edge ((mem _ _).mp hx)),
        fun reverse => missing (reverse ((mem _ _).mpr (.single edge)))⟩
    · apply Finset.card_lt_card
      exact ⟨sub _,fun reverse => missing
        (reverse (Finset.mem_filter.mpr ⟨Finset.mem_univ _,free⟩))⟩

theorem feedback_iff [Fintype R.State] :
    Feedback R W ↔ ∃ rank, Ranked R W rank (freeRows R W).card := by
  refine ⟨fun acyclic => ?_,fun ⟨_,h⟩ => h.feedback⟩
  obtain ⟨rank,good⟩ := (feedbackOn_iff (region := everywhere R)).mp (fun s _ => acyclic s)
  exact ⟨rank,good.bound,fun s a => good.down s a (Set.mem_univ s)⟩

end

/-!
## A restriction theorem for scanning

The sparse function operates only on its own memo. The full memo in
the proof is a specification witness. It need never be materialized.
-/

def keep (M : R.Memo) : R.Memo := M.filter fun e => e.1 ≠ none ∧ e.1 ∈ W

theorem mem_keep {M : R.Memo} {e : R.Entry} :
    e ∈ keep R W M ↔ e ∈ M ∧ e.1 ≠ none ∧ e.1 ∈ W := Finset.mem_filter

theorem keep_card {M : R.Memo} {tape : List α} (valid : R.Valid tape M) :
    (keep R W M).card ≤ W.card * tape.length := by
  have sub : keep R W M ⊆ W ×ˢ Finset.Icc 1 tape.length := by
    intro e mem
    obtain ⟨old,_,watched⟩ := (mem_keep R W).mp mem
    exact Finset.mem_product.mpr ⟨watched,Finset.mem_Icc.mpr
      ⟨(valid e old).1,(valid e old).2.1⟩⟩
  simpa [Finset.card_product,Nat.card_Icc] using Finset.card_le_card sub

section Scan
variable [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β)

def record (s : R.State) (p n : ℕ) (later : R.Search β) : R.Search β :=
  let now := combine key later.answer (ranked key decode (R.batch s n))
  ⟨now,if now.primary = none ∧ s ∈ W then insert (s,p) later.memo else later.memo,
    later.expanded+1⟩

def scan (M : R.Memo) (s : R.State) (p n : ℕ) : List α → R.Search β
  | [] => ⟨empty,M,0⟩
  | a :: xs =>
    let t := R.advance s a
    if t = none ∨ (t,p+1) ∈ M then ⟨empty,M,0⟩
    else record R W key decode t (p+1) (n+1) (scan M t (p+1) (n+1) xs)

private theorem record_mem (s : R.State) (p n : ℕ) (later : R.Search β) (e : R.Entry) :
    e ∈ (record R W key decode s p n later).memo ↔
      (((record R W key decode s p n later).answer.primary = none ∧ s ∈ W) ∧ e = (s,p)) ∨
        e ∈ later.memo := by
  unfold record
  dsimp only
  split <;> simp_all

/-- Even outside the post-acceptance region one scan cannot expand
more keys than remaining letters. Its memo only grows. -/
theorem work (M : R.Memo) (s : R.State) (p n : ℕ) (xs : List α) :
    let r := scan R W key decode M s p n xs
    r.expanded ≤ xs.length ∧ M ⊆ r.memo := by
  induction xs generalizing s p n with
  | nil => exact ⟨le_rfl,Finset.Subset.refl _⟩
  | cons a xs ih =>
    rw [scan]
    split
    · exact ⟨Nat.zero_le _,Finset.Subset.refl _⟩
    · obtain ⟨le,grows⟩ := ih (R.advance s a) (p+1) (n+1)
      refine ⟨Nat.succ_le_succ le,fun e old => ?_⟩
      exact (record_mem R W key decode _ _ _ _ _).mpr (.inr (grows old))

end Scan

section Accuracy
variable {R : Recognizer α} [DecidableEq R.State] (W : Finset R.State)
    [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β)
    {M : R.Memo} {tape xs : List α} {p : ℕ}

theorem answer (valid : R.Valid tape M) (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    (scan R W key decode (keep R W M) s p n xs).answer =
      ranked key decode (R.history s n xs) := by
  induction xs generalizing s p n with
  | nil => rfl
  | cons a xs ih =>
    have tail : tape.drop (p+1) = xs := by rw [← List.drop_drop,input]; rfl
    rw [scan]
    split
    · rename_i short
      have impossible : R.Hopeless (R.advance s a) xs := by
        rcases short with missing | hit
        · rw [missing]
          intro front _
          simp
        · rw [← tail]
          exact (valid _ ((mem_keep R W).mp hit).1).2.2.1
      rw [(R.history_cons_empty s a xs n).mpr impossible]
      rfl
    · rw [history,ranked_append]
      exact congrArg (fun r => combine key r (ranked key decode (R.batch _ _)))
        (ih tail _ _)

/-- The resulting cache is exactly the projection of the full one,
even when the full scan would have stopped at an unwatched entry. -/
theorem projection (valid : R.Valid tape M) (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    (scan R W key decode (keep R W M) s p n xs).memo =
      keep R W (R.memoScan key decode M s p n xs).memo := by
  induction xs generalizing s p n with
  | nil => rfl
  | cons a xs ih =>
    have tail : tape.drop (p+1) = xs := by rw [← List.drop_drop,input]; rfl
    have empty : (scan R W key decode (keep R W M) s p n (a :: xs)).answer.primary = none ↔
        R.Hopeless (R.advance s a) xs := by
      rw [answer W key decode valid input,← R.history_cons_empty _ _ _ n]
      cases R.history s n (a :: xs) <;> simp [ranked]
    ext e
    rw [mem_keep,memoScan_mem key decode valid input,visits_cons]
    rw [scan] at empty ⊢
    split
    · rename_i short
      change e ∈ keep R W M ↔ _
      rw [mem_keep]
      refine ⟨fun h => ⟨.inl h.1,h.2⟩,?_⟩
      rintro ⟨old | ⟨rfl | future,_⟩,real,watched⟩
      · exact ⟨old,real,watched⟩
      · rcases short with missing | hit
        · exact (real missing).elim
        · exact (mem_keep R W).mp hit
      · rcases short with missing | hit
        · obtain ⟨u,_,_,rfl⟩ := future
          exact (real (by simp [missing])).elim
        · have closed := (valid _ ((mem_keep R W).mp hit).1).2.2.2
          exact ⟨closed e (by simpa only [tail] using future),real,watched⟩
    · rename_i miss
      simp only [ite_eq_right miss] at empty
      rw [record_mem,empty,ih tail,mem_keep,memoScan_mem key decode valid tail]
      constructor
      · rintro (⟨⟨dead,watched⟩,rfl⟩|⟨old|⟨later,dead⟩,real,watched⟩)
        · exact ⟨.inr ⟨.inl rfl,by simpa only [tail] using dead⟩,
            fun missing => miss (.inl missing),watched⟩
        · exact ⟨.inl old,real,watched⟩
        · exact ⟨.inr ⟨.inr later,dead⟩,real,watched⟩
      · rintro ⟨old|⟨rfl|later,dead⟩,real,watched⟩
        · exact .inr ⟨.inl old,real,watched⟩
        · exact .inl ⟨⟨by simpa only [tail] using dead,watched⟩,rfl⟩
        · exact .inr ⟨.inr ⟨later,dead⟩,real,watched⟩

theorem suffix {rules : List (LexerRule α)} (ok : R.Recognizes rules)
    (valid : R.Valid tape M) (input : tape.drop p = xs) (e : R.Entry) :
    e ∈ (scan R W key decode (keep R W M) R.initial p 0 xs).memo ↔
      (e ∈ M ∨ R.Visits R.initial p xs e ∧ p + extent rules xs < e.2) ∧
        e.1 ≠ none ∧ e.1 ∈ W := by
  rw [projection W key decode valid input,mem_keep,suffix_iff key decode ok valid input]

end Accuracy

/-!
## Charging unwatched expansions to the descending rank

If the remaining scan finds no winner its allowance is the rank at
entry. A winner pays for its entire prefix and resets the allowance to
the maximum. A newly stored key pays for itself and at most one more
unwatched run.
-/

section Cost
variable {R : Recognizer α} [DecidableEq R.State] {W : Finset R.State}
    {rank : R.State → ℕ} {H : ℕ} {region : Region R} [DecidableEq κ]
    (key : β → κ) (decode : LexerMatch → List β)

private def allowance (rank : R.State → ℕ) (H : ℕ) (s : R.State) (n : ℕ) : Option ℕ → ℕ
  | none => rank s
  | some i => i - n + H

private theorem record_charge (good : RankedOn R W region rank H) (s : R.State) (a : α)
    (p n : ℕ) (later : R.Search β)
    (real : R.advance s a ≠ none) (fresh : (R.advance s a,p) ∉ later.memo)
    (bound : ∀ i, later.answer.primary = some i → n+1 < i) :
    let r := record R W key decode (R.advance s a) p (n+1) later
    region.active s ∨ r.answer.primary ≠ none →
    r.expanded + (H+1) * later.memo.card +
        allowance (R := R) rank H (R.advance s a) (n+1) later.answer.primary ≤
      later.expanded + (H+1) * r.memo.card + allowance (R := R) rank H s n r.answer.primary := by
  dsimp only
  intro use
  cases h : later.answer.primary with
  | some i =>
    have longer := bound i h
    simp [record,combine,h,allowance]
    omega
  | none =>
    have le := good.bound (R.advance s a)
    cases marks : R.indices (R.advance s a) with
    | cons i is =>
      simp [record,combine,h,ranked,batch,marks,allowance]
      omega
    | nil =>
      by_cases watched : R.advance s a ∈ W
      · simp [record,combine,h,ranked,batch,marks,allowance,watched,
          Finset.card_insert_of_notMem fresh,Nat.mul_succ]
        omega
      · have active : region.active s :=
          use.resolve_right (by simp [record,combine,h,ranked,batch,marks])
        have down := good.down s a active ⟨real,watched,marks⟩
        simp [record,combine,h,ranked,batch,marks,allowance,watched]
        omega

variable {M : R.Memo} {tape xs : List α} {p : ℕ}

private theorem charge (good : RankedOn R W region rank H) (valid : R.Valid tape M)
    (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    let r := scan R W key decode (keep R W M) s p n xs
    region.active s ∨ r.answer.primary ≠ none →
    r.expanded + (H+1) * (keep R W M).card ≤
      (H+1) * r.memo.card + allowance (R := R) rank H s n r.answer.primary := by
  induction xs generalizing s p n with
  | nil => simp [scan,empty,allowance]
  | cons a xs ih =>
    have tail : tape.drop (p+1) = xs := by rw [← List.drop_drop,input]; rfl
    rw [scan]
    split
    · simp [empty,allowance]
    · rename_i miss
      let t := R.advance s a
      let later := scan R W key decode (keep R W M) t (p+1) (n+1) xs
      have fresh : (t,p+1) ∉ later.memo := by
        intro seen
        unfold later at seen
        rw [projection W key decode valid tail,mem_keep,
            memoScan_mem key decode valid tail] at seen
        rcases seen with ⟨old|⟨visit,_⟩,watched⟩
        · exact miss (.inr ((mem_keep R W).mpr ⟨old,watched⟩))
        · exact Nat.lt_irrefl _ visit.bounds.1
      have bound (i : ℕ) (h : later.answer.primary = some i) : n+1 < i := by
        unfold later at h
        rw [answer W key decode valid tail,ranked] at h
        cases e : R.history t (n+1) xs with
        | nil => simp [e] at h
        | cons m ms =>
          have eq : m.length = i := by simpa [e] using h
          rw [← eq]
          exact R.history_after (by rw [e]; exact .head _)
      dsimp only
      intro use
      have child : region.active t ∨ later.answer.primary ≠ none := by
        rcases use with active | yes
        · exact .inl (region.closed s a active)
        by_cases mark : R.indices t = []
        · right
          intro dead
          apply yes
          change (record R W key decode t (p+1) (n+1) later).answer.primary = none
          simp [record,combine,ranked,batch,dead,mark]
        · exact .inl (region.accept t mark)
      have spent := record_charge key decode good s a (p+1) n later
        (fun missing => miss (.inl missing)) fresh bound use
      have old := ih tail t (n+1) child
      dsimp only [later,t] at spent old ⊢
      omega

theorem scan_charge_on {rules : List (LexerRule α)} (ok : R.Recognizes rules)
    (good : RankedOn R W region rank H) (valid : R.Valid tape M) (input : tape.drop p = xs)
    (use : region.active R.initial ∨ lexOne rules xs ≠ none) :
    let r := scan R W key decode (keep R W M) R.initial p 0 xs
    r.expanded + (H+1) * (keep R W M).card ≤ (H+1) * r.memo.card + extent rules xs + H := by
  have bound := charge key decode good valid input R.initial 0 (by
    rw [answer W key decode valid input]
    simpa [ranked,ok.head] using use)
  rw [answer W key decode valid input] at bound
  unfold ranked at bound
  simp only [ok.head] at bound
  dsimp only
  unfold extent
  cases h : lexOne rules xs with
  | none =>
    rw [h] at bound
    have le := good.bound R.initial
    simp only [Option.map_none,Option.getD_none,allowance] at bound ⊢
    omega
  | some i =>
    rw [h] at bound
    simpa [allowance,Nat.add_assoc] using bound

theorem scan_charge {rules : List (LexerRule α)} (ok : R.Recognizes rules)
    (good : Ranked R W rank H) (valid : R.Valid tape M) (input : tape.drop p = xs) :
    let r := scan R W key decode (keep R W M) R.initial p 0 xs
    r.expanded + (H+1) * (keep R W M).card ≤ (H+1) * r.memo.card + extent rules xs + H :=
  scan_charge_on key decode ok good.onAll valid input (.inl (Set.mem_univ R.initial))

end Cost

/-!
## Complete ordered tokenization

The cost proof is separate from semantic correctness. Any watch set
gives the same ordered tokens, absolute refusal position and remaining
text. Before the first acceptance, a successful scan consumes any long
prefix outright. A failed scan stops tokenization, so its work can be
charged to the entire remaining input exactly once. Only post-acceptance
lookahead needs a feedback set.
-/

def ordered (M : R.Memo) (p : ℕ) (xs : List α) :=
  scan R W (fun _ => ()) singleton M R.initial p 0 xs

def tokenize (M : R.Memo) (p : ℕ) : ℕ → List α → Option R.Scanned
  | _,[] => some ⟨⟨[],[],none⟩,M,0⟩
  | 0,_ :: _ => none
  | fuel+1,a :: xs =>
    let text := a :: xs
    let r := ordered R W M p text
    match r.answer.choices.head? with
    | none => some ⟨⟨[],text,some p⟩,r.memo,r.expanded⟩
    | some m =>
      (tokenize r.memo (p+m.length) fuel (text.drop m.length)).map
        fun t => ⟨prepend text m t.result,t.memo,r.expanded + t.expanded⟩

section Ordered
variable {R : Recognizer α} [DecidableEq R.State] {W : Finset R.State}
    {M : R.Memo} {tape xs : List α} {p fuel : ℕ} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules)

include ok

theorem tokenization (W : Finset R.State) (valid : R.Valid tape M) (input : tape.drop p = xs)
    (enough : xs.length ≤ fuel) :
    ∃ r N, tokenize R W (keep R W M) p fuel xs = some r ∧
      r.result = tokenizeFrom rules p xs ∧ R.Valid tape N ∧ r.memo = keep R W N ∧
      ∀ rank H region, RankedOn R W region rank H →
        r.expanded + (H+1) * (keep R W M).card ≤ (H+1) * r.memo.card + (H+1) * xs.length := by
  induction fuel generalizing p xs M with
  | zero =>
    have empty : xs = [] := by simpa using enough
    rw [empty]
    exact ⟨_,M,rfl,(tokenizeFrom_nil _ _).symm,valid,rfl,by simp⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨_,M,rfl,(tokenizeFrom_nil _ _).symm,valid,rfl,by simp⟩
    | cons a xs =>
      let r := ordered R W (keep R W M) p (a :: xs)
      let N := (R.ordered M p (a :: xs)).memo
      have cache : r.memo = keep R W N :=
        projection W (fun _ => ()) singleton valid input R.initial 0
      have safe : R.Valid tape N :=
        memoScan_valid (fun _ => ()) singleton valid input R.initial 0
      have head : r.answer.choices.head? = lexOne rules (a :: xs) := by
        unfold r ordered
        rw [answer W _ _ valid input,← R.report_eq]
        exact ok.chosen (fun _ => ()) _
      have pay {rank H region} (good : RankedOn R W region rank H)
          (winner : lexOne rules (a :: xs) ≠ none) :
          r.expanded + (H+1) * (keep R W M).card ≤
            (H+1) * r.memo.card + extent rules (a :: xs) + H :=
        scan_charge_on (fun _ => ()) singleton ok good valid input (.inr winner)
      rw [tokenize]
      unfold r at head
      rw [head]
      cases h : lexOne rules (a :: xs) with
      | none =>
        rw [tokenizeFrom_refused (by simp) h]
        refine ⟨_,N,rfl,rfl,safe,cache,?_⟩
        intro rank H region good
        have entire : r.expanded ≤ (a :: xs).length ∧ keep R W M ⊆ r.memo :=
          work R W (fun _ => ()) singleton (keep R W M) R.initial p 0 (a :: xs)
        have grows := Nat.mul_le_mul_left (H+1) (Finset.card_le_card entire.2)
        have le : (a :: xs).length ≤ (H+1) * (a :: xs).length := by
          rw [Nat.add_mul,Nat.one_mul]
          omega
        change r.expanded + _ ≤ (H+1) * r.memo.card + _
        exact (Nat.add_le_add (entire.1.trans le) grows).trans_eq (Nat.add_comm _ _)
      | some m =>
        have positive := lexOne_positive h
        have bound := lexOne_bound h
        have suffix : tape.drop (p+m.length) = (a :: xs).drop m.length := by
          rw [← List.drop_drop,input]
        have small : ((a :: xs).drop m.length).length ≤ fuel := by
          rw [List.length_drop]
          omega
        obtain ⟨later,P,found,answer,laterValid,laterMemo,cost⟩ := ih safe suffix small
        rw [← cache] at found
        unfold r at found
        rw [tokenizeFrom_next h]
        simp only [found,Option.map_some,Option.some.injEq]
        refine ⟨_,P,rfl,?_,laterValid,laterMemo,?_⟩
        · rw [answer]
          rfl
        intro rank H region good
        have paid := pay good (by simp [h])
        simp only [extent,h,Option.map_some,Option.getD_some] at paid
        have rest := cost rank H region good
        rw [← cache] at rest
        change r.expanded + later.expanded + _ ≤ (H+1) * later.memo.card + _
        have total : (H+1) * (a :: xs).length =
            (H+1) * m.length + (H+1) * ((a :: xs).drop m.length).length := by
          rw [← Nat.mul_add,List.length_drop,Nat.add_sub_of_le bound]
        have room : m.length + H ≤ (H+1) * m.length := by
          have le := Nat.le_mul_of_pos_right H positive
          rw [Nat.add_mul,Nat.one_mul]
          omega
        omega

theorem linear_on {rank : R.State → ℕ} {H : ℕ} {region : Region R}
    (good : RankedOn R W region rank H) (text : List α) :
    ∃ r, tokenize R W ∅ 0 text.length text = some r ∧
      TokenizationDerivation rules 0 text r.result ∧ r.memo.card ≤ W.card * text.length ∧
      r.expanded ≤ (H+1) * (text.length + W.card * text.length) := by
  obtain ⟨r,N,found,eq,valid,cache,paid⟩ :=
    tokenization ok W (R.valid_empty text) (p := 0) rfl le_rfl
  have bound : r.memo.card ≤ W.card * text.length := by
    rw [cache]
    exact keep_card R W valid
  refine ⟨r,by simpa [keep] using found,(tokenizeFrom_eq_iff _ _ _ _).mp eq.symm,bound,?_⟩
  have le := paid rank H region good
  rw [List.drop_zero] at le
  rw [Nat.mul_add]
  have sub := Nat.mul_le_mul_left (H+1) bound
  omega

theorem linear_of_rank {rank : R.State → ℕ} {H : ℕ}
    (good : Ranked R W rank H) (text : List α) :
    ∃ r, tokenize R W ∅ 0 text.length text = some r ∧
      TokenizationDerivation rules 0 text r.result ∧ r.memo.card ≤ W.card * text.length ∧
      r.expanded ≤ (H+1) * (text.length + W.card * text.length) :=
  linear_on ok good.onAll text

theorem linear [Fintype R.State] (feedback : Feedback R W) (text : List α) :
    ∃ r, tokenize R W ∅ 0 text.length text = some r ∧
      TokenizationDerivation rules 0 text r.result ∧ r.memo.card ≤ W.card * text.length ∧
      r.expanded ≤ ((freeRows R W).card+1) * (text.length + W.card * text.length) := by
  obtain ⟨_,ranked⟩ := feedback_iff.mp feedback
  exact linear_of_rank ok ranked text

/-- No cycles before the first acceptance have to be watched, even
when the failed initial search can read the entire remaining input. -/
theorem linear_after [Fintype R.State] (feedback : FeedbackOn R W (afterAcceptance R))
    (text : List α) :
    ∃ r, tokenize R W ∅ 0 text.length text = some r ∧
      TokenizationDerivation rules 0 text r.result ∧ r.memo.card ≤ W.card * text.length ∧
      r.expanded ≤ ((freeRows R W).card+1) * (text.length + W.card * text.length) := by
  obtain ⟨_,ranked⟩ := feedbackOn_iff.mp feedback
  exact linear_on ok ranked text

end Ordered

/-!
## A productive cycle cannot always be skipped

Accept all one-symbol words and all words ending in true. On a run of
false symbols the first symbol wins each time. The later rejecting
state can escape on true, so it cannot be discarded as a dead state.
Leaving its self-loop unwatched gives a triangular number of expansions.
One watched row suffices for at most twice the input length.
-/

namespace Example

def rule : LexerRule Bool where
  language := {xs | xs.length = 1 ∨ xs.getLast? = some true}
  accepts xs := decide (xs.length = 1 ∨ xs.getLast? = some true)
  accepts_correct _ := decide_eq_true_iff

def machine : Recognizer Bool where
  machine := ⟨Option Bool,Bool,id,none,fun q a => some (some (q.isNone || a)),
    fun q => if q = some true then some 0 else none⟩
  count := 1
  marked q i := decide (q = some true ∧ i = 0)

instance : DecidableEq machine.State :=
  inferInstanceAs (DecidableEq (Option (Option Bool)))

def needs (q : Option Bool) (i : ℕ) (xs : List Bool) :=
  i = 0 ∧ ((q = none ∧ xs.length = 1) ∨ (q = some true ∧ xs = []) ∨ xs.getLast? = some true)

theorem correct : machine.Recognizes [rule] := by
  refine machine.of_residuals (rules := [rule]) (by decide) needs ?_ ?_ ?_
  · intro i xs
    change needs none i xs ↔ _
    cases i <;> simp [needs,Accepted]
    rfl
  · intro q i
    change Option Bool at q
    change decide (q = some true ∧ i = 0) = true ↔ _
    simp [needs,and_comm]
  · intro q i a xs
    change needs q i (a :: xs) ↔
      ∃ s, some (some (q.isNone || a)) = some s ∧ needs s i xs
    cases q <;> cases xs <;> simp [needs]

def loop : machine.State := some (some false)
def hit : machine.State := some (some true)

theorem escaping : machine.indices (machine.advance loop true) = [0] := by decide +kernel

theorem missed : ¬ Feedback machine ∅ := by
  intro closed
  have free : Free machine ∅ loop := ⟨by decide,by simp,rfl⟩
  exact closed loop (.single ⟨free,free,false,rfl⟩)

theorem watched : Ranked machine {loop} (fun _ => 0) 0 := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro s a free
  obtain ⟨real,away,missing⟩ := free
  change Option (Option Bool) at s
  rcases s with _ | (_ | b)
  · exact (real rfl).elim
  · have impossible : [0] = [] := missing
    cases impossible
  · cases a
    · exact (away (Finset.mem_singleton.mpr rfl)).elim
    · have impossible : [0] = [] := missing
      cases impossible

theorem fast (text : List Bool) :
    ∃ r, tokenize machine {loop} ∅ 0 text.length text = some r ∧
      TokenizationDerivation [rule] 0 text r.result ∧ r.memo.card ≤ text.length ∧
      r.expanded ≤ text.length + text.length := by
  simpa using linear_of_rank correct watched text

private theorem after (q : machine.State) (step : machine.advance q false = loop) (p n k : ℕ) :
    scan machine ∅ (fun _ => ()) singleton ∅ q p n (List.replicate k false) =
      ⟨empty,∅,k⟩ := by
  induction k generalizing q n p with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,scan]
    have real : loop ≠ none := by decide
    simp only [step,real,Finset.notMem_empty,or_self,ite_false,ih loop rfl]
    rfl

private theorem first (p k : ℕ) :
    ordered machine ∅ ∅ p (false :: List.replicate k false) =
      ⟨⟨some 1,[⟨0,1⟩]⟩,∅,k+1⟩ := by
  rw [ordered,scan]
  have step : machine.advance machine.initial false = hit := rfl
  have real : hit ≠ none := by decide
  simp only [step,real,Finset.notMem_empty,or_self,ite_false,after hit rfl]
  rfl

theorem quadratic (p n : ℕ) :
    ∃ r, tokenize machine ∅ ∅ p n (List.replicate n false) = some r ∧
      r.memo = ∅ ∧ 2 * r.expanded = n * (n+1) := by
  induction n generalizing p with
  | zero => exact ⟨_,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨r,found,none,eq⟩ := ih (p+1)
    rw [List.replicate_succ,tokenize,first]
    simp only [List.head?_cons,List.drop_succ_cons,List.drop_zero,found,Option.map_some]
    refine ⟨_,rfl,none,?_⟩
    change 2 * (n+1+r.expanded) = (n+1)*(n+1+1)
    rw [Nat.mul_add,eq,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

end Example

/-!
## A loop confined to the initial search

The language is zero or more false symbols followed by exactly one
true. No state before the required final symbol is ever reached after
acceptance. The original all-cycle criterion fails, but this scanner
uses no keys and expands at most one pair per input symbol.
-/

namespace InitialLoop

def ends : List Bool → Bool
  | [] => false
  | false :: xs => ends xs
  | true :: xs => xs.isEmpty

def rule : LexerRule Bool := ⟨{xs | ends xs = true},ends,fun _ => Iff.rfl⟩

def machine : Recognizer Bool where
  machine := ⟨Bool,Bool,id,false,fun q a => if q then none else some a,
    fun q => if q then some 0 else none⟩
  count := 1
  marked q i := q && decide (i = 0)

instance : DecidableEq machine.State := inferInstanceAs (DecidableEq (Option Bool))

def needs (q : Bool) (i : ℕ) (xs : List Bool) :=
  i = 0 ∧ if q then xs = [] else ends xs = true

theorem correct : machine.Recognizes [rule] := by
  refine machine.of_residuals (rules := [rule]) (by decide) needs ?_ ?_ ?_
  · intro i xs
    change needs false i xs ↔ _
    cases i <;> simp [needs,Accepted]
    rfl
  · intro q i
    change Bool at q
    change (q && decide (i = 0)) = true ↔ _
    cases q <;> simp [needs,ends]
  · intro q i a xs
    change Bool at q
    change needs q i (a :: xs) ↔ ∃ s, (if q then none else some a) = some s ∧ needs s i xs
    cases q <;> cases a <;> simp [needs,ends]

theorem loop : ¬ Feedback machine ∅ := by
  intro closed
  have free : Free machine ∅ machine.initial := ⟨by decide,by simp,rfl⟩
  exact closed _ (.single ⟨free,free,false,rfl⟩)

theorem rank : RankedOn machine ∅ (afterAcceptance machine) (fun _ => 0) 0 := by
  refine ⟨fun _ => le_rfl,?_⟩
  rintro _ a ⟨q,xs,accept,rfl⟩ free
  exfalso
  apply free.1
  change Option Bool at q
  rcases q with _ | (_ | _)
  · exact (accept rfl).elim
  · exact (accept rfl).elim
  · cases xs with
    | nil => rfl
    | cons b xs =>
      change machine.advance (machine.run none xs) a = none
      rw [run_none]
      rfl

theorem delayed_failure (n p start : ℕ) :
    scan machine ∅ (fun _ => ()) singleton ∅ machine.initial p start (List.replicate n false) =
      ⟨empty,∅,n⟩ := by
  induction n generalizing p start with
  | zero => rfl
  | succ n ih =>
    have step : machine.advance machine.initial false = machine.initial := rfl
    have real : machine.initial ≠ none := by decide
    rw [List.replicate_succ,scan]
    simp only [step,real,Finset.notMem_empty,or_self,ite_false,ih]
    rfl

theorem no_cache (text : List Bool) :
    ∃ r, tokenize machine ∅ ∅ 0 text.length text = some r ∧
      TokenizationDerivation [rule] 0 text r.result ∧ r.memo = ∅ ∧ r.expanded ≤ text.length := by
  simpa using linear_on correct rank text

end InitialLoop

end Mettapedia.Computability.RegularLanguages.Lexical.Recognizer.Sparse
