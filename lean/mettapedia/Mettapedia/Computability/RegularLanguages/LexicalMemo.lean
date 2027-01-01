module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Card
public import Mettapedia.Computability.RegularLanguages.LexicalBoundary
public import Mettapedia.Computability.RegularLanguages.LexicalLattice

/-!
# Memoizing failed lexical searches on a fixed input

A memo key is a state paired with an absolute input position. Its
meaning depends on the entire remaining text, including whether the
current state itself accepts. A sound memo also contains every later
key downstream of a stored key. That closure records the *entire*
nonaccepting suffix, even when a later scan takes a shortcut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Invariant

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

abbrev Entry (R : Recognizer α) := R.State × ℕ
abbrev Memo (R : Recognizer α) := Finset R.Entry

variable (R : Recognizer α)

def Hopeless (s : R.State) (xs : List α) :=
  ∀ front, front <+: xs → R.indices (R.run s front) = []

theorem hopeless_nil (s : R.State) : R.Hopeless s [] ↔ R.indices s = [] := by
  constructor
  · intro h
    exact h [] List.prefix_rfl
  · intro h front sub
    have e : front = [] := by simpa using sub
    subst front
    exact h

theorem hopeless_cons (s : R.State) (a : α) (xs : List α) :
    R.Hopeless s (a :: xs) ↔ R.indices s = [] ∧ R.Hopeless (R.advance s a) xs := by
  constructor
  · intro h
    refine ⟨h [] List.nil_prefix,fun front sub => ?_⟩
    exact h (a :: front) (List.cons_prefix_cons.mpr ⟨rfl,sub⟩)
  · rintro ⟨now,later⟩ front sub
    rcases List.prefix_cons_iff.mp sub with rfl | ⟨tail,rfl,before⟩
    · exact now
    · exact later tail before

theorem hopeless_iff (s : R.State) (xs : List α) (n : ℕ) :
    R.Hopeless s xs ↔ R.indices s = [] ∧ R.history s n xs = [] := by
  induction xs generalizing s n with
  | nil => simp [history,hopeless_nil]
  | cons a xs ih =>
    rw [hopeless_cons,ih _ (n+1),history]
    simp [batch,and_comm]

theorem history_cons_empty (s : R.State) (a : α) (xs : List α) (n : ℕ) :
    R.history s n (a :: xs) = [] ↔ R.Hopeless (R.advance s a) xs := by
  rw [hopeless_iff _ _ _ (n+1),history]
  simp [batch,and_comm]

/-- Positions visited *after* reading a positive number of letters. -/
def Visits (s : R.State) (p : ℕ) (xs : List α) (e : R.Entry) :=
  ∃ front, front <+: xs ∧ front ≠ [] ∧ e = (R.run s front,p+front.length)

theorem visits_nil (s : R.State) (p : ℕ) (e : R.Entry) : ¬ R.Visits s p [] e := by
  rintro ⟨front,sub,ne,_⟩
  exact ne (by simpa using sub)

theorem visits_cons (s : R.State) (p : ℕ) (a : α) (xs : List α) (e : R.Entry) :
    R.Visits s p (a :: xs) e ↔
      e = (R.advance s a,p+1) ∨ R.Visits (R.advance s a) (p+1) xs e := by
  constructor
  · rintro ⟨front,sub,ne,eq⟩
    rcases List.prefix_cons_iff.mp sub with rfl | ⟨tail,rfl,before⟩
    · exact (ne rfl).elim
    by_cases empty : tail = []
    · subst tail
      exact .inl eq
    refine .inr ⟨tail,before,empty,?_⟩
    rw [eq,run_cons,List.length_cons,show p + (tail.length+1) = p + 1 + tail.length by omega]
  · rintro (rfl | ⟨front,sub,_,rfl⟩)
    · exact ⟨[a],List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩,by simp,rfl⟩
    exact ⟨a :: front,List.cons_prefix_cons.mpr ⟨rfl,sub⟩,by simp,
      by rw [run_cons,List.length_cons,show p + (front.length+1) = p + 1 + front.length by omega]⟩

def Valid (tape : List α) (M : R.Memo) :=
  ∀ e ∈ M, 0 < e.2 ∧ e.2 ≤ tape.length ∧ R.Hopeless e.1 (tape.drop e.2) ∧
    ∀ f, R.Visits e.1 e.2 (tape.drop e.2) f → f ∈ M

theorem valid_empty (tape : List α) : R.Valid tape ∅ := by simp [Valid]

section
variable {R : Recognizer α} {M : R.Memo} {tape xs : List α}
    {s : R.State} {p : ℕ} {e f : R.Entry}

theorem Visits.bounds (h : R.Visits s p xs e) : p < e.2 ∧ e.2 ≤ p + xs.length := by
  obtain ⟨front,before,ne,rfl⟩ := h
  have pos := List.length_pos_iff.mpr ne
  have le := before.length_le
  simp only
  omega

theorem Visits.downstream (h : R.Visits s p xs e) (input : tape.drop p = xs)
    (later : R.Visits e.1 e.2 (tape.drop e.2) f) : R.Visits s p xs f := by
  obtain ⟨front,⟨tail,rfl⟩,ne,rfl⟩ := h
  obtain ⟨right,sub,_,rfl⟩ := later
  change right <+: tape.drop (p + front.length) at sub
  rw [← List.drop_drop,input,List.drop_append_length] at sub
  obtain ⟨rest,rfl⟩ := sub
  refine ⟨front ++ right,⟨rest,List.append_assoc _ _ _⟩,by simp [ne],?_⟩
  simp [run_append,Nat.add_assoc]

theorem Hopeless.downstream (h : R.Hopeless s xs) (input : tape.drop p = xs)
    (later : R.Visits s p xs f) : R.Hopeless f.1 (tape.drop f.2) := by
  obtain ⟨front,⟨tail,rfl⟩,_,rfl⟩ := later
  intro right sub
  change right <+: tape.drop (p + front.length) at sub
  rw [← List.drop_drop,input,List.drop_append_length] at sub
  obtain ⟨rest,rfl⟩ := sub
  have no := h (front ++ right) ⟨rest,List.append_assoc _ _ _⟩
  rwa [run_append] at no

theorem Valid.card [Fintype R.State] (h : R.Valid tape M) :
    M.card ≤ Fintype.card R.State * tape.length := by
  have sub : M ⊆ Finset.univ ×ˢ Finset.Icc 1 tape.length := by
    intro e mem
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr
      ⟨(h e mem).1,(h e mem).2.1⟩⟩
  simpa [Finset.card_product,Nat.card_Icc] using Finset.card_le_card sub

end

end Recognizer

end Invariant

/-!
## Memoizing maximal munch without forgetting alternatives

Scan until the end of the remaining text or a known hopeless state and
position. On return, add a key precisely when no acceptance occurred
at or after that position. The extension is characterized exactly as
a set and the report agrees with the full fused scan, including order,
payloads, and accepting points whose decoder produced no offers.

All keys are relative to one fixed input. Keys cannot be carried across
a change of that input without re-establishing the invariant.
-/

section Shortcuts

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

open Report
universe w
variable {β : Type w} (R : Recognizer α)

structure Search (β : Type w) where
  answer : Report β
  memo : R.Memo
  expanded : ℕ

variable [DecidableEq R.State] [DecidableEq κ]
    (key : β → κ) (decode : LexerMatch → List β)

def back (s : R.State) (p n : ℕ) (later : R.Search β) : R.Search β :=
  let now := combine key later.answer (ranked key decode (R.batch s n))
  ⟨now,if now.primary = none then insert (s,p) later.memo else later.memo,later.expanded+1⟩

def memoScan (M : R.Memo) (s : R.State) (p n : ℕ) : List α → R.Search β
  | [] => ⟨empty,M,0⟩
  | a :: xs =>
    let t := R.advance s a
    if (t,p+1) ∈ M then ⟨empty,M,0⟩
    else R.back key decode t (p+1) (n+1) (memoScan M t (p+1) (n+1) xs)

theorem back_mem (s : R.State) (p n : ℕ) (later : R.Search β) (e : R.Entry) :
    e ∈ (R.back key decode s p n later).memo ↔
      ((R.back key decode s p n later).answer.primary = none ∧ e = (s,p)) ∨
        e ∈ later.memo := by
  unfold back
  dsimp only
  split <;> simp_all

section
variable {R : Recognizer α} [DecidableEq R.State] {M : R.Memo} {tape xs : List α}
    {s : R.State} {p : ℕ} (valid : R.Valid tape M)

include valid in
theorem memoScan_report (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    (R.memoScan key decode M s p n xs).answer =
      ranked key decode (R.history s n xs) := by
  induction xs generalizing s p n with
  | nil => rfl
  | cons a xs ih =>
    have tail : tape.drop (p+1) = xs := by rw [← List.drop_drop,input]; rfl
    rw [memoScan]
    split
    · rename_i hit
      have impossible := (valid _ hit).2.2.1
      change R.Hopeless (R.advance s a) (tape.drop (p+1)) at impossible
      rw [tail] at impossible
      rw [(R.history_cons_empty s a xs n).mpr impossible]
      rfl
    · rw [history,ranked_append]
      exact congrArg (fun r => combine key r (ranked key decode (R.batch _ _)))
        (ih tail _ _)

include valid in
theorem memoScan_eq_fused (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    (R.memoScan key decode M s p n xs).answer =
      R.fused key decode s n empty xs := by
  rw [memoScan_report key decode valid input,fusion,combine_empty]

include valid in
theorem memoScan_empty {a : α} (input : tape.drop p = a :: xs) (s : R.State) (n : ℕ) :
    (R.memoScan key decode M s p n (a :: xs)).answer.primary = none ↔
      R.Hopeless (R.advance s a) xs := by
  rw [memoScan_report key decode valid input,← R.history_cons_empty _ _ _ n]
  cases R.history s n (a :: xs) <;> simp [ranked]

/- Every new key and only the new keys on the nonaccepting suffix
are installed. Descendants of a shortcut were already classified. -/
include valid in
theorem memoScan_mem (input : tape.drop p = xs) (s : R.State) (n : ℕ) (e : R.Entry) :
    e ∈ (R.memoScan key decode M s p n xs).memo ↔
      e ∈ M ∨ R.Visits s p xs e ∧ R.Hopeless e.1 (tape.drop e.2) := by
  induction xs generalizing s p n with
  | nil => simp [memoScan,visits_nil]
  | cons a xs ih =>
    have tail : tape.drop (p+1) = xs := by rw [← List.drop_drop,input]; rfl
    have none := memoScan_empty key decode valid input s n
    rw [memoScan] at none ⊢
    rw [visits_cons]
    split
    · rename_i hit
      refine ⟨fun h => .inl h,?_⟩
      rintro (old | ⟨rfl | future,_⟩)
      · exact old
      · exact hit
      · exact (valid _ hit).2.2.2 e (by simpa only [tail] using future)
    · rename_i miss
      simp only [ite_eq_right miss] at none
      rw [back_mem,none,ih tail]
      constructor
      · rintro (⟨dead,rfl⟩ | old | ⟨future,dead⟩)
        · exact .inr ⟨.inl rfl,by simpa only [tail] using dead⟩
        · exact .inl old
        · exact .inr ⟨.inr future,dead⟩
      · rintro (old | ⟨rfl | future,dead⟩)
        · exact .inr (.inl old)
        · exact .inl ⟨by simpa only [tail] using dead,rfl⟩
        · exact .inr (.inr ⟨future,dead⟩)

include valid in
theorem memoScan_grows (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    M ⊆ (R.memoScan key decode M s p n xs).memo :=
  fun e old => (memoScan_mem key decode valid input s n e).mpr (.inl old)

include valid in
theorem memoScan_valid (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    R.Valid tape (R.memoScan key decode M s p n xs).memo := by
  intro e mem
  rcases (memoScan_mem key decode valid input s n e).mp mem with old | ⟨visits,dead⟩
  · obtain ⟨pos,le,hopeless,closed⟩ := valid e old
    exact ⟨pos,le,hopeless,fun f later =>
      memoScan_grows key decode valid input s n (closed f later)⟩
  · obtain ⟨pos,le⟩ := visits.bounds
    have len : xs.length = tape.length - p := by rw [← input,List.length_drop]
    refine ⟨by omega,by omega,dead,fun f later => ?_⟩
    exact (memoScan_mem key decode valid input s n f).mpr
      (.inr ⟨visits.downstream input later,dead.downstream rfl later⟩)

end

end Recognizer

end Shortcuts

/-!
## Exact suffix and amortized cost of a memoized scan

Every expansion is charged either to a symbol of the winning prefix
or to a newly recorded state-position pair. The charge is independent
of both the decoder and the number of surviving alternatives. It counts
expansions, not the cost of dictionary access or payload construction.
-/

section Amortization

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

open Report
universe w
variable {β : Type w} {rules : List (LexerRule α)} {tape xs ys : List α}

def extent (rules : List (LexerRule α)) (xs : List α) :=
  ((lexOne rules xs).map LexerMatch.length).getD 0

theorem no_crossing_iff :
    ¬ Crosses rules xs ys ↔ extent rules (xs ++ ys) ≤ xs.length := by
  constructor
  · intro no
    unfold extent
    rw [decision_iff.mpr no]
    cases h : lexOne rules xs with
    | none => exact Nat.zero_le _
    | some m => exact lexOne_bound h
  · rintro le ⟨m,hit,lt⟩
    obtain ⟨n,selected,dom⟩ := lexOne_complete _ _ _ hit
    unfold extent at le
    rw [selected] at le
    exact (Nat.not_lt_of_ge (dom.1.trans le)) lt

variable {R : Recognizer α} {p : ℕ} {e : R.Entry}

theorem Recognizes.after_last (ok : R.Recognizes rules) (input : tape.drop p = xs)
    (visit : R.Visits R.initial p xs e) :
    R.Hopeless e.1 (tape.drop e.2) ↔ p + extent rules xs < e.2 := by
  obtain ⟨front,⟨tail,rfl⟩,ne,rfl⟩ := visit
  rcases front.eq_nil_or_concat with rfl | ⟨left,c,rfl⟩
  · contradiction
  change R.Hopeless (R.run R.initial (left.concat c))
    (tape.drop (p+(left.concat c).length)) ↔ _
  rw [← List.drop_drop,input,List.drop_append_length,List.concat_eq_append,run_snoc]
  rw [← R.history_cons_empty (R.run R.initial left) c tail left.length,
      ok.boundary,decision_iff,no_crossing_iff]
  simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton]
  omega

variable [DecidableEq R.State] [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β)
    {M : R.Memo}

theorem suffix_iff (ok : R.Recognizes rules) (valid : R.Valid tape M)
    (input : tape.drop p = xs) (e : R.Entry) :
    e ∈ (R.memoScan key decode M R.initial p 0 xs).memo ↔
      e ∈ M ∨ R.Visits R.initial p xs e ∧ p + extent rules xs < e.2 := by
  rw [memoScan_mem key decode valid input]
  exact or_congr_right (and_congr_right fun v => ok.after_last input v)

private theorem back_charge (s : R.State) (p n : ℕ) (later : R.Search β)
    (fresh : (s,p) ∉ later.memo)
    (bound : ∀ i, later.answer.primary = some i → n+1 < i) :
    let r := R.back key decode s p (n+1) later
    r.expanded + later.memo.card + (later.answer.primary.getD (n+1) - (n+1)) ≤
      later.expanded + r.memo.card + (r.answer.primary.getD n - n) := by
  unfold back
  cases h : later.answer.primary with
  | none =>
    cases seen : R.indices s <;>
      simp [combine,ranked,batch,h,seen,Finset.card_insert_of_notMem fresh] <;> omega
  | some i =>
    have longer := bound i h
    simp [combine,h]
    omega

theorem charge (valid : R.Valid tape M) (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    let r := R.memoScan key decode M s p n xs
    r.expanded + M.card ≤ r.memo.card + (r.answer.primary.getD n - n) := by
  induction xs generalizing s p n with
  | nil => simp [memoScan,empty]
  | cons a xs ih =>
    have tail : tape.drop (p+1) = xs := by rw [← List.drop_drop,input]; rfl
    rw [memoScan]
    split
    · simp [empty]
    · rename_i miss
      let t := R.advance s a
      let later := R.memoScan key decode M t (p+1) (n+1) xs
      have fresh : (t,p+1) ∉ later.memo := by
        intro seen
        rcases (memoScan_mem key decode valid tail t (n+1) _).mp seen with old | ⟨visit,_⟩
        · exact miss old
        · exact Nat.lt_irrefl _ visit.bounds.1
      have bound (i : ℕ) (h : later.answer.primary = some i) : n+1 < i := by
        unfold later at h
        rw [memoScan_report key decode valid tail,ranked] at h
        cases e : R.history t (n+1) xs with
        | nil => simp [e] at h
        | cons m ms =>
          have eq : m.length = i := by simpa [e] using h
          rw [← eq]
          exact R.history_after (by rw [e]; exact .head _)
      have spent := back_charge key decode t (p+1) n later fresh bound
      have old := ih tail t (n+1)
      dsimp only [later,t] at spent old ⊢
      omega

theorem scan_charge (ok : R.Recognizes rules) (valid : R.Valid tape M) (input : tape.drop p = xs) :
    let r := R.memoScan key decode M R.initial p 0 xs
    r.expanded + M.card ≤ r.memo.card + extent rules xs := by
  have bound := charge key decode valid input R.initial 0
  dsimp only at bound
  rw [memoScan_eq_fused key decode valid input] at bound
  change _ ≤ _ + ((R.report key decode xs).primary.getD 0 - 0) at bound
  rw [ok.primary,Nat.sub_zero] at bound
  exact bound

end Recognizer

end Amortization

/-!
## Memoized ordered tokenization

On a fixed tape of length N, complete ordered tokenization expands at
most N + N · |Q| keys, where Q includes the absorbing absent state.
The bound also applies when tokenization refuses. Each scan can add
at most one extra lookup that hits the memo without expanding a key.
Dictionary access and output construction have their own costs.
-/

section Ordered

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

variable (R : Recognizer α) [DecidableEq R.State]

structure Scanned where
  result : TokenizationResult α
  memo : R.Memo
  expanded : ℕ

def ordered (M : R.Memo) (p : ℕ) (xs : List α) :=
  R.memoScan (fun _ => ()) singleton M R.initial p 0 xs

/-- An insufficient bound returns no result. One round per input
symbol always suffices. -/
def tokenizeMemo (M : R.Memo) (p : ℕ) : ℕ → List α → Option R.Scanned
  | _,[] => some ⟨⟨[],[],none⟩,M,0⟩
  | 0,_ :: _ => none
  | fuel+1,a :: xs =>
    let text := a :: xs
    let r := R.ordered M p text
    match r.answer.choices.head? with
    | none => some ⟨⟨[],text,some p⟩,r.memo,r.expanded⟩
    | some m =>
      (tokenizeMemo r.memo (p+m.length) fuel (text.drop m.length)).map
        fun t => ⟨prepend text m t.result,t.memo,r.expanded + t.expanded⟩

section
variable {R : Recognizer α} [DecidableEq R.State] {M : R.Memo} {tape xs : List α}
    {p fuel : ℕ} {rules : List (LexerRule α)} (ok : R.Recognizes rules)

include ok in
theorem ordered_head (valid : R.Valid tape M) (input : tape.drop p = xs) :
    (R.ordered M p xs).answer.choices.head? = lexOne rules xs := by
  rw [ordered,memoScan_eq_fused _ _ valid input]
  exact ok.chosen (fun _ => ()) _

include ok in
theorem memo_tokenization (valid : R.Valid tape M) (input : tape.drop p = xs)
    (enough : xs.length ≤ fuel) :
    ∃ r, R.tokenizeMemo M p fuel xs = some r ∧ r.result = tokenizeFrom rules p xs ∧
      R.Valid tape r.memo ∧ M ⊆ r.memo ∧ r.expanded + M.card ≤ xs.length + r.memo.card := by
  induction fuel generalizing p xs M with
  | zero =>
    have empty : xs = [] := by simpa using enough
    rw [empty]
    exact ⟨_,rfl,(tokenizeFrom_nil _ _).symm,valid,Finset.Subset.refl _,by simp⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨_,rfl,(tokenizeFrom_nil _ _).symm,valid,Finset.Subset.refl _,by simp⟩
    | cons a xs =>
      let r := R.ordered M p (a :: xs)
      have good : R.Valid tape r.memo :=
        memoScan_valid (fun _ => ()) singleton valid input _ _
      have grows : M ⊆ r.memo :=
        memoScan_grows (fun _ => ()) singleton valid input _ _
      have paid : r.expanded + M.card ≤ r.memo.card + extent rules (a :: xs) :=
        scan_charge (fun _ => ()) singleton ok valid input
      rw [tokenizeMemo]
      rw [ordered_head ok valid input]
      unfold extent at paid
      cases h : lexOne rules (a :: xs) with
      | none =>
        rw [h] at paid
        rw [tokenizeFrom_refused (by simp) h]
        refine ⟨_,rfl,rfl,good,grows,?_⟩
        change r.expanded + M.card ≤ _ + r.memo.card
        simp only [Option.map_none,Option.getD_none] at paid
        omega
      | some m =>
        rw [h] at paid
        have positive := lexOne_positive h
        have bound := lexOne_bound h
        have suffix : tape.drop (p+m.length) = (a :: xs).drop m.length := by
          rw [← List.drop_drop,input]
        have small : ((a :: xs).drop m.length).length ≤ fuel := by
          rw [List.length_drop]
          omega
        obtain ⟨later,found,answer,laterValid,laterGrows,tailCost⟩ := ih good suffix small
        rw [tokenizeFrom_next h]
        change R.tokenizeMemo (R.ordered M p (a :: xs)).memo _ _ _ = _ at found
        simp only [found,Option.map_some,Option.some.injEq]
        refine ⟨_,rfl,?_,laterValid,Finset.Subset.trans grows laterGrows,?_⟩
        · rw [answer]
          rfl
        · change r.expanded + later.expanded + M.card ≤ (a :: xs).length + later.memo.card
          rw [List.length_drop] at tailCost
          simp only [Option.map_some,Option.getD_some] at paid
          omega

include ok in
theorem memo_linear [Fintype R.State] (text : List α) :
    ∃ r, R.tokenizeMemo ∅ 0 text.length text = some r ∧
      TokenizationDerivation rules 0 text r.result ∧
      R.Valid text r.memo ∧ r.expanded ≤ text.length + Fintype.card R.State * text.length := by
  obtain ⟨r,found,eq,valid,_,cost⟩ :=
    memo_tokenization ok (R.valid_empty text) (p := 0) rfl le_rfl
  refine ⟨r,found,(tokenizeFrom_eq_iff _ _ _ _).mp eq.symm,valid,?_⟩
  exact le_trans (Nat.le_add_right _ _)
    (cost.trans (Nat.add_le_add_left valid.card _))

end

end Recognizer

end Ordered

end Mettapedia.Computability.RegularLanguages.Lexical
