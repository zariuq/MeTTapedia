module

public import Mettapedia.Computability.RegularLanguages.LexerAutomaton
public import Mettapedia.Computability.RegularLanguages.LexerSemantics
public import Mettapedia.Computability.RegularLanguages.LexicalSelection

/-!
# Recognition, ranking and ordered lexical policies

The scalar observation of the original automaton is sufficient for
ordered maximal munch. Alternative-preserving readers need a different
observation of the same state: the set of all accepting definition
positions. Rule positions, including repeated identical rules, are
preserved by differentiation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Marks

universe u v
variable {α : Type u} {κ : Type v}

/-- Acceptance of a complete word at a specified authored position.
An empty word may be accepted; token edges will require positive length. -/
def Accepted (rules : List (LexerRule α)) (word : List α) (i : ℕ) :=
  ∃ r, rules[i]? = some r ∧ word ∈ r.language

theorem Accepted.bound {rules : List (LexerRule α)} {word : List α} {i : ℕ}
    (h : Accepted rules word i) : i < rules.length := by
  obtain ⟨_,atIndex,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp atIndex).1

structure Recognizer (α : Type u) where
  machine : LexerAutomaton α
  count : ℕ
  marked : machine.State → ℕ → Bool

namespace Recognizer

variable (R : Recognizer α)

abbrev State := Option R.machine.State
def initial : R.State := some R.machine.start

/-- Missing transitions are absorbing. -/
def advance (s : R.State) (a : α) : R.State :=
  s.bind fun t => R.machine.step t (R.machine.classOf a)

def run (s : R.State) (text : List α) : R.State := text.foldl R.advance s

def indices (s : R.State) : List ℕ :=
  (List.range R.count).filter (fun i => s.any fun t => R.marked t i)

def Recognizes (rules : List (LexerRule α)) :=
  ∀ word i, i ∈ R.indices (R.run R.initial word) ↔ Accepted rules word i

@[simp] theorem run_nil (s : R.State) : R.run s [] = s := rfl
@[simp] theorem run_cons (s : R.State) (c : α) (cs : List α) :
    R.run s (c :: cs) = R.run (R.advance s c) cs := rfl
@[simp] theorem run_none (cs : List α) : R.run none cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem run_append (s : R.State) (xs ys : List α) :
    R.run s (xs ++ ys) = R.run (R.run s xs) ys := List.foldl_append

theorem run_snoc (s : R.State) (xs : List α) (c : α) :
    R.run s (xs ++ [c]) = R.advance (R.run s xs) c := R.run_append s xs [c]

theorem run_eq_behind (s : R.machine.State) (word : List α) :
    R.run (some s) word = R.machine.behind s word := by
  induction word generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change R.run (R.machine.step s (R.machine.classOf c)) cs =
      (R.machine.step s (R.machine.classOf c)).bind (R.machine.behind · cs)
    cases R.machine.step s (R.machine.classOf c) with
    | none => exact R.run_none _
    | some t => exact ih t

@[simp] theorem indices_none : R.indices none = [] := by simp [indices]

theorem sorted (s : R.State) : (R.indices s).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Any residual presentation satisfying the one-letter equations
implements full recognition. No particular representation of a residual
language or of the alphabet partition is required. -/
theorem of_residuals {rules : List (LexerRule α)}
    (cover : rules.length ≤ R.count)
    (needs : R.machine.State → ℕ → List α → Prop)
    (start : ∀ i w, needs R.machine.start i w ↔ Accepted rules w i)
    (mark : ∀ s i, R.marked s i = true ↔ needs s i [])
    (step : ∀ s i a w, needs s i (a :: w) ↔
      ∃ t, R.machine.step s (R.machine.classOf a) = some t ∧ needs t i w) :
    R.Recognizes rules := by
  have residual (s : R.State) (i : ℕ) (word : List α) :
      (R.run s word).any (fun t => R.marked t i) = true ↔
        ∃ t, s = some t ∧ needs t i word := by
    induction word generalizing s with
    | nil => cases s <;> simp [mark]
    | cons a w ih =>
      rw [run_cons,ih]
      cases s <;> simp [advance,step]
  intro word i
  simp only [indices,List.mem_filter,List.mem_range,residual,initial,Option.some.injEq]
  constructor
  · rintro ⟨_,t,rfl,h⟩
    exact (start _ _).mp h
  · exact fun h => ⟨h.bound.trans_le cover,_,rfl,(start _ _).mpr h⟩

theorem no_extension {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) {xs : List α} (stopped : R.run R.initial xs = none)
    (ys : List α) (i : ℕ) : ¬ Accepted rules (xs ++ ys) i := by
  rw [← ok,run_append,stopped,run_none,indices_none]
  exact List.not_mem_nil

/-- Use the very same state and transition function as the existing
derivative automaton; read every nullable coordinate. -/
def expressions (xs : List (GeneralizedRegex α)) {C : Type u} (classOf : α → C) (one : C → α)
    (alike : ∀ x ∈ xs, ∀ a, x.Alike (one (classOf a)) a) : Recognizer α where
  machine := .ofExpressions xs classOf one alike
  count := xs.length
  marked s i := (s.1[i]?).any GeneralizedRegex.nullable

theorem expressions_correct (xs : List (GeneralizedRegex α)) {C : Type u}
    (classOf : α → C) (one : C → α)
    (alike : ∀ x ∈ xs, ∀ a, x.Alike (one (classOf a)) a) :
    (expressions xs classOf one alike).Recognizes (xs.map GeneralizedRegex.rule) := by
  let R := expressions xs classOf one alike
  apply R.of_residuals (by simp [R,expressions])
    (fun s i w => ∃ x, s.1[i]? = some x ∧ w ∈ x.language)
  · intro i w
    change (∃ x, xs[i]? = some x ∧ w ∈ x.language) ↔ _
    simp only [Accepted,List.getElem?_map]
    cases xs[i]? <;> simp [GeneralizedRegex.rule]
  · intro s i
    change (s.1[i]?).any GeneralizedRegex.nullable = true ↔ _
    cases s.1[i]? <;> simp [GeneralizedRegex.nullable_correct]
  · intro s i a w
    let t : R.machine.State :=
      ⟨s.1.map (·.derivative (one (classOf a))), fun x mem b => by
        obtain ⟨y,inside,rfl⟩ := List.mem_map.mp mem
        exact (s.2 y inside b).derivative _⟩
    have observed : R.machine.step s (R.machine.classOf a) = some t := rfl
    have entry : t.1[i]? = s.1[i]?.map (·.derivative (one (classOf a))) :=
      List.getElem?_map
    have travel (x : GeneralizedRegex α) (h : s.1[i]? = some x) :
        (x.derivative (one (classOf a))).language = leftDerivative a x.language :=
      (congrArg _ (GeneralizedRegex.derivative_alike (s.2 x (List.mem_of_getElem? h) a))).trans
        (x.derivative_language a)
    constructor
    · rintro ⟨x,h,member⟩
      refine ⟨t,observed,x.derivative (one (classOf a)),?_,?_⟩
      · rw [entry,h]; rfl
      · rw [travel x h]; exact member
    · rintro ⟨u,step,y,hy,member⟩
      obtain rfl := Option.some.inj (step.symm.trans observed)
      rw [entry] at hy
      obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp hy
      rw [travel x h] at member
      exact ⟨x,h,member⟩

def letters (xs : List (GeneralizedRegex α)) : Recognizer α :=
  expressions xs id id (fun x _ c => .refl c x)

theorem letters_correct (xs : List (GeneralizedRegex α)) :
    (letters xs).Recognizes (xs.map GeneralizedRegex.rule) :=
  expressions_correct xs _ _ _

end Recognizer

end Marks

/-!
## Ranked recognition and independent lexical policies

Record every positive prefix accepted at an authored position. Longer
endpoints come first, and equal endpoints carry increasing rule indices.
A token definition is identified by its rule position. Policies may
explicitly group positions; a single group gives ordinary maximal munch.
No result-category comparison enters this decision.
-/

section Ranking

universe u v
variable {α : Type u} {κ : Type v}

def Before (a b : LexerMatch) : Prop :=
  b.length < a.length ∨ (b.length = a.length ∧ a.ruleIndex < b.ruleIndex)

theorem before_asymm (a b : LexerMatch) (h : Before a b) : ¬ Before b a := by
  unfold Before at *
  omega

theorem dominates_iff (a b : LexerMatch) :
    a.Dominates b ↔ a = b ∨ Before a b := by
  cases a
  cases b
  simp only [LexerMatch.Dominates,Before,LexerMatch.mk.injEq]
  omega

def Wins (rules : List (LexerRule α)) (kind : ℕ → κ) (xs : List α) (m : LexerMatch) : Prop :=
  LexerCandidate rules xs m ∧ ∀ x, LexerCandidate rules xs x →
    kind x.ruleIndex = kind m.ruleIndex → m.Dominates x

def code (kind : ℕ → κ) (m : LexerMatch) := kind m.ruleIndex

namespace Recognizer

variable (R : Recognizer α)

def batch (s : R.State) (n : ℕ) : List LexerMatch :=
  (R.indices s).map fun i => ⟨i,n⟩

theorem mem_batch {s : R.State} {n : ℕ} {m : LexerMatch} :
    m ∈ R.batch s n ↔ m.ruleIndex ∈ R.indices s ∧ m.length = n := by
  cases m
  simp [batch,eq_comm]

/-- Word endpoints in descending order. Absence of the state is absorbing,
and therefore contributes no matches on the rest of the text. -/
def history (s : R.State) (n : ℕ) : List α → List LexerMatch
  | [] => []
  | a :: rest =>
    let t := R.advance s a
    history t (n+1) rest ++ R.batch t (n+1)

theorem history_after {s : R.State} {n : ℕ} {xs : List α} {m : LexerMatch}
    (h : m ∈ R.history s n xs) : n < m.length := by
  induction xs generalizing s n with
  | nil => cases h
  | cons a xs ih =>
    rw [history] at h
    rcases List.mem_append.mp h with next|now
    · exact Nat.lt_trans (Nat.lt_succ_self _) (ih next)
    · rw [(R.mem_batch.mp now).2]
      exact Nat.lt_succ_self _

theorem history_order (s : R.State) (n : ℕ) (xs : List α) :
    (R.history s n xs).Pairwise Before := by
  induction xs generalizing s n with
  | nil => exact .nil
  | cons a xs ih =>
    rw [history,List.pairwise_append]
    refine ⟨ih _ _,?_,?_⟩
    · rw [batch,List.pairwise_map]
      exact (R.sorted _).imp (fun lt => Or.inr ⟨rfl,lt⟩)
    · intro m later u now
      exact .inl ((R.mem_batch.mp now).2 ▸ R.history_after later)

theorem history_append (s : R.State) (n : ℕ) (xs ys : List α) :
    R.history s n (xs ++ ys) =
      R.history (R.run s xs) (n + xs.length) ys ++ R.history s n xs := by
  induction xs generalizing s n with
  | nil => simp [history]
  | cons c xs ih =>
    rw [List.cons_append,history,history,ih,run_cons,List.length_cons]
    rw [show n + 1 + xs.length = n + (xs.length + 1) by omega,List.append_assoc]

section

variable {R : Recognizer α} {rules : List (LexerRule α)}

theorem exact_candidate {m : LexerMatch} {xs : List α} :
    LexerCandidate rules xs m ↔
      0 < m.length ∧ m.length ≤ xs.length ∧ Accepted rules (xs.take m.length) m.ruleIndex := by
  constructor
  · rintro ⟨positive,r,idx,le,member⟩
    exact ⟨positive,le,r,idx,member⟩
  · rintro ⟨positive,le,r,idx,member⟩
    exact ⟨positive,r,idx,le,member⟩

theorem Recognizes.history_iff (ok : R.Recognizes rules) (first more : List α) (m : LexerMatch) :
    m ∈ R.history (R.run R.initial first) first.length more ↔
      LexerCandidate rules (first ++ more) m ∧ first.length < m.length := by
  induction more generalizing first with
  | nil =>
    simp only [history,List.not_mem_nil,false_iff,List.append_nil,exact_candidate]
    intro h
    exact Nat.not_lt_of_ge h.1.2.1 h.2
  | cons c xs ih =>
    have step := ih (first ++ [c])
    have split : (first ++ [c]) ++ xs = first ++ c :: xs := by simp
    rw [R.run_snoc,split,List.length_append,List.length_singleton] at step
    rw [history,List.mem_append,step,R.mem_batch,← R.run_snoc,ok]
    constructor
    · rintro (⟨h,lt⟩ | ⟨h,e⟩)
      · exact ⟨h,by omega⟩
      · have take : (first ++ c :: xs).take m.length = first ++ [c] := by
          rw [← split,show m.length = (first ++ [c]).length by simp [e],List.take_left]
        refine ⟨exact_candidate.mpr ⟨by omega,?_,by rwa [take]⟩,by omega⟩
        simp only [List.length_append,List.length_cons]
        omega
    · rintro ⟨h,lt⟩
      by_cases e : m.length = first.length+1
      · right
        have member := (exact_candidate.mp h).2.2
        rw [← split,show m.length = (first ++ [c]).length by simp [e],List.take_left] at member
        exact ⟨member,e⟩
      · exact .inl ⟨h,by omega⟩

theorem Recognizes.matches (ok : R.Recognizes rules) (xs : List α) (m : LexerMatch) :
    m ∈ R.history R.initial 0 xs ↔ LexerCandidate rules xs m := by
  exact (ok.history_iff [] xs m).trans ⟨And.left,fun h => ⟨h,h.1⟩⟩

theorem Recognizes.selected_iff [DecidableEq κ] (ok : R.Recognizes rules) (kind : ℕ → κ)
    (xs : List α) (m : LexerMatch) :
    m ∈ select (code kind) (R.history R.initial 0 xs) ↔ Wins rules kind xs m := by
  rw [ordered _ before_asymm (R.history_order _ _ _)]
  simp only [ok.matches,code,Wins,dominates_iff]

end

end Recognizer

end Ranking

/-!
## Scalar selection and definition-sensitive selection

The ranked stream has two independent readings. Its head is the usual
longest positive prefix with ordered ties. Selecting once per definition
keeps precisely the existing positive rule maxima, now in endpoint order.
-/

section Policies

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
variable {R : Recognizer α} {rules : List (LexerRule α)}

theorem Recognizes.head (ok : R.Recognizes rules) (xs : List α) :
    (R.history R.initial 0 xs).head? = lexOne rules xs := by
  have ranked := R.history_order R.initial 0 xs
  have all := ok.matches xs
  cases h : R.history R.initial 0 xs with
  | nil =>
    rw [h] at all
    exact ((lexOne_none_iff _ _).mpr (fun m accept => List.not_mem_nil ((all m).mpr accept))).symm
  | cons m ms =>
    rw [h] at ranked all
    have first := (List.pairwise_cons.mp ranked).1
    symm
    apply (lexOne_some_iff rules xs m).mpr
    refine ⟨(all _).mp (.head _),fun q hit => (dominates_iff _ _).mpr ?_⟩
    rcases List.mem_cons.mp ((all _).mpr hit) with rfl|later
    · exact .inl rfl
    · exact .inr (first _ later)

theorem Recognizes.per_definition (ok : R.Recognizes rules) (xs : List α) (m : LexerMatch) :
    m ∈ select LexerMatch.ruleIndex (R.history R.initial 0 xs) ↔
      m ∈ lexerCandidates rules xs := by
  refine (ok.selected_iff id xs m).trans ?_
  rw [mem_lexerCandidates_iff]
  constructor
  · rintro ⟨⟨positive,r,index,hit⟩,greatest⟩
    refine ⟨r,index,positive,hit,?_⟩
    intro n member
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (greatest ⟨m.ruleIndex,n+1⟩ ⟨Nat.succ_pos _,r,index,member⟩ rfl).1
  · rintro ⟨r,index,pos,hit,maximal⟩
    refine ⟨⟨pos,r,index,hit⟩,?_⟩
    rintro a ⟨_,q,e,accepted⟩ same
    change a.ruleIndex = m.ruleIndex at same
    rw [same,index] at e
    obtain rfl := Option.some.inj e
    exact ⟨maximal _ accepted,fun _ => same.ge⟩

theorem Recognizes.single_group (ok : R.Recognizes rules) (xs : List α) :
    select (fun _ => ()) (R.history R.initial 0 xs) = (lexOne rules xs).toList := by
  rw [← ok.head]
  generalize R.history R.initial 0 xs = raw
  cases raw with
  | nil => rfl
  | cons m ms =>
    have ignored (rest : List LexerMatch) : visit (fun _ => ()) [()] rest = [] := by
      induction rest with
      | nil => rfl
      | cons a rest ih => exact ih
    simp [select,visit,ignored]

theorem Recognizes.scan (ok : R.Recognizes rules)
    (scalar : R.machine.Recognizes (rules.map (·.language))) (xs : List α) :
    (R.history R.initial 0 xs).head? = R.machine.scan R.machine.start 0 none xs :=
  (ok.head xs).trans (R.machine.scan_eq_lexOne scalar xs).symm

end Recognizer

end Policies

end Mettapedia.Computability.RegularLanguages.Lexical
