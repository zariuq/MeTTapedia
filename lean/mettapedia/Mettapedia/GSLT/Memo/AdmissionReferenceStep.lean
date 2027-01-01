module

public import Mettapedia.GSLT.Memo.Admission
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-!
# Admission on the reference step

The theorem of `Memo.Admission` on OSLF's reference step relation (`ReferenceStep.Step`).

## Contexts as towers of a unary constructor

A context is a tower of `c` applications of a constructor `ctor`, the hole at the top of the tower
(`tower`); `peel` recovers the hole. The frame takes the language's own step for the term's step, and normal forms
for completed terms (`towerFrame`). **A finite check proves the frame laws** on a finite set of states
(`laws_of_check`). The rules read their inputs and replies by capture (`LinearCongruence.witness_iff`),
every state's successors are listed completely (`enough`), the set is
closed under them, and for every way of reading a state as a tower over a term, the term's steps lift into the
tower and are the tower's only steps.

## A language with a pure and a nondeterministic call

`dblCoin` has `Dbl Z ~> Z`, `Dbl (S x) ~> S (S (Dbl x))`, `S x ~> S y if x ~> y`, and `Coin ~> Z`, `Coin ~> S Z`.
From `Dbl (S Z)` the program reaches `S (S (Dbl Z))`, a call to `Dbl` inside two `S`, then `S (S Z)`; from
`S Coin` it reaches `S Z` and `S (S Z)`. The calls are keyed by the call term, which holds every input the call
reads (`region`), and the region is admitted with each call's answers (`admitted`).

* **Positive (fusion)**: serving a table of whole answer sets changes no observation of any term
  (`served_results_eq`). From `Dbl (S Z)` the served system jumps in one step to `S (S Z)`, which the language
  reaches in two (`dbl_served_one_step`, `dbl_two_steps`): paths differ, observations agree.
* **A single cached answer loses answers**: serving `{Z}` for `Coin` observes only `S Z` from `S Coin`, where the
  language observes `S Z` and `S (S Z)` (`coin_single_answer_loses`).
* **A wrong answer adds an observation**: serving `{S (S Z)}` for `Coin` observes `S (S (S Z))`, which the language
  never reaches (`coin_wrong_answer_adds`). The served system still simulates the table; only the backward
  direction fails.
* **A key without the argument admits no table**: `Dbl (S Z)` and `Dbl Z` share the head `Dbl` and have different
  answers (`head_key_not_keyed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.ReferenceStepAdmission

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Relation

/-! ## Towers of a unary constructor -/

section Towers

variable (ctor : String)

/-- **A tower** of `c` applications of `ctor` over a term. -/
def tower : ℕ → Pattern → Pattern
  | 0, t => t
  | c + 1, t => .apply ctor [tower c t]

/-- The term under `c` applications of `ctor`, if there are that many. -/
def peel : ℕ → Pattern → Option Pattern
  | 0, p => some p
  | c + 1, p => match p with
    | .apply name [u] => if name = ctor then peel c u else none
    | _ => none

theorem peel_tower : ∀ (c : ℕ) (t : Pattern), peel ctor c (tower ctor c t) = some t
  | 0, _ => rfl
  | c + 1, t => by simp [tower, peel, peel_tower c t]

end Towers

variable (relEnv : RelationEnv) (language : LanguageDef.Source) (fuel : ℕ)

/-- The successors the executor lists at a fuel. -/
def targets (p : Pattern) : List Pattern := (stepsAt relEnv language fuel p).map (·.2)

/-- Normal forms of the language. -/
def Normal (p : Pattern) : Prop := ∀ q, ¬ Step relEnv language p q

/-- **The frame of towers**: the term steps by the language's own step; completed terms are normal forms. -/
def towerFrame (ctor : String) : Frame Pattern ℕ Pattern where
  plug := tower ctor
  inner := Step relEnv language
  answer := Normal relEnv language

/-- A finite traversal alone cannot settle questions with a schematic
input. Check that the ordinary table and open reading agree on each
witness before using the traversal's stopping test. -/
def covered (p : Pattern) : Bool :=
  language.rewrites.all ruleAligned && LinearCongruence.checked language && enough relEnv language fuel p

/-- The check at one reading of a state as a tower of height `c`. -/
def checkAt (ctor : String) (p : Pattern) (c : ℕ) : Bool :=
  match peel ctor c p with
  | none => true
  | some t =>
      covered relEnv language fuel t &&
        (targets relEnv language fuel t).all (fun t' => (targets relEnv language fuel p).contains (tower ctor c t')) &&
        ((targets relEnv language fuel t).isEmpty ||
          (targets relEnv language fuel p).all
            (fun s => (targets relEnv language fuel t).any fun t' => s == tower ctor c t'))

/-- **The finite check of the frame laws** on a list of states, reading towers of height below `B`. -/
def checkFrame (ctor : String) (states : List Pattern) (B : ℕ) : Bool :=
  states.all fun p =>
    covered relEnv language fuel p && (targets relEnv language fuel p).all (fun q => states.contains q) &&
      (List.range B).all (checkAt relEnv language fuel ctor p)

theorem step_iff_targets {p q : Pattern} (checked : covered relEnv language fuel p = true) :
    Step relEnv language p q ↔ q ∈ targets relEnv language fuel p := by
  obtain ⟨classOk,done⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨profile,linear⟩ := Bool.and_eq_true_iff.mp classOk
  have same : Fixed.Step relEnv language p q ↔ Step relEnv language p q :=
    exists_congr fun _ =>
      LinearCongruence.witness_iff relEnv (List.all_eq_true.mp profile) linear
  exact same.symm.trans (step_iff_mem_of_enough done)

theorem normal_iff {p : Pattern} (checked : covered relEnv language fuel p = true) :
    Normal relEnv language p ↔ targets relEnv language fuel p = [] := by
  constructor
  · intro normal
    cases h : targets relEnv language fuel p with
    | nil => rfl
    | cons q _ => exact absurd ((step_iff_targets relEnv language fuel checked).mpr (by simp [h])) (normal q)
  · intro empty q stepped
    have := (step_iff_targets relEnv language fuel checked).mp stepped
    simp [empty] at this

/-- **The finite check proves the frame laws.** -/
theorem laws_of_check (ctor : String) (states : List Pattern) (B : ℕ)
    (bound : ∀ p ∈ states, ∀ k, peel ctor (k + B) p = none)
    (check : checkFrame relEnv language fuel ctor states B = true) :
    (towerFrame relEnv language ctor).Laws (Step relEnv language) (Normal relEnv language) (· ∈ states) := by
  simp only [checkFrame, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range] at check
  have reading : ∀ c t, tower ctor c t ∈ states →
      covered relEnv language fuel (tower ctor c t) = true ∧ covered relEnv language fuel t = true ∧
        (∀ t' ∈ targets relEnv language fuel t, tower ctor c t' ∈ targets relEnv language fuel (tower ctor c t)) ∧
        (targets relEnv language fuel t ≠ [] → ∀ s ∈ targets relEnv language fuel (tower ctor c t),
          ∃ t' ∈ targets relEnv language fuel t, s = tower ctor c t') := by
    intro c t inside
    obtain ⟨⟨enoughP, -⟩, atAll⟩ := check _ inside
    have small : c < B := by
      by_contra large
      obtain ⟨k, rfl⟩ : ∃ k, c = k + B := ⟨c - B, by omega⟩
      have := bound _ inside k
      rw [peel_tower] at this
      cases this
    have at' := atAll c small
    simp only [checkAt, peel_tower, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem,
      List.isEmpty_iff, List.any_eq_true, beq_iff_eq] at at'
    obtain ⟨⟨enoughT, lifts⟩, splits⟩ := at'
    refine ⟨enoughP, enoughT, lifts, fun nonempty s member => ?_⟩
    rcases splits with empty | all
    · exact absurd empty nonempty
    · exact all s member
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q inside stepped
    obtain ⟨⟨enoughP, closed⟩, -⟩ := check p inside
    exact closed q ((step_iff_targets relEnv language fuel enoughP).mp stepped)
  · intro c t t' inside stepped
    obtain ⟨enoughP, enoughT, lifts, -⟩ := reading c t inside
    exact (step_iff_targets relEnv language fuel enoughP).mpr
      (lifts t' ((step_iff_targets relEnv language fuel enoughT).mp stepped))
  · intro c t s inside unfinished stepped
    obtain ⟨enoughP, enoughT, -, splits⟩ := reading c t inside
    have nonempty : targets relEnv language fuel t ≠ [] := fun empty =>
      unfinished ((normal_iff relEnv language fuel enoughT).mpr empty)
    obtain ⟨t', member, rfl⟩ := splits nonempty s ((step_iff_targets relEnv language fuel enoughP).mp stepped)
    exact Or.inl ⟨t', (step_iff_targets relEnv language fuel enoughT).mpr member, rfl⟩
  · intro c t inside unfinished done
    obtain ⟨enoughP, enoughT, lifts, -⟩ := reading c t inside
    have nonempty : targets relEnv language fuel t ≠ [] := fun empty =>
      unfinished ((normal_iff relEnv language fuel enoughT).mpr empty)
    obtain ⟨t', member⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact done _ ((step_iff_targets relEnv language fuel enoughP).mpr (lifts t' member))

/-- Within a list closed under the listed successors, every reachable state stays in the list. -/
theorem reach_mem (R : List Pattern)
    (closed : ∀ q ∈ R, covered relEnv language fuel q = true ∧ ∀ r ∈ targets relEnv language fuel q, r ∈ R)
    {p q : Pattern} (inside : p ∈ R) (path : ReflTransGen (Step relEnv language) p q) : q ∈ R := by
  induction path with
  | refl => exact inside
  | tail _ last ih =>
      obtain ⟨enoughQ, succs⟩ := closed _ ih
      exact succs _ ((step_iff_targets relEnv language fuel enoughQ).mp last)

/-! ## The language -/

/-- `Z`. -/
def zero : Pattern := .apply "Z" []
/-- `S p`. -/
def succ (p : Pattern) : Pattern := .apply "S" [p]
/-- `Dbl p`. -/
def dbl (p : Pattern) : Pattern := .apply "Dbl" [p]
/-- `Coin`. -/
def coin : Pattern := .apply "Coin" []

/-- `Dbl Z ~> Z`. -/
def dblZero : RewriteRule :=
  { name := "DblZero", typeContext := [], premises := [], left := dbl zero, right := zero }

/-- `Dbl (S x) ~> S (S (Dbl x))`. -/
def dblSucc : RewriteRule :=
  { name := "DblSucc", typeContext := [], premises := [], left := dbl (succ (.fvar "x")),
    right := succ (succ (dbl (.fvar "x"))) }

/-- `S x ~> S y if x ~> y`. -/
def succCong : RewriteRule :=
  { name := "SuccCong", typeContext := [], premises := [.congruence (.fvar "x") (.fvar "y")],
    left := succ (.fvar "x"), right := succ (.fvar "y") }

/-- `Coin ~> Z`. -/
def coinZero : RewriteRule :=
  { name := "CoinZero", typeContext := [], premises := [], left := coin, right := zero }

/-- `Coin ~> S Z`. -/
def coinOne : RewriteRule :=
  { name := "CoinOne", typeContext := [], premises := [], left := coin, right := succ zero }

/-- **The language**: doubling, the congruence of `S`, and a coin. -/
def dblCoin : LanguageDef.Source :=
  { name := "DblCoin", types := ["Nat"], terms := [], equations := [],
    rewrites := [dblZero, dblSucc, succCong, coinZero, coinOne] }

/-- The step of the language. -/
abbrev step : Pattern → Pattern → Prop := Step RelationEnv.empty dblCoin

/-- The listed successors at fuel four. -/
abbrev succs : Pattern → List Pattern := targets RelationEnv.empty dblCoin 4

/-- **The states of both programs**, closed under the step. -/
def states : List Pattern :=
  [dbl (succ zero), succ (succ (dbl zero)), succ (succ zero), succ coin, succ zero]

theorem states_bound : ∀ p ∈ states, ∀ k, peel "S" (k + 3) p = none := by
  intro p member k
  simp only [states, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem states_check : checkFrame RelationEnv.empty dblCoin 4 "S" states 3 = true := by decide +kernel

/-- **The frame laws hold on the two programs.** -/
theorem laws : (towerFrame RelationEnv.empty dblCoin "S").Laws step (Normal RelationEnv.empty dblCoin) (· ∈ states) :=
  laws_of_check RelationEnv.empty dblCoin 4 "S" states 3 states_bound states_check

/-! ## The region of calls -/

/-- The calls: `Dbl (S Z)`, `Dbl Z` inside two `S`, and `Coin` inside one. -/
def calls : List Pattern := [dbl (succ zero), succ (succ (dbl zero)), succ coin]

/-- The height of the tower above a call. -/
def ctx (p : Pattern) : ℕ := if p = succ (succ (dbl zero)) then 2 else if p = succ coin then 1 else 0

/-- The call term. -/
def term (p : Pattern) : Pattern := ((peel "S" (ctx p) p).getD p)

/-- **The region of calls, keyed by the call term**: the term holds every input the call reads. -/
def region : Region Pattern Pattern Pattern :=
  (towerFrame RelationEnv.empty dblCoin "S").region (· ∈ calls) ctx term id

theorem decomposes : ∀ p, p ∈ calls → p ∈ states ∧ tower "S" (ctx p) (term p) = p ∧
    ¬ Normal RelationEnv.empty dblCoin (term p) := by
  intro p member
  have enough : ∀ p ∈ calls, covered RelationEnv.empty dblCoin 4 (term p) = true := by decide +kernel
  have stepping : ∀ p ∈ calls, succs (term p) ≠ [] := by decide +kernel
  have shape : ∀ p ∈ calls, p ∈ states ∧ tower "S" (ctx p) (term p) = p := by decide +kernel
  exact ⟨(shape p member).1, (shape p member).2,
    fun normal => stepping p member ((normal_iff RelationEnv.empty dblCoin 4 (enough p member)).mp normal)⟩

/-- **The region is admitted** with each call's answers. -/
theorem admitted : region.Admitted step (Normal RelationEnv.empty dblCoin) id
    (towerFrame RelationEnv.empty dblCoin "S").answers :=
  Frame.admitted id laws (· ∈ calls) ctx term id _ decomposes fun _ _ => rfl

/-- **Serving a sound table over the region changes no observation of any term.** -/
theorem served_results_eq {memo : Pattern → Option (Set Pattern)}
    (sound : Region.SoundTable memo (towerFrame RelationEnv.empty dblCoin "S").answers) (p : Pattern) :
    results (region.served step memo) (Normal RelationEnv.empty dblCoin) id p =
      results step (Normal RelationEnv.empty dblCoin) id p :=
  region.served_results_eq step _ id admitted sound p

/-! ## Answers, computed -/

theorem enough_of_mem {p : Pattern} (inside : p ∈ states ∨ p ∈ [zero, dbl zero, coin, succ (dbl zero)]) :
    covered RelationEnv.empty dblCoin 4 p = true := by
  have all : ∀ p ∈ states ++ [zero, dbl zero, coin, succ (dbl zero)],
      covered RelationEnv.empty dblCoin 4 p = true := by decide +kernel
  exact all p (List.mem_append.mpr inside)

/-- The answers of a term, from a closed list of the states it reaches. -/
theorem answers_eq (t : Pattern) (R : List Pattern) (start : t ∈ R)
    (closed : ∀ q ∈ R, covered RelationEnv.empty dblCoin 4 q = true ∧ ∀ r ∈ succs q, r ∈ R)
    (reached : ∀ a ∈ R, succs a = [] → ReflTransGen step t a) :
    (towerFrame RelationEnv.empty dblCoin "S").answers t = {a | a ∈ R ∧ succs a = []} := by
  ext a
  constructor
  · rintro ⟨path, normal⟩
    have inside := reach_mem RelationEnv.empty dblCoin 4 R closed start path
    exact ⟨inside, (normal_iff RelationEnv.empty dblCoin 4 (closed a inside).1).mp normal⟩
  · rintro ⟨inside, empty⟩
    exact ⟨reached a inside empty, (normal_iff RelationEnv.empty dblCoin 4 (closed a inside).1).mpr empty⟩

/-- A listed successor is a step. -/
theorem step_of_succs {p q : Pattern} (checked : covered RelationEnv.empty dblCoin 4 p = true) (listed : q ∈ succs p) :
    step p q :=
  (step_iff_targets RelationEnv.empty dblCoin 4 checked).mpr listed

/-- The answers of `Dbl Z`: `Z`. -/
theorem answers_dbl_zero : (towerFrame RelationEnv.empty dblCoin "S").answers (dbl zero) = {zero} := by
  rw [answers_eq (dbl zero) [dbl zero, zero] (by simp) (by decide +kernel) ?_]
  · ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl, empty⟩
      · exact absurd empty (by decide +kernel)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by decide +kernel⟩
  · intro a member empty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact absurd empty (by decide +kernel)
    · exact .single (step_of_succs (by decide +kernel) (by decide +kernel))

/-- The answers of `Dbl (S Z)`: `S (S Z)`. -/
theorem answers_dbl_one :
    (towerFrame RelationEnv.empty dblCoin "S").answers (dbl (succ zero)) = {succ (succ zero)} := by
  rw [answers_eq (dbl (succ zero)) [dbl (succ zero), succ (succ (dbl zero)), succ (succ zero)] (by simp)
    (by decide +kernel) ?_]
  · ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl | rfl, empty⟩
      · exact absurd empty (by decide +kernel)
      · exact absurd empty (by decide +kernel)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), by decide +kernel⟩
  · intro a member empty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact absurd empty (by decide +kernel)
    · exact absurd empty (by decide +kernel)
    · exact .head (step_of_succs (q := succ (succ (dbl zero))) (by decide +kernel) (by decide +kernel))
        (.single (step_of_succs (by decide +kernel) (by decide +kernel)))

/-- The answers of `Coin`: `Z` and `S Z`. -/
theorem answers_coin : (towerFrame RelationEnv.empty dblCoin "S").answers coin = {zero, succ zero} := by
  rw [answers_eq coin [coin, zero, succ zero] (by simp) (by decide +kernel) ?_]
  · ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨rfl | rfl | rfl, empty⟩
      · exact absurd empty (by decide +kernel)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by decide +kernel⟩
      · exact ⟨Or.inr (Or.inr rfl), by decide +kernel⟩
  · intro a member empty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact absurd empty (by decide +kernel)
    · exact .single (step_of_succs (by decide +kernel) (by decide +kernel))
    · exact .single (step_of_succs (by decide +kernel) (by decide +kernel))

/-! ## Positive: a table of whole answer sets -/

/-- The table a run of `Dbl (S Z)` fills: both of its calls, with their whole answer sets. -/
def dblTable (k : Pattern) : Option (Set Pattern) :=
  if k = dbl (succ zero) then some {succ (succ zero)} else if k = dbl zero then some {zero} else none

theorem dblTable_sound : Region.SoundTable dblTable (towerFrame RelationEnv.empty dblCoin "S").answers := by
  intro k v found
  unfold dblTable at found
  by_cases one : k = dbl (succ zero)
  · subst one
    simp only [↓reduceIte, Option.some.injEq] at found
    subst found
    exact answers_dbl_one.symm
  · by_cases zero' : k = dbl zero
    · subst zero'
      have ne : (dbl zero = dbl (succ zero)) = False := eq_false (by decide)
      simp only [ne, ↓reduceIte, Option.some.injEq] at found
      subst found
      exact answers_dbl_zero.symm
    · simp [one, zero'] at found

/-- **Serving the table changes no observation** of any term. -/
theorem dbl_served_results (p : Pattern) :
    results (region.served step dblTable) (Normal RelationEnv.empty dblCoin) id p =
      results step (Normal RelationEnv.empty dblCoin) id p :=
  served_results_eq dblTable_sound p

/-- The language takes two steps from `Dbl (S Z)` to `S (S Z)`: the rule, then the call to `Dbl Z` under two `S`. -/
theorem dbl_two_steps : StepsIn step 2 (dbl (succ zero)) (succ (succ zero)) :=
  .head (step_of_succs (q := succ (succ (dbl zero))) (by decide +kernel) (by decide +kernel))
    (.head (step_of_succs (by decide +kernel) (by decide +kernel)) (.refl _))

/-- **The served system takes one**: paths differ, observations agree. -/
theorem dbl_served_one_step : region.served step dblTable (dbl (succ zero)) (succ (succ zero)) := by
  have key : region.key (dbl (succ zero)) = dbl (succ zero) := by decide +kernel
  refine Or.inl ⟨show dbl (succ zero) ∈ calls by decide, {succ (succ zero)}, ?_, succ (succ zero), rfl,
    by decide +kernel⟩
  rw [key]
  simp [dblTable]

/-! ## Controls -/

/-- The table of the coin's first answer only. -/
def firstAnswerTable (k : Pattern) : Option (Set Pattern) := if k = coin then some {zero} else none

/-- **A single cached answer loses answers**: the language observes `S (S Z)` from `S Coin`; served the first
answer only, no completed run observes it. -/
theorem coin_single_answer_loses :
    succ (succ zero) ∈ results step (Normal RelationEnv.empty dblCoin) id (succ coin) ∧
      succ (succ zero) ∉ results (region.served step firstAnswerTable) (Normal RelationEnv.empty dblCoin) id
        (succ coin) := by
  constructor
  · exact ⟨_, .single (step_of_succs (by decide +kernel) (by decide +kernel)),
      (normal_iff RelationEnv.empty dblCoin 4 (by decide +kernel)).mpr (by decide +kernel), rfl⟩
  · rintro ⟨r, path, -, same⟩
    simp only [id] at same
    subst same
    have first : ∀ q, region.served step firstAnswerTable (succ coin) q → q = succ zero := by
      intro q h
      rcases h with ⟨-, v, found, a, member, rfl⟩ | ⟨miss, -⟩
      · have key : region.key (succ coin) = coin := by decide +kernel
        rw [key] at found
        simp only [firstAnswerTable, ↓reduceIte, Option.some.injEq] at found
        subst found
        rw [Set.mem_singleton_iff] at member
        subst member
        decide +kernel
      · have key : region.key (succ coin) = coin := by decide +kernel
        rcases miss with notCall | none
        · exact absurd (show succ coin ∈ calls by decide) notCall
        · rw [key] at none; simp [firstAnswerTable] at none
    have stuck : ∀ q, ¬ region.served step firstAnswerTable (succ zero) q := by
      intro q h
      rcases h with ⟨call, -⟩ | ⟨-, stepped⟩
      · exact absurd (show succ zero ∈ calls from call) (by decide)
      · have := (step_iff_targets RelationEnv.empty dblCoin 4 (by decide +kernel)).mp stepped
        have empty : targets RelationEnv.empty dblCoin 4 (succ zero) = [] := by decide +kernel
        rw [empty] at this
        exact absurd this List.not_mem_nil
    rcases path.cases_head with same | ⟨q, h, path⟩
    · exact absurd same (by decide)
    rw [first q h] at path
    rcases path.cases_head with same | ⟨q', h', -⟩
    · exact absurd same (by decide)
    · exact stuck q' h'

/-- A table holding an answer the coin does not give. -/
def wrongAnswerTable (k : Pattern) : Option (Set Pattern) := if k = coin then some {succ (succ zero)} else none

/-- **A wrong answer adds an observation**: served `{S (S Z)}` for `Coin`, the run from `S Coin` completes with
`S (S (S Z))`, which the language never reaches. -/
theorem coin_wrong_answer_adds :
    succ (succ (succ zero)) ∈ results (region.served step wrongAnswerTable) (Normal RelationEnv.empty dblCoin) id
        (succ coin) ∧
      succ (succ (succ zero)) ∉ results step (Normal RelationEnv.empty dblCoin) id (succ coin) := by
  constructor
  · have key : region.key (succ coin) = coin := by decide +kernel
    have found : wrongAnswerTable (region.key (succ coin)) = some {succ (succ zero)} := by
      rw [key]; simp [wrongAnswerTable]
    refine ⟨_, .single (Or.inl ⟨show succ coin ∈ calls by decide, {succ (succ zero)}, found, succ (succ zero), rfl,
      rfl⟩), ?_, rfl⟩
    show Normal RelationEnv.empty dblCoin (tower "S" (ctx (succ coin)) (succ (succ zero)))
    rw [show tower "S" (ctx (succ coin)) (succ (succ zero)) = succ (succ (succ zero)) by decide +kernel]
    exact (normal_iff RelationEnv.empty dblCoin 4 (by decide +kernel)).mpr (by decide +kernel)
  · rintro ⟨r, path, -, same⟩
    simp only [id] at same
    subst same
    have closedReach : ∀ q, ReflTransGen step (succ coin) q → q ∈ states := by
      intro q h
      induction h with
      | refl => decide
      | tail _ last ih => exact laws.closed _ _ ih last
    exact absurd (closedReach _ path) (by decide)

/-- The head symbol of a term: a key that forgets the arguments. -/
def headKey : Pattern → String
  | .apply head _ => head
  | _ => ""

/-- **A key without the argument admits no table**: `Dbl (S Z)` and `Dbl Z`, both calls, share the head `Dbl` and
have different answers. -/
theorem head_key_not_keyed :
    ¬ ∃ F : String → Set Pattern, ∀ p, p ∈ calls →
      F (headKey (term p)) = (towerFrame RelationEnv.empty dblCoin "S").answers (term p) := by
  refine Frame.not_keyed_of_forgetful _ (· ∈ calls) term headKey (p := dbl (succ zero))
    (q := succ (succ (dbl zero))) (by decide) (by decide) (by decide +kernel) ?_
  have termP : term (dbl (succ zero)) = dbl (succ zero) := by decide +kernel
  have termQ : term (succ (succ (dbl zero))) = dbl zero := by decide +kernel
  rw [termP, termQ, answers_dbl_one, answers_dbl_zero]
  intro same
  have : succ (succ zero) ∈ ({zero} : Set Pattern) := same ▸ rfl
  exact absurd this (by decide)

#print axioms laws_of_check
#print axioms laws
#print axioms admitted
#print axioms served_results_eq
#print axioms answers_dbl_zero
#print axioms answers_dbl_one
#print axioms answers_coin
#print axioms dbl_served_results
#print axioms dbl_two_steps
#print axioms dbl_served_one_step
#print axioms coin_single_answer_loses
#print axioms coin_wrong_answer_adds
#print axioms head_key_not_keyed

end Mettapedia.GSLT.Memo.ReferenceStepAdmission
