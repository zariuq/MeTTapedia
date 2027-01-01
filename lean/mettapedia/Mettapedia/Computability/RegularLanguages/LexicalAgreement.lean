module

public import Mettapedia.Computability.RegularLanguages.LexicalCompiler
public import Mettapedia.Computability.RegularLanguages.LexicalMorphism
public import Mathlib.Data.Fintype.BigOperators
public import Mettapedia.Computability.RegularLanguages.LexicalStream
public import Mathlib.Data.List.Sort

/-!
# Finite alphabets and representation independence

A letter is observed only through the finitely many tests in the
expressions. One representative per realized bit vector suffices for
all transitions, hence for live-state computation. Even an incomplete
sample can still be used for scanning by classifying unsampled letters
as themselves. Absence of an extension needs a covering sample.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Profiles

universe u v
variable {α : Type u} {κ : Type v}

namespace Alphabet

def tests : GeneralizedRegex α → List (α → Bool)
  | .zero | .epsilon => []
  | .letters p => [p]
  | .plus x y | .comp x y | .minus x y => tests x ++ tests y
  | .star x => tests x

theorem tests_iff (x : GeneralizedRegex α) (a b : α) :
    x.Alike a b ↔ ∀ p ∈ tests x, p a = p b := by
  induction x <;> simp_all [GeneralizedRegex.Alike,tests,-List.mem_append,List.forall_mem_append]

variable (xs : List (GeneralizedRegex α))

def signature (a : α) (i : Fin (xs.flatMap tests).length) :=
  ((xs.flatMap tests).get i) a

theorem signature_iff (a b : α) :
    signature xs a = signature xs b ↔ ∀ x ∈ xs, x.Alike a b := by
  constructor
  · intro eq x inside
    apply (tests_iff _ _ _).mpr
    intro p mem
    obtain ⟨i,atIndex⟩ := List.mem_iff_get.mp
      (List.mem_flatMap.mpr ⟨x,inside,mem⟩ : p ∈ xs.flatMap tests)
    subst p
    exact congrFun eq i
  · intro h
    funext i
    obtain ⟨x,inside,mem⟩ := List.mem_flatMap.mp (List.get_mem (xs.flatMap tests) i)
    exact (tests_iff x a b).mp (h x inside) _ mem

def Covers (letters : List α) := ∀ a, ∃ d ∈ letters, signature xs d = signature xs a

def compress (letters : List α) := select (signature xs) letters

theorem compress_iff (letters : List α) : Covers xs (compress xs letters) ↔ Covers xs letters := by
  unfold Covers compress
  simp only [← List.mem_map,keys]

theorem bound (letters : List α) :
    (compress xs letters).length ≤ 2 ^ (xs.flatMap tests).length := by
  simpa [compress,Fintype.card_fun] using
    (distinct (signature xs) letters).length_le_card

/-- This existence proof uses a choice of one letter for each realized
profile. The compression of a supplied covering list is constructive. -/
theorem representatives :
    ∃ letters, Covers xs letters ∧ letters.length ≤ 2 ^ (xs.flatMap tests).length := by
  classical
  let pick : Set.range (signature xs) → α := fun bit => Classical.choose bit.property
  let all := (Finset.univ : Finset (Set.range (signature xs))).toList.map pick
  refine ⟨compress xs all,(compress_iff xs all).mpr ?_,bound xs all⟩
  intro a
  let v : Set.range (signature xs) := ⟨signature xs a,a,rfl⟩
  exact ⟨pick v,List.mem_map.mpr ⟨v,by simp,rfl⟩,Classical.choose_spec v.property⟩

variable (letters : List α)

def representative (a : α) :=
  (letters.find? (fun d => decide (signature xs d = signature xs a))).getD a

theorem same (a : α) :
    signature xs (representative xs letters a) = signature xs a := by
  unfold representative
  cases h : letters.find? _ with
  | none => rfl
  | some d => exact of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

theorem complete (enough : Covers xs letters) :
    ∀ a, ∃ d ∈ letters, representative xs letters d = representative xs letters a := by
  intro a
  obtain ⟨d,mem,e⟩ := enough a
  refine ⟨d,mem,?_⟩
  unfold representative
  simp only [e]
  cases h : letters.find? (fun c => decide (signature xs c = signature xs a)) with
  | some => rfl
  | none => exact ((List.find?_eq_none.mp h d mem) (decide_eq_true e)).elim

def machine := Family.recognize xs (representative xs letters) id

def quotient : Recognizer.Morphism (Family.letters xs) (machine xs letters) where
  state := fun s => s
  start := rfl
  step q a := by
    have alike := (signature_iff xs _ _).mp (same xs letters a)
    exact congrArg (fun t => some (ULift.up t))
      (Family.compile_alike xs alike q.down).symm
  output _ := rfl

theorem correct :
    (machine xs letters).Recognizes (xs.map GeneralizedRegex.rule) :=
  ((quotient xs letters).correct _).mpr (Family.letters_correct xs)

def live (enough : Covers xs letters) : (machine xs letters).Liveness :=
  @Recognizer.tabulated α (machine xs letters)
    (inferInstanceAs (Fintype (Option (ULift.{u} (Family.compile xs).State))))
    (inferInstanceAs (DecidableEq (Option (ULift.{u} (Family.compile xs).State))))
    letters (complete xs letters enough)

end Alphabet

end Profiles

/-!
## Representation independence of lexical observations

No state morphism is needed to compare two recognizers of the same
ordered rule languages. Sortedness recovers the *ordered* acceptance
list from its membership law. Consequently a derivative presentation
and a finite one agree on uncensored histories, exact decoded reports,
tokenization paths, tentative answers and committed prefixes.
-/

section Agreement

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

universe w
variable {β : Type w} {R S : Recognizer α} {rules : List (LexerRule α)}
    (left : R.Recognizes rules) (right : S.Recognizes rules)

include left right

theorem same_indices (word : List α) :
    R.indices (R.run R.initial word) = S.indices (S.run S.initial word) :=
  List.Pairwise.eq_of_mem_iff (R.sorted _) (S.sorted _)
    (fun i => (left word i).trans (right word i).symm)

theorem same_history (before : List α) (n : ℕ) (xs : List α) :
    R.history (R.run R.initial before) n xs =
      S.history (S.run S.initial before) n xs := by
  induction xs generalizing before n with
  | nil => rfl
  | cons a xs ih =>
    rw [history,history,← run_snoc,← run_snoc,ih]
    simp only [batch,same_indices left right]

theorem same_report [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β) (xs : List α) :
    R.report key decode xs = S.report key decode xs := by
  rw [report_eq,report_eq]
  exact congrArg (Report.ranked key decode) (same_history left right [] 0 xs)

theorem same_paths [DecidableEq κ] (kind : ℕ → κ) (fuel p : ℕ) (xs : List α) :
    R.paths kind fuel p xs = S.paths kind fuel p xs := by
  induction fuel generalizing p xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [paths,paths]
      simp only [choices,same_report left right,ih]
      rfl

theorem same_status (A : R.Liveness) (B : S.Liveness) (final : Bool) (xs : List α) :
    R.scanStatus A final xs = S.scanStatus B final xs := by
  by_cases ne : xs = []
  · subst xs
    rw [empty_status,empty_status]
  have same := (test_grows left A xs).trans (test_grows right B xs).symm
  rw [status_of_nonempty left A ne,status_of_nonempty right B ne]
  cases h : A.test (R.run R.initial xs) <;>
    cases k : B.test (S.run S.initial xs) <;> simp_all only [Bool.false_eq_true,iff_false,
      iff_true,not_true_eq_false]

theorem same_stream (A : R.Liveness) (B : S.Liveness) (p : ℕ) (xs : List α) :
    R.drain left A p xs = S.drain right B p xs := by
  have one := (longest left A p xs _).mpr
    ((longest right B p xs _).mp List.prefix_rfl)
  have two := (longest right B p xs _).mpr
    ((longest left A p xs _).mp List.prefix_rfl)
  have eq := two.eq_of_length (Nat.le_antisymm two.length_le one.length_le)
  obtain ⟨len,source⟩ := drain_offset left A p xs
  obtain ⟨len',source'⟩ := drain_offset right B p xs
  rw [eq] at len source
  have offset := len.trans len'.symm
  have pending := List.append_cancel_left (source.trans source'.symm)
  generalize R.drain left A p xs = r at eq offset pending ⊢
  generalize S.drain right B p xs = t at eq offset pending ⊢
  cases r; cases t
  cases eq; cases offset; cases pending; rfl

omit left right

/-- Totalization explicitly represents the dead residual by a sink.
The extra state is unobservable by the full language recognition
contract but observable by an adjacency test on the transition graph. -/
def total (R : Recognizer α) : Recognizer α where
  machine := {
    State := R.State
    Class := R.machine.Class
    classOf := R.machine.classOf
    start := R.initial
    step s c := some (s.bind fun q => R.machine.step q c)
    first s := s.bind R.machine.first }
  count := R.count
  marked s i := s.any fun q => R.marked q i

theorem total_run (R : Recognizer α) (s : R.State) (xs : List α) :
    R.total.run (some s) xs = some (R.run s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih _

theorem total_iff (R : Recognizer α) (rules : List (LexerRule α)) :
    R.total.Recognizes rules ↔ R.Recognizes rules := by
  have eq (xs : List α) :
      R.total.indices (R.total.run R.total.initial xs) = R.indices (R.run R.initial xs) := by
    change R.total.indices (R.total.run (some R.initial) xs) = _
    rw [total_run]
    rfl
  simp only [Recognizes,eq]

theorem total_pair (R : Recognizer α) (a b : α) : ¬ R.total.Forbids a b := by
  intro blocked
  have impossible : R.total.run (some R.initial) [a,b] = none := blocked R.total.initial
  rw [total_run] at impossible
  contradiction

theorem no_total_morphism {a b : α} (blocked : R.Forbids a b) :
    ¬ Nonempty (Morphism R R.total) := by
  rintro ⟨f⟩
  have absent := (f.absent R.initial [a,b]).mpr (blocked _)
  rw [f.initial] at absent
  change R.total.run (some R.initial) [a,b] = none at absent
  rw [total_run] at absent
  contradiction

/-- Equality of every token path cannot recover the missing-edge test. -/
theorem total_counterexample [DecidableEq κ] (ok : R.Recognizes rules) {a b : α}
    (blocked : R.Forbids a b) (kind : ℕ → κ) :
    (∀ fuel p xs, R.total.paths kind fuel p xs = R.paths kind fuel p xs) ∧
      ¬ R.total.Forbids a b ∧ ¬ Nonempty (Morphism R R.total) :=
  ⟨same_paths ((R.total_iff rules).mpr ok) ok kind,R.total_pair a b,no_total_morphism blocked⟩

end Recognizer

end Agreement

end Mettapedia.Computability.RegularLanguages.Lexical
