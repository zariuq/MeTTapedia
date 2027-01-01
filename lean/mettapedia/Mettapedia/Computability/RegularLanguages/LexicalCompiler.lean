module

public import Mettapedia.Computability.RegularLanguages.LexicalBoundary
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Basic
public import Mettapedia.Computability.RegularLanguages.LexicalLattice

/-!
# Compiling generalized expressions to a finite lexical automaton

An expression may have infinitely many syntactically distinct derivatives.
This construction keeps explicit finite state spaces, without needing
equality of languages. A frontier contains the residual states reached
from **every** viable cut in the input. It will be used both for
concatenation and for iteration, including nullable operands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Frontiers

universe u v
variable {α : Type u} {κ : Type v}

structure FiniteScan (α : Type u) where
  State : Type
  [dec : DecidableEq State]
  [states : Fintype State]
  start : State
  step : State → α → State
  accepts : State → Bool

attribute [instance] FiniteScan.dec FiniteScan.states

namespace FiniteScan
variable (M N : FiniteScan α)

def read (xs : List α) := xs.foldl M.step M.start

@[simp] theorem read_nil : M.read [] = M.start := rfl

theorem read_next (xs : List α) (a : α) : M.read (xs ++ [a]) = M.step (M.read xs) a := by
  simp [read]

def Correct (L : Language α) := ∀ xs, M.accepts (M.read xs) = true ↔ xs ∈ L

def atStart (accept : Bool) : FiniteScan α where
  State := Bool
  start := true
  step _ _ := false
  accepts q := q && accept

theorem atStart_iff (b : Bool) (xs : List α) :
    (atStart b).accepts ((atStart b).read xs) = true ↔ xs = [] ∧ b = true := by
  induction xs using List.reverseRecOn with
  | nil => simp [atStart]
  | append_singleton xs a _ => simp [read_next,atStart]

def letter (p : α → Bool) : FiniteScan α where
  State := Option Bool
  start := none
  step q a := some (q.isNone && p a)
  accepts q := q.getD false

theorem letter_correct (p : α → Bool) : (letter p).Correct (.letters p : GeneralizedRegex α).language := by
  intro xs
  change _ ↔ ∃ a, p a = true ∧ xs = [a]
  induction xs using List.reverseRecOn with
  | nil => simp [letter]
  | append_singleton xs a _ =>
    induction xs using List.reverseRecOn with
    | nil => simp [read,letter]
    | append_singleton ys b _ =>
      rw [read_next,read_next]
      simp [letter,List.append_eq_singleton_iff]

def pair (combine : Bool → Bool → Bool) : FiniteScan α where
  State := M.State × N.State
  start := (M.start,N.start)
  step q a := (M.step q.1 a,N.step q.2 a)
  accepts q := combine (M.accepts q.1) (N.accepts q.2)

theorem read_pair (combine : Bool → Bool → Bool) (xs : List α) :
    (M.pair N combine).read xs = (M.read xs,N.read xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih => rw [read_next,ih,read_next,read_next]; rfl

def move (qs : Finset M.State) (a : α) := qs.image (fun q => M.step q a)

def restart (qs : Finset M.State) (b : Bool) :=
  if b then insert M.start qs else qs

theorem mem_restart (qs : Finset M.State) (b : Bool) (q : M.State) :
    q ∈ M.restart qs b ↔ (b = true ∧ q = M.start) ∨ q ∈ qs := by
  cases b <;> simp [restart]

def hit (qs : Finset M.State) := decide (∃ q ∈ qs, M.accepts q = true)

theorem hit_iff (qs : Finset M.State) : M.hit qs = true ↔ ∃ q ∈ qs, M.accepts q = true := by
  simp [hit]

def Frontier (L : Language α) (xs : List α) (qs : Finset M.State) :=
  ∀ q, q ∈ qs ↔ ∃ left right, xs = left ++ right ∧ left ∈ L ∧ M.read right = q

theorem frontier_start {L : Language α} {b : Bool} (accept : b = true ↔ [] ∈ L) :
    M.Frontier L [] (M.restart ∅ b) := by
  intro q
  simp [mem_restart,accept,eq_comm (a := q)]

section
variable {M} {xs : List α} {qs : Finset M.State} {L K : Language α}

theorem Frontier.next (h : M.Frontier L xs qs) {a : α} {b : Bool}
    (accept : b = true ↔ xs ++ [a] ∈ L) :
    M.Frontier L (xs ++ [a]) (M.restart (M.move qs a) b) := by
  intro q
  rw [mem_restart,accept,move,Finset.mem_image]
  constructor
  · rintro (⟨yes,rfl⟩|⟨r,inSet,rfl⟩)
    · exact ⟨_,[],(List.append_nil _).symm,yes,rfl⟩
    obtain ⟨ys,zs,rfl,good,rfl⟩ := (h r).mp inSet
    exact ⟨ys,zs ++ [a],List.append_assoc _ _ _,good,read_next _ _ _⟩
  · rintro ⟨ys,zs,split,good,rfl⟩
    rcases zs.eq_nil_or_concat with rfl | ⟨rest,c,rfl⟩
    · rw [List.append_nil] at split
      exact .inl ⟨split.symm ▸ good,rfl⟩
    rw [List.concat_eq_append,← List.append_assoc] at split
    obtain ⟨input,rfl⟩ := List.append_singleton_inj.mp split
    exact .inr ⟨M.read rest,(h _).mpr ⟨_,_,input,good,rfl⟩,
      by rw [List.concat_eq_append,read_next]⟩

theorem Frontier.accept (h : M.Frontier L xs qs) (correct : M.Correct K) :
    M.hit qs = true ↔ xs ∈ L * K := by
  rw [hit_iff,Language.mem_mul]
  constructor
  · rintro ⟨q,mem,yes⟩
    obtain ⟨ys,zs,rfl,good,rfl⟩ := (h q).mp mem
    exact ⟨ys,good,zs,(correct _).mp yes,rfl⟩
  · rintro ⟨ys,good,zs,yes,rfl⟩
    exact ⟨_,(h _).mpr ⟨ys,zs,rfl,good,rfl⟩,(correct _).mpr yes⟩

theorem Frontier.moved (h : M.Frontier L xs qs) (correct : M.Correct K) (a : α) :
    M.hit (M.move qs a) = true ↔
      ∃ ys zs, xs = ys ++ zs ∧ ys ∈ L ∧ zs ++ [a] ∈ K := by
  rw [hit_iff]
  constructor
  · rintro ⟨q,mem,yes⟩
    obtain ⟨r,old,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨ys,zs,rfl,good,rfl⟩ := (h r).mp old
    exact ⟨_,_,rfl,good,(correct _).mp (by rwa [read_next])⟩
  · rintro ⟨ys,zs,rfl,good,yes⟩
    exact ⟨_, Finset.mem_image.mpr ⟨_,(h _).mpr ⟨ys,zs,rfl,good,rfl⟩,rfl⟩,
      by rw [← read_next]; exact (correct _).mpr yes⟩

end
end FiniteScan

end Frontiers

/-!
## Compiling generalized expressions to finite scans

The product scan for concatenation installs a new right start at every
accepting left prefix. Iteration installs a new start after every
accepted factorization and tests the moved frontier *before* installing
that start. Consequently a nullable factor cannot generate an unbounded
chain of zero-width moves. Set subtraction uses an ordinary product.
-/

section Expressions

universe u v
variable {α : Type u} {κ : Type v}

open scoped _root_.Computability

namespace FiniteScan
variable (M N : FiniteScan α)

def concat : FiniteScan α where
  State := M.State × Finset N.State
  start := (M.start,N.restart ∅ (M.accepts M.start))
  step q a :=
    let next := M.step q.1 a
    (next,N.restart (N.move q.2 a) (M.accepts next))
  accepts q := N.hit q.2

theorem read_concat {L : Language α} (left : M.Correct L) (xs : List α) :
    let q : M.State × Finset N.State := (M.concat N).read xs
    q.1 = M.read xs ∧ N.Frontier L xs q.2 := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,N.frontier_start (left [])⟩
  | append_singleton xs a ih =>
    rw [read_next]
    let q : M.State × Finset N.State := (M.concat N).read xs
    have same : q.1 = M.read xs := ih.1
    have next : M.step q.1 a = M.read (xs ++ [a]) := by rw [same,read_next]
    exact ⟨next,ih.2.next (by rw [next]; exact left _)⟩

theorem concat_correct {L K : Language α} (left : M.Correct L) (right : N.Correct K) :
    (M.concat N).Correct (L * K) :=
  fun xs => (M.read_concat N left xs).2.accept right

def iterate : FiniteScan α where
  State := Bool × Finset M.State
  start := (true,M.restart ∅ true)
  step q a :=
    let next := M.move q.2 a
    let yes := M.hit next
    (yes,M.restart next yes)
  accepts q := q.1

theorem iterate_step (L : Language α) (xs : List α) (a : α) :
    xs ++ [a] ∈ L∗ ↔ ∃ ys zs, xs = ys ++ zs ∧ ys ∈ L∗ ∧ zs ++ [a] ∈ L := by
  constructor
  · intro yes
    obtain ⟨pieces,eq,nonempty⟩ := Language.mem_kstar_iff_exists_nonempty.mp yes
    rcases pieces.eq_nil_or_concat with rfl | ⟨front,last,rfl⟩
    · simp at eq
    rw [List.concat_eq_append] at nonempty eq
    have tail := nonempty last (by simp)
    rcases last.eq_nil_or_concat with rfl | ⟨zs,b,rfl⟩
    · exact (tail.2 rfl).elim
    simp only [List.flatten_append,List.flatten_singleton,List.concat_eq_append,
      ← List.append_assoc] at eq
    obtain ⟨split,rfl⟩ := List.append_singleton_inj.mp eq
    exact ⟨_,_,split,Language.join_mem_kstar
      (fun p h => (nonempty _ (List.mem_append_left _ h)).1),by simpa using tail.1⟩
  · rintro ⟨ys,zs,rfl,good,last⟩
    rw [List.append_assoc]
    obtain ⟨pieces,rfl,all⟩ := Language.mem_kstar.mp good
    refine Language.mem_kstar.mpr ⟨pieces ++ [zs ++ [a]],by simp,?_⟩
    intro w hit
    rcases List.mem_append.mp hit with old | new
    · exact all w old
    obtain rfl := List.mem_singleton.mp new
    exact last

theorem read_iterate {L : Language α} (correct : M.Correct L) (xs : List α) :
    let q : Bool × Finset M.State := M.iterate.read xs
    (q.1 = true ↔ xs ∈ L∗) ∧ M.Frontier L∗ xs q.2 := by
  induction xs using List.reverseRecOn with
  | nil =>
    have base : true = true ↔ [] ∈ L∗ := iff_of_true rfl (Language.nil_mem_kstar L)
    exact ⟨base,M.frontier_start base⟩
  | append_singleton xs a ih =>
    rw [read_next]
    have next := (ih.2.moved correct a).trans (iterate_step L xs a).symm
    exact ⟨next,ih.2.next next⟩

theorem iterate_correct {L : Language α} (correct : M.Correct L) :
    M.iterate.Correct L∗ := fun xs => (M.read_iterate correct xs).1

def compile : GeneralizedRegex α → FiniteScan α
  | .zero => atStart false
  | .epsilon => atStart true
  | .letters p => letter p
  | .plus x y => (compile x).pair (compile y) (· || ·)
  | .comp x y => (compile x).concat (compile y)
  | .star x => (compile x).iterate
  | .minus x y => (compile x).pair (compile y) (fun u v => u && !v)

theorem compile_correct (x : GeneralizedRegex α) : (compile x).Correct x.language := by
  induction x with
  | zero =>
    intro xs
    rw [compile,atStart_iff]
    simp [GeneralizedRegex.language]
  | epsilon =>
    intro xs
    rw [compile,atStart_iff]
    simp [GeneralizedRegex.language]
  | letters p => exact letter_correct p
  | plus x y left right =>
    intro xs
    rw [compile,read_pair,GeneralizedRegex.language,Language.mem_add]
    change ((compile x).accepts ((compile x).read xs) ||
      (compile y).accepts ((compile y).read xs)) = true ↔ _
    rw [Bool.or_eq_true,left,right]
  | comp x y left right => exact concat_correct _ _ left right
  | star x ih => exact iterate_correct _ ih
  | minus x y left right =>
    intro xs
    rw [compile,read_pair,GeneralizedRegex.language]
    change ((compile x).accepts ((compile x).read xs) &&
      !(compile y).accepts ((compile y).read xs)) = true ↔
      xs ∈ x.language ∧ xs ∉ y.language
    rw [Bool.and_eq_true,left,← right]
    simp

theorem compile_alike (x : GeneralizedRegex α) {a b : α} (alike : x.Alike a b) :
    ∀ q, (compile x).step q a = (compile x).step q b := by
  induction x with
  | zero | epsilon => intro _; rfl
  | letters p =>
    intro q
    change p a = p b at alike
    simp [compile,letter,alike]
  | plus x y left right | minus x y left right =>
    intro q
    simp only [compile,pair,left alike.1,right alike.2]
  | comp x y left right =>
    intro q
    have same := funext (right alike.2)
    simp only [compile,concat,move,left alike.1,same]
  | star x ih =>
    intro q
    have same := funext (ih alike)
    simp only [compile,iterate,move,same]

end FiniteScan

end Expressions

/-!
## Compiling all lexical definitions into a finite recognizer

The state is a product of the finite expression states. The output
bits are indexed by declaration occurrence. Even identical expressions
occupy distinct positions. Partitioning the alphabet is sound when each
class representative agrees on the letter tests made by the expressions.
-/

section Families

universe u v
variable {α : Type u} {κ : Type v}

structure Family (α : Type u) where
  State : Type
  [dec : DecidableEq State]
  [states : Fintype State]
  start : State
  step : State → α → State
  bits : State → List Bool

attribute [instance] Family.dec Family.states

namespace Family
variable (F : Family α)

def prepend (M : FiniteScan α) : Family α where
  State := M.State × F.State
  start := (M.start,F.start)
  step s c := (M.step s.1 c,F.step s.2 c)
  bits s := M.accepts s.1 :: F.bits s.2

def compile : List (GeneralizedRegex α) → Family α
  | [] => ⟨Unit,(),fun _ _ => (),fun _ => []⟩
  | x :: xs => (compile xs).prepend (FiniteScan.compile x)

def read (xs : List α) := xs.foldl F.step F.start

theorem read_next (xs : List α) (a : α) : F.read (xs ++ [a]) = F.step (F.read xs) a := by
  simp [read]

theorem read_prepend (M : FiniteScan α) (word : List α) :
    (F.prepend M).read word = (M.read word,F.read word) := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih => rw [read_next,ih,FiniteScan.read_next,read_next]; rfl

theorem compile_alike (xs : List (GeneralizedRegex α)) {a b : α}
    (alike : ∀ x ∈ xs, x.Alike a b) :
    ∀ q, (compile xs).step q a = (compile xs).step q b := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro q
    exact Prod.ext (FiniteScan.compile_alike x (alike x (.head _)) _)
      (ih (fun y mem => alike y (.tail _ mem)) _)

theorem compile_bits (xs : List (GeneralizedRegex α)) (word : List α) (i : ℕ) :
    ((compile xs).bits ((compile xs).read word))[i]? = some true ↔
      Accepted (xs.map GeneralizedRegex.rule) word i := by
  induction xs generalizing i with
  | nil => simp [compile,Accepted]
  | cons x xs ih =>
    rw [compile,read_prepend]
    cases i with
    | zero =>
      simp only [prepend,List.getElem?_cons_zero,Option.some.injEq,Accepted,List.map_cons,
        FiniteScan.compile_correct x word]
      simp [GeneralizedRegex.rule]
    | succ i =>
      change ((compile xs).bits ((compile xs).read word))[i]? = some true ↔ _
      rw [ih]
      simp [Accepted]

variable (xs : List (GeneralizedRegex α)) {C : Type u} (classOf : α → C) (one : C → α)

def recognize : Recognizer α where
  machine := {
    State := ULift.{u} (compile xs).State
    Class := C
    classOf := classOf
    start := ⟨(compile xs).start⟩
    step s k := some ⟨(compile xs).step s.down (one k)⟩
    first s := ((compile xs).bits s.down).findIdx? id }
  count := xs.length
  marked s i := ((compile xs).bits s.down)[i]?.getD false

instance : Fintype (recognize xs classOf one).State :=
  inferInstanceAs (Fintype (Option (ULift.{u} (compile xs).State)))

theorem recognize_correct
    (alike : ∀ x ∈ xs, ∀ a, x.Alike (one (classOf a)) a) :
    (recognize xs classOf one).Recognizes (xs.map GeneralizedRegex.rule) := by
  let R := recognize xs classOf one
  have reached (word : List α) :
      R.run R.initial word = some (ULift.up ((compile xs).read word)) := by
    induction word using List.reverseRecOn with
    | nil => rfl
    | append_singleton word a ih =>
      rw [Recognizer.run_snoc,ih,read_next]
      exact congrArg (fun q => some (ULift.up q))
        (compile_alike xs (fun x mem => alike x mem a) _)
  intro word i
  change i ∈ R.indices (R.run R.initial word) ↔ _
  rw [reached]
  unfold Recognizer.indices
  rw [List.mem_filter,List.mem_range]
  change i < xs.length ∧ ((compile xs).bits ((compile xs).read word))[i]?.getD false = true ↔ _
  have bit : ∀ v : Option Bool, v.getD false = true ↔ v = some true := by
    intro v
    cases v <;> simp
  rw [bit,compile_bits]
  exact ⟨And.right,fun hit => ⟨by simpa using hit.bound,hit⟩⟩

/-- No alphabet quotient is required for path enumeration. -/
def letters := recognize xs id id

theorem letters_correct : (letters xs).Recognizes (xs.map GeneralizedRegex.rule) :=
  recognize_correct xs id id (fun x _ c => .refl c x)

instance : Fintype (letters xs).State :=
  inferInstanceAs (Fintype (recognize xs id id).State)

def liveness {alphabet : List α} (enough : ∀ a, ∃ d ∈ alphabet, classOf d = classOf a) :
    (recognize xs classOf one).Liveness :=
  (recognize xs classOf one).finiteLiveness (letters := alphabet) enough

end Family

end Families

/-!
## Tabulated liveness for a finite recognizer

The backward search computes each layer for all states once and stops
at a fixed point, or at the general simple-path bound. Each layer has
the same extension semantics as the depth-bounded search. The final
table is reusable for any number of cursors.
-/

section Tabulation

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

variable (R : Recognizer α) [Fintype R.State] [DecidableEq R.State] (letters : List α)

def predecessors (qs : Finset R.State) :=
  Finset.univ.filter fun q => ∃ a ∈ letters, R.advance q a ∈ qs

def finals := Finset.univ.filter fun q => R.finalState q = true

def layer (qs : Finset R.State) := R.finals ∪ R.predecessors letters qs

def table : ℕ → Finset R.State
  | 0 => R.finals
  | n+1 => R.layer letters (table n)

theorem table_iff (n : ℕ) (s : R.State) :
    s ∈ R.table letters n ↔ R.within letters n s = true := by
  induction n generalizing s with
  | zero => simp [table,finals,within]
  | succ n ih =>
    simp [table,layer,predecessors,finals,within,ih,List.any_eq_true,Bool.or_eq_true]

theorem fixed {qs : Finset R.State} {n : ℕ} (here : R.table letters n = qs)
    (stop : R.layer letters qs = qs) (k : ℕ) : R.table letters (n+k) = qs := by
  induction k with
  | zero => exact here
  | succ k ih => rw [Nat.add_succ,table,ih,stop]

def saturate (qs : Finset R.State) : ℕ → Finset R.State
  | 0 => qs
  | n+1 =>
    let next := R.layer letters qs
    if next = qs then qs else saturate next n

theorem saturate_eq (n k : ℕ) :
    R.saturate letters (R.table letters n) k = R.table letters (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [saturate]
    split
    · rename_i done
      exact (R.fixed letters (n := n) rfl done _).symm
    · exact (ih (n+1)).trans (by rw [show n + 1 + k = n + (k+1) by omega])

def liveStates :=
  R.predecessors letters (R.saturate letters R.finals (Fintype.card R.State - 1))

theorem liveStates_iff (enough : R.Covers letters) (s : R.State) :
    s ∈ R.liveStates letters ↔ R.Live s := by
  have same := R.saturate_eq letters 0 (Fintype.card R.State - 1)
  rw [Nat.zero_add] at same
  rw [← (R.finiteLiveness enough).exact]
  unfold liveStates
  rw [show R.finals = R.table letters 0 from rfl,same]
  simp [predecessors,finiteLiveness,table_iff,List.any_eq_true]

def tabulated (enough : R.Covers letters) : R.Liveness :=
  let states := R.liveStates letters
  ⟨fun s => decide (s ∈ states),fun s => decide_eq_true_iff.trans (R.liveStates_iff letters enough s)⟩

end Recognizer

end Tabulation

end Mettapedia.Computability.RegularLanguages.Lexical
