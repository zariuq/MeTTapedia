module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.MinMax

/-!
# What a sequence of answers comes to

Somebody asks for all answers to a question and wants to know how many there are, their sum or the
greatest of them, or wants to have them in a list. A *collector* gets the answers one after the other.
It keeps a state. Each answer changes the state, or an error is found in it. At the end the state gives
a result, or none, or an error.

What comes out is a function of the list of all answers (`Collector.result`). So a collector says two
things at once: which function of the list is meant, and that it can be computed by somebody who does
not keep the list.

## What is proved

* `after_eq_error`: an error is that of the first answer at which there is one. What comes later plays
  no part.
* `listed`, `counted`, `summed`, `reduced`, `greatest`: the list, the number of answers, a sum from the
  left, the answers put together by an operation, and the first of the greatest answers with all that it
  says (`result_greatest`, which is `List.argmax`). `both`: two collectors at once.
* `distinct`: each answer once, in their order. Neither the order in which the answers come matters, nor
  how often each of them comes (`result_distinct_congr`).
* **`late`: the errors are kept until the end.** The result is the same (`result_late`), and no answer
  raises an error (`after_late`). Who makes a list first and then computes a function of it raises
  errors in this way. So a collector may stand for the two together (`late_alike`), but one that raises
  an error at the answer may not.
* `after_perm`: if the steps commute, only the bag of the answers matters. So it is with a number and
  with a sum in a commutative monoid (`result_summed_perm`).

## Controls

* `Controls.witness_sees_order`: of two answers that are equally great the first is the witness.
* `Controls.bounded_sum_sees_order`: a sum whose values are kept in a range sees the order, as sums of
  rounded numbers do.
* `Controls.error_now`, `Controls.error_later`: the error of an answer in the middle, raised there or at
  the end.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.Collections

/-- **What is done with the answers to a question**, one after the other. `step`: an answer changes the
state, or raises an error. `finish`: at the end the state gives a result, or none, or an error. -/
structure Collector (V W ε : Type) where
  State : Type
  start : State
  step : State → V → Except ε State
  finish : State → Except ε (Option W)

namespace Collector

variable {V U W W' N K ε : Type}

section Laws

variable (c : Collector V W ε) (d : Collector V W' ε) (xs ys : List V)

/-- The state after the answers `xs`, or the error that one of them has raised. -/
def after : Except ε c.State := xs.foldlM c.step c.start

/-- **What the answers `xs` come to.** -/
def result : Except ε (Option W) := c.after xs >>= c.finish

@[simp] theorem after_nil : c.after [] = .ok c.start := rfl

theorem after_append :
    c.after (xs ++ ys) = c.after xs >>= fun state => ys.foldlM c.step state :=
  List.foldlM_append

/-- One answer more is one step more. -/
theorem after_concat (v : V) : c.after (xs ++ [v]) = c.after xs >>= fun state => c.step state v := by
  rw [after_append]
  refine congrArg (c.after xs >>= ·) (funext fun state => ?_)
  rw [List.foldlM_cons]
  cases c.step state v <;> rfl

variable {c d xs ys}

/-- If no answer has raised an error, none of the first ones has. -/
theorem after_of_prefix (le : xs <+: ys) {state : c.State} (fine : c.after ys = .ok state) :
    ∃ before, c.after xs = .ok before := by
  obtain ⟨zs, rfl⟩ := le
  rw [after_append] at fine
  cases first : c.after xs with
  | ok before => exact ⟨before, rfl⟩
  | error e =>
      rw [first] at fine
      cases fine

/-- **An error is that of the first answer at which there is one.** -/
theorem after_eq_error {e : ε} : c.after ys = .error e ↔
    ∃ first v later state, ys = first ++ v :: later ∧ c.after first = .ok state ∧
      c.step state v = .error e := by
  constructor
  · induction ys using List.reverseRecOn with
    | nil => intro raised; cases raised
    | append_singleton ys v ih =>
        intro raised
        rw [after_concat] at raised
        cases before : c.after ys with
        | ok state =>
            rw [before] at raised
            exact ⟨ys, v, [], state, rfl, before, raised⟩
        | error e' =>
            rw [before] at raised
            obtain rfl : e' = e := Except.error.inj raised
            obtain ⟨first, v', later, state, rfl, fine, here⟩ := ih before
            exact ⟨first, v', later ++ [v], state, by simp, fine, here⟩
  · rintro ⟨first, v, later, state, rfl, fine, here⟩
    rw [after_append, fine]
    change (v :: later).foldlM c.step state = _
    rw [List.foldlM_cons, here]
    rfl

/-- **If the steps commute, only the bag of the answers matters.** -/
theorem after_perm (commute : ∀ state v v', (c.step state v >>= fun next => c.step next v') =
    c.step state v' >>= fun next => c.step next v) (same : xs.Perm ys) :
    c.after xs = c.after ys := by
  suffices all : ∀ state, xs.foldlM c.step state = ys.foldlM c.step state from all _
  induction same with
  | nil => exact fun _ => rfl
  | cons v _ ih =>
      intro state
      rw [List.foldlM_cons, List.foldlM_cons]
      exact congrArg (c.step state v >>= ·) (funext ih)
  | swap v v' l =>
      intro state
      simp only [List.foldlM_cons]
      rw [← bind_assoc, ← bind_assoc, commute state v' v]
  | trans _ _ first second => exact fun state => (first state).trans (second state)

theorem result_perm (commute : ∀ state v v', (c.step state v >>= fun next => c.step next v') =
    c.step state v' >>= fun next => c.step next v) (same : xs.Perm ys) :
    c.result xs = c.result ys := by
  rw [result, result, after_perm commute same]

end Laws

/-! ## All answers, and how many they are -/

/-- All answers in a list. -/
abbrev listed : Collector V (List V) ε where
  State := List V
  start := []
  step xs v := .ok (xs ++ [v])
  finish xs := .ok (some xs)

@[simp] theorem after_listed (xs : List V) : (listed (ε := ε)).after xs = .ok xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
      rw [after_concat, ih]
      rfl

@[simp] theorem result_listed (xs : List V) : (listed (ε := ε)).result xs = .ok (some xs) := by
  rw [result, after_listed]
  rfl

/-- How many answers there are. -/
abbrev counted : Collector V ℕ ε where
  State := ℕ
  start := 0
  step n _ := .ok (n + 1)
  finish n := .ok (some n)

@[simp] theorem after_counted (xs : List V) : (counted (ε := ε)).after xs = .ok xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
      rw [after_concat, ih, List.length_append]
      rfl

@[simp] theorem result_counted (xs : List V) :
    (counted (ε := ε)).result xs = .ok (some xs.length) := by
  rw [result, after_counted]
  rfl

/-! ## A sum, and other operations -/

/-- **A sum from the left**, which begins with `zero`. Each answer gives a number or raises an error,
and to add it may raise an error, too. -/
abbrev summed (number : V → Except ε N) (add : N → N → Except ε N) (zero : N) :
    Collector V N ε where
  State := N
  start := zero
  step n v := number v >>= add n
  finish n := .ok (some n)

/-- The answers put together by `op`, beginning with the first: the greatest value, the least one.
Without answers there is no result. -/
abbrev reduced (number : V → Except ε N) (op : N → N → Except ε N) : Collector V N ε where
  State := Option N
  start := none
  step before v := number v >>= fun n =>
    match before with
    | none => .ok (some n)
    | some m => (op m n).map some
  finish n := .ok n

section Numbers

variable {number : V → Except ε N} {add op : N → N → Except ε N} {zero : N} {num : V → N}
  {plus : N → N → N} {xs ys : List V}

theorem after_summed (fine : ∀ v ∈ xs, number v = .ok (num v))
    (adds : ∀ a b, add a b = .ok (plus a b)) :
    (summed number add zero).after xs = .ok ((xs.map num).foldl plus zero) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
      rw [after_concat, ih fun v' member => fine v' (List.mem_append_left _ member), List.map_append,
        List.foldl_append]
      change (number v >>= add _) = _
      rw [fine v (by simp)]
      exact adds _ _

/-- If each answer gives a number, the result is the sum of the numbers, taken from the left. -/
theorem result_summed (fine : ∀ v ∈ xs, number v = .ok (num v))
    (adds : ∀ a b, add a b = .ok (plus a b)) :
    (summed number add zero).result xs = .ok (some ((xs.map num).foldl plus zero)) := by
  rw [result, after_summed fine adds]
  rfl

/-- In a monoid it is the sum of the list. -/
theorem result_summed_monoid [AddMonoid N] (fine : ∀ v ∈ xs, number v = .ok (num v))
    (adds : ∀ a b : N, add a b = .ok (a + b)) :
    (summed number add 0).result xs = .ok (some (xs.map num).sum) := by
  rw [result_summed fine adds, List.sum_eq_foldl]

/-- **In a commutative monoid the order of the answers does not matter.** -/
theorem result_summed_perm [AddCommMonoid N] (fine : ∀ v ∈ xs, number v = .ok (num v))
    (adds : ∀ a b : N, add a b = .ok (a + b)) (same : xs.Perm ys) :
    (summed number add 0).result xs = (summed number add 0).result ys := by
  rw [result_summed_monoid fine adds,
    result_summed_monoid (fun v member => fine v (same.mem_iff.mpr member)) adds,
    (same.map num).sum_eq]

theorem after_reduced {v : V} (fine : ∀ v' ∈ v :: xs, number v' = .ok (num v'))
    (ops : ∀ a b, op a b = .ok (plus a b)) :
    (reduced number op).after (v :: xs) = .ok (some ((xs.map num).foldl plus (num v))) := by
  induction xs using List.reverseRecOn with
  | nil =>
      change (number v >>= fun n => Except.ok (some n)) >>= Except.ok = _
      rw [fine v (by simp)]
      rfl
  | append_singleton xs v' ih =>
      have before := ih fun u member => fine u <| by
        rw [← List.cons_append]
        exact List.mem_append_left _ member
      rw [← List.cons_append, after_concat, before, List.map_append, List.foldl_append]
      change (number v' >>= fun n => (op _ n).map some) = _
      rw [fine v' (by simp)]
      change (op _ (num v')).map some = _
      rw [ops]
      rfl

/-- The first answer, with the others put to it from the left. -/
theorem result_reduced {v : V} (fine : ∀ v' ∈ v :: xs, number v' = .ok (num v'))
    (ops : ∀ a b, op a b = .ok (plus a b)) :
    (reduced number op).result (v :: xs) = .ok (some ((xs.map num).foldl plus (num v))) := by
  rw [result, after_reduced fine ops]
  rfl

/-- Without an answer there is none, and no error. -/
theorem result_reduced_nil : (reduced number op).result [] = .ok none := rfl

end Numbers

/-! ## The greatest answer, with its witness -/

/-- **The first of the greatest answers.** Each answer has a key, or raises an error. `greater a b`: the
key `b` of a new answer is greater than the greatest so far, `a`. The result is the key with the whole
answer. For the least answer `greater` is the other way round. -/
abbrev greatest (key : V → Except ε K) (greater : K → K → Except ε Bool) :
    Collector V (K × V) ε where
  State := Option (K × V)
  start := none
  step best v := key v >>= fun k =>
    match best with
    | none => .ok (some (k, v))
    | some best => (greater best.1 k).map fun new => some (if new then (k, v) else best)
  finish best := .ok best

section Greatest

variable {key : V → Except ε K} {greater : K → K → Except ε Bool} {xs : List V}

/-- **Of an answer that is not greater nothing is kept.** So only a new witness has to be copied. -/
theorem step_greatest_old {best : K × V} {v : V} {k : K} (here : key v = .ok k)
    (not : greater best.1 k = .ok false) :
    (greatest key greater).step (some best) v = .ok (some best) := by
  change (key v >>= fun k => (greater best.1 k).map _) = _
  rw [here]
  change (greater best.1 k).map _ = _
  rw [not]
  rfl

theorem after_greatest [LinearOrder K] {keyOf : V → K} (fine : ∀ v ∈ xs, key v = .ok (keyOf v))
    (order : ∀ a b, greater a b = .ok (decide (a < b))) :
    (greatest key greater).after xs = .ok ((xs.argmax keyOf).map fun v => (keyOf v, v)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
      rw [after_concat, ih fun v' member => fine v' (List.mem_append_left _ member),
        List.argmax_concat]
      change (key v >>= _) = _
      rw [fine v (by simp)]
      cases xs.argmax keyOf with
      | none => rfl
      | some best =>
          change (greater (keyOf best) (keyOf v)).map _ = _
          rw [order]
          change _ = Except.ok (Option.map (fun v => (keyOf v, v))
            (if keyOf best < keyOf v then some v else some best))
          by_cases less : keyOf best < keyOf v
          · rw [decide_eq_true less, ite_eq_left less]
            rfl
          · rw [decide_eq_false less, ite_eq_right less]
            rfl

/-- **The result is the first of the answers whose key is the greatest**; without answers there is
none. -/
theorem result_greatest [LinearOrder K] {keyOf : V → K} (fine : ∀ v ∈ xs, key v = .ok (keyOf v))
    (order : ∀ a b, greater a b = .ok (decide (a < b))) :
    (greatest key greater).result xs = .ok ((xs.argmax keyOf).map fun v => (keyOf v, v)) := by
  rw [result, after_greatest fine order]
  rfl

end Greatest

/-! ## The set of the answers -/

/-- **Each answer once, in their order.** The state is the set of the answers so far. -/
abbrev distinct [LinearOrder V] : Collector V (List V) ε where
  State := Finset V
  start := ∅
  step s v := .ok (insert v s)
  finish s := .ok (some s.sort)

section Distinct

variable [LinearOrder V] {xs ys l : List V}

@[simp] theorem after_distinct (xs : List V) : (distinct (ε := ε)).after xs = .ok xs.toFinset := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
      rw [after_concat, ih]
      refine congrArg Except.ok (Finset.ext fun u => ?_)
      simp

@[simp] theorem result_distinct (xs : List V) :
    (distinct (ε := ε)).result xs = .ok (some xs.toFinset.sort) := by
  rw [result, after_distinct]
  rfl

/-- **The result is the one list that is strictly ordered and has just the answers as members.** So it
does not matter whether somebody sorts them at the end, or puts each in its place when it comes. -/
theorem result_distinct_iff : (distinct (ε := ε)).result xs = .ok (some l) ↔
    l.SortedLT ∧ ∀ v, v ∈ l ↔ v ∈ xs := by
  rw [result_distinct]
  constructor
  · intro same
    obtain rfl := Option.some.inj (Except.ok.inj same)
    exact ⟨Finset.sortedLT_sort _, fun v => (Finset.mem_sort _).trans List.mem_toFinset⟩
  · rintro ⟨sorted, members⟩
    have sets : xs.toFinset = l.toFinset := Finset.ext fun v => by
      rw [List.mem_toFinset, List.mem_toFinset, members v]
    rw [sets, (List.toFinset_sort _ sorted.nodup).mpr sorted.sortedLE.pairwise]

/-- **Neither the order of the answers matters, nor how often each of them comes.** -/
theorem result_distinct_congr (same : ∀ v, v ∈ xs ↔ v ∈ ys) :
    (distinct (ε := ε)).result xs = (distinct (ε := ε)).result ys := by
  rw [result_distinct, result_distinct, show xs.toFinset = ys.toFinset from Finset.ext fun v => by
    rw [List.mem_toFinset, List.mem_toFinset, same v]]

end Distinct

/-! ## Collectors made from others -/

/-- **Two collectors at once.** The first of them looks at each answer before the second does. There is
a result if both have one. -/
abbrev both (c : Collector V W ε) (d : Collector V W' ε) : Collector V (W × W') ε where
  State := c.State × d.State
  start := (c.start, d.start)
  step state v := c.step state.1 v >>= fun first =>
    (d.step state.2 v).map fun second => (first, second)
  finish state := c.finish state.1 >>= fun w =>
    (d.finish state.2).map fun w' => w.bind fun w => w'.map fun w' => (w, w')

theorem after_both {c : Collector V W ε} {d : Collector V W' ε} {xs : List V} {state : c.State}
    {state' : d.State} (first : c.after xs = .ok state) (second : d.after xs = .ok state') :
    (c.both d).after xs = .ok (state, state') := by
  induction xs using List.reverseRecOn generalizing state state' with
  | nil =>
      cases first
      cases second
      rfl
  | append_singleton xs v ih =>
      obtain ⟨before, fine⟩ := after_of_prefix (List.prefix_append xs [v]) first
      obtain ⟨before', fine'⟩ := after_of_prefix (List.prefix_append xs [v]) second
      rw [after_concat, fine] at first
      rw [after_concat, fine'] at second
      rw [after_concat, ih fine fine']
      change (c.step before v >>= fun first => (d.step before' v).map fun second =>
        (first, second)) = _
      rw [show c.step before v = .ok state from first, show d.step before' v = .ok state' from second]
      rfl

/-- **The errors are kept until the end.** -/
abbrev late (c : Collector V W ε) : Collector V W ε where
  State := Except ε c.State
  start := .ok c.start
  step state v := .ok (state >>= fun state => c.step state v)
  finish state := state >>= c.finish

/-- No answer raises an error. -/
@[simp] theorem after_late (c : Collector V W ε) (xs : List V) :
    c.late.after xs = .ok (c.after xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
      rw [after_concat, ih, after_concat]
      rfl

/-- And the result is the same. -/
@[simp] theorem result_late (c : Collector V W ε) (xs : List V) :
    c.late.result xs = c.result xs := by
  rw [result, after_late]
  rfl

/-- A function of the result, which may have no value or raise an error. -/
abbrev andThen (c : Collector V W ε) (f : W → Except ε (Option W')) : Collector V W' ε where
  State := c.State
  start := c.start
  step := c.step
  finish state := c.finish state >>= fun w =>
    match w with
    | none => .ok none
    | some w => f w

/-- First the list, and then a function of it. -/
@[simp] theorem result_listed_andThen (f : List V → Except ε (Option W)) (xs : List V) :
    (listed.andThen f).result xs = f xs := by
  change ((listed (ε := ε)).after xs >>= fun state => (listed.andThen f).finish state) = _
  rw [after_listed]
  rfl

/-- Of each answer only `f` is looked at. -/
abbrev over (c : Collector V W ε) (f : U → V) : Collector U W ε where
  State := c.State
  start := c.start
  step state u := c.step state (f u)
  finish := c.finish

theorem after_over (c : Collector V W ε) (f : U → V) (xs : List U) :
    (c.over f).after xs = c.after (xs.map f) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs u ih =>
      rw [after_concat, ih, List.map_append, List.map_singleton, after_concat]

theorem result_over (c : Collector V W ε) (f : U → V) (xs : List U) :
    (c.over f).result xs = c.result (xs.map f) := by
  rw [result, after_over]
  rfl

/-! ## Who computes the same -/

/-- The error, if there is one. -/
def errorOf {α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- What is noticed of the state after some answers: whether an error has been raised, and which. -/
def raises (c : Collector V W ε) (xs : List V) : Option ε := errorOf (c.after xs)

/-- If the answers have raised no error, neither have the first ones. -/
theorem raises_of_prefix {c : Collector V W ε} {xs ys : List V} (le : xs <+: ys)
    (calm : c.raises ys = none) : c.raises xs = none := by
  unfold raises at calm ⊢
  cases whole : c.after ys with
  | error e =>
      rw [whole] at calm
      cases calm
  | ok state =>
      obtain ⟨before, fine⟩ := after_of_prefix le whole
      rw [fine]
      rfl

/-- **Two collectors are alike** if they raise the same errors at the same answers, and have the same
results. -/
def Alike (c d : Collector V W ε) : Prop :=
  ∀ xs, c.raises xs = d.raises xs ∧ c.result xs = d.result xs

/-- **A list and then a function of it: that is a collector that keeps its errors until the end.** -/
theorem late_alike (c : Collector V W ε) : c.late.Alike (listed.andThen c.result) := fun xs =>
  ⟨by
    have lists : (listed.andThen c.result).after xs = .ok xs := after_listed xs
    rw [raises, raises, after_late, lists]
    rfl, by rw [result_late, result_listed_andThen]⟩

/-- If no error is raised at an answer, it does not matter whether errors are kept until the end. -/
theorem late_alike_self {c : Collector V W ε} (calm : ∀ xs, c.raises xs = none) : c.late.Alike c :=
  fun xs => ⟨by
    rw [calm xs, raises, after_late]
    rfl, result_late c xs⟩

/-! ## Controls -/

namespace Controls

/-- The greatest number among pairs of a number and a letter. -/
def greatestPair : Collector (ℕ × Char) (ℕ × ℕ × Char) Unit :=
  greatest (fun v => .ok v.1) fun a b => .ok (decide (a < b))

/-- **Who asks for a witness sees the order**: of two equally great answers the first counts. -/
theorem witness_sees_order :
    greatestPair.result [(1, 'a'), (3, 'b'), (3, 'c'), (2, 'd')] = .ok (some (3, 3, 'b')) ∧
      greatestPair.result [(1, 'a'), (3, 'c'), (3, 'b'), (2, 'd')] = .ok (some (3, 3, 'c')) :=
  ⟨rfl, rfl⟩

/-- A sum that does not go beyond 10. -/
def boundedSum : Collector ℤ ℤ Unit := summed .ok (fun a b => .ok (min 10 (a + b))) 0

/-- **A sum whose values are kept in a range sees the order**, though the operation is commutative: it
is not associative. So it is with sums of rounded numbers. -/
theorem bounded_sum_sees_order :
    boundedSum.result [6, 6, -6] = .ok (some 4) ∧ boundedSum.result [6, -6, 6] = .ok (some 6) :=
  ⟨rfl, rfl⟩

/-- A sum of what may be a number. -/
def sumOf : Collector (Option ℕ) ℕ String :=
  summed (fun v => v.elim (.error "no number") .ok) (fun a b => .ok (a + b)) 0

/-- **An error at the answer**: after the second one nothing is asked any more. -/
theorem error_now :
    sumOf.raises [some 1] = none ∧ sumOf.raises [some 1, none] = some "no number" := ⟨rfl, rfl⟩

/-- **An error at the end**: the third answer is still asked for, and then the error is the same. -/
theorem error_later : sumOf.late.raises [some 1, none, some 2] = none ∧
    sumOf.late.result [some 1, none, some 2] = .error "no number" ∧
      (listed.andThen sumOf.result).result [some 1, none, some 2] = .error "no number" :=
  ⟨rfl, rfl, rfl⟩

/-- Without answers: a number and a sum are 0, and there is no greatest. -/
theorem no_answers : (counted (V := ℕ) (ε := Unit)).result [] = .ok (some 0) ∧
    boundedSum.result [] = .ok (some 0) ∧ greatestPair.result [] = .ok none := ⟨rfl, rfl, rfl⟩

end Controls

end Collector

end Mettapedia.Algebra.Collections

/-! ## Axioms -/

section Axioms

open Mettapedia.Algebra.Collections

#print axioms Collector.after_eq_error
#print axioms Collector.after_perm
#print axioms Collector.result_summed_monoid
#print axioms Collector.result_summed_perm
#print axioms Collector.result_reduced
#print axioms Collector.step_greatest_old
#print axioms Collector.result_greatest
#print axioms Collector.result_distinct_iff
#print axioms Collector.result_distinct_congr
#print axioms Collector.after_both
#print axioms Collector.result_late
#print axioms Collector.late_alike
#print axioms Collector.result_over
#print axioms Collector.Controls.witness_sees_order
#print axioms Collector.Controls.bounded_sum_sees_order
#print axioms Collector.Controls.error_now
#print axioms Collector.Controls.error_later
#print axioms Collector.Controls.no_answers

end Axioms
