module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SignatureBridge

/-!
# Carriers identified by their declaration: parallel and choice as bare bags

A fragment of CCS declares two bare collections of one kind: parallel composition is a bag of
processes, and choice is a bag of guards `a.P`. By its kind alone, a bag literal cannot say which
it is. Its formation comes from the carrier it is declared at (`Formed`): a parallel bag at the
sort `par`, a choice at the sort `sum`, and either one is a process.

The frames at a sort follow the declaration (`frames`, `elements_follow_declaration`):
* an element of a parallel bag is a process;
* an element of a choice is a guard;
* at the sort of processes, where the kind does not tell the carrier, a bag has no element frames.

Conversion reaches into a bag through its carrier, by the inclusion of each carrier into
processes (`Law.ofPar`, `Law.ofSum`).

Flattening a nested parallel bag is a law of the parallel carrier (`Law.flatten`).
* **Declared by kind**, flattening also flattens a choice nested in a parallel bag, and then
  identifies the processes `0 | (a + b)` and `0 | a | b` (`kind_flattening_identifies`). Its middle
  step is no process at all (`not_formed_mixed`).
* **Declared by carrier**, it does not. The fibred conversion keeps the threads of a process
  (`threads_invariant`), and the two have different threads (`carrier_flattening_keeps_apart`).

The fragment's raw laws preserve formation and sort (`rawLaws_sound`), so the general bridge
applies: on raw judgments, the guarded conversion of two formed processes is their fibred
conversion (`bridge`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.TypedCarriers

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.GSLT.Control (SortedFrameSet)

/-- The sorts: processes, guards, and the two declared bag carriers. -/
inductive CSort
  | proc
  | guard
  | par
  | sum
  deriving DecidableEq

/-- A bag literal. -/
def bag (elems : List Pattern) : Pattern := .collection .hashBag elems none

/-- The guard `a.P`. -/
def pre (a : String) (P : Pattern) : Pattern := .apply "pre" [.apply a [], P]

/-- **Formation by declaration.** A bag is a parallel composition at the sort `par` when its
elements are processes, and a choice at the sort `sum` when its elements are guards. -/
inductive Formed : CSort → Pattern → Prop
  | par {elems : List Pattern} : (∀ e ∈ elems, Formed .proc e) → Formed .par (bag elems)
  | sum {elems : List Pattern} : (∀ e ∈ elems, Formed .guard e) → Formed .sum (bag elems)
  | ofPar {p : Pattern} : Formed .par p → Formed .proc p
  | ofSum {p : Pattern} : Formed .sum p → Formed .proc p
  | pre {a : String} {P : Pattern} : Formed .proc P → Formed .guard (pre a P)

theorem formed_par_iff {p : Pattern} :
    Formed .par p ↔ ∃ elems, p = bag elems ∧ ∀ e ∈ elems, Formed .proc e := by
  constructor
  · intro h
    cases h with
    | par all => exact ⟨_, rfl, all⟩
  · rintro ⟨elems, rfl, all⟩
    exact .par all

theorem formed_sum_iff {p : Pattern} :
    Formed .sum p ↔ ∃ elems, p = bag elems ∧ ∀ e ∈ elems, Formed .guard e := by
  constructor
  · intro h
    cases h with
    | sum all => exact ⟨_, rfl, all⟩
  · rintro ⟨elems, rfl, all⟩
    exact .sum all

theorem formed_guard_iff {p : Pattern} :
    Formed .guard p ↔ ∃ a P, p = pre a P ∧ Formed .proc P := by
  constructor
  · intro h
    cases h with
    | pre hP => exact ⟨_, _, rfl, hP⟩
  · rintro ⟨a, P, rfl, hP⟩
    exact .pre hP

theorem formed_proc_iff {p : Pattern} : Formed .proc p ↔ Formed .par p ∨ Formed .sum p := by
  constructor
  · intro h
    cases h with
    | ofPar h => exact .inl h
    | ofSum h => exact .inr h
  · rintro (h | h)
    · exact .ofPar h
    · exact .ofSum h

/-- **The frames at a sort follow the declaration.** -/
def frames : SortedFrameSet CSort where
  argument s c _ i := if s = .guard ∧ c = "pre" ∧ i = 1 then some .proc else none
  port _ _ _ _ := none
  element s ct _ rest _ := match s, ct, rest with
    | .par, .hashBag, none => some .proc
    | .sum, .hashBag, none => some .guard
    | _, _, _ => none
  group _ _ _ _ := none

/-- An element of a parallel bag is a process, an element of a choice is a guard, and a bag at the
sort of processes has no element frames. -/
theorem elements_follow_declaration (elems : List Pattern) (i : Nat) :
    frames.element .par .hashBag elems none i = some .proc ∧
      frames.element .sum .hashBag elems none i = some .guard ∧
      frames.element .proc .hashBag elems none i = none :=
  ⟨rfl, rfl, rfl⟩

theorem element_frame_cases {s s' : CSort} {ct : CollType} {elems : List Pattern}
    {rest : Option String} {i : Nat} (frame : frames.element s ct elems rest i = some s') :
    ct = .hashBag ∧ rest = none ∧ ((s = .par ∧ s' = .proc) ∨ (s = .sum ∧ s' = .guard)) := by
  cases s <;> cases ct <;> cases rest <;> simp [frames] at frame <;> simp_all

theorem argument_frame_cases {s s' : CSort} {c : String} {args : List Pattern} {i : Nat}
    (frame : frames.argument s c args i = some s') :
    s = .guard ∧ c = "pre" ∧ i = 1 ∧ s' = .proc := by
  simp only [frames] at frame
  split_ifs at frame with h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases frame
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The signature**: frames by declaration, and formation. No position is dependent. -/
def signature : Signature CSort where
  frames := frames
  Formed := Formed
  dependent _ _ _ _ := false
  argument_content := by
    intro s s' c args i x formed frame at'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := argument_frame_cases frame
    obtain ⟨a, P, same, hP⟩ := formed_guard_iff.mp formed
    simp only [pre, Pattern.apply.injEq, true_and] at same
    subst same
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
    subst at'
    exact hP
  argument_refill := by
    intro s s' c args i y formed frame _ hy
    obtain ⟨rfl, rfl, rfl, rfl⟩ := argument_frame_cases frame
    obtain ⟨a, P, same, _⟩ := formed_guard_iff.mp formed
    simp only [pre, Pattern.apply.injEq, true_and] at same
    subst same
    exact .pre hy
  element_content := by
    intro s s' ct elems rest i x formed frame at'
    obtain ⟨rfl, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := element_frame_cases frame
    · obtain ⟨elems', same, all⟩ := formed_par_iff.mp formed
      simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
      subst same
      exact all x (List.mem_of_getElem? at')
    · obtain ⟨elems', same, all⟩ := formed_sum_iff.mp formed
      simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
      subst same
      exact all x (List.mem_of_getElem? at')
  element_refill := by
    intro s s' ct elems rest i y formed frame hy
    obtain ⟨rfl, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := element_frame_cases frame
    · obtain ⟨elems', same, all⟩ := formed_par_iff.mp formed
      simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
      subst same
      exact .par fun e member => (List.mem_or_eq_of_mem_set member).elim (all e) (fun h => h ▸ hy)
    · obtain ⟨elems', same, all⟩ := formed_sum_iff.mp formed
      simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
      subst same
      exact .sum fun e member => (List.mem_or_eq_of_mem_set member).elim (all e) (fun h => h ▸ hy)
  port_content := by
    intro s opened c args i b n body _ frame
    simp [frames] at frame
  port_refill := by
    intro s opened c args i b n body body' avoid _ frame
    simp [frames] at frame
  cut_content := by
    intro s s' ct elems rest unit part _ frame
    simp [frames] at frame
  cut_refill := by
    intro s s' ct elems rest unit pre post y _ frame
    simp [frames] at frame

/-- **The laws.** Each carrier's terms are processes, and a parallel bag flattens a nested
parallel bag. -/
inductive Law (R : SortedRel signature.Carrier) :
    (s : CSort) → signature.Carrier s → signature.Carrier s → Prop
  | ofPar (u v : signature.Carrier .par) (x y : signature.Carrier .proc) :
      R .par u v → x.1 = u.1 → y.1 = v.1 → Law R .proc x y
  | ofSum (u v : signature.Carrier .sum) (x y : signature.Carrier .proc) :
      R .sum u v → x.1 = u.1 → y.1 = v.1 → Law R .proc x y
  | flatten {xs ys zs : List Pattern} (x y : signature.Carrier .par) :
      Formed .par (bag ys) → x.1 = bag (xs ++ bag ys :: zs) → y.1 = bag (xs ++ ys ++ zs) →
        Law R .par x y

theorem Law.mono {R R' : SortedRel signature.Carrier} (le : R ≤ R') {s : CSort}
    {x y : signature.Carrier s} (holds : Law R s x y) : Law R' s x y := by
  cases holds with
  | ofPar u v x y r hx hy => exact .ofPar u v x y (le _ _ _ r) hx hy
  | ofSum u v x y r hx hy => exact .ofSum u v x y (le _ _ _ r) hx hy
  | flatten x y inner hx hy => exact .flatten x y inner hx hy

/-- The fibred declaration of the fragment. -/
def declaration : Declaration.{0, 0, 0} signature.Carrier :=
  signature.declaration ⟨Law, fun _ _ le _ _ _ holds => Law.mono le holds⟩

/-! ## Threads: what the fibred conversion keeps -/

/-- Whether a pattern is a guard. -/
def isPre : Pattern → Bool
  | .apply "pre" _ => true
  | _ => false

mutual
/-- The threads of a process: a nonempty bag of guards is one thread, whose size is its number of
guards; any other bag contributes the threads of its elements. -/
def threads : Pattern → List Nat
  | .collection .hashBag elems none =>
      if !elems.isEmpty && elems.all isPre then [elems.length] else threadsList elems
  | _ => []
termination_by structural p => p

/-- The threads of a list of processes, in order. -/
def threadsList : List Pattern → List Nat
  | [] => []
  | e :: es => threads e ++ threadsList es
termination_by structural l => l
end

theorem threadsList_append (l₁ l₂ : List Pattern) :
    threadsList (l₁ ++ l₂) = threadsList l₁ ++ threadsList l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append, threadsList, ih, List.append_assoc]

theorem threadsList_set_congr {x y : Pattern} (same : threads x = threads y) :
    ∀ (l : List Pattern) (i : Nat), threadsList (l.set i x) = threadsList (l.set i y)
  | [], _ => rfl
  | _ :: _, 0 => by simp only [List.set_cons_zero, threadsList, same]
  | e :: es, i + 1 => by
      simp only [List.set_cons_succ, threadsList, threadsList_set_congr same es i]

theorem isPre_of_guard {p : Pattern} (h : Formed .guard p) : isPre p = true := by
  obtain ⟨a, P, rfl, _⟩ := formed_guard_iff.mp h
  rfl

theorem isPre_of_proc {p : Pattern} (h : Formed .proc p) : isPre p = false := by
  rcases formed_proc_iff.mp h with h | h
  · obtain ⟨elems, rfl, _⟩ := formed_par_iff.mp h
    rfl
  · obtain ⟨elems, rfl, _⟩ := formed_sum_iff.mp h
    rfl

theorem threads_par {l : List Pattern} (all : ∀ e ∈ l, Formed .proc e) :
    threads (bag l) = threadsList l := by
  cases l with
  | nil => rfl
  | cons e es =>
      have notGuard : isPre e = false := isPre_of_proc (all e List.mem_cons_self)
      simp [threads, bag, notGuard]

theorem threads_sum {l : List Pattern} (all : ∀ e ∈ l, Formed .guard e) (nonempty : l ≠ []) :
    threads (bag l) = [l.length] := by
  have guards : l.all isPre = true := List.all_eq_true.mpr fun e member => isPre_of_guard (all e member)
  have notEmpty : l.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
  simp [threads, bag, guards, notEmpty]

/-- **The fibred conversion keeps the threads of a process.** -/
theorem threads_invariant {s : CSort} {x y : signature.Carrier s}
    (related : Conversion declaration s x y) : threads x.1 = threads y.1 := by
  refine least (D := declaration) (R := fun _ x y => threads x.1 = threads y.1) ?_ ?_ ?_ ?_ ?_
    related
  · intro s x
    rfl
  · intro s x y h
    exact h.symm
  · intro s x y z h h'
    exact h.trans h'
  · intro s x y holds
    rcases holds with law | port | dep | cut
    · cases law with
      | ofPar u v x y r hx hy => rw [hx, hy]; exact r
      | ofSum u v x y r hx hy => rw [hx, hy]; exact r
      | @flatten xs ys zs x y inner hx hy =>
          have fx : Formed .par x.1 := x.2
          have fy : Formed .par y.1 := y.2
          rw [hx] at fx ⊢
          rw [hy] at fy ⊢
          obtain ⟨_, sameX, allX⟩ := formed_par_iff.mp fx
          obtain ⟨_, sameY, allY⟩ := formed_par_iff.mp fy
          obtain ⟨_, sameInner, allInner⟩ := formed_par_iff.mp inner
          simp only [bag, Pattern.collection.injEq, true_and, and_true] at sameX sameY sameInner
          rw [threads_par (sameX ▸ allX), threads_par (sameY ▸ allY), threadsList_append,
            threadsList_append, threadsList_append]
          simp only [threadsList, threads_par (sameInner ▸ allInner), List.append_assoc]
    · cases port with
      | port _ _ _ frame => simp [signature, frames] at frame
    · cases dep with
      | argument _ _ _ _ _ dependent => simp [signature] at dependent
    · cases cut with
      | group _ _ _ _ frame => simp [signature, frames] at frame
      | segment _ _ _ _ frame => simp [signature, frames] at frame
  · intro s s' f x y h
    rcases f with f | f
    · show threads (Pattern.apply f.c (f.args.set f.i x.1)) =
        threads (Pattern.apply f.c (f.args.set f.i y.1))
      simp [threads]
    · obtain ⟨ct, elems, rest, i, formed, declared⟩ := f
      obtain ⟨rfl, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := element_frame_cases declared
      · show threads (bag (elems.set i x.1)) = threads (bag (elems.set i y.1))
        obtain ⟨_, same, all⟩ := formed_par_iff.mp formed
        simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
        subst same
        have allX : ∀ e ∈ elems.set i x.1, Formed .proc e := fun e member =>
          (List.mem_or_eq_of_mem_set member).elim (all e) (fun h => h ▸ x.2)
        have allY : ∀ e ∈ elems.set i y.1, Formed .proc e := fun e member =>
          (List.mem_or_eq_of_mem_set member).elim (all e) (fun h => h ▸ y.2)
        rw [threads_par allX, threads_par allY]
        exact threadsList_set_congr h elems i
      · show threads (bag (elems.set i x.1)) = threads (bag (elems.set i y.1))
        obtain ⟨_, same, all⟩ := formed_sum_iff.mp formed
        simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
        subst same
        have allX : ∀ e ∈ elems.set i x.1, Formed .guard e := fun e member =>
          (List.mem_or_eq_of_mem_set member).elim (all e) (fun h => h ▸ x.2)
        have allY : ∀ e ∈ elems.set i y.1, Formed .guard e := fun e member =>
          (List.mem_or_eq_of_mem_set member).elim (all e) (fun h => h ▸ y.2)
        by_cases nonempty : elems = []
        · subst nonempty
          simp
        · rw [threads_sum allX (by simpa using nonempty), threads_sum allY (by simpa using nonempty)]
          simp

/-! ## Examples -/

/-- `0`, the empty parallel bag. -/
abbrev nil : Pattern := bag []

/-- The guards `a.0` and `b.0`. -/
abbrev g1 : Pattern := pre "a" nil

abbrev g2 : Pattern := pre "b" nil

theorem formed_nil : Formed .proc nil := .ofPar (.par (by simp))

theorem formed_g1 : Formed .guard g1 := .pre formed_nil

theorem formed_g2 : Formed .guard g2 := .pre formed_nil

/-- Positive: the empty bag is formed at both carriers, as two terms of two sorts. -/
theorem empty_two_carriers : Formed .par nil ∧ Formed .sum nil :=
  ⟨.par (by simp), .sum (by simp)⟩

/-- `0 | (a.0 + b.0)`. -/
abbrev withChoice : Pattern := bag [nil, bag [g1, g2]]

/-- `0 | a.0 | b.0`. -/
abbrev withThreads : Pattern := bag [nil, bag [g1], bag [g2]]

theorem formed_withChoice : Formed .proc withChoice := by
  refine .ofPar (.par ?_)
  intro e member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact formed_nil
  · refine .ofSum (.sum ?_)
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact formed_g1
    · exact formed_g2

theorem formed_withThreads : Formed .proc withThreads := by
  refine .ofPar (.par ?_)
  intro e member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact formed_nil
  · refine .ofSum (.sum ?_)
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact formed_g1
  · refine .ofSum (.sum ?_)
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact formed_g2

/-- Positive: flattening a nested parallel bag is a conversion at the sort of processes, through
the parallel carrier. -/
theorem flatten_conv :
    Conversion declaration .proc ⟨bag [nil, bag [nil]], .ofPar (.par (by
      intro e member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact formed_nil
      · exact .ofPar (.par (by simp [formed_nil])))) ⟩
      ⟨bag [nil, nil], .ofPar (.par (by simp [formed_nil]))⟩ := by
  have atPar : Conversion declaration .par
      ⟨bag ([nil] ++ bag [nil] :: []), .par (by
        intro e member
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at member
        rcases member with rfl | rfl
        · exact formed_nil
        · exact .ofPar (.par (by simp [formed_nil])))⟩
      ⟨bag ([nil] ++ [nil] ++ []), .par (by simp [formed_nil])⟩ :=
    contains (D := declaration) (.inl (Law.flatten (ys := [nil]) _ _ (.par (by simp [formed_nil]))
      rfl rfl))
  exact contains (D := declaration) (.inl (Law.ofPar _ _ _ _ atPar rfl rfl))

/-- **Flattening declared by kind**: any nested bag of the same kind flattens. -/
inductive KindFlatten : Pattern → Pattern → Prop
  | flatten (xs ys zs : List Pattern) : KindFlatten (bag (xs ++ bag ys :: zs)) (bag (xs ++ ys ++ zs))

/-- **Negative: declared by kind, flattening identifies a choice with parallel threads.** -/
theorem kind_flattening_identifies : Relation.EqvGen KindFlatten withChoice withThreads := by
  have choiceFlat : KindFlatten withChoice (bag [nil, g1, g2]) := KindFlatten.flatten [nil] [g1, g2] []
  have firstFlat : KindFlatten withThreads (bag [nil, g1, bag [g2]]) :=
    KindFlatten.flatten [nil] [g1] [bag [g2]]
  have secondFlat : KindFlatten (bag [nil, g1, bag [g2]]) (bag [nil, g1, g2]) :=
    KindFlatten.flatten [nil, g1] [g2] []
  exact .trans _ _ _ (.rel _ _ choiceFlat)
    (.symm _ _ (.trans _ _ _ (.rel _ _ firstFlat) (.rel _ _ secondFlat)))

/-- The middle term of that identification is no process: a guard is not a process. -/
theorem not_formed_mixed : ¬ Formed .proc (bag [nil, g1, g2]) := by
  intro h
  rcases formed_proc_iff.mp h with h | h
  · obtain ⟨elems, same, all⟩ := formed_par_iff.mp h
    simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
    have member : g1 ∈ elems := by
      rw [← same]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have := isPre_of_proc (all g1 member)
    simp [isPre, pre] at this
  · obtain ⟨elems, same, all⟩ := formed_sum_iff.mp h
    simp only [bag, Pattern.collection.injEq, true_and, and_true] at same
    have member : nil ∈ elems := by
      rw [← same]
      exact List.mem_cons_self
    have := isPre_of_guard (all nil member)
    simp [isPre, nil, bag] at this

/-- **Declared by carrier, flattening keeps them apart**: the fibred conversion does not relate
`0 | (a.0 + b.0)` and `0 | a.0 | b.0`, which have different threads. -/
theorem carrier_flattening_keeps_apart :
    ¬ Conversion declaration .proc ⟨withChoice, formed_withChoice⟩ ⟨withThreads, formed_withThreads⟩ := by
  intro related
  have same := threads_invariant related
  exact absurd same (by decide)

/-! ## The bridge for the fragment -/

/-- **The raw laws** on judgments: each carrier's terms are processes, and a formed parallel bag
flattens a nested parallel bag, both sides formed. -/
inductive RawLaw (R : CSort × Pattern → CSort × Pattern → Prop) :
    CSort × Pattern → CSort × Pattern → Prop
  | ofPar {p q : Pattern} : R (.par, p) (.par, q) → RawLaw R (.proc, p) (.proc, q)
  | ofSum {p q : Pattern} : R (.sum, p) (.sum, q) → RawLaw R (.proc, p) (.proc, q)
  | flatten {xs ys zs : List Pattern} : R (.par, bag ys) (.par, bag ys) →
      R (.par, bag (xs ++ bag ys :: zs)) (.par, bag (xs ++ bag ys :: zs)) →
      R (.par, bag (xs ++ ys ++ zs)) (.par, bag (xs ++ ys ++ zs)) →
      RawLaw R (.par, bag (xs ++ bag ys :: zs)) (.par, bag (xs ++ ys ++ zs))

/-- The raw laws as a monotone operator. -/
def rawLaws : (CSort × Pattern → CSort × Pattern → Prop) →o (CSort × Pattern → CSort × Pattern → Prop) where
  toFun := RawLaw
  monotone' := fun _ _ le _ _ holds => by
    cases holds with
    | ofPar r => exact .ofPar (le _ _ r)
    | ofSum r => exact .ofSum (le _ _ r)
    | flatten inner left right => exact .flatten (le _ _ inner) (le _ _ left) (le _ _ right)

/-- **The raw laws preserve formation and sort.** -/
theorem rawLaws_sound : signature.LawsSound rawLaws := by
  intro R sound a b holds
  cases holds with
  | ofPar r =>
      obtain ⟨-, formedP, formedQ⟩ := sound _ _ r
      exact ⟨rfl, .ofPar formedP, .ofPar formedQ⟩
  | ofSum r =>
      obtain ⟨-, formedP, formedQ⟩ := sound _ _ r
      exact ⟨rfl, .ofSum formedP, .ofSum formedQ⟩
  | flatten _ left right =>
      exact ⟨rfl, (sound _ _ left).2.1, (sound _ _ right).2.1⟩

/-- **The bridge for the fragment**: on raw judgments, the guarded conversion of two formed terms of
one sort is their fibred conversion. -/
theorem bridge {s : CSort} {x y : signature.Carrier s} :
    Mettapedia.Logic.Relation.Guarded.GuardedConversion (signature.extrinsic rawLaws) (s, x.1) (s, y.1) ↔
      Conversion (signature.declaration (signature.induced rawLaws)) s x y :=
  Signature.bridge rawLaws_sound

/-- Formation in the guarded conversion is formation by declaration. -/
theorem formed_iff {a : CSort × Pattern} :
    Mettapedia.Logic.Relation.Guarded.Formed (signature.extrinsic rawLaws) a ↔ Formed a.1 a.2 :=
  Signature.formed_iff rawLaws_sound

/-! ## Axiom audit -/

#print axioms elements_follow_declaration
#print axioms threads_invariant
#print axioms flatten_conv
#print axioms kind_flattening_identifies
#print axioms not_formed_mixed
#print axioms carrier_flattening_keeps_apart
#print axioms rawLaws_sound
#print axioms bridge

end Mettapedia.GSLT.LanguageDef.FormationFibred.TypedCarriers
