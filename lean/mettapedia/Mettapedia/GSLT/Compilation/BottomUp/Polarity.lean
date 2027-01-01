module

public import Mathlib.Data.List.Basic

/-!
# Which changes to a branch escape all Boolean tests?

A wiring gives the locations of the condition and of the values
selected on true and false. A separate bit names the distinguished
constructor of the test. Exchanging the constructor names or the
physical arms interchanges the Boolean outcomes. Doing both leaves
every Boolean test unchanged.

A third answer distinguishes the two policies for a defaulting
conditional. A conditional which retains an undecided test cannot
distinguish them, even on arbitrary finite streams of answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Polarity

variable {I : Type}

@[ext] structure Wiring (I : Type) where
  test : I
  yes : I
  no : I
  testYes : test ≠ yes
  testNo : test ≠ no
  apart : yes ≠ no

structure Plan (I : Type) where
  wires : Wiring I
  reversed : Bool

def Wiring.swap (p : Wiring I) : Wiring I :=
  ⟨p.test,p.no,p.yes,p.testNo,p.testYes,p.apart.symm⟩

def exchangeArms (p : Plan I) : Plan I := ⟨p.wires.swap,p.reversed⟩
def exchangeNames (p : Plan I) : Plan I := ⟨p.wires.swap,!p.reversed⟩

def Wiring.answer (p : Wiring I) (x : I → Bool) : Bool :=
  if x p.test then x p.yes else x p.no

variable [DecidableEq I]

/-- Exactly one true input identifies the arm selected on false. -/
theorem one_true (p : Wiring I) (i : I) :
    p.answer (fun j => decide (j = i)) = decide (p.no = i) := by
  by_cases test : p.test = i
  · subst i
    simp [Wiring.answer,p.testYes.symm,p.testNo.symm]
  · simp [Wiring.answer,test]

/-- Exactly one false input identifies the arm selected on true. -/
theorem one_false (p : Wiring I) (i : I) :
    p.answer (fun j => decide (j ≠ i)) = decide (p.yes ≠ i) := by
  by_cases test : p.test = i
  · subst i
    simp [Wiring.answer,p.testYes.symm,p.testNo.symm]
  · simp [Wiring.answer,test]

theorem booleans_iff (p q : Wiring I) :
    (∀ x, p.answer x = q.answer x) ↔ p = q := by
  refine ⟨fun h => ?_, by rintro rfl; exact fun _ => rfl⟩
  have n := h (fun j => decide (j = q.no))
  rw [one_true,one_true] at n
  have sameNo : p.no = q.no := by simpa using n
  have y := h (fun j => decide (j ≠ q.yes))
  rw [one_false,one_false] at y
  have sameYes : p.yes = q.yes := by simpa using y
  refine Wiring.ext ?_ sameYes sameNo
  by_contra clash
  have probe := h (fun j => decide (j = p.test ∨ j = p.yes))
  simp [Wiring.answer,sameYes,q.testYes,q.apart.symm,
    show q.no ≠ p.test by rw [← sameNo]; exact p.testNo.symm] at probe
  exact clash probe.symm

/-- On an undecided input, the complement arm is physically second.
The position selected by it depends on which symbol the test names. -/
def Plan.other (p : Plan I) : I :=
  if p.reversed then p.wires.yes else p.wires.no

def run {A : Type} (keep : Bool) (p : Plan I) (truth : A → Option Bool)
    (held : I → A → A) (answers : I → List A) : List A :=
  (answers p.wires.test).flatMap fun c =>
    match truth c with
    | some true => answers p.wires.yes
    | some false => answers p.wires.no
    | none => if keep then [held p.wires.test c] else answers p.other

def ground (keep : Bool) (p : Plan I) (x : I → Option Bool) :=
  run keep p id (fun _ c => c) (fun i => [x i])

omit [DecidableEq I] in
theorem on_bool (keep : Bool) (p : Plan I) (x : I → Bool) :
    ground keep p (some ∘ x) = [some (p.wires.answer x)] := by
  cases h : x p.wires.test <;> simp [ground,run,Wiring.answer,h]

def probe (w : Wiring I) (i : I) : Option Bool :=
  if i = w.test then none else some (decide (i = w.yes))

theorem third (p : Plan I) :
    ground false p (probe p.wires) = [some p.reversed] := by
  cases h : p.reversed <;>
    simp [ground,run,probe,Plan.other,h,p.wires.testYes.symm,
      p.wires.testNo.symm,p.wires.apart.symm]

def Same (keep : Bool) (p q : Plan I) :=
  p.wires = q.wires ∧ (keep = true ∨ p.reversed = q.reversed)

omit [DecidableEq I] in
theorem Same.streams {keep : Bool} {p q : Plan I} (h : Same keep p q)
    {A : Type} (truth : A → Option Bool) (held : I → A → A) (answers : I → List A) :
    run keep p truth held answers = run keep q truth held answers := by
  rcases h with ⟨same,rfl | sense⟩
  · simp [run,same]
  · simp [run,Plan.other,same,sense]

/-- Three ground values suffice for all finite streams, including
silence, duplicates and the relative order of answers. -/
theorem complete (keep : Bool) (p q : Plan I) :
    (∀ x, ground keep p x = ground keep q x) ↔ Same keep p q := by
  refine ⟨fun h => ?_,fun h _ => h.streams ..⟩
  have same : p.wires = q.wires := by
    apply (booleans_iff ..).mp
    intro x
    have test := h (some ∘ x)
    simpa only [on_bool,List.cons.injEq,Option.some.injEq,and_true] using test
  refine ⟨same,?_⟩
  cases keep with
  | true => exact .inl rfl
  | false =>
    have diff := h (probe p.wires)
    rw [third,same,third] at diff
    exact .inr (Option.some.inj (List.cons.inj diff).1)

theorem streams_iff (keep : Bool) (p q : Plan I) :
    (∀ (A : Type) (truth : A → Option Bool) (held : I → A → A) (answers : I → List A),
      run keep p truth held answers = run keep q truth held answers) ↔ Same keep p q :=
  ⟨fun h => (complete ..).mp fun x => h _ id (fun _ c => c) (fun i => [x i]),
   fun h _ => h.streams⟩

theorem two_changes (p : Plan I) :
    let both := exchangeArms (exchangeNames p)
    (∃ x, p.wires.answer x ≠ (exchangeArms p).wires.answer x) ∧
    (∃ x, p.wires.answer x ≠ (exchangeNames p).wires.answer x) ∧
    (∀ x, p.wires.answer x = both.wires.answer x) ∧
    (∀ x, ground true p x = ground true both x) ∧
    ground false p (probe p.wires) ≠ ground false both (probe p.wires) := by
  intro both
  have diff : ∃ x, p.wires.answer x ≠ p.wires.swap.answer x := by
    by_contra! h
    exact p.wires.apart (congrArg Wiring.yes ((booleans_iff ..).mp h))
  have same : p.wires = both.wires := rfl
  refine ⟨diff,diff,fun _ => rfl,(complete ..).mpr ⟨same,.inl rfl⟩,?_⟩
  rw [third,same,third]
  change [some p.reversed] ≠ [some (!p.reversed)]
  cases p.reversed <;> decide

end Mettapedia.GSLT.Compilation.BottomUp.Polarity

