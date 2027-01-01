module

public import Mettapedia.Machines.GuardClassification
public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations
public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-!
# Grouped guards in higher-order answer search

The source tests a subject against an ordered list of exclusions with
one failure action. The compiled equation reads a finite discriminator
and evaluates the remaining guards. Only pure completed comparisons
can be grouped. The continuations can issue further questions, bind
answers, test absence, collect or take the first answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardBitmap

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

variable {Tag : Type} {V : Type} {Q R : Type}

namespace Rigid

/-- Distinguish the literal from an ordinary nullary constructor.
The arity and the binding depth of every field remain part of the term. -/
abbrev Tree (Tag : Type) := Term (Scalar ⊕ Tag)

def syntaxOf : Key Tag → Tree Tag
  | .number none i => .node (.inl i) .nil
  | .number (some t) i => .node (.inr t) (.cons 0 (.node (.inl i) .nil) .nil)
  | .nullary t => .node (.inr t) .nil

def inspect : Tree Tag → Option (Key Tag)
  | .node (.inl i) .nil => some (.number none i)
  | .node (.inr t) .nil => some (.nullary t)
  | .node (.inr t) (.cons 0 (.node (.inl i) .nil) .nil) => some (.number (some t) i)
  | _ => none

theorem inspect_iff (t : Tree Tag) (k : Key Tag) :
    inspect t = some k ↔ t = syntaxOf k := by
  constructor
  · intro h
    unfold inspect at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    cases k with
    | number wrap i => cases wrap <;> rfl
    | nullary => rfl

theorem lawful [DecidableEq (Tree Tag)] :
    Recognizes (inspect (Tag := Tag)) (fun a b => decide (a = b)) := by
  intro x y k matchY
  rw [decide_eq_true_eq,inspect_iff, (inspect_iff ..).mp matchY]

theorem binding_is_observable (t : Tag) (i : Scalar) :
    inspect (.node (.inr t) (.cons 1 (.node (.inl i) .nil) .nil)) = none ∧
    inspect (syntaxOf (.number (some t) i)) = some (.number (some t) i) ∧
    inspect (syntaxOf (.number (some t) i)) ≠ some (.number none i) := by
  refine ⟨rfl,rfl,?_⟩
  intro impossible
  cases impossible

end Rigid

namespace Selection

def source (eq : V → V → Bool) (x : V)
    (miss pass : Clause Q R) : List V → Clause Q R
  | [] => pass
  | y :: ys => if eq x y then miss else source eq x miss pass ys

variable (view : V → Option (Key Tag)) (eq : V → V → Bool)

def indexed [DecidableEq Tag] (x : V) (miss pass : Code Q R) (tests : Group V Tag) : Code Q R :=
  if rejects view eq tests x then miss else pass

theorem source_all (x : V) (miss pass : Clause Q R) (tests : List V) :
    source eq x miss pass tests =
      if tests.any (eq x) then miss else pass := by
  induction tests with
  | nil => rfl
  | cons y ys ih => cases h : eq x y <;> simp [source,h,ih]

variable [DecidableEq Tag]

theorem compiled (ok : Recognizes view eq) (x : V) (miss pass : Clause Q R)
    (tests : List V) :
    indexed view eq x (translate miss) (translate pass) (group view tests) =
      translate (source eq x miss pass tests) := by
  rw [indexed,exact_group _ _ ok,source_all]
  cases tests.any (eq x) <;> rfl

theorem under_binder (ok : Recognizes view eq) (x : V) (miss pass : Clause Q R)
    (tests : List V) (o : Order) (answers : Replies Q R) :
    (indexed view eq x (translate miss) (translate pass) (group view tests)).eval o answers =
      (source eq x miss pass tests).read o answers := by
  rw [compiled _ _ ok,translate_correct]

theorem all_reports (ok : Recognizes view eq) (x : Q → V)
    (miss pass : Definition Q R) (tests : Q → List V) (o : Order) :
    Equations.runs (fun i => indexed view eq (x i) (translate (miss i)) (translate (pass i))
        (group view (tests i))) o =
      Reported (Definition.step (fun i => source eq (x i) (miss i) (pass i) (tests i)) o) := by
  apply congrArg Reported
  funext answers i
  exact under_binder _ _ ok _ _ _ _ _ _

end Selection

end Mettapedia.Machines.GuardBitmap
