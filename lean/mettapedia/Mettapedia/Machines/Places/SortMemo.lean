module

public import Mettapedia.Machines.Places.SortSpelling
public import Mettapedia.Machines.LiveRegionAdmission

/-!
# Which computed sorts may be remembered as pure syntax?

A call can depend on the language and the local environment, consume
work or decline. Each argument is examined at its own binder depth.
The state can include all of these resources. A success with no calls
changes none of them. The converse uses an interpretation that declines
the first application, including an application inside a term index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.TypeTheory Mettapedia.TypeTheory.IndexedPolynomial
open Cursor Cursor.LiveAdmission

variable {N State Key : Type}

abbrev Apply (N State : Type) := Nat → Row N → State → Option (Tree N × State)

mutual
  def evaluate (call : Apply N State) (d : Nat) (s : State) :
      Tree N → Option (Tree N × State)
    | .idx i => some (.idx i, s)
    | .node h xs => do
      let (ys, s') ← evaluateRow call d s xs
      if isCall h then call d ys s' else some (.node h ys, s')

  def evaluateRow (call : Apply N State) (d : Nat) (s : State) :
      Row N → Option (Row N × State)
    | .nil => some (.nil, s)
    | .cons n x xs => do
      let (y, t) ← evaluate call (d+n) s x
      let (ys, u) ← evaluateRow call d t xs
      some (.cons n y ys, u)
end

mutual
  theorem pure_eval (call : Apply N State) (d : Nat) (s : State) :
      ∀ t : Tree N, hasCall t = false → evaluate call d s t = some (t, s)
    | .idx _, _ => rfl
    | .node h xs, ok => by
      obtain ⟨head, rest⟩ := Bool.or_eq_false_iff.mp ok
      simp [evaluate, pure_row call d s xs rest, head]

  theorem pure_row (call : Apply N State) (d : Nat) (s : State) :
      ∀ xs : Row N, calls xs = false → evaluateRow call d s xs = some (xs, s)
    | .nil, _ => rfl
    | .cons n x xs, ok => by
      obtain ⟨head, rest⟩ := Bool.or_eq_false_iff.mp ok
      simp [evaluateRow, pure_eval call (d+n) s x head, pure_row call d s xs rest]
end

def stop : Apply N State := fun _ _ _ => none

mutual
  theorem stop_call (d : Nat) (s : State) :
      ∀ t : Tree N, hasCall t = true → evaluate stop d s t = none
    | .idx _, ok => by contradiction
    | .node h xs, ok => by
      rw [hasCall, Bool.or_eq_true] at ok
      rcases ok with head | rest
      · rw [evaluate]
        cases evaluateRow stop d s xs <;> simp [head, stop]
      · simp [evaluate, stop_row d s xs rest]

  theorem stop_row (d : Nat) (s : State) :
      ∀ xs : Row N, calls xs = true → evaluateRow stop d s xs = none
    | .nil, ok => by contradiction
    | .cons n x xs, ok => by
      cases h : hasCall x with
      | true => simp [evaluateRow, stop_call (d+n) s x h]
      | false =>
        have rest : calls xs = true := by simpa [calls, h] using ok
        simp [evaluateRow, pure_eval stop (d+n) s x h, stop_row d s xs rest]
end

/-- The fully evaluated expression is put into its sort spelling. -/
def compute (call : Apply N State) (d : Nat) (s : State) (t : Tree N) :=
  (evaluate call d s t).map fun result => (form result.1, result.2)

/-- The widest unconditional success region for arbitrary application
services, even if the spelling function ignores some of their outputs. -/
theorem reuse_iff (d : Nat) (s : State) (t proposed : Tree N) :
    (∀ call : Apply N State, compute call d s t = some (proposed, s)) ↔
      hasCall t = false ∧ form t = proposed := by
  constructor
  · intro always
    have answer := always stop
    cases h : hasCall t with
    | true => simp [compute, stop_call d s t h] at answer
    | false =>
      refine ⟨rfl, ?_⟩
      simpa [compute, pure_eval stop d s t h] using answer
  · rintro ⟨noCall, rfl⟩ call
    simp [compute, pure_eval call d s t noCall]

theorem both_keys (call : Apply N State) (d : Nat) (s : State) (t : Tree N)
    (ready : hasCall t = false) :
    compute call d s t = some (form t, s) ∧
      compute call d s (form t) = some (form t, s) :=
  ⟨(reuse_iff _ _ _ _).mpr ⟨ready, rfl⟩ _,
    (reuse_iff _ _ _ _).mpr ⟨(form_calls t).trans ready, idempotent _⟩ _⟩

/-- A partial table of completed computations. Arbitrary entries may
be dropped. Only unconditional answers are stored by this worker. -/
def Accurate (resolve : Key → Tree N) (rows : Key → Option (Tree N)) :=
  ∀ key result, rows key = some result → hasCall (resolve key) = false ∧ form (resolve key) = result

variable [DecidableEq Key]

theorem install (resolve : Key → Tree N) (rows : Key → Option (Tree N))
    (valid : Accurate resolve rows) (first second : Key)
    (pureKey : hasCall (resolve first) = false) (normal : resolve second = form (resolve first)) :
    Accurate resolve (Function.update (Function.update rows first (some (resolve second)))
      second (some (resolve second))) := by
  intro key result hit
  by_cases a : key = second
  · subst key
    simp at hit
    subst result
    exact ⟨by rw [normal, form_calls, pureKey], by rw [normal, idempotent]⟩
  rw [Function.update_of_ne a] at hit
  by_cases b : key = first
  · subst key
    simp at hit
    exact ⟨pureKey, normal.symm.trans hit⟩
  · rw [Function.update_of_ne b] at hit
    exact valid _ _ hit

omit [DecidableEq Key] in
theorem evict {resolve : Key → Tree N} {before after : Key → Option (Tree N)}
    (valid : Accurate resolve before)
    (retained : ∀ i r, after i = some r → before i = some r) :
    Accurate resolve after :=
  fun i r hit => valid i r (retained i r hit)

abbrev protocol (N Key : Type) : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := Key × Nat
  Position _ := Option (Tree N)
  next _ _ := ()

def reference (resolve : Key → Tree N) (call : Apply N State) : Provider (protocol N Key) where
  State _ _ := State
  step s request :=
    match compute call request.2 s (resolve request.1) with
    | none => ⟨none, s⟩
    | some (t, u) => ⟨some t, u⟩

def worker (resolve : Key → Tree N) (call : Apply N State)
    (rows : Key → Option (Tree N)) (valid : Accurate resolve rows) :
    PartialWorker (reference resolve call) where
  attempt s request := (rows request.1).map fun t => ⟨some t, s⟩
  correct := by
    intro base index s request result accepted
    change State at s
    change Key × Nat at request
    obtain ⟨t, hit, rfl⟩ := Option.map_eq_some_iff.mp accepted
    have eq := (reuse_iff request.2 s _ _).mpr (valid _ _ hit) call
    simp only [reference]
    rw [eq]

namespace Controls

def plain : Tree Nat := .node (.bare 5) .nil
def applied : Tree Nat := .node (.nullary 5) .nil

def atIndex (i : Tree Nat) : Tree Nat := .node (.family 0) (.cons 0 i .nil)

theorem index_is_data : Same applied plain ∧ ¬ Same (atIndex applied) (atIndex plain) := by
  refine ⟨.name _, fun h => ?_⟩
  have wrong := h.exact
  simp [form, atIndex, through, spell, applied, plain] at wrong

def product (d : Nat) (u v : Tree Nat) : Tree Nat :=
  .node .pi (.cons 0 u (.cons d v .nil))

theorem must_bind :
    Same (product 1 plain applied) (product 1 applied plain) ∧
    ¬ Same (product 0 plain applied) (product 0 applied plain) := by
  refine ⟨(form_iff _ _).mp rfl, fun h => ?_⟩
  have wrong := h.exact
  simp [form, product, scope, through, spell, applied, plain] at wrong

theorem call_under_index :
    compute stop 0 11 (atIndex (.node .apply (.cons 0 plain .nil))) = none := by
  rw [compute, stop_call _ _ _ rfl]
  rfl

end Controls

end Mettapedia.Machines.SortSpelling
