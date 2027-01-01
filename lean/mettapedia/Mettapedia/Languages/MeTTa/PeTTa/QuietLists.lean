module

public import Mettapedia.Languages.MeTTa.PeTTa.QuietCalls
public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietPolicy

/-!
# PeTTa combinators with inline bodies and first-class functions

An inline body runs in the caller's error scope. The function-value
forms of `map-atom`, `filter-atom` and `foldl-atom` open a recovery scope
after operand and arity checks. An error in one alternative leaves its
siblings available. The list-library operations `maplist` and `foldl`
invoke their supplied function directly and propagate its failures.

A callback describes its alternatives in execution order. Each path
may emit effects before its own answers, fault or pause. The finite-path
specialization proves the exact occurrence lists using the established
PeTTa error-scope interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.QuietLists

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.ConstraintTypes (Trace)

variable {W A B F E : Type}

open Quiet (Run Policy Stop)
open DispatchErrorScope (Path)

/-- The choice is fixed by the syntactic role of the supplied expression,
independently of its eventual implementation as a closure. -/
inductive Form where
  | inlineBody
  | functionValue
  | libraryCall
  deriving DecidableEq, Repr

def Form.policy : Form → Policy
  | .inlineBody | .libraryCall => .direct
  | .functionValue => .eachScope

/-- Preflight is kept outside the per-alternative recovery scope. -/
def applyAt (form : Form) (prepare : A → Run W F E) (body : W → List (Run B F E))
    (x : A) : Run B F E :=
  Quiet.call form.policy (prepare x) body

/-- Successful dispatch at the current item. -/
def item (form : Form) (body : A → List (Run B F E)) (x : A) : Run B F E :=
  Quiet.invoke form.policy (body x)

theorem supplied (form : Form) (body : A → List (Run B F E)) (x : A) :
    applyAt form Quiet.yields body x = item form body x := Quiet.call_entered ..

theorem checked_first (form : Form) (prepare : A → Run W F E) (body : W → List (Run B F E))
    (x : A) (f : F) (failed : prepare x = .fault (.raised f)) :
    applyAt form prepare body x = .fault (.raised f) := by
  rw [applyAt, failed]
  rfl

theorem inline_iff (body : A → List (Run B F E)) (x : A) :
    item .functionValue body x = item .inlineBody body x ↔
      Quiet.raised? (item .inlineBody body x) = none :=
  Quiet.erase_handler_iff .eachScope (by decide) _

def mapAtom (form : Form) (f : A → List (Run B F E)) (xs : List A) : Run (List B) F E :=
  Quiet.mapAll (item form f) xs

/-- Function-first list traversal makes a direct library call. -/
def maplist (f : A → List (Run B F E)) (xs : List A) : Run (List B) F E :=
  mapAtom .libraryCall f xs

def predicate (x : Atom) : Bool := x == Effects.boolean true

def filterAtom (form : Form) (f : A → List (Run Atom F E)) (xs : List A) : Run (List A) F E :=
  Quiet.filterAll predicate (item form f) xs

def foldAtom (form : Form) (f : B → A → List (Run B F E)) (xs : List A) (initial : B) : Run B F E :=
  Quiet.foldAll (fun acc => item form (f acc)) xs initial

/-- Function-first foldl supplies the element before the accumulator
and uses an ordinary direct call. -/
def foldl (f : A → B → List (Run B F E)) (xs : List A) (initial : B) : Run B F E :=
  foldAtom .libraryCall (fun acc x => f x acc) xs initial

theorem maplist_clean (f : A → List (Run B F E)) (xs : List A)
    (clean : ∀ a ∈ xs, Quiet.raised? (Quiet.chain (f a)) = none) :
    mapAtom .functionValue f xs = maplist f xs :=
  (Quiet.traverse_clean .eachScope f (fun _ => false) xs clean).1

theorem foldl_clean (f : A → B → List (Run B F E)) (xs : List A) (initial : B)
    (clean : ∀ a ∈ xs, ∀ b, Quiet.raised? (Quiet.chain (f a b)) = none) :
    foldAtom .functionValue (fun b a => f a b) xs initial = foldl f xs initial :=
  Quiet.fold_clean .eachScope (fun b a => f a b) xs initial clean

theorem erase_map_filter (f : A → List (Run Atom F E)) (xs : List A)
    (clean : ∀ a ∈ xs, Quiet.raised? (Quiet.chain (f a)) = none) :
    mapAtom .functionValue f xs = mapAtom .inlineBody f xs ∧
    filterAtom .functionValue f xs = filterAtom .inlineBody f xs :=
  Quiet.traverse_clean .eachScope f predicate xs clean

theorem erase_fold (f : B → A → List (Run B F E)) (xs : List A) (initial : B)
    (clean : ∀ a ∈ xs, ∀ b, Quiet.raised? (Quiet.chain (f b a)) = none) :
    foldAtom .functionValue f xs initial = foldAtom .inlineBody f xs initial :=
  Quiet.fold_clean .eachScope f xs initial clean

/-- One successful return before an exception is a sufficient witness for
the filter, including its effect trace. -/
theorem first_true (f : A → List (Run Atom F E)) (x : A)
    (seen : ∃ v ∈ (Quiet.cutoff (f x)).answers, predicate v = true) :
    Quiet.hit predicate (item .functionValue f x) = Quiet.hit predicate (Quiet.cutoff (f x)) :=
  Quiet.predicate_agrees _ _ seen

theorem one_visit (form : Form) (f : A → List (Run Atom F E)) (xs : List A)
    (ready : ∀ x ∈ xs, (item form f x).answers.any predicate = true ∨
      (item form f x).terminalFault = none) :
    (filterAtom form f xs).effects =
      xs.flatMap (fun x => (Quiet.probe predicate (item form f x)).effects) :=
  (Quiet.filter_complete _ _ _ ready).2.2

/-! ## Finite path semantics -/

def each (E : Type) (xs : List (Path B F)) : List (Run B F E) :=
  xs.map (QuietCalls.pathRun E)

theorem ends (E : Type) (xs : List (Path B F)) :
    (Quiet.perBranch (each E xs)).terminalFault = none := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | raise => exact ih
    | answer => exact ih

theorem map_occurrences (E : Type) (f : A → List (Path B F)) (xs : List A) :
    (mapAtom .functionValue (fun a => each E (f a)) xs).answers =
      Quiet.products (fun a => DispatchErrorScope.recoverList (f a)) xs := by
  have ready := Quiet.map_complete (fun a => Quiet.perBranch (each E (f a))) xs
    (fun a _ => ends E (f a))
  have occurrence (a : A) : (Quiet.perBranch (each E (f a))).answers =
      DispatchErrorScope.recoverList (f a) := QuietCalls.read_path_word ..
  exact ready.2.trans (by simp only [occurrence])

theorem filter_occurrences (E : Type) (f : A → List (Path Atom F)) (xs : List A) :
    (filterAtom .functionValue (fun a => each E (f a)) xs).answers =
      [xs.filter fun a => (DispatchErrorScope.recoverList (f a)).any predicate] := by
  have ready := Quiet.filter_complete predicate (fun a => Quiet.perBranch (each E (f a))) xs
    (fun a _ => .inr (ends E (f a)))
  have occurrence (a : A) : (Quiet.perBranch (each E (f a))).answers =
      DispatchErrorScope.recoverList (f a) := QuietCalls.read_path_word ..
  exact ready.2.1.trans (by simp only [occurrence])

theorem fold_occurrences (E : Type) (f : B → A → List (Path B F)) (xs : List A) (initial : B) :
    (foldAtom .functionValue (fun b a => each E (f b a)) xs initial).answers =
      Quiet.thread (fun b a => DispatchErrorScope.recoverList (f b a)) xs initial := by
  have ready := Quiet.fold_complete (fun b a => Quiet.perBranch (each E (f b a))) xs initial
    (fun a _ b => ends E (f b a))
  have occurrence (b : B) (a : A) : (Quiet.perBranch (each E (f b a))).answers =
      DispatchErrorScope.recoverList (f b a) := QuietCalls.read_path_word ..
  exact ready.2.trans (by simp only [occurrence])

namespace Controls

abbrev Reply (V : Type) := Run V Effects.Fault Nat

def decideItem (x : Nat) : List (Reply Atom) :=
  if x = 0 then [.effect x (.fault (.raised .zeroDivisor))]
  else [.effect x (Quiet.yields (Effects.boolean true))]

/-- Inline and passed functions can give different results and can visit
different items. Both preserve the write at the failing item. -/
theorem filter_boundary :
    filterAtom .inlineBody decideItem [1,0,2] =
      .effect 1 (.effect 0 (.fault (.raised .zeroDivisor))) ∧
    filterAtom .functionValue decideItem [1,0,2] =
      .effect 1 (.effect 0 (.effect 2 (Quiet.yields [1,2]))) := by
  exact ⟨rfl, rfl⟩

theorem map_boundary :
    mapAtom .inlineBody decideItem [1,0,2] =
      .effect 1 (.effect 0 (.fault (.raised .zeroDivisor))) ∧
    mapAtom .functionValue decideItem [1,0,2] = .effect 1 (.effect 0 .done) := by
  exact ⟨rfl, rfl⟩

def update (b x : Nat) : List (Reply Nat) :=
  if x = 0 then [.effect x (.fault (.raised .zeroDivisor))]
  else [.effect x (Quiet.yields (b+x))]

theorem fold_boundary :
    foldAtom .inlineBody update [1,0,2] 12 =
      .effect 1 (.effect 0 (.fault (.raised .zeroDivisor))) ∧
    foldAtom .functionValue update [1,0,2] 12 = .effect 1 (.effect 0 .done) := by
  exact ⟨rfl, rfl⟩

theorem direct_library_errors :
    maplist decideItem [1,0,2] ≠ mapAtom .functionValue decideItem [1,0,2] ∧
      foldl (fun x b => update b x) [1,0,2] 12 ≠ foldAtom .functionValue update [1,0,2] 12 := by
  constructor <;> intro eq <;> cases eq

def predicatePaths (_ : Nat) : List (Reply Atom) := [
  .effect 1 (Quiet.yields (Effects.boolean false)),
  .effect 2 (.fault (.raised .zeroDivisor)),
  .effect 3 (Quiet.yields (Effects.boolean true)),
  .effect 4 (Quiet.yields (Effects.boolean true))]

/-- The last effect would be observable in a full traversal. A successful
filter asks only through the first true result. -/
theorem early_stop :
    filterAtom .functionValue predicatePaths [7] =
      .effect 1 (.effect 2 (.effect 3 (Quiet.yields [7]))) ∧
    Quiet.filterAll predicate (fun x => Quiet.cutoff (predicatePaths x)) [7] =
      .effect 1 (.effect 2 (Quiet.yields [])) := by
  exact ⟨rfl, rfl⟩

theorem duplicated_product :
    let twice : Nat → List (Reply Nat) := fun x => [Quiet.yields x, Quiet.yields x]
    (mapAtom .functionValue twice [1,2]).answers = [[1,2],[1,2],[1,2],[1,2]] := by
  rfl

theorem pause_not_false :
    let t : Nat → List (Reply Atom) := fun _ => [.fault .pending]
    Quiet.report (filterAtom .functionValue t [7]) = .more [] := rfl

theorem fold_argument_order :
    let digit : Nat → Nat → List (Reply Nat) := fun b x => [Quiet.yields (10*b+x)]
    (foldAtom .functionValue digit [1,2] 0).answers = [12] ∧
      (foldl digit [1,2] 0).answers = [30] := by
  exact ⟨rfl, rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.QuietLists
