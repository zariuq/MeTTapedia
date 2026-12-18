module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaCorrespondence

/-!
# Reduction in a retained or changing equation environment

For root rewriting, each choice enters the body as the next request.
The environment is supplied at each call. Keeping it fixed gives the
read-only interpretation of an equation snapshot. A path records which
occurrences were entered. A successful visit that ends at a term with
no applicable equation returns that term. A bounded search can also
leave unfinished paths.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Reduction

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Presentation
open Interpretation

/-- A definition in the selected space, before assigning its occurrence. -/
structure Definition where
  head : Pattern
  code : Pattern

variable {R D K : Type} (idOf : R × Nat ↪ String)

def read (environment : Environment R Definition D K) (head : String) : List Entry :=
  (environment.lookup head).entries.map fun (id, e) =>
    ⟨e.head, key idOf id, e.code⟩

abbrev Library := Pattern → List Entry

def library (head : Pattern → String) (env : Environment R Definition D K) : Library :=
  fun q => read idOf env (head q)

/-- History-dependent lookup. A history is in reverse chronological order. -/
abbrev Lookup := List Pattern → Library

def constant (lib : Library) : Lookup := fun _ => lib

def applicable (env : Lookup) (path : List Pattern) (q : Pattern) : List Entry :=
  (env path q).filter fun e => Frame.agrees e.head q

inductive State where
  | request (path : List Pattern) (subject : Pattern)
  | entered (path : List Pattern) (site body : Pattern)

def resume : State → List Pattern × Pattern
  | .request h q => (h, q)
  | .entered h i b => (i :: h, b)

/-- A compiled response leaves a body to activate. Activation itself
does not inspect the current space or read the equation again. -/
inductive Execute (env : Lookup) (select : Nat → Bool) : State → State → Prop where
  | invoke {h q i b proof}
      (step : ScopedContexts.fires .presentation select
        (ScopedContexts.compile (visible (env h q)) language)
        (call q) proof (enter i b)) :
      Execute env select (.request h q) (.entered h i b)
  | activate (h i b) : Execute env select (.entered h i b) (.request (i :: h) b)

def State.expression : State → Pattern
  | .request _ q => call q
  | .entered _ i b => enter i b

/-- All generated successors of an encoded state are accounted for.
In particular administrative activation has one successor, regardless
of which table is visible when it runs. -/
theorem issued_iff (env : Lookup) (select : Nat → Bool) (x : State) (t : Pattern) :
    (∃ w, ScopedContexts.fires .presentation select
       (ScopedContexts.compile (visible (env (resume x).1 (resume x).2)) language)
       x.expression w t) ↔
      ∃ y, Execute env select x y ∧ y.expression = t := by
  cases x with
  | request h q =>
    constructor
    · rintro ⟨w, step⟩
      obtain ⟨e, _, _, _, rfl⟩ := (fires_iff (env h q) select q t w).mp step
      exact ⟨_, .invoke step, rfl⟩
    · rintro ⟨y, step, rfl⟩
      cases step with
      | invoke proof => exact ⟨_, proof⟩
  | entered h i b =>
    constructor
    · rintro ⟨w, step⟩
      obtain ⟨_, rfl⟩ := (activation_iff (env (i :: h) b) select i b t w).mp step
      exact ⟨_, .activate .., rfl⟩
    · rintro ⟨y, step, rfl⟩
      cases step
      exact ⟨_, (activation_iff (env (i :: h) b) select i b (call b) _).mpr ⟨rfl, rfl⟩⟩

/-- A source step reads the occurrence directly, without compiled code. -/
inductive Contracts (env : Lookup) :
    List Pattern × Pattern → List Pattern × Pattern → Prop where
  | use {h q e} (live : e ∈ env h q) (fits : Pattern.AlphaEquiv e.head q) :
      Contracts env (h, q) (e.site :: h, e.code)

variable {env : Lookup} {select : Nat → Bool}
open Relation

theorem forward {x y} (step : Contracts env x y) (select : Nat → Bool) :
    ReflTransGen (Execute env select) (.request x.1 x.2) (.request y.1 y.2) := by
  cases step with
  | @use h q e live fits =>
    exact (ReflTransGen.single (.invoke ((fires_iff (env h q) select q (enter e.site e.code) (witness q e.site e.code)).mpr
      ⟨e, live, fits, rfl, rfl⟩))).tail (.activate ..)

theorem reflect {s t} (step : Execute env select s t) :
    ReflTransGen (Contracts env) (resume s) (resume t) := by
  cases step with
  | activate => exact .refl
  | invoke run =>
    obtain ⟨e, live, fits, _, same⟩ := (fires_iff ..).mp run
    simp only [Presentation.enter, Pattern.apply.injEq, List.cons.injEq, true_and, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .single (.use live fits)

theorem runs_iff (select : Nat → Bool) (x y : List Pattern × Pattern) :
    ReflTransGen (Execute env select) (.request x.1 x.2) (.request y.1 y.2) ↔
      ReflTransGen (Contracts env) x y := by
  constructor
  · intro run
    suffices ∀ {s t}, ReflTransGen (Execute env select) s t →
        ReflTransGen (Contracts env) (resume s) (resume t) from this run
    intro s t steps
    induction steps with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans (reflect step)
  · intro run
    induction run with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans (forward step select)

theorem no_match_iff (env : Lookup) (select : Nat → Bool) (h : List Pattern) (q : Pattern) :
    applicable env h q = [] ↔ ¬ ∃ t, Execute env select (.request h q) t := by
  rw [applicable, List.filter_eq_nil_iff]
  constructor
  · rintro empty ⟨t, step⟩
    cases step with
    | invoke run =>
      obtain ⟨e, live, fits, _, _⟩ := (fires_iff ..).mp run
      exact empty e live (Frame.agrees_iff.mpr fits)
  · intro dead e live fits
    exact dead ⟨_, .invoke ((fires_iff (env h q) select q (enter e.site e.code)
      (witness q e.site e.code)).mpr ⟨e, live, Frame.agrees_iff.mp fits, rfl, rfl⟩)⟩

inductive Result where
  | returned (path : List Pattern) (value : Pattern)
  | pending (path : List Pattern) (subject : Pattern)
  deriving DecidableEq

def search (env : Lookup) : Nat → List Pattern → Pattern → List Result
  | 0, h, q => [.pending h q]
  | fuel + 1, h, q =>
    let entries := applicable env h q
    if entries.isEmpty then [.returned h q]
    else entries.flatMap fun e => search env fuel (e.site :: h) e.code

/-- Read the reply of the declared premise through the very same
schematic reducer that enters its conclusion. -/
def destinations (entries : List Entry) (q : Pattern) : List (Pattern × Pattern) :=
  (replies entries q).filterMap fun bs => do
    let .apply "Enter" [i, b] ← ruleReduct? invoke bs .schematic | none
    return (i, b)

theorem destinations_eq (entries : List Entry) (q : Pattern) :
    destinations entries q =
      (entries.filter fun e => Frame.agrees e.head q).map fun e => (e.site, e.code) := by
  rw [destinations, replies_eq]
  generalize entries.filter _ = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.filterMap_cons, finish, ih]
    rfl

/-- Bounded evaluation by the premise answers, including the boundary
at which further work is needed. -/
def evaluate (env : Lookup) : Nat → List Pattern → Pattern → List Result
  | 0, h, q => [.pending h q]
  | fuel + 1, h, q =>
    match destinations (env h q) q with
    | [] => [.returned h q]
    | first :: rest =>
      (first :: rest).flatMap fun (i,b) => evaluate env fuel (i :: h) b

/-- Equality as lists, retaining order, duplicates and unfinished paths. -/
theorem evaluate_eq (env : Lookup) (fuel : Nat) (h : List Pattern) (q : Pattern) :
    evaluate env fuel h q = search env fuel h q := by
  induction fuel generalizing h q with
  | zero => rfl
  | succ fuel ih =>
    rw [evaluate, search, destinations_eq, applicable]
    cases (env h q).filter (fun e => Frame.agrees e.head q) with
    | nil => rfl
    | cons e rest =>
      simp [List.flatMap_map, ih]

theorem retained_search {w u : World R Definition D K} (change : Extends w u)
    (head : Pattern → String) (fuel : Nat) (h : List Pattern) (q : Pattern) :
    search (constant (library idOf head (w.retain.read u.spaces))) fuel h q =
      search (constant (library idOf head w.current)) fuel h q := by
  rw [historical change]

theorem returned_sound {fuel : Nat} {h p : List Pattern} {q v : Pattern}
    (found : Result.returned p v ∈ search env fuel h q) :
    ReflTransGen (Contracts env) (h,q) (p,v) ∧ applicable env p v = [] := by
  induction fuel generalizing h q with
  | zero => simp [search] at found
  | succ fuel ih =>
    rw [search] at found
    split at found
    · rename_i empty
      simp only [List.mem_singleton, Result.returned.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨.refl, List.isEmpty_iff.mp empty⟩
    · obtain ⟨e, mem, later⟩ := List.mem_flatMap.mp found
      obtain ⟨alive, eq⟩ := List.mem_filter.mp mem
      obtain ⟨path, last⟩ := ih later
      exact ⟨path.head (.use alive (Frame.agrees_iff.mp eq)), last⟩

theorem returned_complete {x : List Pattern × Pattern} {p : List Pattern} {v : Pattern}
    (path : ReflTransGen (Contracts env) x (p,v)) (last : applicable env p v = []) :
    ∃ fuel, Result.returned p v ∈ search env fuel x.1 x.2 := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨1, by simp [search, last]⟩
  | head step _ ih =>
    cases step with
    | @use h q e live fits =>
      have mem : e ∈ applicable env h q := List.mem_filter.mpr ⟨live, Frame.agrees_iff.mpr fits⟩
      obtain ⟨fuel, outcome⟩ := ih
      refine ⟨fuel + 1, ?_⟩
      rw [search]
      dsimp only
      split
      · rename_i empty
        rw [List.isEmpty_iff.mp empty] at mem
        contradiction
      · exact List.mem_flatMap.mpr ⟨e, mem, outcome⟩

/-- Finite successful branches, with their entire occurrence history.
No termination or search-order assumption is needed. -/
theorem returned_iff (select : Nat → Bool) (q v : Pattern) (p : List Pattern) :
    (∃ fuel, Result.returned p v ∈ search env fuel [] q) ↔
      ReflTransGen (Execute env select) (.request [] q) (.request p v) ∧
        ¬ ∃ t, Execute env select (.request p v) t := by
  rw [← no_match_iff]
  have paths := runs_iff (env := env) select ([],q) (p,v)
  constructor
  · rintro ⟨fuel, found⟩
    obtain ⟨run, last⟩ := returned_sound found
    exact ⟨paths.mpr run, last⟩
  · rintro ⟨run, last⟩
    exact returned_complete (paths.mp run) last

theorem pending_sound {fuel : Nat} {h p : List Pattern} {q v : Pattern}
    (found : Result.pending p v ∈ search env fuel h q) :
    ReflTransGen (Contracts env) (h,q) (p,v) ∧ p.length = h.length + fuel := by
  induction fuel generalizing h q with
  | zero =>
    simp [search] at found
    obtain ⟨rfl, rfl⟩ := found
    exact ⟨.refl, rfl⟩
  | succ fuel ih =>
    rw [search] at found
    split at found
    · simp at found
    · obtain ⟨e, mem, later⟩ := List.mem_flatMap.mp found
      obtain ⟨alive, eq⟩ := List.mem_filter.mp mem
      obtain ⟨path, len⟩ := ih later
      simp only [List.length_cons] at len
      exact ⟨path.head (.use alive (Frame.agrees_iff.mp eq)), by omega⟩

namespace Examples

open Mettapedia.Machines.Cursor.StampedSnapshots

def atom (name : String) := Pattern.apply name []
def label : Unit × Nat ↪ String :=
  ⟨fun i => toString i.2, fun ⟨_,i⟩ ⟨_,j⟩ same => by
    have eq : i = j := Nat.repr_injective same
    cases eq
    rfl⟩

def original : World Unit Definition Unit Unit :=
  ⟨⟨fun _ => [()], fun _ => (), ()⟩, fun _ =>
    add (add empty ⟨atom "color", atom "shade"⟩) ⟨atom "shade", atom "red"⟩⟩

def changed : World Unit Definition Unit Unit :=
  {original with
    spaces := fun r => add (add (remove (remove (original.spaces r) 0) 1) ⟨atom "color", atom "blue"⟩)
      ⟨atom "shade", atom "green"⟩}

def allHeads (_ : Pattern) := "self"
def past := library label allHeads (original.retain.read changed.spaces)
def now := library label allHeads changed.current

/-- Two edits change both live calls, but a retained call can still
follow both steps of the old chain, with its old occurrence identities. -/
theorem colors :
    search (constant past) 3 [] (atom "color") =
      [.returned [key label ((), 1), key label ((), 0)] (atom "red")] ∧
    search (constant now) 3 [] (atom "color") =
      [.returned [key label ((), 2)] (atom "blue")] ∧
    search (constant now) 3 [] (atom "shade") =
      [.returned [key label ((), 3)] (atom "green")] ∧
    search (fun h => if h.isEmpty then past else now) 3 [] (atom "color") =
      [.returned [key label ((), 3), key label ((), 0)] (atom "green")] := by
  exact ⟨by rfl, by rfl, by rfl, by rfl⟩

end Examples
end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Reduction
