module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaLivePublication
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaInvocation
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaElaboration

/-!
# Live lookup, retained worlds and fresh equation instances

An entered call retains the eligible occurrences at its own entry. A
subsequent call consults the live environment unless a saved view was
requested. A view includes the visibility relation, declaration context
and captured knowledge, as well as a cut in each local history.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa

open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage
open Interface.Frames (Frame)
open LivePublication (Edits)

namespace Interpretation

variable {R A D K : Type}

/-- The scope supplies the visible spaces in lookup order, the declarations
governing demand and the knowledge captured from the surrounding world. -/
structure Scope (R D K : Type) where
  visible : String → List R
  declarations : String → D
  knowledge : K

structure World (R A D K : Type) where
  context : Scope R D K
  spaces : R → Store A

structure View (R D K : Type) where
  context : Scope R D K
  readers : R → Reader

def World.retain (w : World R A D K) : View R D K :=
  ⟨w.context, fun r => start (w.spaces r)⟩

/-- Only insertion and retirement on the same histories permit a view
to be read from later stores. A revision number alone is insufficient. -/
def Extends (w u : World R A D K) := ∀ r, Edits (w.spaces r) (u.spaces r)

theorem Edits.snapshot_eq {b c : Store A} (changes : Edits b c)
    {cursor : Reader} (ok : Admissible b cursor) :
    Admissible c cursor ∧ snapshot c cursor = snapshot b cursor := by
  induction changes with
  | start => exact ⟨ok, rfl⟩
  | insert _ v ih => exact ⟨admissible_add _ v _ ih.1, (snapshot_add _ v _ ih.1).trans ih.2⟩
  | retire _ n ih => exact ⟨admissible_remove _ n _ ih.1, (snapshot_remove _ n _ ih.1).trans ih.2⟩

/-- A read-only environment. The occurrence key is independent of the
position in the list of visible definitions. -/
structure Environment (R A D K : Type) where
  context : Scope R D K
  entries : R → List (Nat × A)

def View.read (v : View R D K) (spaces : R → Store A) : Environment R A D K :=
  ⟨v.context, fun r => (snapshot (spaces r) (v.readers r)).filterMap id⟩

def World.current (w : World R A D K) := w.retain.read w.spaces

theorem historical {w u : World R A D K} (e : Extends w u) :
    w.retain.read u.spaces = w.current := by
  unfold World.current View.read
  congr 1
  funext r
  exact congrArg (List.filterMap id) (Edits.snapshot_eq (e r)
    (cursor := w.retain.readers r) ⟨le_rfl, le_rfl⟩).2

/-- This covers nested reads too, even if an earlier read chooses the
name of a later call. The computation can change its own private state. -/
theorem read_only {w u : World R A D K} (e : Extends w u)
    {Result : Type} (compute : Environment R A D K → Result) :
    compute (w.retain.read u.spaces) = compute w.current :=
  congrArg compute (historical e)

structure Lookup (R A D K : Type) where
  declaration : D
  knowledge : K
  entries : List ((R × Nat) × A)

def Environment.lookup (env : Environment R A D K) (head : String) : Lookup R A D K :=
  ⟨env.context.declarations head, env.context.knowledge,
    (env.context.visible head).flatMap fun r =>
      (env.entries r).map fun (slot, a) => ((r, slot), a)⟩

/-- The selected head can be reused across edits elsewhere. -/
theorem lookup_stable {w u : World R A D K} (h : String) (e : Extends w u)
    (routes : u.context.visible h = w.context.visible h)
    (decl : u.context.declarations h = w.context.declarations h)
    (knowledge : u.context.knowledge = w.context.knowledge)
    (same : ∀ r ∈ w.context.visible h, (w.spaces r).clock = (u.spaces r).clock) :
    u.current.lookup h = w.current.lookup h := by
  simp only [Environment.lookup, World.current, View.read, World.retain, routes, decl, knowledge]
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r mem
  rw [(e r).unchanged (same r mem)]

/-- A declaration head is looked up only when evaluation reaches it. -/
def enter (w : World R A D K) (head : String) := w.current.lookup head

theorem same_clock_different_answer :
    let a := add empty "red"
    let b := add empty "blue"
    a.clock = b.clock ∧ snapshot a (start a) ≠ snapshot b (start a) := by
  decide +kernel

end Interpretation

namespace Invocation

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt} {ι : Type} [DecidableEq ι]

/-- A stored definition is ordinary binding syntax. A captured name
retains its identity when the surrounding equation is opened. -/
structure Definition (κ : Keys S) (Γ : Ctx S) (s : S.Srt) where
  clause : Elaboration.Clause κ (Data κ Γ s)
  captured : Name κ → Bool

def opening (e : Definition κ Γ s) (scope : Nat) : Assignment (fam κ) (fam κ) :=
  relabel κ fun n => if e.captured n then n.scopes else scope :: n.scopes

theorem captured_name (e : Definition κ Γ s) (scope : Nat) (n : Name κ)
    (yes : e.captured n = true) :
    opening e scope n = generator (fam κ) n := by
  apply congrArg (fun scopes => nameAt κ scopes n.key)
  simp [yes]

theorem private_name (e : Definition κ Γ s) (scope : Nat) (n : Name κ)
    (no : e.captured n = false) :
    opening e scope n = nameAt κ (scope :: n.scopes) n.key := by
  apply congrArg (fun scopes => nameAt κ scopes n.key)
  simp [no]

def Definition.opened (e : Definition κ Γ s) (scope : Nat) :=
  e.clause.map (instantiate (opening e scope))

def residual (K : List (Constraint κ Γ s)) (a : Data κ Γ s) (n : Nat)
    (e : Definition κ Γ s) := K ++ [((e.opened n).lhs, a)]

/-- Projection to a fixed program recovers its call store and held body.
For general stored syntax, activation is a separate operation. -/
theorem fixed_program (e : Elaboration.Clause κ (Data κ Γ s)) (n : Nat)
    (K : List (Constraint κ Γ s)) (a : Data κ Γ s) (D : Discipline S Γ s) :
    let stored : Definition κ Γ s := ⟨e, fun _ => false⟩
    let b := callBranch D n K a [] [] (Elaboration.equation .ret e)
    b.store = residual K a n stored ∧ b.focus = .eval (.ret (stored.opened n).rhs) := by
  simp [residual, Definition.opened, opening, Elaboration.Clause.map, Elaboration.equation,
    copyAt, callBranch, Comp.inst, Comp.mapData]

variable (N : Hosting.Nodes S Γ s) (K : List (Constraint κ Γ s)) (a : Data κ Γ s)
  (n : Nat) (ids : List ι) (rules : ι → Definition κ Γ s)

def prepared :=
  initial N (F := family κ) (NativeQuery.MatchKernel.observedStore K) a ids.toFinset
    (fun i => ((rules i).opened n).lhs) (fun i => ((rules i).opened n).rhs)

def Fires (i : ι) :=
  (useAt N (F := family κ) i).Admits (Interface.Frames.contextual S) (prepared N K a n ids rules)

theorem fires_iff (i : ι) :
    Fires N K a n ids rules i ↔ i ∈ ids ∧ Solvable (residual K a n (rules i)) := by
  rw [← List.mem_toFinset]
  exact read_iff N ids.toFinset i K a (fun j => ((rules j).opened n).lhs)
    (fun j => ((rules j).opened n).rhs)

/- Ordered occurrence words. Filtering a list, rather than a set of
labels or a set of final values, keeps repeated answers. -/
open Classical in
noncomputable def selected :=
  ids.filter fun i => decide (Solvable (residual K a n (rules i)))

open Classical in
noncomputable def firings :=
  ids.filter fun i => decide (Fires N K a n ids rules i)

theorem firings_eq : firings N K a n ids rules = selected K a n ids rules := by
  unfold firings selected
  apply List.filter_congr
  intro i mem
  simp [fires_iff, mem]

end Invocation
end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa
