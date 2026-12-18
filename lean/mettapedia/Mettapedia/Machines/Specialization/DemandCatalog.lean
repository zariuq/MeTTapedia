module

public import Mettapedia.Machines.CallabilityTranslation
public import Mettapedia.Machines.Specialization.InterleavedDriving

/-!
# Demand-driven preparation of a live equation catalog

Occurrence order and identity are fixed at registration. A plan for a
particular occurrence can be built later, when the live reader first
demands its head. Head selection also retains wildcard occurrences. The
translation boundary uses the complete current callability interpretation,
including names with no prepared bodies. The captured reader instead asks
for every occurrence at capture and keeps that ordered answer thereafter.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.DemandCatalog

open Mettapedia.Machines.CallabilityTranslation

variable {N V I A : Type} [DecidableEq N]

structure Row (N V I : Type) where
  id : I
  head : Option N
  body : Source N V
  prepared : Option (N → Bool)

def wants (demand : Option N) (head : Option N) : Bool :=
  match demand, head with
  | some key, some name => decide (name = key)
  | _, _ => true

def realize (live : N → Bool) (row : Row N V I) : Plan N V :=
  match row.prepared with
  | none => (capture live row.body).plan
  | some old => refresh live (capture old row.body)

def lease (live : N → Bool) (demand : Option N) :
    List (Row N V I) → List (I × Plan N V)
  | [] => []
  | r :: rs =>
    if wants demand r.head then (r.id, realize live r) :: lease live demand rs
    else lease live demand rs

def eager (live : N → Bool) (demand : Option N) (rows : List (Row N V I)) :=
  ((rows.map fun r => (r.head, r.id, compile live r.body)).filter fun r =>
    wants demand r.1).map Prod.snd

omit [DecidableEq N] in
theorem realize_current (live : N → Bool) (row : Row N V I) :
    realize live row = compile live row.body := by
  unfold realize
  split
  · exact capture_compiles _ _
  · exact refresh_capture _ _ _

/-- Equality of ordered candidate streams, including their occurrence
identities. The caller may distinguish identical plans at different rows. -/
theorem live_lease (live : N → Bool) (key : Option N) (rows : List (Row N V I)) :
    lease live key rows = eager live key rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold eager at ih ⊢
    simp only [lease, List.map_cons, List.filter_cons, realize_current, ih]
    split <;> rfl

def remember (live : N → Bool) (key : Option N) (rows : List (Row N V I)) :=
  rows.map fun r => if wants key r.head then {r with prepared := some live} else r

theorem reenter (first next : N → Bool) (oldKey newKey : Option N)
    (rows : List (Row N V I)) :
    lease next newKey (remember first oldKey rows) = eager next newKey rows := by
  rw [live_lease]
  unfold eager remember
  rw [List.map_map]
  congr 2
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  split <;> rfl

/-- The suffix may ask a different question in a world determined by
the first lease. Previously accepted observations remain the first
lease's own, including in the case of a revision between the two. -/
theorem across_edit (first : N → Bool) (key : Option N) (rows : List (Row N V I))
    (edit : List (I × Plan N V) → N → Bool)
    (resume : List (I × Plan N V) → Option N)
    (observe : List (I × Plan N V) → List (I × Plan N V) → A) :
    let prior := lease first key rows
    let ref := eager first key rows
    observe prior (lease (edit prior) (resume prior) (remember first key rows)) =
      observe ref (eager (edit ref) (resume ref) rows) := by
  dsimp only
  rw [reenter, live_lease]

/-- The selected source rows, independently of any compilation. A failed
lookup has an empty selection and can become nonempty after an insertion. -/
def selected (key : Option N) (rows : List (Row N V I)) :=
  (rows.filter fun r => wants key r.head).map fun r => (r.id, r.body)

theorem compile_selected (live : N → Bool) (key : Option N)
    (rows : List (Row N V I)) :
    eager live key rows =
      (selected key rows).map fun r => (r.1, compile live r.2) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold eager selected at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    split <;> simp only [List.map_cons, ih]

/-- Two independent parts of validation. The first is a statement about
the source index, and includes the exclusion of novel wildcard answers.
The second concerns the interpretation of just the head reads in the
selected bodies, with absent names included. -/
structure Guard (old now : N → Bool) (key : Option N)
    (original current : List (Row N V I)) : Prop where
  rowsAgree : selected key original = selected key current
  names : ∀ r ∈ selected key original, ∀ n ∈ observedNames r.2, old n = now n

theorem reuse {old now : N → Bool} {key : Option N}
    {original current : List (Row N V I)} (valid : Guard old now key original current) :
    lease old key original = eager now key current := by
  rw [live_lease, compile_selected, compile_selected, ← valid.rowsAgree]
  apply List.map_congr_left
  intro r hr
  exact congrArg (Prod.mk r.1) ((compile_eq_iff_names old now r.2).mpr (valid.names r hr))

/-- If the retained prefix still denotes the same syntax, plans agree
exactly when the interpretation agrees on the recorded reads. -/
theorem names_necessary {old now : N → Bool} {key : Option N}
    {original current : List (Row N V I)}
    (same : selected key original = selected key current)
    (equal : lease old key original = eager now key current) :
    Guard old now key original current := by
  rw [live_lease, compile_selected, compile_selected, ← same] at equal
  refine ⟨same, ?_⟩
  intro r hr
  apply (compile_eq_iff_names old now r.2).mp
  have item := List.map_inj_left.mp equal r hr
  exact congrArg Prod.snd item

open Driving

/-- Dispatch after a guarded catalog reuse. A caller supplies the actual
scoped environment, demand, history and continuation in the entry state.
The driver can mix verified source segments with ordinary transitions
within the allowance. Equality includes the exact paused state and debit. -/
theorem resume_guarded {Term Context : Type}
    {old now : N → Bool} {key : Option N} {original current : List (Row N V I)}
    (valid : Guard old now key original current)
    (core : MachineCore Term)
    (prepare : (state : core.State) → Option (Advance core state))
    (enter : Context → List (I × Plan N V) → core.State) (context : Context)
    (allowance : Nat) (observe : core.State → Nat → A) :
    let actual := Interleaved.run core prepare allowance (enter context (lease old key original))
    let source := core.runSlice allowance (enter context (eager now key current))
    observe actual.target actual.used = observe source.1 source.2 := by
  dsimp only
  rw [reuse valid]
  exact Interleaved.observe_run core prepare observe allowance _

open Mettapedia.Machines.CallabilityTranslation.Controls

def exampleRows : List (Row Nat Nat Nat) :=
  [⟨0, some 1, caller, none⟩, ⟨1, none, caller, some before⟩,
   ⟨2, some 2, unrelated, none⟩]

theorem duplicate_and_wildcard :
    (lease after (some 1) exampleRows).map Prod.fst = [0, 1] ∧
    (lease after none exampleRows).map Prod.fst = [0, 1, 2] := by decide

theorem prepared_heads_are_insufficient :
    let prepared : Nat → Bool := fun n => n == 1
    realize after (⟨0, some 1, caller, none⟩ : Row Nat Nat Nat) ≠ compile prepared caller := by
  intro prepared
  rw [realize_current]
  intro eq
  cases eq

theorem independent_publication :
    Guard before after (some 2) [⟨2, some 2, unrelated, none⟩]
      [⟨2, some 2, unrelated, none⟩, ⟨3, some 4, caller, none⟩] := by
  constructor
  · rfl
  · simp [selected, wants, unrelated, observedNames, observedArgumentNames, before, after]

theorem missing_wildcard_expires :
    ¬ Guard before before (some 2) ([] : List (Row Nat Nat Nat))
      [⟨3, none, caller, none⟩] := by
  intro g
  have := g.rowsAgree
  cases this

theorem missing_callee_expires :
    ¬ Guard before after (some 1) exampleRows exampleRows := by
  intro g
  have bad : before 7 = after 7 := g.names (0, caller)
    (by simp [selected, exampleRows, wants]) 7
    (by simp [caller, observedNames])
  cases bad

end Mettapedia.Machines.Specialization.DemandCatalog
