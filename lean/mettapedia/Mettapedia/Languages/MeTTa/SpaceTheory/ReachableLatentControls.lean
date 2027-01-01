module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableLatent

/-!
# Reopening a data-selected call

A saved computation obtains a name from a data row and looks up the
graded rules of that name. Selection of just the first row is enough
to witness the boundary. Its guard, its data and the selected name
can all lie outside the caller's literal syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Latent.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run bind)

def picker : Request := .rows (.data "pick")
def grade (name : String) : Request := .rows (.weights ⟨true,true⟩ name)
def fact (name : String) : Atom := .expression [.symbol "pick", .symbol name]
def weighted (name : String) : Atom :=
  .expression [.symbol "=w", .expression [.symbol name, .symbol "x"],
    .symbol "H", .grounded (.int 2)]

def selected : Reply → Option String
  | .rows (.expression [.symbol "pick", .symbol name] :: _) => some name
  | _ => none

def fetch (name : String) : Query (Option (String × Reply)) :=
  .read (grade name) fun r => .pure (some (name, r))

def dispatch : Query (Option (String × Reply)) :=
  .read picker fun r =>
    match selected r with
    | none => .pure none
    | some name => fetch name

/-- Only the selector has to certify a range of possible names. -/
def mask (known : String → Prop) : Mask := fun key reply =>
  key = picker → ∀ name, selected reply = some name → known name

def region (known : String → Prop) : Region := fun k =>
  k = picker ∨ ∃ name, known name ∧ k = grade name

def returned (known : String → Prop) (result : Option (String × Reply)) : Prop :=
  ∀ name reply, result = some (name, reply) → known name

theorem dispatch_cover (known : String → Prop) :
    Covers (mask known) (region known) (returned known) dispatch := by
  refine .read (Or.inl rfl) (fun reply range => ?_)
  cases eq : selected reply with
  | none => exact .pure (by simp [returned])
  | some name =>
    have visible := range rfl name eq
    exact .read (.inr ⟨name, visible, rfl⟩) fun _ _ => .pure (by simp [returned]; exact visible)

/-- A helper can return the computation as a value. The call site
receiving it must propagate the second component of the summary. -/
def helper : Query (Query (Option (String × Reply))) := .pure dispatch

theorem helper_cover (known : String → Prop) :
    Covers (mask known) (fun _ => False) (Covers (mask known) (region known)
      (returned known)) helper :=
  quoted (dispatch_cover known)

theorem forced_cover (known : String → Prop) :
    Covers (mask known) (region known) (returned known) (force helper) :=
  (execute (helper_cover known)).weaken fun _ h => h.resolve_left id

/-- The selected name can be arbitrary. Even when no grade has been
declared, a negative lookup of the selected name has already happened. -/
theorem every_name (s : String) :
    (grade s, .rows []) ∈ (run (Reachable.read [fact s]) (force helper)).reads := by
  change (grade s, Reply.rows []) ∈
    [(picker, Reply.rows [fact s]), (grade s, Reply.rows [])]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem necessary (allowed : Region) (valid : Mask)
    (assumptions : ∀ s, Models [fact s] valid allowed)
    (post : Option (String × Reply) → Prop)
    (cover : Covers valid allowed post (force helper)) :
    ∀ s, allowed (grade s) :=
  fun s => (cover.sound (assumptions s)).2 _ (every_name s)

/-- Same observation for the stored code, different candidates and
different price for the force. -/
theorem reopening :
    run (Reachable.read [fact "heads"]) helper =
        run (Reachable.read [fact "heads", weighted "heads"]) helper ∧
    (run (Reachable.read [fact "heads"]) (force helper)).answer = some ("heads", .rows []) ∧
    (run (Reachable.read [fact "heads", weighted "heads"]) (force helper)).answer =
        some ("heads", .rows [weighted "heads"]) ∧
    charge (force helper) [fact "heads"] indexedPrice = 3 ∧
    charge (force helper) [fact "heads", weighted "heads"] indexedPrice = 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem missed_if_dormant :
    Unreached [fact "heads"] [weighted "heads"] helper ∧
      ¬ Unreached [fact "heads"] [weighted "heads"] (force helper) := by
  refine ⟨by simp [Unreached, helper, run], ?_⟩
  intro safe
  have eq := (answer_and_work _ _ _ safe indexedPrice).2
  rw [show [fact "heads"] ++ [weighted "heads"] = [fact "heads", weighted "heads"] from rfl,
    reopening.2.2.2.1, reopening.2.2.2.2] at eq
  cases eq

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Latent.Controls
