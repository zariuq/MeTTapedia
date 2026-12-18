module

public import Mettapedia.Languages.MeTTa.Relay.IntegerMethod
public import Mettapedia.Machines.RegisterCodePromotion

/-!
# Automatic equation entry

An ordinary call can run in the source evaluator for an arbitrary
prefix, then enter an integer method. Each decision may consult a
different stored program. The caller must justify a hit against the
current definition of every reachable head, not just the root.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.AutomaticMethod

open Mettapedia.Machines.RegisterCode Mettapedia.Machines.RegisterCode.Refinement
open Mettapedia.Machines.RegisterCode.Promotion IntegerMethod

variable {H : Type} {live : Lookup H}

/-- Only the retained part of the old theory needs to agree. -/
structure Image (live : Lookup H) where
  old : Lookup H
  keep : H → Bool
  current : ∀ h, keep h = true → old h = live h

def Image.install (im : Image live) : Fragment (semantics live) :=
  revalidate (portion im.old im.keep) live (fun h => im.keep h = true)
    (by
      intro h vs e selected
      simp only [portion] at selected
      split at selected
      · assumption
      · contradiction) im.current

abbrev Select (live : Lookup H) := ℕ → H → List Value → Option (Image live)

def policy (choose : Select live) : Policy (semantics live) :=
  fun n h vs => (choose n h vs).map Image.install

variable (choose : Select live) (scratch : ℕ → H → List Value → Regs Value) (burst : ℕ)

theorem entry_exact (good : EntersScoped (semantics live)) (h : H) (vs : List Value) (v : Value) :
    (∃ n, mixed (policy choose) fuse scratch burst n h vs = some v) ↔
      ∃ n, nodeAnswer (semantics live) n h vs = some v :=
  eventual _ _ _ _ good _ _ _

/-- A finite collection of requests, with one answer per occurrence.
Nothing is reported until every request has returned a value. -/
def batch (run : Calls H Value) : List (H × List Value) → Option (List Value)
  | [] => some []
  | (h, vs) :: rest => (run h vs).bind fun v => (batch run rest).map (v :: ·)

private theorem batch_mono {f g : Calls H Value}
    (calls : ∀ h vs, Extends (f h vs) (g h vs)) (requests : List (H × List Value)) :
    Extends (batch f requests) (batch g requests) := by
  induction requests with
  | nil => exact .refl _
  | cons q qs ih =>
    obtain ⟨h, vs⟩ := q
    exact (calls h vs).bind fun _ => ih.map _

/-- All the answers use the same depth allowance. Keeping the list is
stronger than retaining its bag and avoids identifying repeated inputs. -/
theorem batch_exact (good : EntersScoped (semantics live))
    (requests : List (H × List Value)) (answers : List Value) :
    (∃ n, batch (mixed (policy choose) fuse scratch burst n) requests = some answers) ↔
      ∃ n, batch (nodeAnswer (semantics live) n) requests = some answers := by
  constructor
  · rintro ⟨n, hit⟩
    exact ⟨n + burst, batch_mono (fun h a =>
      (sandwich (policy choose) fuse scratch burst good n h a).2) requests answers hit⟩
  · rintro ⟨n, hit⟩
    exact ⟨n, batch_mono (fun h a =>
      (sandwich (policy choose) fuse scratch burst good n h a).1) requests answers hit⟩

namespace Examples

open IntegerMethod.Controls

def warm (offset : ℤ) (before after : ℤ) : Image (library offset after) where
  old := library offset before
  keep := used
  current := by
    intro k hk
    cases k <;> first | rfl | contradiction

/-- The first call stays in the source. Its recursive call is promoted.
The stored, unrelated declaration is stale, but is never entered. -/
def late : Select (library 3 19) := fun _ h vs =>
  if h == .integrate && vs == [.num 1, .num 5] then some (warm 3 4 19) else none

def request : Head × List Value := (.integrate, [.num 2, .num 0])

theorem early_answer :
    batch (mixed (policy late) fuse junk 4 2) [request, request] =
        some [.num 9, .num 9] ∧
    batch (nodeAnswer (semantics (library 3 19)) 2) [request, request] = none ∧
    batch (nodeAnswer (semantics (library 3 19)) 3) [request, request] =
        some [.num 9, .num 9] := by
  decide

end Examples

end Mettapedia.Languages.MeTTa.Relay.AutomaticMethod
