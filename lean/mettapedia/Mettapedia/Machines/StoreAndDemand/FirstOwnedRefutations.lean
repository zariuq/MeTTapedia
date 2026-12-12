module

public import Mettapedia.Machines.StoreAndDemand.FirstRefutationHandoff
import all Batteries.Data.Except

/-!
# A refutation on the owner's live continuation

A match opens an occurrence before deciding whether it meets the query.
When it does meet, the source continuation can change the world even if
it returns no answer. A refuter can replace just the matching decision
after a successful opening, using the current world, without owning that
continuation or transferring a different cursor.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.FirstOwnedRefutations

open FirstContinuation (Signal Visit)

variable {World Slot Atom Witness Answer Event Reason : Type}

structure Readback (World Slot Answer Event Reason : Type) where
  world : World
  attempted : List Slot
  remaining : List Slot
  observed : Visit Answer Event Reason

def Readback.prepend (slot : Slot) (paid : List (Signal Answer Event Reason))
    (rest : Readback World Slot Answer Event Reason) : Readback World Slot Answer Event Reason :=
  { rest with attempted := slot :: rest.attempted
              observed := ⟨paid ++ rest.observed.paid, rest.observed.decision⟩ }

/-- Run the opened cursor in source order. The next occurrence is not
attempted before the preceding body has reached its delivery boundary. -/
def drive (tick : World → Slot → World × Visit Answer Event Reason) :
    World → List Slot → Readback World Slot Answer Event Reason
  | world, [] => ⟨world, [], [], ⟨[], none⟩⟩
  | world, slot :: suffix =>
    let (after, visit) := tick world slot
    match visit.decision with
    | some _ => ⟨after, [slot], suffix, visit⟩
    | none => (drive tick after suffix).prepend slot visit.paid

def refusal (reason : Reason) : Visit Answer Event Reason :=
  ⟨[.refuse reason], some (.error reason)⟩

/-- In particular, running out of opening capacity is not a no-match.
Refutation does not run in place of the opening. -/
def ownerTick (opening : World → Slot → Except Reason (World × Atom))
    (matching : World → Atom → Except Reason (Option Witness))
    (body : World → Witness → World × Visit Answer Event Reason)
    (world : World) (slot : Slot) : World × Visit Answer Event Reason :=
  match opening world slot with
  | .error reason => (world, refusal reason)
  | .ok (opened, atom) =>
    match matching opened atom with
    | .error reason => (opened, refusal reason)
    | .ok none => (opened, ⟨[], none⟩)
    | .ok (some binding) => body opened binding

def refineMatching (matching : World → Atom → Except Reason (Option Witness))
    (refutes : World → Atom → Bool) (world : World) (atom : Atom) :
    Except Reason (Option Witness) :=
  if refutes world atom then .ok none else matching world atom

theorem tick_exact (opening : World → Slot → Except Reason (World × Atom))
    (matching : World → Atom → Except Reason (Option Witness))
    (body : World → Witness → World × Visit Answer Event Reason)
    (refutes : World → Atom → Bool)
    (sound : ∀ world atom, refutes world atom = true → matching world atom = .ok none)
    (world : World) (slot : Slot) :
    ownerTick opening (refineMatching matching refutes) body world slot =
      ownerTick opening matching body world slot := by
  cases opened : opening world slot with
  | error why => simp [ownerTick, opened]
  | ok pair =>
    obtain ⟨after, atom⟩ := pair
    cases verdict : refutes after atom with
    | false => simp [ownerTick, opened, refineMatching, verdict]
    | true => simp [ownerTick, opened, refineMatching, verdict, sound after atom verdict]

/-- Same admitted or refused opening attempts, effects, live state,
decision, and unrequested suffix. The match check is the only thing
delegated. This is not a bound on native allocations or time. -/
theorem online_refutation_exact (opening : World → Slot → Except Reason (World × Atom))
    (matching : World → Atom → Except Reason (Option Witness))
    (body : World → Witness → World × Visit Answer Event Reason)
    (refutes : World → Atom → Bool)
    (sound : ∀ world atom, refutes world atom = true → matching world atom = .ok none)
    (world : World) (frontier : List Slot) :
    drive (ownerTick opening (refineMatching matching refutes) body) world frontier =
      drive (ownerTick opening matching body) world frontier := by
  induction frontier generalizing world with
  | nil => rfl
  | cons slot suffix ih =>
    simp only [drive, tick_exact opening matching body refutes sound world slot]
    cases advanced : ownerTick opening matching body world slot with
    | mk after visit =>
      cases visit.decision with
      | none => rw [ih]
      | some _ => rfl

def Readback.resume (before : Readback World Slot Answer Event Reason)
    (tick : World → Slot → World × Visit Answer Event Reason) (later : List Slot) :
    Readback World Slot Answer Event Reason :=
  match before.observed.decision with
  | some _ => { before with remaining := before.remaining ++ later }
  | none =>
    let after := drive tick before.world later
    { after with attempted := before.attempted ++ after.attempted
                 observed := ⟨before.observed.paid ++ after.observed.paid, after.observed.decision⟩ }

/-- Splitting a finite candidate stream does not fix a new initial world
for its suffix, and never opens anything after a terminal decision. -/
theorem append_exact (tick : World → Slot → World × Visit Answer Event Reason)
    (world : World) (first later : List Slot) :
    drive tick world (first ++ later) = (drive tick world first).resume tick later := by
  induction first generalizing world with
  | nil => simp [drive, Readback.resume]
  | cons slot rest ih =>
    cases advanced : tick world slot with
    | mk after visit =>
      cases decision : visit.decision with
      | some won => simp [drive, List.cons_append, advanced, decision, Readback.resume]
      | none =>
        simp only [List.cons_append, drive, advanced, decision, ih]
        cases restClosed : (drive tick after rest).observed.decision <;>
          simp [restClosed, Readback.resume, Readback.prepend, List.append_assoc]

/-- Charge the operations at sites actually reached, using their live
state. An early answer or refusal pays no suffix charge. -/
def charge (tick : World → Slot → World × Visit Answer Event Reason)
    (price : World → Slot → Nat) : World → List Slot → Nat
  | _, [] => 0
  | world, slot :: suffix =>
    let (after, visit) := tick world slot
    price world slot + (if visit.decision.isSome then 0 else charge tick price after suffix)

theorem charge_add (tick : World → Slot → World × Visit Answer Event Reason)
    (left right : World → Slot → Nat) (world : World) (frontier : List Slot) :
    charge tick (fun w slot => left w slot + right w slot) world frontier =
      charge tick left world frontier + charge tick right world frontier := by
  induction frontier generalizing world with
  | nil => simp [charge]
  | cons slot suffix ih =>
    cases once : tick world slot with
    | mk next visit =>
      cases decision : visit.decision with
      | none =>
        simp [charge, once, decision, ih]
        omega
      | some _ => simp [charge, once, decision]

def openingCharge (opening : World → Slot → Except Reason (World × Atom))
    (price : World → Atom → Nat) (selected : World → Atom → Bool)
    (world : World) (slot : Slot) : Nat :=
  match opening world slot with
  | .error _ => 0
  | .ok (opened, atom) => if selected opened atom then price opened atom else 0

theorem charge_partition (tick : World → Slot → World × Visit Answer Event Reason)
    (opening : World → Slot → Except Reason (World × Atom))
    (price : World → Atom → Nat) (claims : World → Atom → Bool)
    (world : World) (frontier : List Slot) :
    charge tick (openingCharge opening price (fun _ _ => true)) world frontier =
      charge tick (openingCharge opening price (fun w atom => !claims w atom)) world frontier +
      charge tick (openingCharge opening price claims) world frontier := by
  rw [← charge_add]
  apply congrArg (fun p => charge tick p world frontier)
  funext w slot
  cases opened : opening w slot with
  | error why => simp [openingCharge, opened]
  | ok pair =>
    obtain ⟨after, atom⟩ := pair
    cases answer : claims after atom <;> simp [openingCharge, opened, answer]

/-- In the additive model, the shared opening and body charges cancel
along the same live trajectory. Setup plus the probes must cost no more
than the exact trials avoided. This does not price CPU operations. -/
theorem owned_break_even
    (opening : World → Slot → Except Reason (World × Atom))
    (matching : World → Atom → Except Reason (Option Witness))
    (body : World → Witness → World × Visit Answer Event Reason)
    (refutes : World → Atom → Bool)
    (sound : ∀ world atom, refutes world atom = true → matching world atom = .ok none)
    (exactPrice probePrice : World → Atom → Nat) (setup : Nat)
    (world : World) (frontier : List Slot) :
    let base := ownerTick opening matching body
    let online := ownerTick opening (refineMatching matching refutes) body
    let skipped := openingCharge opening exactPrice refutes
    let retained := openingCharge opening exactPrice (fun w atom => !refutes w atom)
    let probes := openingCharge opening probePrice (fun _ _ => true)
    setup + charge online probes world frontier + charge online retained world frontier ≤
      charge base (openingCharge opening exactPrice (fun _ _ => true)) world frontier ↔
    setup + charge base probes world frontier ≤ charge base skipped world frontier := by
  dsimp only
  have same := funext (fun w => funext (fun s => tick_exact opening matching body refutes sound w s))
  rw [same, charge_partition _ opening exactPrice refutes world frontier]
  omega

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart

/-- The two sides of an ordinary unification question can supply the
aliased variable. Reverse the existing ordered-part proof; no second
matching procedure is needed. -/
theorem query_alias_refutes_distinct_parts {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (query atom : Term σ) (left right : List Nat) (x y : σ.constants) (v : σ.vars)
    (leftAlias : follow query left = .hit (.var v))
    (rightAlias : follow query right = .hit (.var v))
    (leftKey : follow atom left = .hit (.const x))
    (rightKey : follow atom right = .hit (.const y)) (distinct : x ≠ y) :
    unifyTotal [(query, atom)] = none := by
  have rejected := FirstRefutationHandoff.shared_parts_refute_distinct_constants
    atom query left right x y v leftKey rightKey leftAlias rightAlias distinct
  apply (unifyTotal_none_iff_not_unifiable _).mpr
  intro witness
  apply (unifyTotal_none_iff_not_unifiable _).mp rejected
  obtain ⟨m, holds⟩ := witness
  refine ⟨m, ?_⟩
  intro pair inside
  obtain rfl := List.mem_singleton.mp inside
  exact (holds (query, atom) List.mem_cons_self).symm

namespace Controls

abbrev Source := Bool
abbrev Site := Nat
abbrev Bound := Nat

def opening (w : Source) (site : Site) : Except String (Source × Site) :=
  .ok (w, site)

def matching (enabled : Source) (site : Site) : Except String (Option Bound) :=
  if site == 0 || enabled then .ok (some site) else .ok none

def body (w : Source) (value : Bound) : Source × Visit Nat String String :=
  if value == 0 then (true, ⟨[.event "installed"], none⟩)
  else (w, ⟨[.offer value], some (.ok value)⟩)

def liveRefutes (enabled : Source) (site : Site) : Bool := site != 0 && !enabled

theorem a_matched_body_can_open_a_later_guard :
    let result := drive (ownerTick opening (refineMatching matching liveRefutes) body) false [0, 1, 2]
    result.world = true ∧ result.attempted = [0, 1] ∧ result.remaining = [2] ∧
      result.observed.paid = [.event "installed", .offer 1] := by decide

theorem a_refutation_for_the_entry_world_is_not_a_live_refutation :
    (drive (ownerTick opening (refineMatching matching (fun _ => liveRefutes false)) body)
      false [0, 1]).observed.decision ≠
    (drive (ownerTick opening (refineMatching matching liveRefutes) body)
      false [0, 1]).observed.decision := by decide

def limitedOpening (w : Source) (site : Site) : Except String (Source × Site) :=
  if site == 1 then .error "cannot open" else opening w site

theorem a_logical_refutation_cannot_erase_an_opening_failure :
    let tick := ownerTick limitedOpening (refineMatching matching liveRefutes) body
    (drive tick false [1, 0, 2]).observed.decision = some (.error "cannot open") ∧
      (drive tick false [1, 0, 2]).observed.decision ≠ (drive tick false [0, 2]).observed.decision := by
  decide

end Controls
end Mettapedia.Machines.StoreAndDemand.FirstOwnedRefutations
