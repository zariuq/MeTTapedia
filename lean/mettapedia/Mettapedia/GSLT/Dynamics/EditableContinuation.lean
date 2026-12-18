module

public import Mettapedia.GSLT.Dynamics.PartialRegionPlan

/-!
# Changing one unentered continuation

The cut is after the producer returned its packet. The prefix contains
already published events (including writes and work). The state contains
the live world. Pending packets retain their environments and default
continuations. A compiled consumer can decline at this cut, never at the
start of the producer. Observation projects the pending occurrence and
does not transfer its authority.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EditableContinuation
open PartialRegionPlan

variable {Packet Code World Event : Type}

structure Ticket where
  owner : Nat
  epoch : Nat
  occurrence : Nat
  revision : Nat
  deriving DecidableEq

structure Entry (Packet Code : Type) where
  id : Nat
  packet : Packet
  code : Code

structure Cut (Packet Code World Event : Type) where
  owner : Nat
  epoch : Nat
  revision : Nat
  accepted : List Event
  world : World
  current : Entry Packet Code
  later : List (Entry Packet Code)

variable (s : Cut Packet Code World Event)

def view : Ticket × Code :=
  (⟨s.owner, s.epoch, s.current.id, s.revision⟩, s.current.code)

/-- The decision is made on the owner's packet, even when the view omitted
part of it. One successful edit spends all aliases of the old ticket. -/
def replace (admit : World → Packet → Code → Bool) (t : Ticket) (next : Code) :=
  if t = (view s).1 ∧ admit s.world s.current.packet next then
    { s with epoch := s.epoch + 1, current := { s.current with code := next } }
  else s

abbrev Step (Code Packet World Event : Type) :=
  Code → Packet → World → List Event × World

def drain (step : Step Code Packet World Event) :
    List (Entry Packet Code) → World → List Event × World
  | [], w => ([], w)
  | e :: es, w =>
    let (a, v) := step e.code e.packet w
    let (b, u) := drain step es v
    (a ++ b, u)

def run (step : Step Code Packet World Event) :=
  let (events, w) := drain step (s.current :: s.later) s.world
  (s.accepted ++ events, w)

variable (admit : World → Packet → Code → Bool) (next : Code)

theorem stale_unchanged (t : Ticket) (h : t ≠ (view s).1) :
    replace s admit t next = s := by simp [replace, h]

theorem incompatible_unchanged (t : Ticket) (h : admit s.world s.current.packet next = false) :
    replace s admit t next = s := by simp [replace, h]

theorem spent_once (valid : admit s.world s.current.packet next = true) (other : Code) :
    let edited := replace s admit (view s).1 next
    replace edited admit (view s).1 other = edited := by
  apply stale_unchanged
  simp [view, replace, valid]

/-- Every effect of the replacement is visible to the remaining consumers.
The old history remains a prefix even when the new step yields no answers. -/
theorem edit_suffix (valid : admit s.world s.current.packet next = true)
    (step : Step Code Packet World Event) :
    run (replace s admit (view s).1 next) step =
      let (a, v) := step next s.current.packet s.world
      let (b, u) := drain step s.later v
      (s.accepted ++ a ++ b, u) := by
  simp [replace, valid, run, drain, List.append_assoc]

/-- Optimizing a consumer may depend on its actual packet. Decline
restores the world *at the cut*, including the producer's effects. -/
theorem compiled_resume (step : Step Code Packet World Event)
    (tryStep : Code → Packet → World → Attempt World (List Event × World))
    (restores : ∀ c p, RestoresOnDecline (tryStep c p))
    (commits : ∀ c p, ExactOnCommit (tryStep c p) (step c p)) :
    run s (fun c p => realize (tryStep c p) (step c p)) = run s step := by
  have eq : (fun c p => realize (tryStep c p) (step c p)) = step := by
    funext c p
    exact realize_exact _ _ (restores c p) (commits c p)
  rw [eq]

/-- A permitted selection removes a single occurrence even if all its
neighbours have the same visible value. It preserves the remaining order. -/
def choose (id : Nat) : List (Entry Packet Code) →
    Option (Entry Packet Code × List (Entry Packet Code))
  | [] => none
  | e :: es => if e.id = id then some (e, es)
    else (choose id es).map fun (selected, rest) => (selected, e :: rest)

theorem choose_exact (before after : List (Entry Packet Code)) (e : Entry Packet Code)
    (fresh : ∀ x ∈ before, x.id ≠ e.id) :
    choose e.id (before ++ e :: after) = some (e, before ++ after) := by
  induction before with
  | nil => simp [choose]
  | cons x xs ih =>
    have ne := fresh x (by simp)
    have h := ih (fun y hy => fresh y (by simp [hy]))
    simp [choose, ne, h]

/-- The selected equation has a private environment. A test may read
one of its slots or defer. A leaf denotes the next operation, which can
have any effects or multiplicity. -/
inductive Tests (Value Code : Type) where
  | enter (body : Code)
  | branch (slot : Nat) (test : Value → Bool) (yes no : Tests Value Code)

namespace Tests

variable {Value Result : Type}
variable (privateSlots : Nat → Option Value) (outer : Nat → Value)

def publish (i : Nat) := (privateSlots i).getD (outer i)

def evaluate (env : Nat → Value) (enterBody : Code → Result) : Tests Value Code → Result
  | .enter c => enterBody c
  | .branch i f y n =>
    if f (env i) then evaluate env enterBody y else evaluate env enterBody n

/-- A physical poll or an unknown slot leaves the exact unentered test. -/
def consume : Nat → Tests Value Code → Tests Value Code
  | 0, tree => tree
  | _ + 1, .enter c => .enter c
  | k + 1, .branch i f y n =>
    match privateSlots i with
    | none => .branch i f y n
    | some v => if f v then consume k y else consume k n

theorem resume_published (enterBody : Code → Result) (k : Nat) (tree : Tests Value Code) :
    evaluate (publish privateSlots outer) enterBody (consume privateSlots k tree) =
      evaluate (publish privateSlots outer) enterBody tree := by
  induction k generalizing tree with
  | zero => rfl
  | succ k ih =>
    cases tree with
    | enter => rfl
    | branch i f y n =>
      cases h : privateSlots i with
      | none => simp [consume, h]
      | some v =>
        cases t : f v <;> simp [consume, evaluate, publish, h, t, ih]

/-- A closed leaf accepts no environment. Publication can then be omitted
provided no writes escape into the outside environment. -/
theorem closed_result (body : Code → Result) (k : Nat) (tree : Tests Value Code)
    (code : Code) (hit : consume privateSlots k tree = .enter code) :
    evaluate (publish privateSlots outer) body tree = body code := by
  rw [← resume_published privateSlots outer body k tree, hit]
  rfl

theorem unknown_must_suspend :
    let query : Tests Bool Nat := .branch 0 id (.enter 1) (.enter 2)
    let slots : Nat → Option Bool := fun _ => none
    consume slots 1 query = query ∧
    evaluate (publish slots (fun _ => true)) id query ≠
    evaluate (publish slots (fun _ => false)) id query := by
  exact ⟨rfl, by decide⟩

end Tests

/-- Expose only descriptors. Even a projection that discards every value
still distinguishes different occurrences. -/
def describe {Observation : Type} (observe : Packet → Observation)
    (e : Entry Packet Code) : Ticket × Observation :=
  (⟨s.owner, s.epoch, e.id, s.revision⟩, observe e.packet)

theorem inspect_distinct {Observation : Type} (observe : Packet → Observation)
    (a b : Entry Packet Code) (different : a.id ≠ b.id) :
    describe s observe a ≠ describe s observe b := by
  intro eq
  exact different (congrArg (fun d => d.1.occurrence) eq)

theorem inspect_select {Observation : Type} (observe : Packet → Observation)
    (before after : List (Entry Packet Code)) (e : Entry Packet Code)
    (fresh : ∀ x ∈ before, x.id ≠ e.id) :
    ∃ d ∈ (before ++ e :: after).map (describe s observe),
      d.2 = observe e.packet ∧
      choose d.1.occurrence (before ++ e :: after) = some (e, before ++ after) := by
  refine ⟨describe s observe e, List.mem_map.mpr ⟨e, by simp, rfl⟩, rfl, ?_⟩
  exact choose_exact before after e fresh

/-- A new authority revision invalidates even a copied ticket. -/
theorem revised_unchanged (revision : Nat) (changed : revision ≠ s.revision) :
    let live := { s with revision := revision }
    replace live admit (view s).1 next = live := by
  apply stale_unchanged
  exact fun eq => changed (congrArg Ticket.revision eq.symm)

/-- Consider a particular queued occurrence. New work joins behind it.
A free turn may pass it over. Taking the oldest while the occurrence still
waits removes one predecessor. Switching schedules can forfeit free turns,
but cannot grant more before that next oldest turn. Index by actual turns,
since inspection and changes of policy alone do not run the machine. -/
inductive Waiting (burst : Nat) : Nat → Nat → Nat → Prop
  | endNow (ahead credit : Nat) : Waiting burst ahead credit 0
  | pass {ahead credit turns : Nat} :
      Waiting burst ahead credit turns → Waiting burst ahead (credit + 1) (turns + 1)
  | older {ahead credit grant turns : Nat} :
      grant ≤ burst → Waiting burst ahead grant turns →
      Waiting burst (ahead + 1) credit (turns + 1)
  | switch {ahead credit turns : Nat} :
      Waiting burst ahead 0 turns → Waiting burst ahead credit turns

theorem wait_bound {burst ahead credit turns : Nat}
    (waiting : Waiting burst ahead credit turns) :
    turns ≤ ahead * (burst + 1) + credit := by
  induction waiting with
  | endNow => exact Nat.zero_le _
  | pass _ ih => exact Nat.succ_le_succ ih
  | older bounded _ ih =>
    rw [Nat.succ_mul]
    omega
  | switch _ ih => omega

/-- Resetting to a free turn on every policy change could indefinitely
postpone the oldest. With no remaining credit, even one pass is impossible. -/
theorem oldest_due (burst : Nat) : ¬ Waiting burst 0 0 1 := by
  intro h
  have bound := wait_bound h
  simp at bound

/-- Declaration evidence licenses caching a single judgment. A live
equation overriding type observation still has to be consulted. -/
def functional (types : List (Nat × Nat)) : Prop :=
  ∀ x a b, (x, a) ∈ types → (x, b) ∈ types → a = b

theorem reuse_declarations {saved live : List (Nat × Nat)}
    (same : ∀ x t, (x, t) ∈ saved ↔ (x, t) ∈ live) (overridden : Prop) :
    (functional saved ∧ ¬ overridden) ↔ (functional live ∧ ¬ overridden) := by
  unfold functional
  simp only [same]

theorem overload_invalidates :
    functional [(0, 1), (0, 1)] ∧ ¬ functional [(0, 1), (0, 2)] := by
  constructor
  · intro x a b ha hb
    simp at ha hb
    exact ha.2.trans hb.2.symm
  · intro h
    exact Nat.one_ne_zero (Nat.succ.inj (h 0 2 1 (by simp) (by simp)))

def duplicate : Cut Nat Nat Nat Nat :=
  ⟨7, 1, 0, [3], 1, ⟨2, 3, 0⟩, [⟨3, 0, 0⟩]⟩

theorem edit_one_occurrence :
    let step : Step Nat Nat Nat Nat := fun c p n => ([p + c], n + 1)
    run duplicate step = ([3, 3, 0], 3) ∧
    run (replace duplicate (fun _ _ _ => true) (view duplicate).1 96) step = ([3, 99, 0], 3) := by
  decide

/-- The selected strategy belongs to the packet. Its argument still reads
the live alternatives. Sharing one choice and making two independent ones
are visibly different after an edit. -/
def samples : Step Unit Bool (List Nat) (Nat × Nat) :=
  fun _ share colors =>
    (if share then colors.map fun c => (c, c)
     else colors.flatMap fun c => colors.map fun d => (c, d), colors)

def captured : Cut Bool Unit (List Nat) (Nat × Nat) :=
  ⟨1, 0, 0, [], [0], ⟨1, true, ()⟩, []⟩

theorem historical_and_live :
    let live := { captured with world := [0, 1], revision := 1 }
    (run captured samples).1 = [(0, 0)] ∧
    (run live samples).1 = [(0, 0), (1, 1)] ∧
    (run { live with current := ⟨2, false, ()⟩ } samples).1 =
      [(0, 0), (0, 1), (1, 0), (1, 1)] := by
  decide

/-! A packet retains which correspondence it used. Approval and the
continued existence of that correspondence are live observations. Equal
payloads alone do not authorize exchanging pending consumers. -/
namespace Context

structure Reading where
  link : Nat
  value : Nat

structure Evidence where
  links : List Nat
  reviews : List Nat

def accept : Step Unit Reading Evidence Nat :=
  fun _ r w =>
    (if r.link ∈ w.links ∧ r.link ∈ w.reviews then [r.value] else [], w)

theorem fresh_link_unreviewed (w : Evidence) (old fresh value : Nat)
    (authorized : old ∈ w.reviews) (freshReview : fresh ∉ w.reviews)
    (withdrawn : old ∉ w.links) (installed : fresh ∈ w.links) :
    (accept () ⟨old, value⟩ w).1 = [] ∧
    (accept () ⟨fresh, value⟩ w).1 = [] ∧
    (accept () ⟨fresh, value⟩ {w with reviews := fresh :: w.reviews}).1 = [value] ∧
    (accept () ⟨old, value⟩ {w with links := old :: w.links}).1 = [value] := by
  simp [accept, authorized, freshReview, withdrawn, installed]

theorem payload_only_unsound :
    let a : Reading := ⟨1, 7⟩
    let b : Reading := ⟨2, 7⟩
    let w : Evidence := ⟨[1, 3], [1, 2]⟩
    a.value = b.value ∧ (accept () a w).1 ≠ (accept () b w).1 := by
  decide

end Context

end Mettapedia.GSLT.Dynamics.EditableContinuation
