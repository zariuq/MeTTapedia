module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedSchedules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.InterchangeControls

/-! # Two guarded edits to different children of one occurrence
The rule data, occurrence selections, count/collect premises, output
placements and tells come from the original guarded-diamond fixture.
Only the demand and permission observations vary. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedControls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.Controls StrategyReads
open Interchange.Examples (rs spec ix source middle)
open LiveAddressed
local instance : DecidableEq Tree := Interchange.Ground.structuralEq

inductive Profile where | structural | coarse | sibling | indirect | writer | unusedValue | missing | idleConfig
  deriving DecidableEq, Repr

def consult (a : Address Nat) (k : Option Tree → Q Nat Bool) : Q Nat Bool :=
  Mettapedia.Machines.ReadOnlyQuery.bind (TracedFiringPolicy.full a) k

/-- A saved continuation record chooses its next dependency. Its address
is not itself the dependency on the condition found through it. -/
def indirect (useValue : Bool) : Q Nat Bool := consult (1,[]) fun selector =>
  consult (if selector = some marker then (0,[0]) else (0,[1])) fun value =>
    .pure (!useValue || decide (value = some seed))

def policy (which : Profile) : TracedFiringPolicy.Strategy Nat Bool where
  config := if which = .idleConfig then indirect true else .pure true
  descend := fun cfg _ arity i => match which with
    | .coarse => .read ([],.value) fun _ => .pure true
    | .sibling => if i=1 then .read ([0],.value) fun reply =>
        .pure (match reply with | some (.value t) => decide (t = seed) | _ => false)
      else .pure true
    | .idleConfig => .pure (cfg && i < arity)
    | _ => .pure true
  contracts := fun _ _ _ => match which with
    | .indirect => indirect true
    | .unusedValue => indirect false
    | .missing => consult (0,[0,0]) fun v => .pure v.isNone
    | _ => .pure true

def item (profile : Profile) (b : Bool) : Checked.Item rs Bool where
  plan := spec b
  site := (0,[ix b])
  policy := policy (if b then .structural else profile)
  writer := fun _ => if !b && profile = .writer then indirect true else .pure true

def start_ : Checked.World Bool := ⟨[],source,[]⟩
def path (p : Profile) (first second : Bool) :=
  JointRound.run (Checked.perform (item p)) start_ [first,second]
def swappable (p : Profile) := Checked.certify (item p) start_ true false
def word (p : Profile) := ((path p true false).map (fun w => w.log.map Prod.fst))

def focusObservations (p : Profile) :=
  (TracedFiringPolicy.decision (policy p) source (0,[1])).reads.map Prod.fst

theorem short_reads :
    focusObservations .structural = [((0,[]),.shape),((0,[1]),.value)] ∧
    focusObservations .sibling = [((0,[]),.shape),((0,[0]),.value),((0,[1]),.value)] ∧
    focusObservations .indirect =
      [((0,[]),.shape),((0,[1]),.value),((1,[]),.value),((0,[0]),.value)] := by decide +kernel

theorem shape_not_value :
    store (middle true) ((0,[]),.shape) = store source ((0,[]),.shape) ∧
    store (middle true) ((0,[]),.value) ≠ store source ((0,[]),.value) := by
  constructor
  · rfl
  · intro eq
    change some (Datum.value (pair blue seed)) = some (Datum.value (pair seed seed)) at eq
    have := congrArg (fun t => part? t [0]) (Datum.value.inj (Option.some.inj eq))
    cases this

/-- Editing a potentially overlapping ancestor can leave a concrete miss
unchanged. Validating it is allowed. Making the missing child appear is not. -/
theorem missing_observed :
    let q := policy .missing
    let es := (spec true).edits
    let lost := {source with label:=Function.update source.label 0 (pair (pair seed seed) seed)}
    let reads := (TracedFiringPolicy.decision q source (0,[1])).reads
    unaffected reads es = false ∧ validate (middle true) reads es = true ∧
      validate lost reads [.put (0,[0]) (pair seed seed)] = false ∧
      (TracedFiringPolicy.decision q lost (0,[1])).answer.2 = none := by decide +kernel

/-- Compare the two independently run orders with the licence, not just
their common final atom. A miss can survive an overlapping update. -/
def outcomes (p : Profile) : Bool × Bool × Bool :=
  ((path p true false).isSome,(path p false true).isSome,swappable p)

theorem structural_and_miss :
    outcomes .structural = (true,true,true) ∧ outcomes .missing = (true,true,true) := by decide +kernel

theorem changed_permission :
    outcomes .sibling = (false,true,false) ∧ outcomes .indirect = (false,true,false) ∧
    outcomes .writer = (false,true,false) ∧ outcomes .idleConfig = (false,true,false) := by decide +kernel

theorem same_success_different_reads :
    outcomes .coarse = (true,true,false) ∧ outcomes .unusedValue = (true,true,false) := by decide +kernel

/-- The approved swap is visible to an observer of chronological order.
The retained log is newest first; its bag is not its sequence. -/
theorem ordered_log_not_preserved :
    swappable .structural = true ∧ word .structural = some [false,true] ∧
    (path .structural false true).map (fun w => w.log.map Prod.fst) = some [true,false] := by decide +kernel

/-- Returning true after reading a sibling does not erase the observed
value. In both schedules the writes actually produce the same root. -/
theorem same_root_changed_witness :
    ((path .unusedValue true false).map (fun w => w.storage.label 0)) = some (pair blue red) ∧
    ((path .unusedValue false true).map (fun w => w.storage.label 0)) = some (pair blue red) ∧
    (path .unusedValue true false).map (fun w => w.log.lookup false) ≠
      (path .unusedValue false true).map (fun w => w.log.lookup false) := by
  refine ⟨?_,?_,?_⟩
  · exact rfl
  · exact rfl
  · intro same
    have readAt := congrArg (fun (word : Option (Option Checked.Word)) =>
      (word.join.bind (fun rs => rs.lookup ((0,[0]),Field.value))).join) same
    change some (Datum.value blue) = some (Datum.value seed) at readAt
    cases readAt

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedControls

