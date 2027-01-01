module

public import Mettapedia.Languages.MeTTa.HE.TrialPruning

/-!
# Two incomplete rejection tests

These are transfers over the HE delivery order. The empty tuple
may be visible as a list at one call and coexist with scalar answers
at another. A safe delivery for the first successful trial need not
supply the same evidence to its caller as a later successful trial.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns.Trial.Examples

def scalar := Info.flag .scalar
def nilValue := Info.flag .emptyTuple
def scalarOrNil := scalar ⊔ nilValue
def listValue := Info.marked .literal

/-- A base case returns the empty tuple. The other case takes the
recursive answer unchanged. -/
def finish : Arm Bool .standard where
  layer := .answer .unit
  query := .pure nilValue
  computes _ := rfl

def tailCall : Arm Bool .standard where
  layer := .ask true
  query := .read true .pure
  computes _ := rfl

def arms : Family Bool .standard
  | false => [finish]
  | true => [finish,tailCall]

def result (e : Info) := (equations (arms true)).read (fun _ => e)

theorem read_result (e : Info) : result e = nilValue ⊔ e := by
  change nilValue ⊔ (e ⊔ ⊥) = _
  rw [sup_bot_eq]

/-- The first trial is refused without a literal result. The next one
succeeds and supplies its caller with a projectable list. The third
also succeeds but cannot discharge the caller's list requirement. -/
theorem missed_row :
    fits (result scalar) scalar = false ∧
    fits (result scalar) scalarOrNil ∧
    fits (result listLimit) listLimit ∧
    fits (result scalarOrNil) scalarOrNil ∧
    projectable (result listLimit) = some .list ∧
    projectable (result scalarOrNil) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem row_first :
    [scalar,listLimit,scalarOrNil].find? (fun x => fits (result x) x) = some listLimit ∧
    [scalar,scalarOrNil].find? (fun x => fits (result x) x) = some scalarOrNil := by
  constructor <;> rfl

/-- Refusing scalar-only remains justified by the base case even when
the recursive assumption changed. Rejecting the list trial using the
recursive case does not pass the read check. -/
theorem two_arms :
    rejects (record true finish (fun _ => listLimit)) (fun _ => scalar) ∧
    incompatible (result scalar) listLimit ∧
    rejects (record true tailCall (fun _ => scalar)) (fun _ => listLimit) = false ∧
    accepts arms [false,true] (fun _ => listLimit) := by
  decide

/-- One general equation returns the empty tuple. An additional
equation with a nonempty pattern returns a scalar. Its pattern can be
excluded on an exclusively scalar input. -/
def byPattern (q : Info) : Info :=
  nilValue ⊔ (if fits q scalar then ⊥ else scalar)

/-- An evaluated binding known to be a ready tuple delivers a literal
row. Scalar alternatives prevent that inference. -/
def throughLet (q : Info) : Info :=
  match projectable q with
  | some .ready => listValue
  | _ => q

def step (q : Info) : Info := scalar ⊔ throughLet (byPattern q)

theorem missed_wider :
    fits scalar scalarOrNil ∧ fits (step scalar) scalar = false ∧
    fits (step scalar) scalarOrNil = false ∧ incompatible (step scalar) scalarOrNil ∧
    fits (step listLimit) listLimit = false ∧ fits (step scalarOrNil) scalarOrNil := by
  decide

theorem not_monotone : ¬Monotone step := by
  intro mono
  have increase : scalar ≤ scalarOrNil := le_sup_left
  have good := Layer.subset_safe _ _ ((fits_iff _ _).mp missed_wider.2.2.2.2.2)
  exact (incompatible_iff _ _).mp missed_wider.2.2.2.1 ((mono increase).trans good)

end Mettapedia.Languages.MeTTa.HE.Returns.Trial.Examples
