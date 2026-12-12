module

public import Mettapedia.Logic.LP.DirectionalMatching

/-!
# A guard's observed operands belong to the matched rule head

A compiler may place a rule's variables in arbitrary locals. An ordered
integer guard only observes the two original source operands and its written
branch polarity. When its variables occur in the matched head, every match
gives that same word. Checking a Boolean by itself is weaker: an incorrectly
read operand may leave the Boolean unchanged.

A missing match, or an operand whose value is not a scalar, supplies no
guard word. This is a law of the local observation, not an execution of the
body, a proof of the guard's authority, or a completeness claim about a
scheduler that has not visited the equation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.PreparedGuardEvidence

open DirectionalMatching

inductive Comparison where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

def Comparison.truth (op : Comparison) (left right : Int) : Bool :=
  match op with
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .gt => decide (right < left)
  | .ge => decide (right ≤ left)

universe u v
variable {σ : LPSignature.{u,u,v,u}}

inductive Operand (Name : Type u) where
  | argument (name : Name)
  | literal (value : Int)

def Operand.names {Name : Type u} : Operand Name → List Name
  | .argument name => [name]
  | .literal _ => []

structure Guard (Name : Type u) where
  op : Comparison
  left : Operand Name
  right : Operand Name
  keepWhen : Bool

structure Word where
  left : Int
  right : Int
  passes : Bool
  deriving DecidableEq, Repr

def value (decode : σ.constants → Option Int) (image : Subst σ) : Operand σ.vars → Option Int
  | .literal n => some n
  | .argument name => match image name with
    | .const c => decode c
    | _ => none

def read (decode : σ.constants → Option Int) (image : Subst σ)
    (guard : Guard σ.vars) : Option Word := do
  let left ← value decode image guard.left
  let right ← value decode image guard.right
  return ⟨left,right,guard.op.truth left right == guard.keepWhen⟩

variable [DecidableEq σ.vars]

def supplied (equations : List (Term σ × Term σ)) (name : σ.vars) : Prop :=
  ∃ pair ∈ equations, name ∈ pair.1.freeVars

private theorem value_unique (decode : σ.constants → Option Int)
    {equations : List (Term σ × Term σ)} {a b : Subst σ}
    (ha : Matches a equations) (hb : Matches b equations)
    (operand : Operand σ.vars) (within : ∀ name ∈ operand.names, supplied equations name) :
    value decode a operand = value decode b operand := by
  cases operand with
  | literal _ => rfl
  | argument name =>
    obtain ⟨pair, appears, belongs⟩ := within name (by simp [Operand.names])
    simp only [value, matching_images_unique ha hb appears name belongs]

theorem read_unique (decode : σ.constants → Option Int) (guard : Guard σ.vars)
    {equations : List (Term σ × Term σ)} {a b : Subst σ}
    (ha : Matches a equations) (hb : Matches b equations)
    (within : ∀ name ∈ guard.left.names ++ guard.right.names, supplied equations name) :
    read decode a guard = read decode b guard := by
  unfold read
  rw [value_unique decode ha hb guard.left (fun name member => within name (by simp [member])),
    value_unique decode ha hb guard.right (fun name member => within name (by simp [member]))]

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Confirm an original guard word after an independently checked match. -/
def verify (decode : σ.constants → Option Int) (equations : List (Term σ × Term σ))
    (guard : Guard σ.vars) (claim : Word) : Option Bool :=
  match matchMany equations with
  | none => none
  | some image =>
    match read decode image guard with
    | none => none
    | some actual => if claim = actual then some actual.passes else none

theorem verified_raw_word (decode : σ.constants → Option Int)
    (equations : List (Term σ × Term σ)) (guard : Guard σ.vars) (claim : Word)
    {reported : Bool} (observed : verify decode equations guard claim = some reported)
    (within : ∀ name ∈ guard.left.names ++ guard.right.names, supplied equations name)
    {other : Subst σ} (matchAtSource : Matches other equations) :
    read decode other guard = some claim ∧ reported = claim.passes := by
  cases picked : matchMany equations with
  | none => simp [verify,picked] at observed
  | some image =>
    have same := read_unique decode guard (matchMany_sound _ _ picked).2 matchAtSource within
    rw [← same]
    cases word : read decode image guard with
    | none => simp [verify,picked,word] at observed
    | some expected =>
      by_cases good : claim = expected
      · subst expected
        have samePass : claim.passes = reported := by
          simpa [verify,picked,word] using observed
        exact ⟨rfl,samePass.symm⟩
      · simp [verify,picked,word,good] at observed

theorem complete_for_supported_match (decode : σ.constants → Option Int)
    (equations : List (Term σ × Term σ)) (guard : Guard σ.vars)
    (within : ∀ name ∈ guard.left.names ++ guard.right.names, supplied equations name)
    {image : Subst σ} (fixed : RigidUnification.Fixes (fun name => name ∈ subjectVars equations) image)
    (matched : Matches image equations) (claim : Word) (readAtSource : read decode image guard = some claim) :
    verify decode equations guard claim = some claim.passes := by
  obtain ⟨reference, source⟩ := matchMany_complete equations image fixed matched
  have same := read_unique decode guard matched (matchMany_sound _ _ source).2 within
  have actual := same.symm.trans readAtSource
  simp [verify,source,actual]

namespace Controls

abbrev sig : LPSignature :=
  { constants := Int, vars := Nat, functionSymbols := Unit,
    functionArity := fun _ => 0, relationSymbols := Unit, relationArity := fun _ => 0 }

def matchedInput : List (Term sig × Term sig) :=
  [(.var 0,.const 2),(.var 1,.const 7)]

def less : Guard Nat := ⟨.lt,.argument 0,.argument 1,true⟩

theorem same_boolean_does_not_validate_a_wrong_operand :
    verify (σ := sig) some matchedInput less ⟨2,7,true⟩ = some true ∧
      Comparison.truth .lt 2 8 = true ∧
      verify (σ := sig) some matchedInput less ⟨2,8,true⟩ = none := by
  decide_cbv

theorem repeated_variable_mismatch_has_no_guard_word :
    verify (σ := sig) some [(.var 0,.const 2),(.var 0,.const 7)]
      ⟨.lt,.argument 0,.literal 8,true⟩ ⟨2,8,true⟩ = none := by
  decide_cbv

end Controls
end Mettapedia.Logic.LP.PreparedGuardEvidence
