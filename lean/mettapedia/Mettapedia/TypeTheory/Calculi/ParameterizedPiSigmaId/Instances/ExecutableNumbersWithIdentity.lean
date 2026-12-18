module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableTowerNumbersWeakHead

/-!
# Executable reduction with both natural recursion and identity elimination

Only the last argument is inspected for either computation. In particular
the other five arguments of J need not reduce to recognize reflexivity.
Their typing is checked separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ExecutableNumbersWithIdentity

open NumbersWithIdentity

variable (l : Levels)

instance (head : Tower.Head) : Decidable ((rules l).isUniverse head) :=
  ExecutableTowerChoices.universeDecidable head

instance : DecidableRel (rules l).headEq := LevelTower.instDecidableHeadEq
instance : DecidableRel (rules l).cumulative := LevelTower.instDecidableCumulative

instance (head : Tower.Head) : Decidable ((setting l).R.isUniverse head) :=
  ExecutableTowerChoices.universeDecidable head

instance : DecidableRel (setting l).R.headEq := LevelTower.instDecidableHeadEq
instance : DecidableRel (setting l).R.cumulative := LevelTower.instDecidableCumulative

def choices : ExecutableChecking.HeadChoices (rules l) where
  typing h := some (ExecutableTowerChoices.typing h)
  join := ExecutableTowerChoices.join

def root : ExecutableReduction.RootEvaluator (rules l) := fun {_} term =>
  match term with
  | .app (.app (.app (.app (.app (.app (.const name) A) x) P) d) y) (.refl z) =>
    if h : name = J then some ⟨d,by subst name; exact .inr ⟨A,x,P,d,y,z,rfl,rfl⟩⟩
    else none
  | other => do
    let r ← ExecutableTowerNumbers.root l.number other
    return ⟨r.val, .inl r.property⟩

def plan : ExecutableWeakHead.Plan Tower.Head := fun {_} term =>
  match term with
  | .app (.app (.app (.app (.app (.app (.const name) _) _) _) _) _) _ =>
    if name = J then [.argument .here] else []
  | other => ExecutableTowerNumbersWeakHead.plan other

def reducer : ExecutableReduction.Reducer (rules l) := fun fuel {_} term => do
  let r ← ExecutableWeakHead.run (rules l) (root l) plan fuel term
  return ⟨r.value,r.reduction⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ExecutableNumbersWithIdentity
