module

public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingDecides

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose

/-!
# When demand cannot change a state update

The configuration evaluator substitutes the second argument of
change-state! directly. The standalone PeTTa definition evaluates it.
For a variable or a literal those operations give exactly the same
value without affecting the state. Check this syntactically at every
occurrence, including those beneath a case or let.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


namespace CellWrites

def literal : Atom → Bool
  | .expression (_::_) => false
  | _ => true

def compatible : Atom → Bool
  | .expression [.symbol "change-state!",_,arg] => literal arg
  | .expression (.symbol "change-state!" :: _) => false
  | _ => true

def check (p : Program) := p.equations.all fun eq =>
  (Unifying.subterms eq.body).all compatible

theorem literal_evaluation {x : Atom} (ok : literal x = true)
    (p : Program) (s : State) (b : Subst) :
    Returns p s b x s [applySubst b x] := by
  cases x with
  | var => exact Returns.variable _ _ _ _
  | symbol => exact Returns.symbol _ _ _ _
  | grounded => exact Returns.grounded _ _ _ _
  | expression xs =>
    cases xs with
    | nil => exact Returns.empty _ _ _
    | cons => contradiction

theorem agrees {p : Program} (ok : check p = true)
    {eq : SpaceSemantics.Equation} (member : eq ∈ p.equations)
    {key payload : Atom}
    (appears : form "change-state!" [key,payload] ∈ Unifying.subterms eq.body)
    (s : State) (b : Subst) : Returns p s b payload s [applySubst b payload] := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp ok eq member) _ appears
  exact literal_evaluation found _ _ _

/-- The restriction is observable even without effects in the argument. -/
theorem sum_distinguishes (p : Program) (s : State) :
    let e := form "+" [.grounded (.int 1),.grounded (.int 2)]
    compatible (form "change-state!" [.symbol "c",e]) = false ∧
    Returns p s [] e s [.grounded (.int 3)] ∧ applySubst [] e ≠ .grounded (.int 3) := by
  exact ⟨rfl,Returns.add (i := 1) (j := 2) (Returns.grounded _ _ _ _) (Returns.grounded _ _ _ _),
    by intro h; cases h⟩

end CellWrites

end Mettapedia.Languages.MeTTa.PeTTa.Serial
