module

public import Mettapedia.Languages.HOLLight.TypeInstantiationSupport

/-!
# Capture despite an empty type intersection

Instantiate the argument type of the binder in the term
`λ(x : A). (x : bool)`. Its body has no type variable. Replacing A
by bool would capture that free x, so the binder must be freshened.
The old and new names denote distinct variables by their types alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.SubstitutionSupport.Controls

open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord
open RuleModulePrimitives RuleModuleComparisonLaws RuleModuleInterning RuleModuleKernelSyntax

def one : Lane Str := fun _ => 0
def shared : Lane HTerm := fun _ => 0
def separatedTypes : Lane HTerm
  | .Var _ (.Tyvar _) => 0
  | _ => 1

def x := Str.ncons (.byte .x7 .x8) .nnil
def alpha := Ty.Tyvar nmA
def old := Term.Var x alpha
def image := Term.Var x boolTy
def fresh := Term.Var (strPrime x) boolTy
def env := TmPairs.cons old image .nil
def change := TyPairs.cons boolTy alpha .nil
def sample := Term.Abs old image

def wellTyped : WTerm SymEnv.base sample :=
  WTerm.mkAbs x alpha (WTerm.mkVar _ x boolTy)

theorem danger :
    separated (typeDomain one change) (typeSupport one image) = true ∧
    separated (bit (separatedTypes old)) (term separatedTypes image) = true ∧
    separated (changed separatedTypes env) (term separatedTypes image) = false ∧
    typeSubst change boolTy = boolTy ∧ typeSubst change alpha = boolTy := by decide +kernel

theorem uncaptured : InstRec .nil change image (.ok image) :=
  typed_inst one shared (WTerm.mkVar SymEnv.base x boolTy) .nil change danger.1 (none_left _)

theorem capture :
    InstRec env change image (.clash image) ∧ ¬ InstRec env change image (.ok image) := by
  constructor
  · exact .varClash rfl
  · intro step
    unfold image at step
    cases step with
    | varOk test =>
      have bad : tmEq (tmpRevAssocD (.Var x (typeSubst change boolTy)) env
          (.Var x boolTy)) (.Var x boolTy) = .no := by decide +kernel
      rw [bad] at test
      contradiction

theorem renamed : Inst change sample (.Abs fresh image) := by
  refine .cons (.absClashRename (n2 := strPrime x) (ty2 := boolTy)
    (t2 := image) (ifr := .tmcons image .tmnil) capture.1 ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · exact .prime rfl (.fresh rfl)
  · exact .var
  · exact .absOk (.varOk rfl)

/-- The same word cannot distinguish a bound from a free occurrence.
Clearing a binder's bit would suppress this free occurrence. -/
theorem shadow :
    term shared (.Abs old image) = term shared (.Abs image image) ∧
    occurs shared x boolTy (.Abs old image) = .yes ∧
    occurs shared x boolTy (.Abs image image) = .no ∧
    (term shared (.Abs old image) &&& ~~~bit (shared old)) = 0 := by decide +kernel

theorem untouched_body :
    VsubstRec (.cons image old .nil) (.Abs image image) (.Abs image image) :=
  skipped separatedTypes _ _ (by decide +kernel)

end Mettapedia.Languages.HOLLight.SubstitutionSupport.Controls
