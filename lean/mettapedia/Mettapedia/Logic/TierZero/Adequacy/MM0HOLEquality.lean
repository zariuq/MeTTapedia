module

public import Mettapedia.Logic.TierZero.PresentationPushout
public import Mettapedia.Languages.MM0.Kernel.ProofChecking
public import Mettapedia.Languages.HOLLight.Rules

/-! # A shared equality interface for MM0 and HOL Light

The object vocabulary is the point and the three parameters of the native MM0
fixture. The interface admits hypotheses, reflexivity and ordered transitivity.
The MM0 side computes its instances by the original simultaneous-substitution
checker. The HOL side checks REFL or TRANS and reads its sequent. On these
presentations the legs preserve and reflect open derivability. No reflection
in the unrestricted native theories is required.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality
open Mettapedia.Languages
open MM0.Kernel OpenTheory HOLLight
open PresentationTransport

inductive Obj where | point | x | y | z deriving DecidableEq, Inhabited, Repr
structure Equation where
  left : Obj
  right : Obj
  deriving DecidableEq, Inhabited, Repr

inductive Step where
  | refl (a : Obj)
  | trans (a b c : Obj)
  deriving DecidableEq

def premises : Step → List Equation
  | .refl _ => []
  | .trans a b c => [⟨a,b⟩,⟨b,c⟩]

def conclusion : Step → Equation
  | .refl a => ⟨a,a⟩
  | .trans a _ c => ⟨a,c⟩

def mmObject : Obj → Preterm
  | .point => .term 0
  | .x => .var 0
  | .y => .var 1
  | .z => .var 2

def eqExpr (l r : Preterm) := Preterm.app (.app (.term 1) l) r
def mmImage (e : Equation) := eqExpr (mmObject e.left) (mmObject e.right)

def objBinder := Binder.regular 1 ∅
def signature : TermSignature
  | 0 => some ⟨[],1,∅⟩
  | 1 => some ⟨[objBinder,objBinder],0,∅⟩
  | _ => none

def reflDecl : TheoremDecl := ⟨[objBinder],[],eqExpr (.var 0) (.var 0)⟩
def transDecl : TheoremDecl := ⟨[objBinder,objBinder,objBinder],
  [eqExpr (.var 0) (.var 1),eqExpr (.var 1) (.var 2)],eqExpr (.var 0) (.var 2)⟩

def mmCheck (r : Step) : Option (List Preterm × Preterm) := do
  let (d,ts) := match r with
    | .refl a => (reflDecl,[mmObject a])
    | .trans a b c => (transDecl,[mmObject a,mmObject b,mmObject c])
  let out ← TheoremDecl.instantiate? signature [objBinder,objBinder,objBinder] d ts
  return (out.hypotheses,out.conclusion)

def objName : Obj → String
  | .point => "mm0_point"
  | .x => "mm0_x"
  | .y => "mm0_y"
  | .z => "mm0_z"
def holObject (a : Obj) := CanonicalTerm.free ⟨.global (objName a),Ty.bool⟩
def holImage (e : Equation) :=
  CanonicalTerm.equalityOfSameType (holObject e.left) (holObject e.right) rfl

def assumeEq (e : Equation) := Theorem.emptyResult {holImage e} (holImage e)

def holCheck (r : Step) : Option (List CanonicalTerm × CanonicalTerm) := do
  let req := match r with
    | .refl a => InferenceRequest.refl (holObject a)
    | .trans a b c => .trans (assumeEq ⟨a,b⟩) (assumeEq ⟨b,c⟩)
  let result ← req.check
  return (req.premises.map (·.sequent.concl),result.sequent.concl)

theorem checkedMM (r : Step) :
    mmCheck r = some ((premises r).map mmImage,mmImage (conclusion r)) := by
  cases r with
  | refl a => cases a <;> decide +kernel
  | trans a b c => cases a <;> cases b <;> cases c <;> decide +kernel

theorem checkedHOL (r : Step) :
    holCheck r = some ((premises r).map holImage,holImage (conclusion r)) := by
  cases r with
  | refl a => cases a <;> decide +kernel
  | trans a b c => cases a <;> cases b <;> cases c <;> decide +kernel

abbrev pres {J : Type} (inferStep : Step → Option (List J × J)) : Presentation where
  J := J
  R := Step
  A := Unit
  inst r _ := inferStep r
  side _ := false
abbrev base : Presentation := pres (fun r => some (premises r,conclusion r))
abbrev mm : Presentation := pres mmCheck
abbrev hol : Presentation := pres holCheck

theorem map_preserves {J : Type} {k : Step → Option (List J × J)} {f : Equation → J}
    (law : ∀ r, k r = some ((premises r).map f,f (conclusion r))) :
    Preserves base (pres k) f := by
  apply (implements_iff_preserves (P := base) (Q := pres k) f).mp
  intro r a ps c found
  cases found
  apply Derivable.rule (P := pres k) (r := r) (a := ()) (ps := (premises r).map f)
  · exact law r
  · intro j m _
    apply Derivable.hyp
    simpa [obligations,base,pres] using m

private theorem map_reflects {J : Type} {k : Step → Option (List J × J)} {f : Equation → J}
    (inj : Function.Injective f) (law : ∀ r, k r = some ((premises r).map f,f (conclusion r))) :
    Reflects base (pres k) f := by
  let g := Function.invFun f
  have inv : Function.LeftInverse g f := Function.leftInverse_invFun inj
  have invEq : ∀ a, g (f a) = a := inv
  have back : Preserves (pres k) base g := by
    apply (implements_iff_preserves (P := pres k) (Q := base) g).mp
    intro r a ps c found
    change k r = _ at found
    rw [law r] at found
    cases found
    rw [invEq]
    apply Derivable.rule (P := base) (r := r) (a := ()) rfl
    intro q m _
    apply Derivable.hyp
    simp [obligations,pres,List.map_map,Function.comp_def,invEq,m]
  intro Γ j d
  simpa [List.map_map,Function.comp_def,invEq] using back _ _ d

private def recover {J : Type} [DecidableEq J] (f : Equation → J) (j : J) : Equation :=
  let os := [Obj.point,Obj.x,Obj.y,Obj.z]
  ((os.flatMap fun a => os.map (Equation.mk a)).find? (fun e => decide (f e = j))).getD default

private theorem mmInjective : Function.Injective mmImage := by
  apply Function.LeftInverse.injective (g := recover mmImage)
  rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel

private theorem holInjective : Function.Injective holImage := by
  apply Function.LeftInverse.injective (g := recover holImage)
  rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel

def mmLeg : Pushout.Translation base mm := ⟨mmImage,map_preserves checkedMM⟩
def holLeg : Pushout.Translation base hol := ⟨holImage,map_preserves checkedHOL⟩

theorem glued_claim (e : Equation) :
    Pushout.left mmLeg holLeg (mmImage e) = Pushout.right mmLeg holLeg (holImage e) :=
  Pushout.agree .. 
theorem mm_conservative : Reflects mm (Pushout.presentation mmLeg holLeg) (Pushout.left mmLeg holLeg) :=
  Pushout.left_reflects_of_right_reflects mmLeg holLeg (map_reflects holInjective checkedHOL)
theorem hol_conservative : Reflects hol (Pushout.presentation mmLeg holLeg) (Pushout.right mmLeg holLeg) :=
  Pushout.right_reflects_of_left_reflects mmLeg holLeg (map_reflects mmInjective checkedMM)

end Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality
