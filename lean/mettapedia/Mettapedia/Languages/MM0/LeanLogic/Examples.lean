module

public import Mettapedia.Languages.MM0.LeanLogic.Compiler
public import Mettapedia.Languages.MM0.LeanLogic.Derived
public import Mettapedia.Languages.MM0.LeanLogic.Implicit
public import Mettapedia.Languages.MM0.LeanLogic.World
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresControls
public meta import Mettapedia.Languages.MM0.LeanLogic.Compiler

/-! # Closed and hypothetical derivations exported to MM0 -/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic

open Lean4Lean Kernel

open Mettapedia.Logic.TierZero.Adequacy
open LeanHypothetical

structure Example where
  label : String
  bound : Nat
  facts : List Term
  conclusion : Term
  proof : Option Proof
  parameters : List (String × Nat)

def Example.context (ex : Example) : Kernel.Context :=
  ex.parameters.map (fun p => .regular p.2 ∅) ++ List.replicate ex.bound (.bound 9)

def exportDerivation (sig : TermSignature) (rules : TheoremSignature) {E : VEnv} {U : Nat} {Γ : List VExpr} {a b T : VExpr}
    (label : String) (bound : Nat) (facts : List Term)
    (d : Derives E U ⟨Γ.length,hyps Γ,eqJ a b T⟩) : Example :=
  let ctx : Kernel.Context := .regular 7 ∅ :: List.replicate bound (.bound 9)
  let hit := translateDerivation (Γ := Γ) d facts sig rules ctx
  Example.mk label bound facts (judgment U Γ a b T) (hit.map Subtype.val) [("E",7)]

namespace Examples

def P := VExpr.sort .zero
def T := VExpr.sort (.succ .zero)
def L := VExpr.sort (.param 0)

def polyId := VExpr.lam L (.lam (.bvar 0) (.bvar 0))
def polyType := VExpr.forallE L (.forallE (.bvar 0) (.bvar 1))

def polyProof : Derives VEnv.empty 1 ⟨(0 : Nat),[],eqJ polyId polyId polyType⟩ :=
  lamD (Γ := []) (u := .succ (.param 0)) (sortEqD (levelD (by decide) (by decide) rfl))
    (lamD (Γ := [L]) (u := .param 0)
      (varD (Γ := [L]) (i := 0) .here)
      (varD (Γ := [.bvar 0,L]) (i := 0) .here))

theorem polyTyped : VEnv.empty.HasType 1 [] polyId polyType :=
  sound polyProof (Γ := []) rfl

def propSort : Derives VEnv.empty 0 ⟨(0 : Nat),[],eqJ P P T⟩ :=
  sortEqD (Γ := []) (levelD (by trivial) (by trivial) rfl)

def typeSort : Derives VEnv.empty 0
    ⟨(0 : Nat),[],eqJ T T (.sort (.succ (.succ .zero)))⟩ :=
  sortEqD (Γ := []) (levelD (by trivial) (by trivial) rfl)

def idType : VExpr := .lam T (.bvar 0)
def idTyProof : Derives VEnv.empty 0 ⟨(0 : Nat), [], eqJ idType idType (.forallE T T)⟩ :=
  lamD (Γ := []) (u := .succ (.succ .zero)) typeSort
    (varD (Γ := [T]) (i := 0) .here)

def appProof : Derives VEnv.empty 0 ⟨(0 : Nat),[],eqJ (.app idType P) (.app idType P) T⟩ :=
  appD (Γ := []) (B := T) idTyProof propSort

def betaProof : Derives VEnv.empty 0 ⟨(0 : Nat),[],eqJ (.app idType P) P T⟩ :=
  betaD (Γ := []) (e := .bvar 0) (B := T) (varD (Γ := [T]) (i := 0) .here) propSort

def composeProof : Derives VEnv.empty 0 ⟨(0 : Nat),[],eqJ (.app idType P) (.app idType P) T⟩ :=
  transD (Γ := []) (b := P) betaProof (symmD (Γ := []) betaProof)

def convertProof : Derives VEnv.empty 0 ⟨(0 : Nat),[],eqJ P P T⟩ :=
  convD (Γ := []) (A := T) (u := .succ (.succ .zero)) typeSort propSort

def piProof : Derives VEnv.empty 0 ⟨(0 : Nat),[],
    eqJ (.forallE P (.bvar 0)) (.forallE P (.bvar 0)) (.sort (.imax (.succ .zero) .zero))⟩ :=
  piD (Γ := []) (u := .succ .zero) (v := .zero) propSort
    (varD (Γ := [P]) (i := 0) .here)

def arrow := VExpr.forallE P P
def etaProof : Derives VEnv.empty 0 ⟨(1 : Nat),hyps [arrow],
    eqJ (.lam P (.app (.bvar 1) (.bvar 0))) (.bvar 0) arrow⟩ :=
  etaD (Γ := [arrow]) (A := P) (B := P) (e := .bvar 0)
    (varD (Γ := [arrow]) (i := 0) .here)

def twoProofs : List VExpr := [.bvar 1,.bvar 0,P]
def irrelProof : Derives VEnv.empty 0 ⟨(3 : Nat),hyps twoProofs,
    eqJ (.bvar 1) (.bvar 0) (.bvar 2)⟩ :=
  proofIrrelD (Γ := twoProofs) (p := .bvar 2) (h := .bvar 1) (k := .bvar 0)
    (varD (Γ := twoProofs) (i := 2) (.there (.there .here)))
    (varD (Γ := twoProofs) (i := 1) (.there .here))
    (varD (Γ := twoProofs) (i := 0) .here)

def masked : VLevel := .imax (.succ (.param 0)) .zero

def maskProof : Derives VEnv.empty 1 ⟨(0 : Nat),[],eqJ (.sort masked) P (.sort (.succ masked))⟩ :=
  sortEqD (Γ := []) (levelD (l := masked) (l' := .zero) (by decide) (by trivial) VLevel.imax_zero)

def ci : VConstant := ⟨1,.sort (.succ (.param 0))⟩
def aliasAt (l : VLevel) : VExpr := .const .anonymous [l]
def unfoldAlias : VDefEq := ⟨1,aliasAt (.param 0),L,ci.type⟩

def exampleEnv : VEnv where
  constants name := if name = .anonymous then some ci else none
  defeqs df := df = unfoldAlias

theorem closed : LeanCore.EnvClosed exampleEnv where
  constants n info h := by
    change (if n = .anonymous then some ci else none) = some info at h
    split at h
    · obtain rfl := Option.some.inj h
      trivial
    · contradiction
  defeqs df h := by
    change df = unfoldAlias at h
    subst df
    exact ⟨trivial,trivial,trivial⟩

theorem licensed :
    World.Licensed exampleEnv [declaration .anonymous ci,equation unfoldAlias] := by
  intro t ht
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl
  · exact .inl ⟨.anonymous,ci,by simp [exampleEnv],rfl⟩
  · exact .inr ⟨unfoldAlias,rfl,rfl⟩

/-- A proof of the same symbol at a different type would require a
different world. This quantifies over all MM0 proof producers. -/
theorem wrong_type {sig : TermSignature} {rules : List TheoremDecl} {ctx : Kernel.Context}
    (safe : World.checkTable rules = true) :
    ¬ Kernel.Derives sig (fun _ => none) (fun i => rules[i]?) ctx
      [declaration .anonymous ci,equation unfoldAlias] (declaration .anonymous ⟨1,P⟩) := by
  intro forged
  have mismatch := World.reflect_constant safe closed licensed (by trivial) forged
  simp [exampleEnv,ci,P] at mismatch

#print axioms wrong_type

def constProof : Derives exampleEnv 0 ⟨(0 : Nat),[],eqJ (aliasAt .zero) (aliasAt .zero) T⟩ :=
  constD (c := .anonymous) (ci := ci) (ls := [.zero]) (ls' := [.zero])
    closed (by simp [exampleEnv]) (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)

def extraProof : Derives exampleEnv 0 ⟨(0 : Nat),[],eqJ (aliasAt .zero) P T⟩ :=
  extraD (df := unfoldAlias) (ls := [.zero]) closed rfl (by simp [VLevel.WF]) rfl

local instance : DecidablePred VEnv.empty.defeqs := fun _ => inferInstanceAs (Decidable False)

theorem emptyClosed : LeanCore.EnvClosed VEnv.empty :=
  ⟨fun _ _ h => by simp [VEnv.empty] at h,fun _ h => h.elim⟩

def hints : LeanLogicSearch.Hints where
  assignments _ _ r := LeanHypotheticalSearch.Examples.assignments r.context

def identity := VExpr.lam P (.bvar 0)
def identityType := VExpr.forallE P P

/-- This witness starts at the concrete rule reader and executable search.
The source is checked even when an MM0 rule table is supplied at runtime. -/
def searched (sig : TermSignature) (rules : TheoremSignature) : Example :=
  let ctx : Context := [.regular 7 ∅, .bound 9]
  let hit := translate emptyClosed 0 hints 3 [] [] identity identity identityType sig rules ctx
  Example.mk "sourceId" 1 [] (judgment 0 [] identity identity identityType) (hit.map Subtype.val) [("E",7)]

#guard (candidates emptyClosed 0 hints 2 [] [] identity identity identityType).isEmpty
#guard (candidates emptyClosed 0 hints 3 [] [] (.bvar 0) (.bvar 0) P).isEmpty
#guard (candidates emptyClosed 0 hints 3 [] [] P T T).isEmpty

/-- The existing eight-node Lean core proof, with its three original
context citations. Neither this producer nor the direct path searches
for a replacement proof. -/
def implicitId (sig : TermSignature) (rules : TheoremSignature) : Example :=
  let ctx : Context := [.regular 7 ∅, .bound 9, .bound 9]
  let hit := Implicit.translate emptyClosed ⟨2,[]⟩ 1 [[],[L],[.bvar 0,L]]
    LeanCore.Controls.polyIdProof (.node 7) [] [] polyId polyId polyType sig rules ctx
  Example.mk "implicitId" 2 [] (judgment 1 [] polyId polyId polyType) (hit.map Subtype.val) [("E",7)]

def wrongCitation (sig : TermSignature) (rules : TheoremSignature) : Bool :=
  let ctx : Context := [.regular 7 ∅, .bound 9, .bound 9]
  (Implicit.translate emptyClosed ⟨2,[]⟩ 1 [[],[L]]
    LeanCore.Controls.polyIdProof (.node 7) [] [] polyId polyId polyType sig rules ctx).isSome

def raised : VLevel := .succ (.succ (.max (.param 0) (.param 1)))
def distributed : VLevel := .max (.succ (.succ (.param 0))) (.succ (.succ (.param 1)))

def distributionProof : Derives VEnv.empty 2
    ⟨(0 : Nat),[],eqJ (.sort raised) (.sort distributed) (.sort (.succ raised))⟩ :=
  sortEqD (Γ := []) (levelD (l := raised) (l' := distributed) (by decide) (by decide)
    (VLevel.equiv_def.mpr fun _ => by simp [raised,distributed,VLevel.eval]))

def positiveImax : VLevel := .imax (.param 0) (.succ (.param 1))
def joinLevel : VLevel := .max (.param 0) (.succ (.param 1))

def imaxProof : Derives VEnv.empty 2
    ⟨(0 : Nat),[],eqJ (.sort positiveImax) (.sort joinLevel) (.sort (.succ positiveImax))⟩ :=
  sortEqD (Γ := []) (levelD (l := positiveImax) (l' := joinLevel) (by decide) (by decide)
    (VLevel.IsNeverZero.imax_eq_max (fun _ => Nat.succ_ne_zero _)))

def derivedCases : List Example :=
  [⟨"leftTyping",0,[Derived.eq 3 4 5],Derived.eq 3 3 5,some Derived.left,("E",7)::Derived.params⟩,
   ⟨"rightTyping",0,[Derived.eq 3 4 5],Derived.eq 4 4 5,some Derived.right,("E",7)::Derived.params⟩,
   ⟨"convertRight",0,[Derived.eq 3 4 5,Derived.typeEq 5 6 7],Derived.eq 4 4 6,
     some Derived.convertRight,("E",7)::Derived.params ++ Derived.extra⟩]

/-- The standalone structural judgments have no world parameter.
Remove its reserved slot, refusing any reference to it. -/
def dropWorld : Kernel.Substitution
  | 0 => none
  | i+1 => some (.var i)

mutual
def structuralProof : Proof → Option Proof
  | .theoremApp i args children => do
    return .theoremApp i (← args.mapM (·.substitute dropWorld)) (← structuralChildren children)
  | _ => none
termination_by structural p => p

def structuralChildren : List Proof → Option (List Proof)
  | [] => some []
  | h :: t => do return (← structuralProof h) :: (← structuralChildren t)
termination_by structural l => l
end

def independent (label : String) (bound : Nat) (goal : Term) (pf : Proof) : Example :=
  let stated := goal.substitute dropWorld
  Example.mk label bound [] (stated.getD goal) (stated.bind fun _ => structuralProof pf) []

/-- Structural claims are checked separately from typing. In particular,
selection from an empty list witnesses the default of level substitution.
It supplies no proof of parameter scope. -/
def structural : List Example :=
  let i := VLevel.param 0
  let j := VLevel.param 1
  let z := VLevel.zero
  let l := VLevel.imax j (.max z i)
  let ls := [z,VLevel.succ z]
  let e := VExpr.lam (.sort l) (.forallE (.sort i) (.app (.bvar 1) (.bvar 0)))
  let b := VExpr.lam P (.forallE (.bvar 1) (.app (.bvar 2) (.bvar 0)))
  let (opened,pf) := Instantiation.opening (fresh 0) (expr 0 P) (names 1) 1 b
  let levelExample := fun label n a b => Example.mk label 0 []
    (op .equiv [num n,level a,level b]) (Universe.prove n a b) []
  [levelExample "levelScope" 2 l l,
   levelExample "caseOnJoin" 1 (.imax z (.max z i)) i,
   levelExample "caseOnRaisedJoin" 1 (.imax z (.succ (.max z i))) (.succ i),
   levelExample "dominated" 1 (.max i (.succ i)) (.succ i),
   ⟨"defaultLevel",0,[],op .select [levels [],num 0,level z],some (Instantiation.select [] 0),[]⟩,
   independent "instantiateUnderBinders" 2
     (op .instExpr [levels ls,expr 0 e,expr 0 (e.instL ls)]) (Instantiation.expression ls 0 e),
   independent "openUnderBinders" 3 (op .subst [fresh 0,expr 0 P,expr 1 b,opened]) pf]

def casesToExport (sig : TermSignature) (rules : TheoremSignature) : List Example :=
  derivedCases ++
  [exportDerivation sig rules (Γ := []) "positiveImax" 0 [] imaxProof,
   exportDerivation sig rules (Γ := []) "nestedSuccessor" 0 [] distributionProof,
   searched sig rules,
   implicitId sig rules,
   exportDerivation sig rules (Γ := []) "polyId" 2 [] polyProof,
   exportDerivation sig rules (Γ := []) "applyId" 1 [] appProof,
   exportDerivation sig rules (Γ := []) "betaId" 1 [] betaProof,
   exportDerivation sig rules (Γ := []) "byTrans" 1 [] composeProof,
   exportDerivation sig rules (Γ := []) "byConv" 0 [] convertProof,
   exportDerivation sig rules (Γ := []) "depPi" 1 [] piProof,
   exportDerivation sig rules (Γ := [arrow]) "byEta" 2 [] etaProof,
   exportDerivation sig rules (Γ := twoProofs) "irrelevance" 3 [] irrelProof,
   exportDerivation sig rules (Γ := []) "levelMask" 0 [] maskProof,
   exportDerivation sig rules (Γ := []) "byConst" 0 [declaration .anonymous ci] constProof,
   exportDerivation sig rules (Γ := []) "byEquation" 0 [equation unfoldAlias] extraProof] ++ structural

#print axioms polyTyped
end Examples
end Mettapedia.Languages.MM0.LeanLogic
