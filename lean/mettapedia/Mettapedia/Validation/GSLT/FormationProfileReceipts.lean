module

public import Mettapedia.Validation.GSLT.FormationProfileEvidence

/-!
# Scoped typing and typed beta across the authored profiles

A product over a natural number has a genuinely dependent body.
Inside the second binder, the body uses the nearest assumption while
its type is checked using the earlier, weakened one. The two extensions
then admit respectively the polymorphic identity and a type operator.
All positions below are positions of the original selected table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open LanguageDef.LF (Srt)
open LanguageDef.LFProfile (ProductRule Profile typeTypeType typeKindKind kindKindKind)
open FormationLaws.Transport (Stage Plan Arrow Certified)
open FormationLaws.Patterns.Closed (Proposal)
open FormationActions.Inventory (receipt word)
open FormationLaws.Patterns.Closed (run)

def atom (s : String) := Pattern.apply s []
def constant (s : String) := Pattern.apply "Const" [atom s]
def lam (a b : Pattern) := Pattern.apply "Lam" [a,.lambda none b]
def pi (a b : Pattern) := Pattern.apply "Pi" [a,.lambda none b]
def app (f a : Pattern) := Pattern.apply "App" [f,a]
def nat := constant "Nat"
def zero := constant "Zero"
def one := constant "One"
def family := constant "Family"
def fiber (a : Pattern) := app family a
def carrier := sort .type
def kindSort := sort .kind
def small := level .type
def large := level .kind

def factAt (i : Nat) : Proposal := .apply i [] []
def natType : Proposal := .apply 1 [atom "Nat",carrier] [factAt 9]
def zeroType : Proposal := .apply 1 [atom "Zero",nat] [factAt 11]
def axiomProof : Proposal := .apply 0 [small,large] [factAt 6]
def familyType : Proposal := .apply 1 [atom "Family",pi nat carrier] [factAt 10]
def application (k : Nat) : Proposal :=
  .apply 4 [family,.bvar k,nat,carrier] [familyType,.hyp k]

structure Claim where
  head : String
  args : List Pattern
  proof : Proposal

def Claim.check (q : Claim) (P : Stage) : Bool :=
  run P.program .empty 1 q.head q.args q.proof

/-- Under the outer binder the type of the identity argument is
`Family n` in LF and the type variable itself in the polymorphic case. -/
structure Identity where
  domain : Pattern
  body : Pattern → Pattern
  domainSort : Pattern
  premise : Proposal
  inScope : Nat → Proposal
  formation : Nat

def dependent : Identity := ⟨nat,fiber,small,natType,application,7⟩
def polymorphic : Identity := ⟨carrier,id,large,axiomProof,.hyp,13⟩

namespace Identity

variable (d : Identity)

def inner (i : Nat) := d.body (.bvar i)
def term := lam (d.inner 0) (.bvar 0)
def type := pi (d.inner 0) (d.inner 1)
def source := lam d.domain d.term
def target := pi d.domain d.type

def innerType (k : Nat := 1) : Proposal :=
  .apply 2 [d.inner 0,d.inner 1,small,small,small] [d.inScope 0,d.inScope k,factAt 7]

def innerTerm (h : Nat := 0) : Proposal :=
  .apply 3 [d.inner 0,.bvar 0,d.inner 1,small,small,small]
    [d.inScope 0,.hyp h,d.inScope 1,factAt 7]

def productProof : Claim :=
  ⟨"typing",[d.target,carrier],.apply 2 [d.domain,d.type,d.domainSort,small,small]
    [d.premise,d.innerType 1,factAt d.formation]⟩

def introduction (localAt : Nat := 0) (outerAt : Nat := 1) : Claim :=
  ⟨"typing",[d.source,d.target],.apply 3 [d.domain,d.term,d.type,d.domainSort,small,small]
    [d.premise,d.innerTerm localAt,d.innerType outerAt,factAt d.formation]⟩

def applied (x : Pattern) (arg : Proposal) : Claim :=
  ⟨"typing",[app d.source x,pi (d.body x) (d.body x)],
    .apply 4 [d.source,x,d.domain,d.type] [(d.introduction 0 1).proof,arg]⟩

def beta (x : Pattern) (arg : Proposal) : Claim :=
  ⟨"beta",[app d.source x,lam (d.body x) (.bvar 0),pi (d.body x) (d.body x)],
    .apply 5 [d.domain,x,d.term,d.type,d.domainSort,small,small]
      [d.premise,arg,d.innerTerm 0,d.innerType 1,factAt d.formation]⟩

def claims (x : Pattern) (arg : Proposal) :=
  [d.productProof,d.introduction 0 1,d.applied x arg,d.beta x arg]

end Identity

def familyKind : Claim :=
  ⟨"typing",[pi nat carrier,kindSort],
    .apply 2 [nat,carrier,small,large,large] [natType,axiomProof,factAt 8]⟩

def operatorType : Claim :=
  ⟨"typing",[pi carrier carrier,kindSort],
    .apply 2 [carrier,carrier,large,large,large] [axiomProof,axiomProof,factAt 14]⟩

def operatorTerm : Claim :=
  ⟨"typing",[lam carrier (.bvar 0),pi carrier carrier],
    .apply 3 [carrier,.bvar 0,carrier,large,large,large] [axiomProof,.hyp 0,axiomProof,factAt 14]⟩

def operatorBeta : Claim :=
  ⟨"beta",[app (lam carrier (.bvar 0)) nat,nat,carrier],
    .apply 5 [carrier,nat,.bvar 0,carrier,large,large,large]
      [axiomProof,natType,.hyp 0,axiomProof,factAt 14]⟩

def common := familyKind :: dependent.claims zero zeroType
def overTypes := polymorphic.claims nat natType
def overKinds := [operatorType,operatorTerm,operatorBeta]

def damaged : List Claim :=
  let step := dependent.beta zero zeroType
  let subject := app dependent.source zero
  let wrong : Proposal := .apply 2 [carrier,carrier,large,large,large] [axiomProof,axiomProof,factAt 13]
  [dependent.introduction 1 1,dependent.introduction 0 0,polymorphic.introduction 1 1,
    polymorphic.introduction 0 0,
    {step with args := [subject,lam (fiber one) (.bvar 0),pi (fiber zero) (fiber zero)]},
    {step with args := [subject,lam (fiber zero) (.bvar 0),pi (fiber one) (fiber one)]},
    {operatorType with proof := wrong}]

end Mettapedia.Validation.GSLT.FormationProfiles
