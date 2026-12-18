module

public import Mettapedia.Validation.GSLT.FormationProfiles
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawApplicationSite

/-!
# Application across the authored formation profiles

Check the occurrence against the two readings of the selected theory.
The dependent identity tests both substitution under the inner product
and the distinction between the caller's hypothesis and its nearest binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles.Applications

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (instantiateBVar instantiateBVarAt liftBVars liftBVars_zero)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open FormationLaws.Patterns
open FormationLaws.Patterns.Closed (Proposal check)

/-- The selected source, original visit and two independent readings
all give the same ordinal to the application clause. -/
structure Reading (files : Files Atom) (p : Layer) where
  snapshot : Snapshot
  loaded : load files p = .ok snapshot
  verified : snapshot.verify p
  site : Application.Site snapshot.stage.program
  ordinal : site.position = 4
  typing : site.head.val = 3
  origin : (snapshot.stage.program.input.ordinary[4]?).map (·.1.val) = some 4
  shared : ∃ r, snapshot.shared.rules[4]? = some r ∧ agrees r Application.rule

def read (files : Files Atom) (p : Layer) : Decode (Reading files p) := do
  let ⟨x,loaded⟩ ← DependentJudgments.Guards.known (load files p)
  let some s := Application.locate x.stage.program x.stage.literal 4
    | throw s!"{p.name} has no Application at 4"
  match h : x.shared.rules[4]? with
  | none => throw s!"{p.name} has no shared rule at 4"
  | some r =>
    if ok : x.verify p ∧ s.position = 4 ∧ s.head.val = 3 ∧
        (x.stage.program.input.ordinary[4]?).map (·.1.val) = some 4 ∧ agrees r Application.rule then
      return ⟨x,loaded,ok.1,s,ok.2.1,ok.2.2.1,ok.2.2.2.1,r,h,ok.2.2.2.2⟩
    else throw s!"{p.name} changed the profile or its Application occurrence"

variable {files : Files Atom} {p : Layer}

/-- The second copy of the argument lies under the inner binder. -/
theorem dependent_result (a : Pattern) :
    instantiateBVar a dependent.type = pi (fiber a) (fiber (liftBVars 0 1 a)) := by
  simp [instantiateBVar,dependent,Identity.type,Identity.inner,pi,fiber,app,family,constant,
    atom,instantiateBVarAt,liftBVars_zero]

theorem Reading.dependent_iff (r : Reading files p) (q : r.snapshot.stage.goal)
    (a T : Pattern) (n : Nat) (cf ca : r.snapshot.stage.receipt) :
    r.snapshot.stage.replay (.rule 4 (Application.assign dependent.source a nat dependent.type)
      n [cf,ca]) (r.site.ask q (app dependent.source a) T) ↔
      T = pi (fiber a) (fiber (liftBVars 0 1 a)) ∧
      r.snapshot.stage.replay cf (r.site.ask q dependent.source dependent.target) ∧
      r.snapshot.stage.replay ca (r.site.ask q a nat) := by
  rw [← r.ordinal]
  refine (r.site.two_iff (r.site.ask q (app dependent.source a) T)
    dependent.source a nat dependent.type n cf ca).trans ?_
  rw [dependent_result]
  apply and_congr_left
  intro _
  constructor
  · intro eq
    exact (List.cons.inj (List.cons.inj (Prod.mk.inj eq).2).2).1
  · rintro rfl
    rfl

def Reading.tests (r : Reading files p) : List (String × Bool × Bool) :=
  let P := r.snapshot.stage
  let claim := dependent.applied zero zeroType
  let left := (dependent.introduction 0 1).proof
  let plan := fun cs => Proposal.apply 4 [dependent.source,zero,nat,dependent.type] cs
  let wrong := dependent.applied nat natType
  let op := lam carrier (.bvar 0)
  let operator : Claim := ⟨"typing",[app op nat,carrier],
    .apply 4 [op,nat,carrier,carrier] [operatorTerm.proof,natType]⟩
  let subject := app dependent.source (.bvar 0)
  let localUse := fun i T =>
    let j := r.site.head
    let q : P.goal := ⟨(1 : Nat),[(j,[.bvar 0,nat]),(j,[.bvar 0,carrier])],(j,[subject,T])⟩
    check P.program .empty 1 (.apply 4 [dependent.source,.bvar 0,nat,dependent.type]
      [left,.hyp i]) q [Application.expr]
  let opened := pi (fiber (.bvar 0)) (fiber (.bvar 1))
  let captured := pi (fiber (.bvar 0)) (fiber (.bvar 0))
  [("dependent",claim.check P,true),
   ("polymorphic",(polymorphic.applied nat natType).check P,p != .lf),
   ("operator",operator.check P,p == .coc),
   ("argument alone",Claim.check ⟨"typing",[nat,carrier],natType⟩ P,true),
   ("wrong domain sorted",(FormationLaws.Patterns.Closed.issue P.program .empty 1 []
      wrong.proof).isSome,true),
   ("wrong domain",wrong.check P,false),
   ("stale result",({claim with args := [app dependent.source zero,pi (fiber one) (fiber one)]} :
      Claim).check P,false),
   ("swapped",({claim with proof := plan [zeroType,left]} : Claim).check P,false),
   ("missing",({claim with proof := plan [left]} : Claim).check P,false),
   ("extra",({claim with proof := plan [left,zeroType,zeroType]} : Claim).check P,false),
   ("open",localUse 0 opened,true),
   ("wrong hypothesis",localUse 1 opened,false),
   ("capture",localUse 0 captured,false),
   ("beta occurrence",(Application.locate P.program P.literal 5).isSome,false)]

def inspect (files : Files Atom) : Decode Nat := do
  let mut count := 0
  for p in layers do
    let r ← read files p
    for (name,actual,expected) in r.tests do
      unless actual == expected do throw s!"{p.name} failed the {name} application check"
      count := count + 1
  return count

#print axioms dependent_result
#print axioms Reading.dependent_iff

end Mettapedia.Validation.GSLT.FormationProfiles.Applications
