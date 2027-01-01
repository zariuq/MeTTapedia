module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedImageInstances
public import Mettapedia.GSLT.Compilation.Correctness.DerivedScopedCopies

/-!
# Distinguishing replay from ordered transport

Two steps with the same rule and the same bindings can be issued on two
different presentations of a bag. Exchanging the premises of a parent
can thus leave the *entire* raw parent witness valid. The ordered reader
still rejects the exchange because the first caller requested a different
term. This test observes the request representatives themselves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Images

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages AuthoredStages.Derived
open AuthoredStages.Derived.Ordered (Call Plan Linked accepts accepts_iff)
open Descent (constant)

def observeAt {k : CollType} (r : Row k) : Call := ⟨0,r.expose,r.observe,r.result⟩
def askAt {k : CollType} (r : Row k) : Call := ⟨0,r.call,r.ask,done⟩

/-- The receiving witnesses in the earlier finite table are also
computed by the uniform algorithm. It receives only the source tree. -/
theorem row_images {k : CollType} (r : Row k) :
    let f := plan k r.view
    f.send (observeAt r.source) = observeAt r ∧
    f.send (askAt r.source) = askAt r ∧
    accepts f (language k) (language k) (observeAt r.source) ∧
    accepts f (language k) (language k) (askAt r.source) := by
  obtain ⟨v,b,h⟩ := r
  cases k <;> cases b <;> cases v <;> decide +kernel +revert

/-- Lift uses the actual scopedStep declaration. A false child
permutation and a misplaced rule index fail independently. -/
theorem scoped_steps :
    let firstMove : Call := ⟨0,Scoped.start,Scoped.first,Scoped.middle⟩
    let secondMove : Call := ⟨0,Scoped.middle,Scoped.last,Scoped.finish⟩
    let misplaced := Plan.templates [] (fun i => if i = 2 then 3 else i)
    accepts .identity Scoped.target Scoped.target firstMove ∧
    accepts .identity Scoped.target Scoped.target secondMove ∧
    ¬ accepts .identity Scoped.target Scoped.target {firstMove with proof := Scoped.wrong} ∧
    ¬ accepts misplaced Scoped.target Scoped.target firstMove := by
  decide +kernel

namespace Exchange

def sample : Row .hashBag := ⟨.original,false,by decide⟩

def flipped := Pattern.apply "Expose" [pack .hashBag sample.b sample.a]

def request (swap : Bool) :=
  Premise.congruence (if swap then flipped else sample.expose) sample.result

def subject := Pattern.apply "Same" [constant "A"]

/-- Extend the actual bag entry by a ground caller of its Observe
rule at both orientations. The flag changes the caller's order. -/
def extension (swap : Bool) : LanguageDef.Source :=
  let L := language .hashBag
  {L with «rewrites» := L.rewrites ++
    [⟨"Compare",[],[request swap,request (!swap)],subject,done,none⟩]}

def twice := Witness.premiseStep sample.observe sample.result [] []
def proof := Witness.rule 7 [] [twice,twice]
def call : Call := ⟨0,subject,proof,done⟩
def forward := observeAt sample
def backward := {forward with start := flipped}

theorem changed :
    forward ≠ backward ∧ call.read (extension false) = some [forward,backward] ∧
    call.read (extension true) = some [backward,forward] ∧
    checkStep .empty (extension false) subject proof = some done ∧
    checkStep .empty (extension true) subject proof = some done := by
  decide +kernel

/-- Direct interpretation can succeed while going through a different
middle presentation fails. Even validating the complete parent witness
at both ends cannot replace the ordered child comparison. -/
theorem counterexample :
    accepts (Plan.identity.comp Plan.identity) (extension false) (extension false) call ∧
    accepts .identity (extension true) (extension true) call ∧
    ¬ accepts .identity (extension false) (extension true) call := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro hit
  obtain ⟨ne,left,right,_⟩ := changed
  have mismatch := ((accepts_iff.mp hit).at_index (i := 0) (c := forward) left rfl).1
  rw [Plan.send_id,Plan.send_id,right] at mismatch
  exact ne (Option.some.inj mismatch).symm

end Exchange

#print axioms row_images
#print axioms scoped_steps
#print axioms Exchange.changed
#print axioms Exchange.counterexample

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Images
