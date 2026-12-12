module

public import Mettapedia.Languages.Megalodon.ComparisonLivePublication
public import Mettapedia.Languages.Megalodon.ComparisonPositionedStream
meta import Mettapedia.Tools.KernelReflexivity

/-! # Publication from a projected conversion proof

The reference activation and receiving theory can change independently.
Check both cuts, then project within the offered work and replay in the
receiving signature. The checked article supplies the conversion required
by ordinary theorem admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText.Publication.Positioned

open RuleModuleBindings (Name Tm)
open RuleModuleHoleSoundness (Deps)
open RuleModuleLazyConv
open KernelExactAdmission
open PositionedReceipt (Certified certify)
open PositionedReceipt.Projection (Tape project tasksCost certifyStream)

structure Activation where
  owner : Nat
  revision : Nat
  settings : Nat
  deriving DecidableEq

structure Proposal where
  activation : Activation
  receiving : Live.Cut
  tape : Tape

inductive Refusal where
  | changedActivation
  | authority (reason : Live.Refusal)
  | exhausted
  | invalidProof
  deriving DecidableEq

def reviewWith {Result : Type} (proposal : Proposal) (activation : Activation) (active : Live.Stamp)
    (request : Live.Request) (verify : Unit → Except Refusal Result) : Except Refusal Result :=
  if proposal.activation ≠ activation then .error .changedActivation
  else match proposal.receiving.check active request active.revision with
  | .error reason => .error (.authority reason)
  | .ok () => verify ()

def review (proposal : Proposal) (activation : Activation) (active : Live.Stamp)
    (request : Live.Request) (captured : TermTrie) (work : Nat) :
    Except Refusal (Certified captured request.source request.target) :=
  reviewWith proposal activation active request fun () =>
    match project work proposal.tape with
    | none => .error .exhausted
    | some instructions =>
      match certify captured request.source request.target instructions with
      | none => .error .invalidProof
      | some receipt => .ok receipt

def reviewStream (proposal : Proposal) (activation : Activation) (active : Live.Stamp)
    (request : Live.Request) (captured : TermTrie) (work : Nat) :
    Except Refusal (Certified captured request.source request.target) :=
  reviewWith proposal activation active request fun () =>
    match certifyStream captured request.source request.target work proposal.tape with
    | .exhausted => .error .exhausted
    | .refused => .error .invalidProof
    | .ready receipt => .ok receipt

theorem reviewStream_eq_review (proposal : Proposal) (activation : Activation) (active : Live.Stamp)
    (request : Live.Request) (captured : TermTrie) (work : Nat) :
    reviewStream proposal activation active request captured work =
      review proposal activation active request captured work := by
  simp only [reviewStream, review, PositionedReceipt.Projection.certifyStream_eq_certify]
  apply congrArg (reviewWith proposal activation active request)
  funext invoke
  cases invoke
  cases project work proposal.tape with
  | none => rfl
  | some steps => cases checked : certify captured request.source request.target steps <;> simp [checked]

theorem review_ok_iff {proposal : Proposal} {activation : Activation} {active : Live.Stamp}
    {request : Live.Request} {captured : TermTrie} {work : Nat}
    {receipt : Certified captured request.source request.target} :
    review proposal activation active request captured work = .ok receipt ↔
      proposal.activation = activation ∧
        proposal.receiving.check active request active.revision = .ok () ∧
        tasksCost proposal.tape.rootTasks ≤ work ∧
        certify captured request.source request.target (proposal.tape.instructions false) = some receipt := by
  by_cases same : proposal.activation = activation
  · cases allowed : proposal.receiving.check active request active.revision with
    | error reason => simp [review, reviewWith, same, allowed]
    | ok witness =>
      cases witness
      by_cases enough : tasksCost proposal.tape.rootTasks ≤ work
      · cases checked : certify captured request.source request.target (proposal.tape.instructions false) <;>
          simp [review, reviewWith, same, allowed, PositionedReceipt.Projection.project_exact, enough, checked]
      · simp [review, reviewWith, same, allowed, PositionedReceipt.Projection.project_exact, enough]
  · simp [review, reviewWith, same]

theorem review_exhausted_iff (proposal : Proposal) (activation : Activation) (active : Live.Stamp)
    (request : Live.Request) (captured : TermTrie) (work : Nat) :
    review proposal activation active request captured work = .error .exhausted ↔
      proposal.activation = activation ∧ proposal.receiving.check active request active.revision = .ok () ∧
        work < tasksCost proposal.tape.rootTasks := by
  by_cases same : proposal.activation = activation
  · cases allowed : proposal.receiving.check active request active.revision with
    | error reason => simp [review, reviewWith, same, allowed]
    | ok witness =>
      cases witness
      by_cases enough : tasksCost proposal.tape.rootTasks ≤ work
      · cases checked : certify captured request.source request.target (proposal.tape.instructions false) <;>
          simp [review, reviewWith, same, allowed, PositionedReceipt.Projection.project_exact, enough, checked,
            Nat.not_lt_of_ge enough]
      · simp [review, reviewWith, same, allowed, PositionedReceipt.Projection.project_exact, enough, Nat.lt_of_not_ge enough]
  · simp [review, reviewWith, same]

theorem admitFromProjectedCut {history : Live.Stamp → Option TermTrie} {proposal : Proposal}
    {activation : Activation} {active : Live.Stamp} {captured : TermTrie} {receiving : FullIdxThy}
    {name : Name} {proof : Pf} {source target : Tm} {direct resolved : Deps} {work : Nat}
    {receipt : Certified captured source target}
    (capturedAt : history proposal.receiving.stamp = some captured)
    (receivingAt : history active = some receiving.te.tt)
    (reviewed : review proposal activation active ⟨.ctx .z .nil .nil, source, target⟩ captured work = .ok receipt)
    (wellTyped : WellTypedEnv receiving.te) (acyclic : DefAcyclic receiving.te.tt)
    (sourceProtected : tmProt source = true) (targetProtected : tmProt target = true)
    (proofProtected : pfProt proof = true)
    (sourceTyped : TmIsPropEnv receiving.te .z .nil source)
    (targetTyped : TmIsPropEnv receiving.te .z .nil target)
    (inferred : PfLazy receiving.te receiving.kt.erase (.ctx .z .nil .nil) proof source)
    (fresh : FullFreshKnown receiving name)
    (dependencies : PfDeps receiving.kt proof direct) (resolves : DepsResolve receiving.kt direct resolved) :
    FullAdmitStep receiving
      { receiving with nseq := .s receiving.nseq
                       kt := ktPutMetaFn receiving.kt name (.known target) .thm resolved } := by
  have allowed := (review_ok_iff.mp reviewed).2.1
  exact Live.admitFromCut capturedAt receivingAt allowed receipt.article receipt.checked
    wellTyped acyclic sourceProtected targetProtected proofProtected sourceTyped targetTyped inferred
    fresh dependencies resolves

namespace Controls

private def truth : Tm := .all .prop (.imp (.db .z) (.db .z))
private def request : Live.Request := ⟨.ctx .z .nil .nil, .app (.lam .prop (.db .z)) truth, truth⟩
private def activation : Activation := ⟨4, 8, 2⟩
private def receiving : Live.Stamp := ⟨11, 3⟩
private def proposal : Proposal := ⟨activation, ⟨receiving, request⟩, .head (.beta 0)⟩

example : (review proposal activation receiving request .nil 2).isOk = true := by kernel_reflexivity

example : review proposal activation receiving request .nil 1 = .error .exhausted := by kernel_reflexivity

example : review proposal {activation with settings := 3} receiving request .nil 2 =
    .error .changedActivation := by kernel_reflexivity

example : review proposal activation {receiving with revision := 4} request .nil 2 =
    .error (.authority .revision) := by kernel_reflexivity

example : review {proposal with tape := .empty} activation receiving request .nil 2 =
    .error .invalidProof := by kernel_reflexivity

example : (reviewStream proposal activation receiving request .nil 2).isOk = true := by kernel_reflexivity

example : reviewStream proposal activation receiving request .nil 1 = .error .exhausted := by kernel_reflexivity

example : reviewStream {proposal with tape := .empty} activation receiving request .nil 2 =
    .error .invalidProof := by kernel_reflexivity

end Controls

#print axioms reviewStream_eq_review
#print axioms review_ok_iff
#print axioms review_exhausted_iff
#print axioms admitFromProjectedCut

end Mettapedia.Languages.Megalodon.ComparisonText.Publication.Positioned
