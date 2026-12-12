module

public import Mettapedia.Languages.Megalodon.ComparisonPublication
public import Mettapedia.Machines.VersionedValidation.ReadAuthority
meta import Mettapedia.Tools.KernelReflexivity

@[expose] public section

/-!
# Publication at a captured theory revision

The live authority identifies the receiving theory, its revision, and the
request in its original binder context. The conversion article supplies
the derivation. A history assigns the readable definitions to each stamped
revision. Admission checks typing and proof dependencies in the receiving theory.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText.Publication

open RuleModuleBindings (Name Tm)
open RuleModuleHoleSoundness (Deps)
open RuleModuleLazyConv
open KernelExactAdmission
open PlainConversion (defsOfTermTrie)
open ConversionEvidence (megalodonComp)
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion (conversion)

namespace Live

open Mettapedia.Machines.VersionedValidation

structure Stamp where
  owner : Nat
  revision : Nat
  deriving DecidableEq

structure Request where
  context : Ctx
  source : Tm
  target : Tm
  deriving DecidableEq

structure Cut where
  stamp : Stamp
  request : Request

inductive Refusal where
  | theory
  | revision
  | request
  | articleRevision
  deriving DecidableEq

def Cut.check (cut : Cut) (active : Stamp) (request : Request) (articleRevision : Nat) :
    Except Refusal Unit :=
  match ReadAuthority.compare (some cut.stamp) (some active) with
  | .error _ => if cut.stamp.owner = active.owner then .error .revision else .error .theory
  | .ok _ =>
    if cut.request ≠ request then .error .request
    else if articleRevision ≠ active.revision then .error .articleRevision
    else .ok ()

theorem Cut.check_ok_iff {cut : Cut} {active : Stamp} {request : Request} {articleRevision : Nat} :
    cut.check active request articleRevision = .ok () ↔
      cut.stamp = active ∧ cut.request = request ∧ articleRevision = active.revision := by
  by_cases same : cut.stamp = active
  · by_cases ends : cut.request = request <;> by_cases wire : articleRevision = active.revision <;>
      simp [Cut.check, ReadAuthority.compare, same, ends, wire]
  · by_cases owner : cut.stamp.owner = active.owner <;>
      simp [Cut.check, ReadAuthority.compare, same, owner]

/-- An authorized request reads the definitions assigned to its captured revision. -/
theorem Cut.definitions_eq {history : Stamp → Option TermTrie} {cut : Cut}
    {active : Stamp} {request : Request} {articleRevision : Nat} {captured receiving : TermTrie}
    (capturedAt : history cut.stamp = some captured)
    (receivingAt : history active = some receiving)
    (accepted : cut.check active request articleRevision = .ok ()) : captured = receiving := by
  have same := (Cut.check_ok_iff.mp accepted).1
  exact Option.some.inj (capturedAt.symm.trans ((congrArg history same).trans receivingAt))

/-- A conversion checked at the accepted cut supports admission in the
receiving theory. The revision identifies the definition environment. -/
theorem admitFromCut {history : Stamp → Option TermTrie} {cut : Cut} {active : Stamp}
    {articleRevision : Nat} {captured : TermTrie} {receiving : FullIdxThy} {name : Name} {proof : Pf}
    {source target : Tm} {direct resolved : Deps}
    (capturedAt : history cut.stamp = some captured)
    (receivingAt : history active = some receiving.te.tt)
    (accepted : cut.check active ⟨.ctx .z .nil .nil, source, target⟩ articleRevision = .ok ())
    (article : Query.Article captured)
    (checked : check (P := conversion (megalodonComp (defsOfTermTrie captured))) []
      article.1 article.2 (erase source, erase target) = true)
    (wellTyped : WellTypedEnv receiving.te) (acyclic : DefAcyclic receiving.te.tt)
    (sourceProtected : tmProt source = true) (targetProtected : tmProt target = true)
    (proofProtected : pfProt proof = true)
    (sourceTyped : TmIsPropEnv receiving.te .z .nil source)
    (targetTyped : TmIsPropEnv receiving.te .z .nil target)
    (inferred : PfLazy receiving.te receiving.kt.erase (.ctx .z .nil .nil) proof source)
    (fresh : FullFreshKnown receiving name)
    (dependencies : PfDeps receiving.kt proof direct)
    (resolves : DepsResolve receiving.kt direct resolved) :
    FullAdmitStep receiving
      { receiving with nseq := .s receiving.nseq
                       kt := ktPutMetaFn receiving.kt name (.known target) .thm resolved } := by
  have equalDefinitions := Cut.definitions_eq capturedAt receivingAt accepted
  subst captured
  exact admitTheorem wellTyped acyclic sourceProtected targetProtected proofProtected
    sourceTyped targetTyped inferred article checked fresh dependencies resolves

namespace Controls

private def request : Request :=
  ⟨.ctx .z .nil .nil, .all .prop (.db .z), .all .prop (.imp (.db .z) (.db .z))⟩

private def cut : Cut := ⟨⟨2, 4⟩, request⟩

example : cut.check ⟨2, 4⟩ request 4 = .ok () := by kernel_reflexivity

example : cut.check ⟨3, 4⟩ request 4 = .error .theory := by kernel_reflexivity

example : cut.check ⟨2, 5⟩ request 5 = .error .revision := by kernel_reflexivity

example : cut.check ⟨2, 4⟩ {request with target := request.source} 4 = .error .request := by kernel_reflexivity

example : cut.check ⟨2, 4⟩ {request with context := .ctx .z (.cons .prop .nil) .nil} 4 =
    .error .request := by kernel_reflexivity

example : cut.check ⟨2, 4⟩ request 5 = .error .articleRevision := by kernel_reflexivity

end Controls

#print axioms Cut.definitions_eq
#print axioms admitFromCut

end Live
end Mettapedia.Languages.Megalodon.ComparisonText.Publication
