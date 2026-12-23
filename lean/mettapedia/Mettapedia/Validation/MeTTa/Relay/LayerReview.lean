module

public import Mettapedia.Validation.MeTTa.Relay.ConstructorReview
public import Mettapedia.Validation.MeTTa.Relay.LayerReplay
public import Mettapedia.Tools.Formats.MeTTa.LayerQuestion

/-!
# Replay of one dependent elimination

The original and residual have to check at the same result type
under the generated principle. That is not enough: the receiver
also specializes the selected equation, recovers the child calls
and compares the actual residual before replaying the source
calculus article. No new equality is installed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.LayerReview

open Mettapedia.Validation.GSLT.InferenceReceipt (Order call)
open Mettapedia.Validation.GSLT.InferenceReceipt.Keyed (replay replay_sound)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Tools.Formats.MeTTa.LayerQuestion (Reading)
open Mettapedia.Languages.MeTTa.Relay.InductionArticle (Entry)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Item)
open Mettapedia.Languages.MeTTa.Relay.InductionPrinciple (arrange)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open Transport (Stage Certified)
open ConstructorReview (Budget Failure)

abbrev localRule (r : Reading) :
    InductionPrinciple.Located [.family r.operation.family] :=
  ⟨r.operation,.head _⟩

def Supported (b : Budget) (r : Reading) :=
  Nonempty (Mettapedia.Languages.MeTTa.Relay.InductionClient.Review
    (NumbersWithIdentity.rules b.config.levels)
    [.family r.operation.family] [r.operation] r.clients)

def EquationAt (r : Reading) :=
  LayerReplay.Computes r.operation r.motive.erase r.methodTerms r.subject.word
    r.subject.target r.residual.erase ∧
  ∃ arms, arrange (r.operation.family.constructors.map Entry.label) r.methodTerms = some arms ∧
    r.head arms = some r.original.erase

def WellRead (b : Budget) (r : Reading) :=
  ConstructorReview.Mathematical b r.subject ∧ Supported b r ∧ EquationAt r

def check (b : Budget) (r : Reading) : Except Failure (PLift (WellRead b r)) := do
  let c ← ConstructorReview.examine b r.subject
  let stage ← (InductionPrinciple.replay b.config [localRule r] r.clients).mapError
    fun _ => .unresolved "induction clients do not check"
  match branches : arrange (r.operation.family.constructors.map Entry.label) r.methodTerms with
  | none => throw (.unresolved "case names do not cover the declaration")
  | some arms =>
    if root : r.head arms = some r.original.erase then
      match generated : LayerReplay.execute r.level r.motive.erase r.methodTerms r.subject.word
          b.visits r.operation.family c.signature.reading with
      | .error .clock => throw .indexLimit
      | .error _ => throw (.unresolved "could not open the constructor")
      | .ok value =>
        if same : value = r.residual.erase then
          return ⟨c.mathematical,⟨stage⟩,by
            subst value
            exact LayerReplay.execute_sound
              (MaterialWitness.accepted _ c.positive).1 generated,arms,branches,root⟩
        else throw .differentResidual
    else throw (.unresolved "wrong source application")

def receive (S : Stage) (o : Order S.program) (level : Nat) (b : Budget)
    (r : Reading) (limit : Nat) (claim evidence : Atom) : Except Failure (Certified S) := do
  let some args := r.arguments | throw (.unresolved "outside the branch language")
  -- Establish the one-layer equation before inspecting the argument
  -- copies inside the proof. A different residual at the right type
  -- has its own verdict independently of those copies.
  let _ ← check b r
  let pair ← ConstructorReview.payload S "unfoldAt" (some args) limit b.exposure claim evidence
  (replay S o level "unfoldAt" args pair.1 pair.2).mapError .unresolved

theorem sound {S : Stage} {o : Order S.program} {level : Nat} {b : Budget}
    {r : Reading} {limit : Nat} {claim evidence : Atom} {c : Certified S}
    (h : receive S o level b r limit claim evidence = .ok c) :
    WellRead b r ∧ c.Supported ∧
    ∃ args j, r.arguments = some args ∧ declIndex S.heads "unfoldAt" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules c.goal := by
  unfold receive at h
  split at h
  · rename_i args found
    obtain ⟨read,_,later⟩ := Except.bind_eq_ok h
    obtain ⟨_,_,yes⟩ := Except.bind_eq_ok later
    obtain ⟨support,j,called,eq,valid⟩ := replay_sound (ConstructorReview.decoded yes)
    exact ⟨read.down,support,args,j,found,called,eq,valid⟩
  · contradiction

end Mettapedia.Validation.MeTTa.Relay.LayerReview
