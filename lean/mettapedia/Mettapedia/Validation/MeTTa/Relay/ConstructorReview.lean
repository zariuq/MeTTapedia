module

public import Mettapedia.Validation.GSLT.KeyedHypotheses
public import Mettapedia.Tools.Formats.GSLT.SharedArticles
public import Mettapedia.Tools.Formats.MeTTa.FamilyQuestion

/-!
# Reviewing a constructor derivation at its named source

A source assignment fixes a question. Even a perfectly good proof
for another table is not an answer to it. Conversely the occurrence
of a judgment called realizes in a chosen calculus does not guarantee
a material interpretation. Check both obligations independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.ConstructorReview

open Mettapedia.Validation.GSLT.InferenceReceipt (Order)
open Mettapedia.Validation.GSLT.InferenceReceipt.Keyed (replay replay_sound)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Tools.Formats.MeTTa.FamilyQuestion (Request)
open Mettapedia.Languages.MeTTa.Relay
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Frame Names Family)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open Transport (Stage Certified)

structure Budget where
  config : SignatureFormation.ReviewOptions
  space : Nat
  visits : Nat
  exposure : Nat := 0

def formation (b : Budget) (q : Request) :=
  MaterialSignature.check b.config q.family none q.definitions b.space

/-- Resource limits and a computed mismatch cross the review
boundary as data. Diagnostic text is not part of this protocol. -/
inductive Failure where
  | expansionLimit
  | indexLimit
  | exposureLimit
  | differentResidual
  | unresolved (reason : String)
  deriving Repr

theorem decoded {α : Type} {result : Except String α} {x : α}
    (h : result.mapError Failure.unresolved = .ok x) : result = .ok x := by
  cases result <;> cases h
  rfl

abbrev Signature (b : Budget) (q : Request) :=
  MaterialSignature.Receipt b.config none q.definitions q.family b.space

def Mathematical (b : Budget) (q : Request) : Prop :=
  ∃ (r : Signature b q), formation b q = .ok (some r) ∧
    MaterialWitness.Meaning (IndexExpansion.openArticle q.family q.definitions)
      r.reading q.word q.target ∧
    ∃ (env : Names r.interpretation.size) (result : Frame),
      Family (NumbersWithIdentity.rules b.config.levels)
        ⟨r.interpretation.size,r.interpretation.target,env⟩
        (IndexExpansion.openArticle q.family q.definitions) result ∧
      CtxFormed (NumbersWithIdentity.rules b.config.levels) result.context ∧
      ConstructorTyping.Judgment b.config.levels result q.word q.target

structure Checked (b : Budget) (q : Request) where
  signature : Signature b q
  admitted : formation b q = .ok (some signature)
  positive : (MaterialWitness.review signature b.visits q.word q.target).isOk = true

theorem Checked.mathematical {b q} (r : Checked b q) : Mathematical b q :=
  ⟨r.signature,r.admitted,MaterialWitness.accepted _ r.positive⟩

def examine (b : Budget) (q : Request) : Except Failure (Checked b q) := do
  if b.space < IndexExpansion.cost q.family (fun _ => 1) q.definitions then
    throw .expansionLimit
  match admitted : formation b q with
  | .error _ => throw (.unresolved "formation unresolved")
  | .ok none => throw (.unresolved "family outside the interpretation")
  | .ok (some r) =>
    match verified : MaterialWitness.review r b.visits q.word q.target with
    | .error .clock => throw .indexLimit
    | .error .outside => throw (.unresolved "outside ground words")
    | .error .mismatch => throw (.unresolved "wrong index")
    | .ok _ =>
      return ⟨r,admitted,by rw [verified]; rfl⟩

def review (S : Stage) (o : Order S.program) (level : Nat) (b : Budget)
    (q : Request) (proof sub : Atom) : Except Failure (Certified S) := do
  let some args := q.arguments | throw (.unresolved "not in the constructor-table presentation")
  let _checked ← examine b q
  (replay S o level "realizes" args proof sub).mapError .unresolved

theorem sound {S : Stage} {o : Order S.program} {level : Nat} {b : Budget}
    {q : Request} {proof sub : Atom} {c : Certified S}
    (h : review S o level b q proof sub = .ok c) :
    Mathematical b q ∧ c.Supported ∧
    ∃ args j, q.arguments = some args ∧ declIndex S.heads "realizes" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules c.goal := by
  unfold review at h
  split at h
  · rename_i args found
    obtain ⟨answer,_,p⟩ := Except.bind_eq_ok h
    obtain ⟨support,j,called,eq,valid⟩ := replay_sound (decoded p)
    exact ⟨answer.mathematical,support,args,j,found,called,eq,valid⟩
  · contradiction

open Mettapedia.Tools.Formats.MeTTa
open Mettapedia.Validation.GSLT.InferenceReceipt (call)

/-- Receiver-chosen source, not a goal projected out of the proof.
The displayed Relay claim and Transform's published application
must both match the expression reconstructed from that source. -/
def payload (S : Stage) (op : String) (expected : Option (List Pattern))
    (limit exposure : Nat) (claim evidence : Atom) :
    Except Failure (Atom × Atom) := do
  let .expr [.sym "Evidence",.sym "Dependent",goal,proof,sub] := evidence
    | throw (.unresolved "missing dependent article")
  let (head,args) ← (TheoryQuestion.read limit claim).mapError .unresolved
  unless head == op && expected == some args do
    throw (.unresolved "wrong interpretation of the named constructor table")
  let displayed ← (call S.program goal).mapError .unresolved
  unless displayed.head == head && displayed.args.map (·.eraseBinderMetadata) == args do
    throw (.unresolved "the published question differs from the original")
  (Mettapedia.Tools.Formats.GSLT.SharedArticles.resolve exposure proof sub).mapError fun
    | .expansion _ => .exposureLimit
    | .outside msg => .unresolved msg
    | .wrongConclusion => .unresolved "two different conclusions"

def receive (S : Stage) (o : Order S.program) (level : Nat) (b : Budget)
    (q : Request) (limit : Nat) (claim evidence : Atom) : Except Failure (Certified S) := do
  let pair ← payload S "realizes" q.arguments limit b.exposure claim evidence
  review S o level b q pair.1 pair.2

theorem receive_sound {S : Stage} {o : Order S.program} {level : Nat} {b : Budget}
    {q : Request} {limit : Nat} {claim evidence : Atom} {c : Certified S}
    (h : receive S o level b q limit claim evidence = .ok c) :
    Mathematical b q ∧ c.Supported ∧
    ∃ args j, q.arguments = some args ∧ declIndex S.heads "realizes" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules c.goal := by
  obtain ⟨_,_,p⟩ := Except.bind_eq_ok h
  exact sound p

end Mettapedia.Validation.MeTTa.Relay.ConstructorReview
