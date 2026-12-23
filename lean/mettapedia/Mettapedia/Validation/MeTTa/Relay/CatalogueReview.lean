module

public import Mettapedia.Validation.MeTTa.Relay.ConstructorReview
public import Mettapedia.Tools.Formats.MeTTa.CatalogueQuestion

/-!
# Named constructors in a family catalogue

The receiver has the declarations and the named expression, not
just the proposed table indices. Check the family block, type the
expression in that block, and replay the proof of the translated
question. This does not assign a material meaning to an arbitrary
family, nor does it rely on the displayed native verdict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.CatalogueReview

open Mettapedia.Validation.GSLT.InferenceReceipt (Order)
open Mettapedia.Validation.GSLT.InferenceReceipt.Keyed (replay replay_sound)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Tools.Formats.MeTTa.CatalogueQuestion (Request)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Item)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (declIndex)
open Transport (Stage Certified)
open ConstructorReview (Budget Failure)

abbrev Supported (b : Budget) (q : Request) :=
  SignatureFormation.Review b.config (q.families.map Item.family) [q.claim]

def receive (S : Stage) (o : Order S.program) (level : Nat) (b : Budget)
    (q : Request) (limit : Nat) (claim evidence : Atom) : Except Failure (Certified S) := do
  let some args := q.arguments | throw (.unresolved "outside the family catalogue")
  let _ ← (SignatureFormation.replay b.config (q.families.map Item.family) [q.claim]).mapError
    fun _ => .unresolved "declarations or client did not check"
  let pair ← ConstructorReview.payload S "formedBy" (some args) limit b.exposure claim evidence
  (replay S o level "formedBy" args pair.1 pair.2).mapError .unresolved

theorem sound {S : Stage} {o : Order S.program} {level : Nat} {b : Budget}
    {q : Request} {limit : Nat} {claim evidence : Atom} {c : Certified S}
    (h : receive S o level b q limit claim evidence = .ok c) :
    Nonempty (Supported b q) ∧ c.Supported ∧
    ∃ args j, q.arguments = some args ∧ declIndex S.heads "formedBy" = some j ∧
      c.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules c.goal := by
  unfold receive at h
  split at h
  · rename_i args found
    obtain ⟨read,_,later⟩ := Except.bind_eq_ok h
    obtain ⟨_,_,yes⟩ := Except.bind_eq_ok later
    obtain ⟨support,j,called,eq,valid⟩ := replay_sound (ConstructorReview.decoded yes)
    exact ⟨⟨read⟩,support,args,j,found,called,eq,valid⟩
  · contradiction

end Mettapedia.Validation.MeTTa.Relay.CatalogueReview
