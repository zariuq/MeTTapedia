module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffWords

/-!
# Projection and structure eta use the same record

The two field domains are obtained from the supplied parameters
alone. A receiver need only supply the spelling of its type to
locate the public row.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr level head sortAt convert prop const)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open AppliedFamily (field appAt)
open QuotientMembers (member constructorOf)
open ConstructorLookup (first flag)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open BranchSchedule (Listed Index Found Key)
open NumeralHeader (named)
open ContextualAssumptions (Locals)
open JudgmentsWithProofs (constant)
open ProjectionInputs (record)
open Elimination (expandAt)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {U : Nat}
    {old : Library N} {hs : Facts Judged (Names N) Γ} {env : Scope (Names N) Γ}
    {f : Key → N} {D : Index N} {large : Bool} {a : N} {L : List LocalDecl}
open MixedAnswers (Observation)
open RecordProjection (Head)

variable {M : Places N} {p q : Expr} {s : T (Names N) Γ expr}
    (ordered : (old.map Prod.fst).Nodup) (seen : Listed f D old large (.standard .equivalence))
    (path : Extension (D.book.scope M U) env hs L) (word : env.write (carrier p q) = some s)
include ordered seen path word

theorem observed :
    ∃ b t, env.write (introduce p q) = some b ∧ env.write (fields p q) = some t ∧
      Observation old hs (record s (env.recordAt iffName).1 (env.recordAt iffName).2 (expandAt noSorts) b t) := by
  obtain ⟨P,Q,left,right⟩ := recover word
  have here := locate seen.found path
  obtain ⟨ty,builder,row⟩ := write_pair here left right
  obtain rfl := Option.some.inj (word.symm.trans ty)
  refine ⟨_,_,builder,row,?_⟩
  rw [here.field]
  exact MixedAnswers.observe M ordered (fun _ m => m) (observation M seen (aligned path).locals P Q)

theorem projection (test : Expr → Prop) :
    ProjectionLibrary.Row old env hs iffName iffIntroName [] [p,q] [] schema test := by
  obtain ⟨b,t,build,ty,record⟩ := observed ordered seen path word
  exact ⟨s,b,t,fields p q,none,word,build,ty,parameters p q,.declared _ record,
    ProjectionLibrary.plain test⟩

theorem expansion (x : Expr) : RecordEta.Display old env hs iffName iffIntroName [] [p,q] x 2 := by
  obtain ⟨b,t,build,ty,record⟩ := observed ordered seen path word
  exact ⟨s,b,t,fields p q,word,build,ty,finishes p q (.proj iffName 0 x) (.proj iffName 1 x),record⟩

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
