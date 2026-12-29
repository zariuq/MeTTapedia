module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConversionLibrary

/-!
# Reusing the selected premises of a public declaration

A selected observation records the sublibrary actually used.
Its proof travels unchanged to any library containing the old
entries. This property extends to recursor rows, the six-binder
quotient computation, ordinary definitions and numerals.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged J)
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open SelectedSpine (TermAt)
open FieldIndices (Scope)
open Files (Names)
open DeclarationOrder (Library)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)

noncomputable section

variable {N : Type} {old next : Library N} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω} {j : J (Names N) Ω} {n : Name}
    {ls ms : List VLevel} {x A : Expr} {df : Equation} {a b w : TermAt N Ω}
    {h : T (Names N) Ω head}

theorem MixedAnswers.Observation.grow (seen : MixedAnswers.Observation old hs j) (keep : old ⊆ next) :
    MixedAnswers.Observation next hs j := by
  obtain ⟨host,lines,ordered,used,proof⟩ := seen
  exact ⟨host,lines,ordered,fun _ m => keep (used _ m),proof⟩

theorem MixedAnswers.Imported.grow (seen : MixedAnswers.Imported old env hs n ls ms A)
    (keep : old ⊆ next) : MixedAnswers.Imported next env hs n ls ms A := by
  obtain ⟨type,val,read,header,same⟩ := seen
  exact ⟨type,val,read,header.grow keep,same.grow keep⟩

theorem MixedTransport.Body.grow (seen : MixedTransport.Body old env hs n ls x A)
    (keep : old ⊆ next) : MixedTransport.Body next env hs n ls x A := by
  obtain ⟨v,t,value,type,header⟩ := seen
  exact ⟨v,t,value,type,header.grow keep⟩

theorem PrimitiveEquation.Input.grow (seen : PrimitiveEquation.Input old hs a b w)
    (keep : old ⊆ next) : PrimitiveEquation.Input next hs a b w := by
  induction seen with
  | recursor statement target row permission major =>
    exact .recursor (statement.grow keep) (target.grow keep) (row.grow keep)
      (permission.grow keep) (major.grow keep)
  | quotient statement arg lift => exact .quotient (statement.grow keep) (arg.grow keep) (lift.grow keep)
  | binder domain _ ih => exact .binder (domain.grow keep) ih

theorem PrimitiveEquation.Row.grow (seen : PrimitiveEquation.Row old env hs df ls)
    (keep : old ⊆ next) : PrimitiveEquation.Row next env hs df ls := by
  obtain ⟨l,r,t,left,right,type,proof⟩ := seen
  exact ⟨l,r,t,left,right,type,proof.grow keep⟩

theorem NumericImport.Family.grow (seen : NumericImport.Family old env hs h)
    (keep : old ⊆ next) : NumericImport.Family next env hs h :=
  ⟨seen.literals,seen.selected.grow keep⟩

end
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
