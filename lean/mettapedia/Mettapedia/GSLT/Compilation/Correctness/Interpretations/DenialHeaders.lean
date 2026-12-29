module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.NegativeCalls
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# The judgments asked by negative premises

Read both inferences and movement conditions against one selected
signature. A denial uses the input telescope at the original declaration
site. It adds neither a rule nor a provider.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Header Section)
open MovementTelescopes (Selection Statement)
open Judgments.Notation (denialName)
open LbnfDecode (Decode)

def denialHeader (h : Header) : Header :=
  ⟨denialName h.name,h.inputs,[],.ordinary,h.afterObjects,false⟩

def askedNames : Statement → List String
  | .inference r => r.premises.flatMap fun p => NegativeCalls.asked (JudgmentFormation.premise p)
  | .movement m => m.premises.flatMap NegativeCalls.asked

def withDenials (s : Selection) : Decode Selection := do
  let names := s.sites.flatMap (fun site => askedNames site.statement)
  let js ← NegativeCalls.additions Header.name denialHeader (JudgmentTelescopes.headers s.parts) names
  return if js.isEmpty then s else {s with parts := s.parts ++ [.judgments js]}

theorem denial_origins {s t : Selection} (ok : withDenials s = .ok t) :
    t.sites = s.sites ∧ t.target = s.target := by
  unfold withDenials at ok
  obtain ⟨_,_,done⟩ := SortReadback.bind_ok ok
  split at done <;> cases done <;> exact ⟨rfl,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
