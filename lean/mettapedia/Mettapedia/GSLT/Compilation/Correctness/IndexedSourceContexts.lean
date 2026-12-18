module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceAdmission

/-!
# Caller context formation for indexed applications

Replay the caller telescope independently of the shape of the
substituted result. A nested application of an unannotated lambda
can have a known type by substitution without synthesizing that
type by inspection of its new head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Entry

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (choices decoder)
open FormationSensitiveElaboration (ConversionCode)

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y
local instance (e : Entry) : DecidableRel e.rules.headTyping :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.headTyping x y))
local instance (e : Entry) : DecidablePred e.rules.isUniverse :=
  fun x => inferInstanceAs (Decidable (Tower.rules.isUniverse x))
local instance (e : Entry) : ∀ a b c, Decidable (e.rules.join a b c) :=
  fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance (e : Entry) : DecidableRel e.rules.cumulative :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.cumulative x y))
local instance (e : Entry) : DecidableRel e.rules.headEq :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.headEq x y))

abbrev ScopeProof (n : Nat) :=
  StructuralTypingReplay.ContextCode Tower.Head (ConversionCode Tower.Head decoder.Code) n

variable {n : Nat} (e : Entry) (Γ : Tower.Ctx n)

def scope (fuel : Nat) : Option (ScopeProof n) :=
  FormationSensitiveElaboration.context e.rules choices fuel Γ

def checkScope (h : ScopeProof n) :=
  StructuralTypingReplay.checkContext e.rules (ConversionCode := ConversionCode Tower.Head decoder.Code)
    (fun c x y => c.check e.rules.headEq decoder.decode x y) Γ h

theorem checkScope_iff : (∃ h, e.checkScope Γ h) ↔ FormationSensitive.ContextFormation e.rules Γ := by
  constructor
  · rintro ⟨h,seen⟩
    exact StructuralTypingReplay.checkContext_sound e.rules
      (ConversionCode := ConversionCode Tower.Head decoder.Code)
      (fun c x y => c.check e.rules.headEq decoder.decode x y)
      (fun valid => StructuralConversionCode.Code.check_sound decoder valid) h seen
  · exact StructuralTypingReplay.checkContext_complete e.rules
      (ConversionCode := ConversionCode Tower.Head decoder.Code)
      (fun c x y => c.check e.rules.headEq decoder.decode x y)
      (fun valid => (StructuralConversionCode.Code.conversion_iff_checked decoder).mp valid)

#print axioms checkScope_iff

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Entry
