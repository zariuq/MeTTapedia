module

public import Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeElaboration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.DeclarationConversionSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralTypingReplaySubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionSubstitution

/-! # Transporting vector-tree evidence to another fold caller

The existing contextual certificates for the constant-result VectorTree
fold can be instantiated with new index and vector terms. The operations
below carry their actual finite conversion codes through substitution.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCaseTransport
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PositiveInductiveVectorTreeGuest ResultFold
open DeclarationConversionCode (RootCode)

local instance : DecidableRel checkingRules.headEq :=
  fun x y => inferInstanceAs (Decidable (Tower.rules.headEq x y))

def emptyMap {n m : Nat} (_ : Sub Tower.Head n m) : Empty → Empty := id

def naturalRoot {n m : Nat} (σ : Sub Tower.Head n m) (c : NativeVectorAll.decoder.Code n) :
    NativeVectorAll.decoder.Code m :=
  c.substitute emptyMap SchemaTableConversionCode.Code.substitute σ

def root {n m : Nat} (σ : Sub Tower.Head n m) (c : checkingDecoder.Code n) : checkingDecoder.Code m :=
  c.substitute naturalRoot emptyMap σ

private theorem base_natural {n m : Nat} (σ : Sub Tower.Head n m) (c : NativeVectorAll.decoder.Code n) :
    NativeVectorAll.decoder.decode (naturalRoot σ c) = (NativeVectorAll.decoder.decode c).map (fun (l,r) => (subst σ l,subst σ r)) := by
  apply DeclarationConversionCode.decode_substitute emptyMap SchemaTableConversionCode.Code.substitute
  · rintro _ _ _ ⟨⟩
  · exact SchemaTableConversionCode.decode_substitute NativeNaturalVectorFamilies.Checking.table NativeNaturalVectorFamilies.Checking.enabled

private theorem root_natural {n m : Nat} (σ : Sub Tower.Head n m) (c : checkingDecoder.Code n) :
    checkingDecoder.decode (root σ c) = StructuralConversionCode.mapEndpoints (subst σ) (checkingDecoder.decode c) := by
  apply DeclarationConversionCode.decode_substitute naturalRoot emptyMap
  · exact base_natural
  · rintro _ _ _ ⟨⟩

abbrev Conversion (n : Nat) := StructuralConversionCode.Code Tower.Head checkingDecoder.Code n

def sub {n m : Nat} (σ : Sub Tower.Head n m) (c : Conversion n) : Conversion m := c.substitute root σ
def ren {n m : Nat} (ρ : Ren n m) (c : Conversion n) : Conversion m := sub (renSub ρ) c

theorem sub_checked {n m : Nat} (σ : Sub Tower.Head n m) (c : Conversion n) {a b : Tower.Tm n}
    (ok : c.check checkingRules.headEq checkingDecoder.decode a b = true) :
    (sub σ c).check checkingRules.headEq checkingDecoder.decode (subst σ a) (subst σ b) = true :=
  StructuralConversionCode.Code.check_substitute root checkingRules.headEq checkingDecoder.decode root_natural σ c ok

theorem ren_checked {n m : Nat} (ρ : Ren n m) (c : Conversion n) {a b : Tower.Tm n}
    (ok : c.check checkingRules.headEq checkingDecoder.decode a b = true) :
    (ren ρ c).check checkingRules.headEq checkingDecoder.decode (rename ρ a) (rename ρ b) = true := by
  simpa only [ren,subst_renSub] using sub_checked (renSub ρ) c ok

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCaseTransport
