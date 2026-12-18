module

public import Mettapedia.Validation.GSLT.TelescopeRecordTerms

/-!
# Evidence accompanying the displayed telescope

Each position in the declaration ledger comes with the receipt replayed
by the dependent checker. Keep the actual object syntax in that receipt,
including de Bruijn slots, universe levels and the source of a conversion.
A comparison of displayed arguments alone cannot recover a chosen
conversion or the order of its steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open FamilyRecord (array tag kind)
open LbnfDecode (Decode)
open ModuleGrammar (Files)
open ModuleTelescope (Checked)

namespace Evidence

open DependentFormation.Standard (decoder)

def syntaxOf : {n : Nat} → Term n → Json
  | _,.var i => tag "slot" [toJson i.val]
  | _,.const c => tag "const" [.str c.toString]
  | _,.head u => tag "head" [sortLevel u]
  | _,.pi a b => tag "pi" [syntaxOf a,syntaxOf b]
  | _,.sigma a b => tag "sigma" [syntaxOf a,syntaxOf b]
  | _,.id a x y => tag "identity" [syntaxOf a,syntaxOf x,syntaxOf y]
  | _,.lam b => tag "lam" [syntaxOf b]
  | _,.app g a => tag "app" [syntaxOf g,syntaxOf a]
  | _,.pair x y => tag "pair" [syntaxOf x,syntaxOf y]
  | _,.fst p => tag "fst" [syntaxOf p]
  | _,.snd p => tag "snd" [syntaxOf p]
  | _,.refl x => tag "refl" [syntaxOf x]

abbrev Step := StructuralConversionCode.StepCode Tower.Head decoder.Code
abbrev Conversion := StructuralConversionCode.Code Tower.Head decoder.Code
abbrev Proof := FormationSensitiveElaboration.Code Tower.Head decoder.Code

def step : {n : Nat} → Step n → Json
  | _,.betaPi b a => tag "betaPi" [syntaxOf b,syntaxOf a]
  | _,.betaSigmaFst a b => tag "betaSigmaFst" [syntaxOf a,syntaxOf b]
  | _,.betaSigmaSnd a b => tag "betaSigmaSnd" [syntaxOf a,syntaxOf b]
  | _,.head l r => tag "head" [sortLevel l,sortLevel r]
  | _,.root code => nomatch code
  | _,.congPiDom p b => tag "congPiDom" [step p,syntaxOf b]
  | _,.congPiCod a p => tag "congPiCod" [syntaxOf a,step p]
  | _,.congSigmaDom p b => tag "congSigmaDom" [step p,syntaxOf b]
  | _,.congSigmaCod a p => tag "congSigmaCod" [syntaxOf a,step p]
  | _,.congIdTy p x y => tag "congIdTy" [step p,syntaxOf x,syntaxOf y]
  | _,.congIdLeft t p y => tag "congIdLeft" [syntaxOf t,step p,syntaxOf y]
  | _,.congIdRight t x p => tag "congIdRight" [syntaxOf t,syntaxOf x,step p]
  | _,.congLam p => tag "congLam" [step p]
  | _,.congAppFun p x => tag "congAppFun" [step p,syntaxOf x]
  | _,.congAppArg f p => tag "congAppArg" [syntaxOf f,step p]
  | _,.congPairFst p y => tag "congPairFst" [step p,syntaxOf y]
  | _,.congPairSnd x p => tag "congPairSnd" [syntaxOf x,step p]
  | _,.congFst p => tag "congFst" [step p]
  | _,.congSnd p => tag "congSnd" [step p]
  | _,.congRefl p => tag "congRefl" [step p]

def conversion {n : Nat} : Conversion n → Json
  | .single p => tag "single" [step p]
  | .refl t => tag "refl" [syntaxOf t]
  | .symm p => tag "symm" [conversion p]
  | .trans p q => tag "trans" [conversion p,conversion q]

def typing : {n : Nat} → Proof n → Json
  | _,.headType => .str "headType"
  | _,.var => .str "var"
  | _,.const u p => tag "const" [sortLevel u,typing p]
  | _,.piForm u v p q => tag "piForm" [sortLevel u,sortLevel v,typing p,typing q]
  | _,.sigmaForm u v p q => tag "sigmaForm" [sortLevel u,sortLevel v,typing p,typing q]
  | _,.lamIntro u p q => tag "lamIntro" [sortLevel u,typing p,typing q]
  | _,.appElim a b p q => tag "appElim" [syntaxOf a,syntaxOf b,typing p,typing q]
  | _,.pairIntro u p x y => tag "pairIntro" [sortLevel u,typing p,typing x,typing y]
  | _,.fstElim b p => tag "fstElim" [syntaxOf b,typing p]
  | _,.sndElim a b p => tag "sndElim" [syntaxOf a,syntaxOf b,typing p]
  | _,.idForm u p x y => tag "idForm" [sortLevel u,typing p,typing x,typing y]
  | _,.reflIntro a p => tag "reflIntro" [syntaxOf a,typing p]
  | _,.cumul u p => tag "cumul" [sortLevel u,typing p]
  | _,.convert a u p q h => tag "convert" [syntaxOf a,sortLevel u,typing p,typing q,conversion h]

def context : {n : Nat} → Context n → ScopeProof n → List Json
  | _,.nil,.nil => []
  | _,.snoc Γ a,.snoc prior u p =>
    context Γ prior ++ [array [syntaxOf a,sortLevel u,typing p]]

def record : (q : Check) → q.Proof → Json
  | .scope Γ,h => tag "scope" [array (context Γ h)]
  | .field Γ t a,h =>
    tag "field" [array (context Γ h.context),syntaxOf t,syntaxOf a,typing h.term]

variable {raw : Files Atom} {pick : Option String} (c : Checked raw pick)

def entries : List Json :=
  List.ofFn fun i : Fin c.theory.declarations.length =>
    record (c.theory.declarations.get i) (c.certificate i)

theorem position (i : Fin c.theory.declarations.length) :
    (entries c)[i.val]? = some (record (c.theory.declarations.get i) (c.certificate i)) ∧
    Check.verify c.theory.entry (c.theory.declarations.get i) (c.certificate i) := by
  constructor
  · rw [entries,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  · exact List.all_eq_true.mp c.registered i (List.mem_finRange _)

#print axioms position

end Evidence
end Mettapedia.Validation.GSLT.TelescopeRecord
