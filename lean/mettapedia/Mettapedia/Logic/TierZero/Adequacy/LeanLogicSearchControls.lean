module

public import Mettapedia.Logic.TierZero.Adequacy.LeanSearchCertificate
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanSearchCertificate

/-! # Search in a universe-polymorphic environment -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch.Controls

open Lean4Lean
open LeanHypothetical
open LeanHypotheticalSearch.Examples

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
#judgment_module_file "../../../../../../metta/gslt/module/LeanLogicFixtures.module"
end

/-- Imports use the source file name even when the command takes a relative path. -/
theorem fixture_import :
    LeanLogicFixtures.library.lookup "LeanLogic.module" = some LeanLogicSource.LeanLogic.module :=
  by rfl

theorem fixture_zero :
    ((LeanLogicFixtures.judgments.lookup "Environment").bind fun b => b.inferences.head?) =
      some levelZero := by decide +kernel

def aliasAt (l : VLevel) : VExpr := .const `Alias [l]

def unfoldAlias : VDefEq :=
  ⟨1, aliasAt (.param 0), .sort (.param 0), .sort (.succ (.param 0))⟩

def exampleEnv : VEnv where
  constants c := if c = `Alias then some ⟨1,unfoldAlias.type⟩ else none
  defeqs d := d = unfoldAlias

open LeanHypotheticalSearch.Candidates (term term_roundtrip)

def key (d : VDefEq) := (d.uvars,term d.lhs,term d.rhs,term d.type)

theorem key_injective : Function.Injective key := by
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp [key,(Function.LeftInverse.injective term_roundtrip).eq_iff]

local instance : DecidablePred exampleEnv.defeqs := fun d =>
  decidable_of_iff (key d = key unfoldAlias) key_injective.eq_iff

theorem closed : LeanCore.EnvClosed exampleEnv where
  constants c ci h := by
    change (if c = `Alias then some _ else none) = some ci at h
    split at h
    · obtain rfl := Option.some.inj h
      trivial
    · contradiction
  defeqs d h := by
    change d = unfoldAlias at h
    subst d
    exact ⟨trivial,trivial,trivial⟩

def hints : Hints where
  assignments _ _ r := assignments r.context
  equations _ _ := [(unfoldAlias,[.zero])]

def propFun := VExpr.lam (.sort .zero) (.bvar 0)
def propFunType := VExpr.forallE (.sort .zero) (.sort .zero)

#guard !(compare closed 0 hints [] propFun propFun propFunType).run 2
#guard (compare closed 0 hints [] propFun propFun propFunType).run 3
#guard !(compare closed 0 {} [] (aliasAt .zero) (aliasAt .zero) (.sort (.succ .zero))).run 1
#guard (compare closed 0 {} [] (aliasAt .zero) (aliasAt .zero) (.sort (.succ .zero))).run 2
#guard (compare closed 0 hints [] (aliasAt .zero) (.sort .zero) (.sort (.succ .zero))).run 2
#guard !(compare closed 0 hints [] (aliasAt .zero) (.sort .zero) (.sort .zero)).run 2
#guard !(compare closed 0 {} [] (aliasAt (.param 0)) (aliasAt (.param 0))
  (.sort (.succ (.param 0)))).run 2
#guard (compare closed 1 {} [] (aliasAt (.param 0)) (aliasAt (.param 0))
  (.sort (.succ (.param 0)))).run 2

open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec (ofV)

/-- The direct path never calls the enumerator of certificates. -/
def proofSize (E : Spec.Env) (Γ : List VExpr) (a b T : VExpr) (n : ℕ) :=
  (LeanSearchCertificate.tryReplay (fun _ => False) .safe .semEqZero E ⟨0,[]⟩
    closed hints Γ a b T 0 n).map (fun c => c.val.proof.length)

def installed := Spec.Env.empty.extend (.defnInfo `Alias 1
  (ofV unfoldAlias.type) (ofV unfoldAlias.rhs) .safe)

#guard proofSize installed [] propFun propFun propFunType 3 == some 5
#guard proofSize installed [] propFun propFun propFunType 2 == none
#guard proofSize installed [.sort .zero] (.bvar 0) (.bvar 0) (.sort .zero) 2 == some 2
#guard proofSize installed [] (aliasAt .zero) (aliasAt .zero) (.sort (.succ .zero)) 2 == some 2
#guard proofSize installed [] (aliasAt .zero) (.sort .zero) (.sort (.succ .zero)) 2 == some 2

-- The same tree cannot establish this equation when there is no definition.
def justDeclared := Spec.Env.empty.extend (.axiomInfo `Alias 1 (ofV unfoldAlias.type) false)

#guard proofSize justDeclared [] (aliasAt .zero) (aliasAt .zero) (.sort (.succ .zero)) 2 == some 2
#guard proofSize justDeclared [] (aliasAt .zero) (.sort .zero) (.sort (.succ .zero)) 2 == none

end Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch.Controls
