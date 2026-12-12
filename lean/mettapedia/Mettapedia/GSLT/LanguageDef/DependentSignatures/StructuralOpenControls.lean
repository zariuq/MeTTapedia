module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralProgramsCorpus
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralProgramsCorpus
import all Mathlib.Data.Multiset.Defs
/-! # A transported function argument and authored open Nat/Vec calls -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenControls

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions
open StructuralClosedPrograms.NatVec (heads scalars)
open StructuralOpenGuards
open StructuralOpenPrograms (left right)

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev wire (n : Nat) := InferredRootPrograms.typedEncoding (Hosting.termEncoding heads n scalars)
def runtime {n : Nat} (P : List (Schema Tower.Head)) (Γ : Tower.Ctx n) :=
  hooks heads scalars Programs.decoder P Γ (discover heads scalars Programs.decoder P Γ Programs.choices 96)

def functionType {n : Nat} : Tower.Tm n := .pi natTm natTm

/-- Function eta-expansion introduces a binder around its argument. -/
def eta : Schema Tower.Head :=
  ⟨1,.snoc .nil functionType,.var 0,.lam (.app (.var 1) (.var 0)),functionType,functionType⟩

private theorem checked {n : Nat} {Γ : Tower.Ctx n} {t a : Tower.Tm n}
    (ok : (FormationSensitiveElaboration.elaborate Programs.rules Programs.decoder Programs.choices 96 Γ t a).isSome = true) :
    FormationSensitive.Judgment Programs.rules Γ t a := by
  obtain ⟨cert,proof⟩ := Option.isSome_iff_exists.mp ok
  exact FormationSensitiveElaboration.elaborate_sound _ _ _ _ _ _ _ cert proof

theorem eta_qualified : eta.Qualified Programs.rules :=
  ⟨checked (by decide +kernel),checked (by decide +kernel),.refl _⟩

abbrev oneFunction : Tower.Ctx 1 := .snoc .nil functionType
abbrev twoFunctions : Tower.Ctx 2 := .snoc oneFunction functionType
abbrev etaProgram := emitted heads scalars [eta]
abbrev expand {n : Nat} (i : Fin n) : Tower.Tm n := .lam (.app (.var i.succ) (.var 0))

/-- The answer contains exactly the function slot weakened through one binder.
The lambda, application and local bound variable belong to the fixed rule. -/
theorem only_missing_field :
    needed (left heads scalars eta) (right heads scalars eta) = [Nat.pair 0 1] := by decide +kernel

theorem open_firing :
    (wire 1).store (functionType,expand 0) ∈ Executable.successors (runtime [eta] oneFunction) etaProgram
      ((wire 1).store (functionType,.var 0)) :=
  discovered_instance heads scalars Programs.decoder [eta] oneFunction Programs.choices 96 0
    (fun _ => .var 0) (by decide +kernel) (by decide +kernel)

theorem same_rule_two_binders :
    (wire 2).store (functionType,expand 1) ∈ Executable.successors (runtime [eta] twoFunctions) etaProgram
      ((wire 2).store (functionType,.var 1)) :=
  discovered_instance heads scalars Programs.decoder [eta] twoFunctions Programs.choices 96 0
    (fun _ => .var 1) (by decide +kernel) (by decide +kernel)

/-- Even an arbitrary proposed receipt supply cannot make the captured
target by this firing. -/
theorem excludes_capture (offers : Supply Programs.decoder [eta] oneFunction) :
    (wire 1).store (functionType,.lam (.app (.var 0) (.var 0))) ∉
      Executable.successors (hooks heads scalars Programs.decoder [eta] oneFunction offers) etaProgram
        ((wire 1).store (functionType,.var 0)) := by
  intro hit
  obtain ⟨_,c,_,_,_,src,dst⟩ := (program_exact heads scalars Programs.decoder [eta] oneFunction offers _ _).mp hit
  obtain ⟨i,σ,args,conversion⟩ := c
  have idx : i = ⟨0,by decide⟩ := by
    apply Fin.ext
    have limit := i.isLt
    change i.val < 1 at limit
    change i.val = 0
    omega
  subst i
  have name := congrArg Prod.snd ((wire 1).injective src)
  have result := congrArg Prod.snd ((wire 1).injective dst)
  let slot : Fin 1 := 0
  change σ slot = .var 0 at name
  change Tm.lam (.app (rename wk (σ slot)) (.var 0)) = .lam (.app (.var 0) (.var 0)) at result
  rw [name] at result
  cases result

namespace Corpus
open CorpusSteps.Append (inventory)
abbrev natFrame : Tower.Ctx 1 := .snoc .nil natTm
abbrev fixed := emitted heads scalars inventory

theorem add_open :
    (wire 1).store (natTm,.var 0) ∈ Executable.successors (runtime inventory natFrame) fixed
      ((wire 1).store (natTm,Programs.add zeroTm (.var 0))) := by
  let i : Fin inventory.length := ⟨0,by decide +kernel⟩
  let σ : Sub Tower.Head inventory[i].arity 1 := fun _ => .var 0
  have hit := discovered_instance heads scalars Programs.decoder inventory natFrame Programs.choices 96 i σ
    (by decide +kernel) (by decide +kernel)
  exact hit

/-- The element stored in the singleton left vector comes from the
ambient Nat binder; the two vector tails are empty. -/
def values : Sub Tower.Head 6 1
  | i => match i.val with
    | 0 | 1 => vnilApp natTm
    | 2 => .var 0
    | 3 | 4 => zeroTm
    | _ => natTm

theorem append_open :
    let s := CorpusSteps.Append.cons
    let a := subst values s.leftType
    (wire 1).store (a,subst values s.right) ∈ Executable.successors (runtime inventory natFrame) fixed
      ((wire 1).store (a,subst values s.left)) :=
  discovered_instance heads scalars Programs.decoder inventory natFrame Programs.choices 96 ⟨3,by decide +kernel⟩ values
    (by decide +kernel) (by decide +kernel)

end Corpus
end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenControls
