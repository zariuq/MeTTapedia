module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MajorSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Published recursors and their computation equations

A generated equation needs permission from both its declaration
and the family of the major argument. A type request needs only
the permission to eliminate into its target universe.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursorConclusions

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head headSays saysAt)
open InductiveAdmission (declaration declarationAt firstAt)
open ContainerInstance (beneath shift substitute)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open CopiedConstructors (nextAt)

open UnseenValues (const constAt convert convertAt primitive primitiveAt saying sayingAt)
open CopiedConstructors (nameAt)
open InductiveAdmission (goal memberAt typeOfAt recursorAt)
open MethodSources (ruleOfAt)
open RecursionInputs (askAt)

def sites : List Nat := evaluated%
  (["RecursorMember","Computation"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def intoAt (τ : Parameter [] → Ty H V)
    (e : T B Γ elimination) (m : T B Γ level) : J B Γ :=
  ⟨⟨.inl (judgment% "into"),τ⟩,.cons e (.cons m .nil)⟩

abbrev startAt (τ : Parameter [] → Ty H V) (h : T B Γ head) (m : T B Γ level)
    (r : T B Γ recTy) (u : T B (head :: Γ) level) (b : T B (head :: Γ) block)
    (d : T B Γ block) (g : T B Γ goal) (x y t : T B Γ expr) : J B Γ :=
  askAt τ h m (firstAt τ) r (constAt τ (.var .zero))
    (constAt τ (recursorAt τ (.var .zero) u)) b d g x y t

abbrev demand (h : T B Γ head) (m : T B Γ level) (r : T B Γ recTy)
    (b : T B Γ block) (g : T B Γ goal) (x y t : T B Γ expr) :=
  startAt noSorts h m r (shift head m) (shift head b) b g x y t

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def recursor : Rule :=
  let E := scope (names := []) [("h",head),("k",pos),("l",level),("m",level),
      ("E",elimination),("r",recTy),("B",block),("L",expr),
      ("R",expr),("T",expr)]
    [("h",0),("k",0),("l",0),("m",0),("E",0),("r",0),("B",0),
      ("L",0),("R",0),("T",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 10))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 10))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 10))) .nil
  let m {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (3 : Fin 10))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (4 : Fin 10))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (5 : Fin 10))) .nil
  let b {Ω} : T (unknowns E) Ω block := .op (.inr (.mk (6 : Fin 10))) .nil
  let x : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 10))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 10))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 10))) .nil
  .mk [] E ([premise [] (headSays h (declaration l e r b)),premise [] (intoAt noSorts e m),
      premise [] (startAt noSorts h m r m b b (typeOfAt noSorts (memberAt noSorts h k)) x y t)],
    headSays (recursorAt noSorts (memberAt noSorts h k) m) (saying t primitive))

def computation : Rule :=
  let E := scope (names := []) [("h",head),("k",pos),("i",pos),("l",level),
      ("m",level),("E",elimination),("r",recTy),("B",block),
      ("L",expr),("R",expr),("T",expr)]
    [("h",0),("k",0),("i",0),("l",0),("m",0),("E",0),("r",0),
      ("B",0),("L",0),("R",0),("T",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 11))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 11))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 11))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 11))) .nil
  let m {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (4 : Fin 11))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (5 : Fin 11))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (6 : Fin 11))) .nil
  let b {Ω} : T (unknowns E) Ω block := .op (.inr (.mk (7 : Fin 11))) .nil
  let x : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 11))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 11))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 11))) .nil
  .mk [] E ([premise [] (headSays h (declaration l e r b)),premise [] (intoAt noSorts e m),
      premise [] (startAt noSorts h m r m b b (ruleOfAt noSorts (nameAt noSorts h k i)) x y t),
      premise [] (MajorInputs.permitsAt noSorts e),premise [] (MajorInputs.ask b k)],
    convert x y t)

abbrev allSites := [recursor,computation]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

end RecursorConclusions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
