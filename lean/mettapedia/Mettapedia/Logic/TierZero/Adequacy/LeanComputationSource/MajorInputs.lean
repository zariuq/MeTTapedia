module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRecursion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Identifying the family of a major argument

The permission to use a recursor equation depends on the type
that owns the major argument. A restored family can have a
different owner from the surrounding recursive block.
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

namespace MajorInputs

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head headSays saysAt)
open InductiveAdmission (declaration declarationAt firstAt)
open ContainerInstance (beneath shift substitute)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open CopiedConstructors (nextAt)

def sites : List Nat := evaluated%
  (["MajorParameter","MajorMember","MajorNext","MajorNested","MajorAfterNested"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V) (b : T B Γ block) (k : T B Γ pos) : J B Γ :=
  ⟨⟨.inl (judgment% "majorEquations"),τ⟩,.cons b (.cons k .nil)⟩

abbrev ask (b : T B Γ block) (k : T B Γ pos) := askAt noSorts b k

def permitsAt (τ : Parameter [] → Ty H V) (e : T B Γ elimination) : J B Γ :=
  ⟨⟨.inl (judgment% "equations"),τ⟩,.cons e .nil⟩

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def parameter : Rule :=
  let E := scope (names := []) [("k",pos),("A",expr),("B",.arrow expr block)]
    [("B",1),("B",1),("k",0),("A",0),("B",0)]
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (0 : Fin 3))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (2 : Fin 3))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],ask (b (.var .zero)) k⟩],
    ask (paramAt noSorts a (b (.var .zero))) k)

def member : Rule :=
  let E := beneath (selection := sourceRules) [("B",[expr])] <|
    scope (names := []) [("T",expr),("B",.arrow expr block)]
    [("B",1),("T",0),("B",0)]
  let t : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (1 : Fin 2))) (.cons x .nil)
  .mk [] E ([],ask (formerAt noSorts t (b (.var .zero))) first)

def next : Rule :=
  let E := scope (names := []) [("T",expr),("B",.arrow expr block),("k",pos)]
    [("B",1),("B",1),("T",0),("B",0),("k",0)]
  let t : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (1 : Fin 3))) (.cons x .nil)
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([.claim ⟨[expr],[],ask (b (.var .zero)) k⟩],
    ask (formerAt noSorts t (b (.var .zero))) (following k))

def nested : Rule :=
  let E := beneath (selection := sourceRules) [("B",[expr]),("q",[head])] <|
    scope (names := []) [("F",expr),("T",expr),("B",.arrow expr block),("g",head),
      ("k",pos),("q",.arrow head expr),("D",block),("l",level),
      ("E",elimination),("r",recTy),("I",block)]
    [("q",1),("B",1),("F",0),("T",0),("B",0),("g",0),("k",0),
      ("q",0),("D",0),("l",0),("E",0),("r",0),("I",0)]
  let f : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 11))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 11))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (2 : Fin 11))) (.cons x .nil)
  let g : T (unknowns E) [] head := .op (.inr (.mk (3 : Fin 11))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 11))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 11))) (.cons x .nil)
  let d : T (unknowns E) [] block := .op (.inr (.mk (6 : Fin 11))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (7 : Fin 11))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (8 : Fin 11))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (9 : Fin 11))) .nil
  let y : T (unknowns E) [] block := .op (.inr (.mk (10 : Fin 11))) .nil
  .mk [] E ([premise [] (ContainerInstance.ask f g k (q (.var .zero)) d),
    premise [] (headSays g (declaration l e r y)),premise [] (EquationPermission.ask e)],
    ask (nestedAt noSorts f t (b (.var .zero))) first)

def afterNested : Rule :=
  let E := scope (names := []) [("F",expr),("T",expr),("B",.arrow expr block),("k",pos)]
    [("B",1),("B",1),("F",0),("T",0),("B",0),("k",0)]
  let f : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (2 : Fin 4))) (.cons x .nil)
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (ask (b f) k)],
    ask (nestedAt noSorts f t (b (.var .zero))) (following k))

abbrev allSites := [parameter,member,next,nested,afterNested]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

end MajorInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
