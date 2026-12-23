module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionRegistryLaws
import Mettapedia.Tools.KernelReflexivity

/-!
# Controls for sort images

A binary family may be represented by an operation returning a universe.
Its two arguments must retain their positions. A term with the same
name as a separately declared sort is independent of that sort.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

namespace SortControls

open LanguageDef.ModuleSource.JudgmentTelescopes (Section)
open FamilyReading (Vertex)
open FamilyReading.Receiving (Hop)

def stage (name : String) : Vertex := ⟨[],⟨"Declarations",name,.symbol "relations"⟩⟩

def policy (s t : String) (ops : List (String × Rule) := []) : Hop :=
  ⟨stage "From",stage "To",.symbol "interpret",[(s,t)],ops,[],[]⟩

def binary (name : String) : List Section :=
  [.objects (.operations [
    ⟨name,[⟨"X",[],.name "Type"⟩,⟨"Y",[],.name "Type"⟩],.name "Type"⟩])]

def unary : List Section :=
  [.objects (.operations [⟨"Unary",[⟨"X",[],.name "Type"⟩],.name "Type"⟩])]

def source := (assemble (binary "Binary")).toOption.get (by kernel_reflexivity)
def target := (assemble (binary "Pair")).toOption.get (by kernel_reflexivity)
def narrow := (assemble unary).toOption.get (by kernel_reflexivity)
def plain := (assemble []).toOption.get (by kernel_reflexivity)



def renamed := policy "Binary" "Pair"

def induced : Rule := .named "Binary" 2 (.apply "Pair" [.bvar 0,.bvar 1]) (by decide)

def exchanged : Rule := .named "Binary" 2 (.apply "Pair" [.bvar 1,.bvar 0]) (by decide)


def fromHead : ConstructorNames.Interpretation :=
  (ConstructorNames.lookup source.view .operation "Binary").get (by kernel_reflexivity)

def toHead : ConstructorNames.Interpretation :=
  (ConstructorNames.lookup target.view .operation "Pair").get (by kernel_reflexivity)

private theorem fromLookup :
    ConstructorNames.lookup source.view .operation "Binary" = some fromHead := by
  kernel_reflexivity

private theorem toLookup :
    ConstructorNames.lookup target.view .operation "Pair" = some toHead := by
  kernel_reflexivity

private theorem fromSort : sortEntry source "Binary" = some fromHead := by kernel_reflexivity
private theorem toSort : sortEntry target "Pair" = some toHead := by kernel_reflexivity

private theorem oneName : (program source).profiles.map Prod.fst = [fromHead.name] := by
  kernel_reflexivity

private theorem forward :
    forwardHead fromHead toHead = some (.const `Pair) := by kernel_reflexivity

private theorem positional_check (op : Rule) (arity : op.arity = 2) :
    consistentSort source target (policy "Binary" "Pair" [("Binary",op)]) ("Binary","Pair") =
      decide (op.image = Pattern.apply "Pair" [.bvar 0,.bvar 1]) := by
  have sourceSize : fromHead.before.arity = 2 := by kernel_reflexivity
  have targetSize : toHead.before.arity = 2 := by kernel_reflexivity
  obtain ⟨_,_,role,sourceName⟩ := ConstructorNames.available fromLookup
  obtain ⟨_,_,_,targetName⟩ := ConstructorNames.available toLookup
  have atHead : constructor target "Pair" = some toHead := by simp [constructor,toLookup]
  let h := policy "Binary" "Pair" [("Binary",op)]
  have name : Pattern.literalHead "Binary" = "Binary" := by kernel_reflexivity
  have explicit : explicitImage h .operation "Binary" = some op := by
    conv_lhs => rhs; rw [← name]
    rw [explicitImage_operation]
    simp [h,policy]
  have canonical : Pattern.literalHead (Pattern.displayHead "Pair") = "Pair" := by kernel_reflexivity
  have targetLabel : sortImage h "Binary" = "Pair" := by simp [sortImage,h,policy]
  change consistentSort source target h _ = _
  simp [consistentSort,targetLabel,fromSort,toSort,sourceSize,targetSize,role,sourceName,
    targetName,explicit,positional,atHead,arity,canonical]
  rfl

theorem changes_the_registered_operation :
    (registry source target renamed).map (fun f => f `Binary) = some (.const `Pair) := by
  have good : renamed.sorts.all (consistentSort source target renamed) := by kernel_reflexivity
  have selected : inheritedSort source renamed .operation "Binary" = some "Pair" := by
    kernel_reflexivity
  obtain ⟨_,_,role,label⟩ := ConstructorNames.available fromLookup
  have key : fromHead.name = `Binary := by kernel_reflexivity
  rw [registry,ite_eq_left good,oneName,installHeads,headImage,site_lookup fromLookup]
  simp [operatorImage,role,label,selected,toSort,forward,installHeads,key]

theorem explicit_agreement :
    (registry source target (policy "Binary" "Pair" [("Binary",induced)])).map
      (fun f => f `Binary) = some (.const `Pair) := by
  let h := policy "Binary" "Pair" [("Binary",induced)]
  have ok : consistentSort source target h ("Binary","Pair") := by
    rw [positional_check induced rfl]; decide
  have good : h.sorts.all (consistentSort source target h) := by
    change ([("Binary","Pair")] : List (String × String)).all _ = true
    simp [ok]
  have selected : inheritedSort source h .operation "Binary" = some "Pair" := by
    unfold h
    kernel_reflexivity
  obtain ⟨_,_,role,label⟩ := ConstructorNames.available fromLookup
  have key : fromHead.name = `Binary := by kernel_reflexivity
  change (registry source target h).map (fun f => f `Binary) = _
  rw [registry,ite_eq_left good,oneName,installHeads,headImage,site_lookup fromLookup]
  simp [operatorImage,role,label,selected,toSort,forward,installHeads,key]

theorem fixed_primitive : (registry plain plain (policy "Type" "Type")).isSome := by
  kernel_reflexivity

set_option maxRecDepth 30000 in
theorem primitive_cannot_change :
    (registry plain target (policy "Type" "Pair")).isNone := by kernel_reflexivity

set_option maxRecDepth 30000 in
theorem changed_arity :
    (registry source narrow (policy "Binary" "Unary")).isNone := by kernel_reflexivity

theorem changed_order :
    (registry source target (policy "Binary" "Pair" [("Binary",exchanged)])).isNone := by
  let h := policy "Binary" "Pair" [("Binary",exchanged)]
  have bad : consistentSort source target h ("Binary","Pair") = false := by
    rw [positional_check exchanged rfl]; decide
  have rejected : h.sorts.all (consistentSort source target h) = false := by
    change ([("Binary","Pair")] : List (String × String)).all _ = false
    simp [bad]
  change (registry source target h).isNone = true
  rw [registry,rejected]; rfl

/-- An unrelated constructor does not inherit the renaming of a
same-spelled sort. The two registration equations are independent. -/
theorem same_spelling_separate_roles {src dst : Entry}
    {sort term sort' term' : ConstructorNames.Interpretation} {images : ConstantExpansion.Bodies Tower.Head}
    (seen : registry src dst (policy "Point" "Node") = some images)
    (firstSort : ConstructorNames.lookup src.view .family "Point" = some sort)
    (lastSort : ConstructorNames.lookup dst.view .family "Node" = some sort')
    (firstTerm : ConstructorNames.lookup src.view .operation "Point" = some term)
    (lastTerm : ConstructorNames.lookup dst.view .operation "Point" = some term') :
    forwardHead sort sort' = some (images sort.name) ∧
    forwardHead term term' = some (images term.name) := by
  have printed : Pattern.literalHead "Point" = "Point" := by kernel_reflexivity
  constructor
  · exact registry_sort seen firstSort (by simpa [sortImage,policy] using lastSort)
  · refine registry_implicit (raw := "Point") seen (by rwa [printed]) rfl ?_ (by rwa [printed])
    rw [printed]
    simp [inheritedSort,firstSort,guard,policy]

#print axioms changes_the_registered_operation
#print axioms changed_order
#print axioms same_spelling_separate_roles

end SortControls

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
