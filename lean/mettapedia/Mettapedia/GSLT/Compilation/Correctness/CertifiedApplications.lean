import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases
import Mettapedia.Tools.KernelReflexivity

/-!
# Independent presentation supplied by the module command

The command groups all statements of an owner. In this example each
nonempty group consists of one block of judgments and one of inferences,
both before the first local object declaration. The grammar-driven reader
checks the layout independently.
-/



set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar
open ReceivingOrigins.Cases
set_option maxHeartbeats 0
set_option maxRecDepth 85000

def own (b : Judgments.Blocks) : List (Owned.Placement Judgments.Blocks) :=
  if b = {} then [] else [⟨0,{declarations := b.declarations}⟩,⟨0,{inferences := b.inferences}⟩]

def commandFiles : Files Proofs.Authored :=
  ⟨[],⟨⟨ArgumentPartitions.module,[]⟩, ArgumentPartitions.judgments.map (fun p => (p.1,own p.2))⟩⟩

def picked (name : String) := Proofs.select (choose (some ([name],[])) commandFiles)
def allowed (name : String) := (picked name).filter (fun s => FormationLaws.ready s.typed.context.signature)
def statement (name : String) := (allowed name).bind fun s => (installs direct s).head?
def give (name : String) :=
  let v := Pattern.apply "B" []
  (statement name).map fun d => checkStep .empty d.language (.apply "Return" [v]) (.rule 3 [("x",v)] []) == some v

/- The nested recursive definitions use well-founded recursion. Opening
one equation at a time suffices for calls and comparisons in this module.
Higher-order hypotheses are delegated intact to the original functions. -/

def view (l : LanguageDef.Source) : Judgments.Premise → List Judgments.Premise
  | .call c => (JudgmentViews.call l c).map .call
  | .proving k a b x y =>
    (CollectionViews.term (JudgmentViews.views l) x).flatMap fun u =>
      (CollectionViews.term (JudgmentViews.views l) y).map fun v => .proving k a b u v
  | p => JudgmentViews.premise l p

theorem view_eq : JudgmentViews.premise = view := by
  funext l p
  cases p <;> first | rfl | rw [JudgmentViews.premise]; rfl

def hypothesis : Judgments.Premise → ParametricDecode.Hypothesis TypeExpr
  | .call c => .call c
  | .proving c a b l r => .proving c [] (some (a,b)) l r
  | p => JudgmentFormation.premise p

theorem hypothesis_eq : JudgmentFormation.premise = hypothesis := by
  funext p
  cases p <;> first | rfl | rw [JudgmentFormation.premise]; rfl

def convert {A B : Type} (f : A → LbnfDecode.Decode B) :
    ParametricDecode.Hypothesis A → LbnfDecode.Decode (ParametricDecode.Hypothesis B)
  | .call fact => return .call fact
  | .proving c bs ends l r => do
    let ends ← ends.mapM fun pair => do return (← f pair.1,← f pair.2)
    return .proving c (← bs.mapM f) ends l r
  | p => ParametricDeclarations.hypothesis f p

theorem convert_eq : @ParametricDeclarations.hypothesis = @convert := by
  funext A B f p
  cases p <;> first | rfl | rw [ParametricDeclarations.hypothesis]; rfl


def resolve (visible bound : List String) : Judgments.Premise → Judgments.Premise
  | .call c => .call (Lexical.call visible bound c)
  | .proving k a b x y => .proving k a b (Lexical.term visible bound x) (Lexical.term visible bound y)
  | p => Lexical.premise visible bound p

theorem resolve_eq : Lexical.premise = resolve := by
  funext visible bound p
  cases p <;> first | rfl | rw [Lexical.premise]; rfl

def move (f : Change) : Judgments.Premise → Judgments.Premise
  | .call c => .call (f.call c)
  | .proving k a b x y => .proving k (f.sort a) (f.sort b) (f.term x) (f.term y)
  | p => f.premise p

theorem move_eq : Change.premise = move := by
  funext f p
  cases p <;> first | rfl | rw [Change.premise]; rfl

def uses : Judgments.Premise → ConstructorOccurrences.Uses
  | .call q => Lexical.references q
  | .proving _ _ _ a b => a.constructorRefs ++ b.constructorRefs
  | p => Lexical.uses p

theorem uses_eq : Lexical.uses = uses := by
  funext p
  cases p <;> first | rfl | rw [Lexical.uses]; rfl

open Judgments (Blocks)
def selectedWith (action : Owned.Action Blocks) (docs : Files Proofs.Authored) : Option JudgmentFormation.Reading := do
  guard (docs.library.map Prod.fst).Nodup
  let e ← Entry.choose (Proofs.modules docs) .nominal
  let family ← (@Owned.select Blocks action _ docs.library docs.main e.value).toOption
  (JudgmentFormation.read e.language (@Owned.Family.contents Blocks action family)).toOption

theorem checked (docs : Files Proofs.Authored) :
    (Proofs.select docs).map Proofs.Assembly.typed = selectedWith inferInstance docs := by
  simp [Proofs.select,selectedWith,Option.map_bind]

theorem determined (o : Option Proofs.Assembly) :
    (o.filter (fun s => FormationLaws.ready s.typed.context.signature)).isSome =
    ((o.map Proofs.Assembly.typed).filter fun r => FormationLaws.ready r.context.signature).isSome := by
  cases o <;> simp [Option.filter]
  split <;> rfl

theorem claims_ready : (allowed "Claims").isSome = true := by
  rw [allowed,picked,determined,checked]
  unfold selectedWith
  unfold Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq,uses_eq]
  unfold JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq,hypothesis_eq,convert_eq]
  kernel_reflexivity

theorem collection_firings : [give "BagEntry", give "SetEntry", give "VectorEntry"] =
    [some true,some true,some true] := by kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
