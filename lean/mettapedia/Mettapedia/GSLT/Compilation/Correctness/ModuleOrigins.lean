module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations

/-!
# The site of a judgment in its originating module

A source position carries the creating instance, its declaration
block, the defining theory and the original inference. A join can
retain two equal spellings at distinct origins. A shared origin
appears only once after the ordered join.

The proof follows the source position all the way to a formed call.
The rule name, premise order, binder names and assumption scopes are
unchanged even through a sequence of replacements and exports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Proofs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Blocks Inference)

structure Location where
  address : Owned.Key
  owner : String
  carriers : List Origin
  inference : Inference

def signature (i : Inference) :=
  (i.name,i.context.map Prod.fst,i.premises.map Change.scope)

def original (item : Owned.Item Blocks) : List Location :=
  item.body.original.inferences.map (fun p => ⟨item.origin,item.body.owner,item.body.carriers,p⟩)

def Assembly.origins (s : Assembly) : List Location :=
  s.family.items.flatMap original

def Assembly.inferences (s : Assembly) : List Inference :=
  s.family.contents.flatMap Blocks.inferences

theorem scopes (s : Assembly) :
    s.inferences.map signature = s.origins.map (fun p => signature p.inference) := by
  simp only [Assembly.inferences,Assembly.origins,Owned.Family.contents,
    List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => s.family.items.flatMap f)
  funext i
  simp only [original,List.map_map,Function.comp_def]
  exact Owned.scope i.body

theorem labels (s : Assembly) :
    s.inferences.map Inference.name = s.origins.map (fun p => p.inference.name) := by
  have names := congrArg (List.map Prod.fst) (scopes s)
  simpa only [signature,List.map_map,Function.comp_def] using names

theorem source_sites {docs : Files Authored} {s : Assembly} (selected : Selected docs s) :
    s.typed.context.signature.rules.map (·.body.label) =
      s.origins.map (fun q => q.inference.name) := by
  obtain ⟨_,_,_,_,_,read⟩ := selected
  exact (ordered read).2.trans (labels s)

theorem site_at {docs : Files Authored} {s : Assembly} (selected : Selected docs s)
    (formed : FamilyFormation.Admissible s.typed.context.signature)
    (i : Fin s.origins.length) :
    ∃ k : FamilyFormation.Site s.typed.context.signature, k.position.val = i.val ∧
      (s.typed.context.signature.rules.get k.position).body.label = (s.origins.get i).inference.name ∧
      (s.inferences.map signature)[i.val]? = some (signature (s.origins.get i).inference) := by
  have recorded := source_sites selected
  have length := congrArg List.length recorded
  simp only [List.length_map] at length
  let j : FamilyFormation.Position s.typed.context.signature :=
    ⟨i.val,by rw [length]; exact i.isLt⟩
  obtain ⟨k,same⟩ := (FamilyFormation.admissible_iff _).mp formed j
  refine ⟨k,by rw [same],?_,?_⟩
  · rw [same]
    have atIndex := congrArg (fun xs => xs[i.val]?) recorded
    have inside : i.val < s.typed.context.signature.rules.length := j.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem inside,Option.map_some,Option.some.injEq] at atIndex
    exact atIndex
  · rw [scopes,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Proofs

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Proofs.site_at
