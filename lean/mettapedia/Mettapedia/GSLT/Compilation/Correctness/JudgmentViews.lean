module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationActions

/-!
# Collection constructors in judgment arguments

A collection literal can denote the collection itself or the bare
presentation of a declared carrier. The choice occurs independently
at each argument, including occurrences in local assumptions.
Elaboration checks each proposed head and its element sort against
the signature before using the inference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentViews

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern CollType)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Call Premise Inference)
open CollectionViews (Walk candidates)

variable (l : LanguageDef.Source)

def views : Walk List where
  operation _ _ := [()]
  choose k := (candidates l k).map fun c => c.map fun i => (l.terms.get i).label

theorem available (k : CollType) (label : String) :
    some label ∈ (views l).choose k ↔ ∃ i : Fin l.terms.length,
      CollectionViews.kind (l.terms.get i) = some k ∧ (l.terms.get i).label = label := by
  simp [views,List.mem_map,Option.map_eq_some_iff,CollectionViews.candidates_iff]

def call (c : Call) : List Call :=
  (CollectionViews.terms (views l) c.args).map (fun xs => ⟨c.head,xs⟩)

def premise : Premise → List Premise
  | .call c => (call l c).map .call
  | .fresh x a body => (body.mapM premise).map (.fresh x a)
  | .assuming h body => (call l h).flatMap fun c => (body.mapM premise).map (.assuming c)
  | .proving k a b x y =>
    (CollectionViews.term (views l) x).flatMap fun u =>
      (CollectionViews.term (views l) y).map fun v => .proving k a b u v

def alternatives (r : Inference) : List Inference :=
  (r.premises.mapM (premise l)).flatMap fun ps =>
    (call l r.conclusion).map fun result => {r with premises := ps,conclusion := result}

theorem positions {r s : Inference} (ok : s ∈ alternatives l r) :
    s.name = r.name ∧ s.context = r.context ∧ s.conclusion.head = r.conclusion.head := by
  obtain ⟨ps,_,h⟩ := List.mem_flatMap.mp ok
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨rfl,rfl,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.JudgmentViews
