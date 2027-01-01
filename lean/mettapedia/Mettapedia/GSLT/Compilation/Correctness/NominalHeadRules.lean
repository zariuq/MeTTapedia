module

public import Mettapedia.GSLT.Compilation.Correctness.OpenHeadMaps
public import Mettapedia.GSLT.Control.RepeatedFrames

/-!
# Finite name support from formal arguments

The only literal names that a head rule can introduce occur in its
result on formal arguments. Every other name is supplied by the open
assignment. The resulting finite support suffices for replaying copies
beneath binders. Other target rules need no such property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ContextSubstitution (Assignment lift substitute substituteList_eq_map)
open Substitution (freeVars liftBVars liftBVarsList_eq_map)
open LanguageDef.Pattern (renameFVars)
open Control (SupportedBy swapName renameFVars_fresh)
open Control.OperatorTemplates (Action term)

variable {r : RewriteRule} {l k : Syntax.LanguageDef.Source}
  {x y : Pattern} {f : Action} {order : List Nat}

theorem rename_lift (g : String → String) (x : Pattern) (i n : Nat) :
    renameFVars g (liftBVars i n x) = liftBVars i n (renameFVars g x) := by
  induction x using Pattern.inductionOn generalizing i with
  | hbvar => simp only [renameFVars,liftBVars]; split <;> simp [renameFVars]
  | hfvar => simp [renameFVars,liftBVars]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [renameFVars,liftBVars,ih]
  | hsubst _ _ a b => simp only [renameFVars,liftBVars,a,b]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [renameFVars,liftBVars,liftBVarsList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p mem => ih p mem _

theorem rename_substitute (g : String → String) (σ : Assignment) (x : Pattern) :
    renameFVars g (substitute σ x) =
      substitute (renameFVars g ∘ σ) (renameFVars g x) := by
  have act (k : Nat) (τ : Assignment) :
      renameFVars g ∘ lift k τ = lift k (renameFVars g ∘ τ) := by
    funext j
    simp only [lift,Function.comp_apply]
    split <;> simp only [renameFVars,rename_lift]
  induction x using Pattern.inductionOn generalizing σ with
  | hbvar | hfvar => simp only [renameFVars,substitute,Function.comp_apply]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [renameFVars,substitute,ih,act]
  | hsubst _ _ a b => simp only [renameFVars,substitute,a,b,act]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [renameFVars,substitute,substituteList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p mem => ih p mem _

def support (r : RewriteRule) :=
  match read r with
  | none => []
  | some h => (run r h.subject).toList.flatMap freeVars

theorem natural_names (g : String → String) (fixed : ∀ a ∈ support r, g a = a)
    {h : Shape r} (parsed : read r = some h) (step : run r x = some y) :
    run r (renameFVars g x) = some (renameFVars g y) := by
  obtain ⟨σ,u,observed,rfl,rfl⟩ := h.factor step
  have rule : renameFVars g u = u :=
    renameFVars_fresh _ _ (by simpa [support,parsed,observed] using fixed)
  have shape : renameFVars g h.subject = h.subject := by
    simp [Shape.subject,renameFVars,List.map_map,Function.comp_def]
  rw [rename_substitute,rename_substitute,shape,rule]
  exact natural h observed _

def enabled (k : Syntax.LanguageDef.Source) (x y : Pattern) :=
  ∃ r ∈ k.rewrites, ∃ d, read r = some d ∧ run r x = some y

theorem supported (k : Syntax.LanguageDef.Source) :
    SupportedBy (k.rewrites.flatMap support) (enabled k) := by
  rintro a b fresh free s t ⟨e,inside,d,parsed,step⟩
  refine ⟨e,inside,d,parsed,natural_names _ ?_ parsed step⟩
  intro z mem
  have here : z ∈ k.rewrites.flatMap support := List.mem_flatMap.mpr ⟨e,inside,mem⟩
  simp [swapName,show z ≠ a from fun h => fresh (h ▸ here),show z ≠ b from fun h => free (h ▸ here)]

theorem toRoot (A : Stage) (h : enabled A.definition x y) : A.root x y := by
  obtain ⟨r,mem,d,_,actual⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨w,_,step⟩ := replay_ok (next := A.provider)
    (last := ScopedContexts.policy A.provider A.definition A.reading)
    (k := A.definition) (j := i.val) d (List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩) actual
  exact ⟨w,step⟩

theorem moved {env : Engine.RelationEnv} {first : InternalBoundaryPolicy}
    (ok : reads f order l k) (p : StepWith first env l x y) :
    enabled k (term f x) (term f y) := by
  obtain ⟨d,p⟩ := p
  cases p with
  | rule decl captured guarded output
  | equationalRule decl captured guarded output
  | presentedRule decl captured guarded output =>
    obtain ⟨j,t,_,target,accepted⟩ := checked ok decl
    obtain ⟨⟨h,_⟩,⟨g,found⟩,all⟩ := passes_iff.mp accepted
    rw [h.premises] at guarded
    cases guarded
    exact ⟨t,List.mem_of_getElem? target,g,found,all _ _ ((run_iff h _ _).mpr ⟨_,captured,output⟩)⟩

#print axioms supported
#print axioms moved

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
