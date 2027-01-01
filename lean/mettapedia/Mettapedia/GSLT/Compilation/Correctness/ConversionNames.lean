module

public import Mettapedia.GSLT.Compilation.Correctness.AssignmentNames
public import Mettapedia.GSLT.LanguageDef.StructuralSelection

/-!
# Fresh openings modulo conditional equations

Each side of an equation has its own occurrence sites. A permutation
fixing the declaration acts on both orientations, including their
premises. Induction on the stages of the least congruence then supplies
an executable opening guide for every finite source presentation with
a supported relation provider.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars)
open LanguageDef (ReflectiveFVarRenaming ConstructorsWithin constructorListWithin_iff_forall)
open LanguageDef.WellSorted (HasType CollectionTypedAt FreeTypeContext)
open LanguageDef.EquationSemantics (DerivedInstance SortedAt)
open ScopedEquationExecution (Orientation orientedRule)
open Engine (RelationEnv)

variable (σ : Equiv.Perm String)

variable {l : LanguageDef.Source} {s t : Pattern}

theorem typed {free : FreeTypeContext} {Γ : List TypeExpr} {T : TypeExpr}
    (type : HasType l free Γ t T) : HasType l (free ∘ σ.symm) Γ (renameFVars σ t) T := by
  let map : ReflectiveFVarRenaming free (free ∘ σ.symm) (fun _ => []) (fun _ => []) :=
    ⟨σ,fun h => by simpa using h,fun _ => rfl⟩
  have within (p : Pattern) : ConstructorsWithin (fun x => x ∈ (Set.univ : Set String)) p := by
    induction p using Pattern.inductionOn with
    | hbvar | hfvar => simp
    | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih
    | hsubst _ _ h g => exact ⟨h,g⟩
    | happly _ xs ih => exact ⟨Set.mem_univ _,(constructorListWithin_iff_forall xs).mpr ih⟩
    | hcollection _ xs _ ih => exact (constructorListWithin_iff_forall xs).mpr ih
  exact ((type.withConstructors (within t) (fun _ _ _ => Set.mem_univ _)).renameFVars map).toHasType

theorem sorted {c : String} (ok : SortedAt l t c) : SortedAt l (renameFVars σ t) c := by
  obtain ⟨_,_,type⟩ := ok
  exact ⟨_,_,typed σ type⟩

theorem collection {r : GrammarRule} {k : CollType} {xs : List Pattern}
    (ok : CollectionTypedAt l r k xs) : CollectionTypedAt l r k (xs.map (renameFVars σ)) := by
  obtain ⟨p,mem,a,seen,free,Γ,type⟩ := ok
  have act := typed σ type
  rw [renameFVars] at act
  exact ⟨p,mem,a,seen,_,_,act⟩

theorem derived (ok : DerivedInstance l s t) :
    DerivedInstance l (renameFVars σ s) (renameFVars σ t) :=
  ok.map_terms (renameFVars σ) (by intros; rw [renameFVars])
    (by intros; rw [renameFVars]) (collection σ) (sorted σ)

open LanguageDef.StructuralPatternAction (map_fill freeVariableRenaming freeVariableRenaming_map
  freeVariableRenaming_mapContext renameFVarsContext)

theorem fill (c : DerivedContexts.OneHoleContext) (t : Pattern) :
    renameFVars σ (c.fill t) = (renameFVarsContext σ c).fill (renameFVars σ t) := by
  simpa only [freeVariableRenaming_mapContext,freeVariableRenaming_map] using
    map_fill (freeVariableRenaming σ) () c t

def bothSides (e : Equation) :=
  literals (orientedRule e .forward) ++ literals (orientedRule e .reverse)

def signature (l : LanguageDef.Source) := l.rewrites.flatMap literals ++ l.equations.flatMap bothSides

variable {σ} {E : Setoid Pattern} {env : RelationEnv}

theorem Fixes.side {e : Equation} (known : Fixes σ (bothSides e)) (dir : Orientation) :
    Fixes σ (literals (orientedRule e dir)) := by
  unfold bothSides at known
  cases dir
  · exact known.append.1
  · exact known.append.2

namespace Action

variable (h : Action σ env l E)

include h in
theorem instanceAt {e : Equation} {d : Orientation} {n : Nat}
    (fixed : Fixes σ (bothSides e)) (ok : EquationClosure.Instance .schematic env l E e d n s t) :
    EquationClosure.Instance .schematic env l E e d n (renameFVars σ s) (renameFVars σ t) := by
  have keeps := fixed.side d
  unfold literals at keeps
  obtain ⟨earlier,rhs⟩ := keeps.append
  obtain ⟨sites,conditions⟩ := earlier.append
  let r := orientedRule e d
  simp only [EquationClosure.Instance] at ok ⊢
  split at ok
  next ordinary =>
    rw [ite_eq_left ordinary]
    obtain ⟨yes,a,seen,ws,b,checked,out⟩ := ok
    refine ⟨yes,values σ a,?_,_,_,h.premises sites.start conditions ws checked,?_⟩
    · simp only [EquationClosure.ordinary,matching (agrees σ) (atSite σ _)]
      exact List.mem_map.mpr ⟨_,seen,rfl⟩
    · let source := Inputs.schematic.sitesOf r.left r.premises
      have move := (writesMoved σ source b).form [] 0 _ rhs
      rw [ScopedPatterns.build_moved,ScopedPatterns.build_moved] at move
      rw [EquationClosure.instantiate] at out ⊢
      rw [move,out,Option.map_some]
  next notOrdinary =>
    rw [ite_eq_right notOrdinary]
    split at ok
    next needed =>
      rw [ite_eq_left needed]
      obtain ⟨inScope,outScope,a,seen,ws,b,checked,out⟩ := ok
      refine ⟨by rw [scope]; exact inScope,by rw [scope]; exact outScope,
        values σ a,?_,_,_,h.premises sites.start conditions ws checked,?_⟩
      · rw [sites.initial]
        exact List.mem_map.mpr ⟨_,seen,rfl⟩
      · rw [reduct _ _ sites rhs,out,Option.map_some]
    next simple =>
      rw [ite_eq_right simple]
      obtain ⟨b,byDecl,well,inScope,outScope,stored,found,actual,bodies,wrote⟩ := ok
      have decl : Fixes σ (spelling b) := by simpa [specNames,byDecl] using sites
      refine ⟨b,byDecl,well,by rw [scope]; exact inScope,by rw [scope]; exact outScope,
        assignment σ stored,?_,assignment σ actual,?_,?_⟩
      · change assignment σ stored ∈ ContextualMatching.solutions compare r b n (renameFVars σ s)
        rw [decl.solutions]
        exact List.mem_map.mpr ⟨_,found,rfl⟩
      · split at bodies
        next empty => rw [ite_eq_left empty,bodies]
        next nonempty =>
          rw [ite_eq_right nonempty]
          obtain ⟨ws,final,checked,extended⟩ := bodies
          have frame : AtFrame σ (EquationClosure.guardFrame .schematic r b) := by
            intro a yes
            cases yes
            exact decl
          refine ⟨ws.map (proof σ),values σ final,?_,?_⟩
          · rw [EquationClosure.arguments,payload]
            exact h.premises frame conditions ws checked
          · rw [EquationClosure.reconcile] at extended ⊢
            rw [extend,extended,Option.map_some]
      · rw [decl.right r n _ rhs,wrote,Option.map_some]

end Action

open EquationClosure (Edge generate level)

theorem generation (service : Offers σ env) (fixed : Fixes σ (signature l))
    (previous : Carries σ E) : Carries σ (generate .schematic env l E) := by
  have act : Action σ env l E := ⟨service,fixed.append.1,previous⟩
  have next {u v} (h : Edge .schematic env l E u v) :
      Edge .schematic env l E (renameFVars σ u) (renameFVars σ v) := by
    cases h with
    | apply c arg =>
      rw [fill,fill]
      apply Edge.apply
      obtain seen | ⟨e,mem,d,n,hit⟩ := arg
      · exact .inl (derived σ seen)
      · exact .inr ⟨e,mem,d,n,act.instanceAt (fixed.append.2.part mem) hit⟩
  intro x y he
  change Relation.EqvGen _ x y at he
  induction he with
  | rel a b h => exact .rel _ _ (next h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem conversion (service : Offers σ env) (fixed : Fixes σ (signature l)) :
    Carries σ (equivalentSetoid env l) := by
  have all (n : Nat) : Carries σ (level .schematic env l n) := by
    induction n with
    | zero => exact base σ
    | succ n ih => exact generation service fixed ih
  rintro a b ⟨n,h⟩
  exact ⟨n,all n _ _ h⟩

theorem stable {xs : List String} (provider : ProviderSupport env xs) (l : LanguageDef.Source)
    (mode : ScopedContexts.Reading) :
    Control.SupportedBy (xs ++ signature l) (StepWith (ScopedContexts.policy env l mode) env l) := by
  rintro a b ha hb s t ⟨w,ok⟩
  rw [swapped,swapped]
  have fixed := (swap_avoids ha hb).append.2
  have service := provider a b (fun m => ha (List.mem_append_left _ m))
    (fun m => hb (List.mem_append_left _ m))
  cases mode with
  | presentation => exact ⟨_,step service fixed.append.1 ok⟩
  | equational =>
    have act := Action.mk service fixed.append.1 (conversion service fixed)
    exact ⟨_,act.fires _ ok⟩

/-- A finite guide for both readings. The positions and names used by
the external provider are the only parameters beyond the source. -/
def fromProvider (A : AuthoredStages.Stage) (places : A.places.Equivariant)
    (xs : List String) (provider : ProviderSupport A.provider xs) :
    AuthoredStages.Stage.Guide A where
  literals := xs ++ signature A.definition
  supported := .inr ⟨places,stable provider _ _⟩

def declared (A : AuthoredStages.Stage) (places : A.places = Control.FrameSet.declared A.definition)
    (env : A.provider = RelationEnv.empty) :
    AuthoredStages.Stage.Guide A :=
  fromProvider A (places ▸ Control.declared_equivariant _) [] (env ▸ provider_empty)

#print axioms conversion
#print axioms stable
#print axioms declared

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
