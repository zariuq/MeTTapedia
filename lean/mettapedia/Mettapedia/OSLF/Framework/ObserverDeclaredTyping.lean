module

public import Mettapedia.OSLF.Framework.ObserverDeclaredEquations

/-!
# Typed reassembly from the declared collection laws

A flat residual is not generally a subterm. Here it can be reattached by
a nested pair because the *source* presentation declares flattening on
the actual sorted carrier. The permutation and flattening steps below
carry complete typing derivations. No equation on an ill-sorted bag is
assumed or added.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Declared

open DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule SortedAt)

variable {source : LanguageDef.Source} {env : RelationEnv}

/-- A result is an object sort, or a binding telescope ending in one.
A bare collection constructor also produces an object sort. -/
def objectSort : TypeExpr → Bool
  | .base _ => true
  | .arrow _ cod => objectSort cod
  | _ => false

def objectFields (r : GrammarRule) : Bool :=
  r.params.all fun d => ((parameterType? d).map objectSort).getD false

structure Signature (source : LanguageDef.Source) : Prop where
  fields : ∀ r ∈ source.terms, ¬ UsesBareCollection r → objectFields r = true
  carriers : ∀ r ∈ source.terms, ∀ n e,
    r.bareParams = [.simple n (.collection .hashBag e)] →
      e = .base r.category ∧ r.collectionRepresentation = .bare ∧
        ∃ algebra, AlgebraRule source r .hashBag algebra ∧ algebra.flatten = true

variable {free : FreeTypeContext} {Γ : List TypeExpr} {ty : TypeExpr}

def At (source : LanguageDef.Source) (free : FreeTypeContext) (i : Sorted.Context) (p : Pattern) :=
  Sorted.At source free i p ∧ objectSort i.2 = true

theorem Signature.ports (signature : Signature source)
    {i : Sorted.Context} {q : Question Sorted.Context} (decl : Sorted.Ports source i q)
    (ok : objectSort i.2 = true) (j : Fin q.arity) : objectSort (q.port j).2 = true := by
  cases decl with
  | constructor member ordinary arity decl =>
    obtain ⟨d,h,e⟩ := decl j
    have inside := List.mem_of_getElem? h
    have good := List.all_eq_true.mp (signature.fields _ member ordinary) d inside
    simpa only [e,Option.map_some,Option.getD_some] using good
  | abstraction => exact ok
  | multiple => exact ok
  | peel member =>
    cases member with
    | collection => cases ok
    | bare present args =>
      obtain ⟨rfl,_⟩ := signature.carriers _ present _ _ args
      match j with
      | ⟨0,_⟩ => rfl
      | ⟨1,_⟩ => rfl

theorem Signature.charts (signature : Signature source) (free : FreeTypeContext) :
    Charts (At source free) (Sorted.access source free) where
  atoms h a := (Sorted.charts source free).atoms h.1 a
  ports h shape := by
    obtain ⟨port,decl,typed⟩ := (Sorted.charts source free).ports h.1 shape
    exact ⟨port,decl,fun j => ⟨typed j,signature.ports decl h.2 j⟩⟩

theorem permute {category : String}
    (typed : HasType source free Γ (bag xs) (.base category)) (perm : xs.Perm ys) :
    ReferenceStep.Equivalent env source (bag xs) (bag ys) := by
  obtain ⟨i,r,atIndex,_,decl⟩ := typed.collection_type_origin
  exact derived (.bagPerm (List.mem_of_getElem? atIndex) decl perm)

theorem reassemble (signature : Signature source) (typed : HasType source free Γ (bag xs) ty)
    (ok : objectSort ty = true) (perm : (p :: ys).Perm xs) :
    ReferenceStep.Equivalent env source (bag xs) (bag [p,bag ys]) := by
  obtain ⟨e,decl,members⟩ := Sorted.bag_typed_iff.mp typed
  cases decl with
  | collection => cases ok
  | @bare r n e member args =>
    obtain ⟨rfl,bare,alg,algebra,enabled⟩ := signature.carriers r member n e args
    have reordered : ElementsHaveType source free Γ (p :: ys) (.base r.category) :=
      Sorted.elements_iff.mpr fun x h =>
        Sorted.elements_iff.mp members _ (perm.mem_iff.mp h)
    cases reordered with
    | cons hd tl =>
      have two : SortedAt source (bag [p,bag ys]) r.category :=
        ⟨free,Γ,.collectionConstructor member args
          (.cons hd (.cons (.collectionConstructor member args tl) (.nil _ _)))⟩
      have flat := DerivedInstance.flatten_bare (pre := [p]) (inner := ys) (post := [])
        algebra bare enabled two
      rw [List.append_nil] at flat
      exact (ReferenceStep.equivalentSetoid env source).trans (permute typed perm.symm)
        ((ReferenceStep.equivalentSetoid env source).symm (derived flat))

theorem join (signature : Signature source) {i : Sorted.Context}
    (typed : At source free i (bag xs)) (perm : (p :: ys).Perm xs) :
    (theory env source).r (bag xs) (bag [p,bag ys]) := by
  have erased := HasType.eraseBinderMetadata typed.1
  change ReferenceStep.Equivalent _ _ (Pattern.eraseBinderMetadata _)
    (Pattern.eraseBinderMetadata _)
  simp only [bag,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
    List.map_cons,List.map_nil] at erased ⊢
  exact reassemble signature erased typed.2 (p := p.eraseBinderMetadata)
    (ys := ys.map Pattern.eraseBinderMetadata) (perm.map Pattern.eraseBinderMetadata)

theorem Signature.inverts (signature : Signature source) :
    InvertsAt (theory env source) (At source free) := by
  constructor
  intro i p q k xs ys first second a b rel
  cases a with
  | constructor =>
    cases b
    exact app_congr _ rel
  | abstraction =>
    cases b
    cases rel with
    | cons h => exact lambda_congr _ _ h
  | multiple =>
    cases b
    cases rel with
    | cons h => exact multi_congr _ _ _ h
  | peel _ perm =>
    cases b with
    | peel _ perm' =>
      cases rel with
      | cons h t =>
        cases t with
        | cons g =>
          exact (theory env source).trans (join signature first perm)
            ((theory env source).trans (pair_congr h g)
              ((theory env source).symm (join signature second perm')))

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

