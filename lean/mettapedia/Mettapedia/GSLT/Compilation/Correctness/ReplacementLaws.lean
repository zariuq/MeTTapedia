module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSignatures

/-!
# Renaming an algebra and its unit

The unit of a collection is a declared nullary operation. A change to
that operation's name acts inside every declaration naming it. The
argument permutation also transports the homogeneous field, so the
same algebra laws apply at the corresponding carrier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open LanguageDef.ModuleSource LanguageDef.WellSorted LanguageDef.EquationSemantics
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open LanguageDef.StructuralMorphism (mapCollectionAlgebra)
open Control.OperatorTemplates (term args)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {l k : Syntax.LanguageDef.Source} (signature : Signature l k old new)

def SameAlgebra (old new : GrammarRule) :=
  ∀ c, collectionParameterKind old = some c → collectionParameterKind new = some c →
    (renameUnitReferences old.label new.label new).algebra? =
      (renameUnitReferences old.label new.label old).algebra?

theorem paramCount (named : namedArguments? old new) :
    new.params.length = old.params.length := by
  simpa only [List.length_map] using (namedArguments_parameter_occurrences named).length_eq

include r named in
theorem unary {x : String} {t : TypeExpr} (one : old.params = [.simple x t]) :
    ∃ y, new.params = [.simple y t] := by
  obtain ⟨q,hq,keep⟩ := parameter (.simple x t) (one ▸ List.mem_cons_self) r.typed named
  have oneNew : new.params.length = 1 := (paramCount named).trans (by rw [one];rfl)
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp oneNew
  rw [eq,List.mem_singleton] at hq
  subst a
  cases q with
  | simple y u =>
    obtain rfl : t = u := Option.some.inj (compatibleParameter_type keep)
    exact ⟨y,eq⟩
  | _ => contradiction

theorem label (old new g : GrammarRule) :
    (replaceHead old new g).label = renameName old.label new.label g.label := by
  unfold replaceHead renameName
  split <;> rfl

include named signature in
theorem nullary {g : GrammarRule} (present : g ∈ l.terms) (empty : g.params = []) :
    (replaceHead old new g).params = [] := by
  unfold replaceHead
  split
  · rename_i h
    obtain rfl := signature.unique g present h
    change new.params = []
    exact List.eq_nil_of_length_eq_zero (by rw [paramCount named,empty];rfl)
  · exact empty

include named r signature

theorem constant {g : GrammarRule} (present : g ∈ l.terms) (empty : g.params = []) :
    term r.action (.apply g.label []) = .apply (renameName old.label new.label g.label) [] := by
  rw [r.acts named]
  have target : destination old new g.label 0 = renameName old.label new.label g.label := by
    by_cases h : g.label = old.label
    · obtain rfl := signature.unique g present h
      simp [destination,renameName,empty]
    · simp [destination,renameName,h]
  rw [List.length_nil,target,List.map_nil]
  have perm := reorder.perm (xs := ([] : List Pattern)) (positions named g.label 0)
  rw [List.Perm.eq_nil perm]

variable (algebra : SameAlgebra old new)

include algebra

theorem algebraRule {g kind a} (law : AlgebraRule l g kind a) :
    AlgebraRule k (replaceHead old new g) kind
      (mapCollectionAlgebra (renameName old.label new.label) a) where
  authored := headIn signature law.authored
  declared := by
    have oldDecl : (renameUnitReferences old.label new.label g).algebra? =
        some (mapCollectionAlgebra (renameName old.label new.label) a) := by
      simp [renameUnitReferences, SignatureInterpretation.renameUnitInAlgebra, mapCollectionAlgebra, law.declared]
    unfold replaceHead
    split
    · rename_i h
      have eq := signature.unique g law.authored h
      subst g
      obtain ⟨x,one⟩ := law.selfSorted
      obtain ⟨y,next⟩ := r.unary named one
      exact (algebra kind (by simp [collectionParameterKind,one])
        (by simp [collectionParameterKind,next])).trans oldDecl
    · exact oldDecl
  selfSorted := by
    rw [r.resultSort signature law.authored]
    unfold replaceHead
    split
    · rename_i h
      obtain rfl := signature.unique g law.authored h
      obtain ⟨_,one⟩ := law.selfSorted
      exact r.unary named one
    · exact law.selfSorted
  unitAuthored c atUnit := by
    obtain ⟨u,seen,rfl⟩ := Option.map_eq_some_iff.mp atUnit
    obtain ⟨rule,present,eq,cat,empty⟩ := law.unitAuthored u seen
    refine ⟨_,headIn signature present,?_,?_,nullary named signature present empty⟩
    · rw [label,eq]
    · rw [r.resultSort signature present,r.resultSort signature law.authored,cat]

omit algebra in
theorem unit {g kind a name} (law : AlgebraRule l g kind a) (decl : a.unit = some name) :
    term r.action (.apply name []) = .apply (renameName old.label new.label name) [] := by
  obtain ⟨rule,present,rfl,_,empty⟩ := law.unitAuthored name decl
  exact r.constant named signature present empty

omit algebra in
theorem collection_value {g : GrammarRule} {kind a} (law : AlgebraRule l g kind a) (xs : List Pattern) :
    term r.action (collectionValue g kind xs) =
      collectionValue (replaceHead old new g) kind (xs.map (term r.action)) := by
  have rep : (replaceHead old new g).collectionRepresentation = g.collectionRepresentation := by
    unfold replaceHead
    split
    · rename_i h
      have eq := signature.unique g law.authored h
      subst g
      obtain ⟨x,one⟩ := law.selfSorted
      obtain ⟨y,next⟩ := r.unary named one
      have keep := LanguageDef.ModuleSource.ReplacementTransport.named_bare_iff r named
      change new.collectionRepresentation = old.collectionRepresentation
      cases a : old.collectionRepresentation <;> cases b : new.collectionRepresentation <;>
        simp [UsesBareCollection,GrammarRule.bareParams,a,b,next,one] at keep ⊢
    · rfl
  unfold collectionValue
  rw [rep]
  cases h : g.collectionRepresentation with
  | bare => simp [term,args]
  | wrapped =>
    simp only [r.acts named,label,List.map_cons,List.map_nil,List.length_cons,List.length_nil]
    have target : destination old new g.label 1 = renameName old.label new.label g.label := by
      by_cases eq : g.label = old.label
      · obtain rfl := signature.unique g law.authored eq
        obtain ⟨_,one⟩ := law.selfSorted
        simp [destination,renameName,one]
      · simp [destination,renameName,eq]
    rw [target,List.perm_singleton.mp (reorder.perm (xs := [_]) (positions named g.label 1))]
    simp only [term,args]

theorem structural {x y : Pattern} (actual : DerivedInstance l x y) :
    DerivedInstance k (term r.action x) (term r.action y) := by
  refine actual.map (term r.action) (by intros; simp only [term,args])
    (fun {_ _ _} p _ t => ⟨_,headIn signature p,r.carrier named signature p t⟩) ?_
  intro g k a law
  refine ⟨_,_,r.algebraRule named signature algebra law,id,?_,
    r.collection_value named signature law,fun _ t => ?_⟩
  · intro name decl
    exact ⟨_,congrArg (Option.map (renameName old.label new.label)) decl,
      r.unit named signature law decl⟩
  · rw [r.resultSort signature law.authored]
    exact r.sorted named signature t

#print axioms structural

#print axioms algebraRule

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image
