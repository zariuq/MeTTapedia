module

public import Mettapedia.GSLT.Compilation.Correctness.MemberPresentations
public import Mettapedia.GSLT.Compilation.Correctness.CollectionSearch

/-!
# Finding the declarations that justify a member traversal

Every unordered collection at the selected occurrence has to be
accounted for, including collections inside members. A rest variable
denotes an uninstantiated pattern. A visit can be checked after the
rest has been supplied. The search uses the ordinary collection typing
procedure and reaches every finite typing witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open OpenTypingSearch OpenTypingSearch.Test

variable (l : LanguageDef.Source)

mutual
def sites : (p : Pattern) → Test (SourceCollections l p)
  | .bvar i => known (.bvar i)
  | .fvar x => known (.fvar x)
  | .lambda _ p => (sites p).via ⟨.lambda,fun h => by cases h; assumption⟩
  | .multiLambda _ _ p => (sites p).via ⟨.multiLambda,fun h => by cases h; assumption⟩
  | .apply _ args => (fields args).via ⟨.apply,fun h => by cases h; assumption⟩
  | .subst p q => ((sites p).both (sites q)).via
      ⟨fun h => .subst h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
  | .collection _ _ (some _) => impossible (fun h => by cases h)
  | .collection k xs none =>
    let declared : Test (CollectionLawSite l k xs) :=
      (exactTest (k = .vec)).either (CollectionSearch.declaredKind l k xs)
    (declared.both (fields xs)).via
      ⟨fun h => .collection h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
termination_by structural p => p

def fields : (xs : List Pattern) → Test (∀ x ∈ xs, SourceCollections l x)
  | [] => known (by simp)
  | p :: ps => ((sites p).both (fields ps)).via (by simp)
termination_by structural xs => xs
end

/-- Only the sorting and equality tests use the semantic comparison
of binder syntax. An interpreter receives the original terms. -/
def admitted (k : CollType) (xs ys : List Pattern) :
    Test (SourceCollections l (carrier k xs).eraseBinderMetadata ∧ View k xs ys) :=
  (sites l (carrier k xs).eraseBinderMetadata).both
    ((exactTest (check k xs ys = true)).via check_iff)

theorem eventual (k : CollType) (xs ys : List Pattern) :
    (∃ i, ∀ j ≥ i, (admitted l k xs ys).run j) ↔
      SourceCollections l (carrier k xs).eraseBinderMetadata ∧ View k xs ys :=
  ⟨fun ⟨i,h⟩ => (admitted l k xs ys).sound i (h i le_rfl),(admitted l k xs ys).complete⟩

theorem contextual {k : CollType} {xs ys : List Pattern} {n : Nat}
    (env : Engine.RelationEnv) (c : DerivedContexts.OneHoleContext)
    (ok : (admitted l k xs ys).run n) :
    Equivalent env l (c.fill (carrier k xs).eraseBinderMetadata) (c.fill (carrier k ys).eraseBinderMetadata) := by
  obtain ⟨registered,v⟩ := (admitted l k xs ys).sound n ok
  exact v.reference c registered

end Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.eventual
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.contextual
