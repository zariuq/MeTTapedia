module

public import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.OriginView
public import Mettapedia.Data.List.CheckedUnionMap

/-!
# Instance-local names for a selected class of declarations

A theory parameter can be used twice. Two invocations having a law
called "Assoc" need not agree. But two routes back to one invocation
must agree on that law. Which names are local is a presentation choice,
independent of how the declarations are spelled or parsed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleAlgebra.OriginView

open Mettapedia.GSLT.LanguageDef.Extension

universe u v w i

variable {O : Type u} {L : Type v} {B : Type w} {I : Type i}

def qualify (scope : O → I) (localName : L → Bool) (x : Entry O L B) :
    Entry O (Option I × L) B :=
  ⟨x.origin, (if localName x.label then some (scope x.origin) else none, x.label), x.body⟩

theorem qualify_injective (scope : O → I) (localName : L → Bool) :
    Function.Injective (qualify (B := B) scope localName) := by
  intro x y h
  exact viewKey_injective (congrArg
    (fun z : Entry O (Option I × L) B => (z.origin,z.label.2,z.body)) h)

theorem same_key (scope : O → I) (localName : L → Bool) (x y : Entry O L B) :
    (qualify scope localName x).label = (qualify scope localName y).label ↔
      x.label = y.label ∧ (localName x.label = true → scope x.origin = scope y.origin) := by
  simp only [qualify, Prod.mk.injEq]
  by_cases h : x.label = y.label
  · rw [h]
    cases localName y.label <;> simp
  · simp [h]

variable [DecidableEq O] [DecidableEq L] [DecidableEq B] [DecidableEq I]

/-- Admission is exactly local agreement inside each fibre and global
agreement on every unscoped label. This applies to ordered joins with
duplicates, not only to already normalized input sets. -/
theorem qualified_join_iff (scope : O → I) (localName : L → Bool)
    (left right : List (Entry O L B)) :
    (orderedJoin? (left.map (qualify scope localName)) (right.map (qualify scope localName))).isSome = true ↔
    ∀ x ∈ left ++ right, ∀ y ∈ left ++ right, x.label = y.label →
      (localName x.label = true → scope x.origin = scope y.origin) → x = y := by
  rw [orderedJoin?, ← List.map_append, orderedCheck_isSome_iff]
  simp only [Valid, List.mem_toFinset, List.forall_mem_map, same_key,
    (qualify_injective scope localName).eq_iff, and_imp]

theorem qualify_join (scope : O → I) (localName : L → Bool)
    {left right result : List (Entry O L B)} (old : orderedJoin? left right = some result) :
    orderedJoin? (left.map (qualify scope localName)) (right.map (qualify scope localName)) =
      some (result.map (qualify scope localName)) := by
  have compatible : ∀ a b : Entry O L B, entryCompatible a b →
      entryCompatible (qualify scope localName a) (qualify scope localName b) := by
    intro a b
    simp only [entryCompatible,decide_eq_true_eq,same_key,
      (qualify_injective scope localName).eq_iff]
    exact fun h k => h k.1
  rw [orderedJoin?, ← List.map_append]
  exact List.unionCompatible?_map _ (qualify_injective scope localName) compatible
    (xs := []) (ys := left ++ right) old

namespace InstanceExample
def law (i : ℕ) (body : Bool) : Entry (ℕ × ℕ) String Bool :=
  ⟨(i,0),"Assoc",body⟩

def qualifyLaw := qualify (L := String) (B := Bool) (O := ℕ × ℕ)
  Prod.fst (fun name => name == "Assoc")

theorem two_operations :
    orderedJoin? [law 0 false] [law 1 true] = none ∧
    orderedJoin? [qualifyLaw (law 0 false)] [qualifyLaw (law 1 true)] =
      some [qualifyLaw (law 0 false),qualifyLaw (law 1 true)] ∧
    orderedJoin? [qualifyLaw (law 0 false)] [qualifyLaw (law 0 true)] = none ∧
    orderedJoin? [qualifyLaw (law 0 false)] [qualifyLaw (law 0 false)] =
      some [qualifyLaw (law 0 false)] := by
  decide

end InstanceExample
end Mettapedia.GSLT.LanguageDef.ModuleAlgebra.OriginView
