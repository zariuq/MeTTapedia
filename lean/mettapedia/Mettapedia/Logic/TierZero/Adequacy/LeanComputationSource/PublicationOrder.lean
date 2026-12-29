module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.LibraryReplay
public import Mettapedia.Languages.Lean.Spec.DeclarationGrowth

/-!
# Exact conditions for reusing a checked declaration after library growth
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource


namespace PublicationOrder

open Mettapedia.Languages.Lean.Spec
open Revision
open Core (Event)
open LeanDeclarations.Revised
open _root_.Lean (Name)

variable {p : AxiomPolicy} {t u : Theory} {e : Event} {lib : Library} {c : ConstInfo}

/-- An incoming declaration observes absence of all the names it
publishes. The quotient primitive also observes a separate flag. -/
def Vacant (t : Theory) (e : Event) :=
  (∀ c ∈ records t e, t.env.lookup c.name = none) ∧ (e = .quotient → t.env.quotInit = false)

theorem vacant (yes : Admits p t e) : Vacant t e :=
  ⟨yes.names.1,fun eq => by subst e; exact (quotient_iff.mp yes).1.1⟩

/-- All four kinds of declaration are covered. Reserved names and the
policy were tested at the source. Positive records and permissions
persist by growth. The negative reads have to be made again. -/
theorem reuse (more : Grows t u) (ok : u.Valid) (yes : Admits p t e) :
    Admits p u e ↔ Vacant u e := by
  refine ⟨vacant,?_⟩
  intro free
  cases e with
  | constant ci =>
    have first := constant_iff.mp yes
    exact constant_iff.mpr ⟨free.1 ci List.mem_cons_self,first.2.1,
      DeclarationGrowth.single more first.2.1 first.2.2⟩
  | simultaneous U s ds =>
    exact simultaneous_iff.mpr
      (DeclarationGrowth.simultaneous more free.1 (simultaneous_iff.mp yes))
  | quotient =>
    obtain ⟨first,law⟩ := quotient_iff.mp yes
    exact quotient_iff.mpr ⟨DeclarationGrowth.ready more first (free.2 rfl) free.1,
      DeclarationGrowth.quotient more law⟩
  | family r =>
    have checked := DeclarationGrowth.family more ok free.1 (family_iff.mp yes).1
    exact family_iff.mpr ⟨checked,RecursorEquations.revised ok checked⟩

theorem same_records (more : Grows t u) (e : Event) : records u e = records t e := by
  cases e with
  | quotient => rw [records,records,more.revision]
  | _ => rfl

theorem same_equations (more : Grows t u) (yes : Admits p t e) : e.rules u = e.rules t := by
  cases e with
  | family r =>
    rw [Event.rules,Event.rules,Layout.Request.published,Layout.Request.published,
      DeclarationGrowth.unchanged more (family_iff.mp yes).1]
  | _ => rfl

theorem commit (more : Grows t u) (yes : Admits p t e) :
    Grows (e.commit t) (e.commit u) := by
  cases e with
  | constant | simultaneous => exact DeclarationGrowth.append more _
  | quotient => exact DeclarationGrowth.install more
  | family => exact DeclarationGrowth.add more (family_iff.mp yes).1

theorem stale (yes : Admits p t e) (entry : c ∈ records t e) :
    ¬ Admits p (e.commit t) e := by
  intro repeatCheck
  have found : (e.commit t).env.lookup c.name = some c :=
    yes.lookup_iff.mpr (.inl ⟨entry,rfl⟩)
  have old : records (e.commit t) e = records t e := by cases e <;> rfl
  rw [repeatCheck.names.1 c (old.symm ▸ entry)] at found
  cases found

/-- A proof obtained from a smaller checked library can be used at
a larger one exactly when its negative observations still hold. -/
theorem publish (more : Grows t u) (current : Builds p u lib) (yes : Admits p t e)
    (fresh : Vacant u e) :
    Builds p (e.commit u) ⟨records t e ++ lib.entries,e.rules t ++ lib.laws⟩ ∧
    Grows (e.commit t) (e.commit u) := by
  have built := current.add ((reuse more current.exact_library.1.valid yes).mpr fresh)
  rw [Library.publish,same_records more,same_equations more yes] at built
  exact ⟨built,commit more yes⟩

end PublicationOrder
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
