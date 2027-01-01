module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Completeness
public import Mettapedia.GSLT.LanguageDef.TypedBoundSubstitution
public import Mettapedia.GSLT.LanguageDef.TypingInversion
public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

/-!
# Reading a typed assignment through local binders

A single ambient input can be admitted before substitution. Reading it
after lifting into a premise gives an equivalent typing condition.
The weakening and strengthening arguments apply to native terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef WellSorted
open RestrictionBlocks
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn)

variable {l : LanguageDef.Source} {F : FreeTypeContext} {Γ : List TypeExpr}
    {p : Pattern} {s t : TypeExpr}

theorem under_one :
    HasType l F (s :: Γ) (liftBVars 0 1 p) t ↔ HasType l F Γ p t := by
  constructor
  · intro typed
    rw [liftBVars_eq_rename] at typed
    have unused : ¬ FreeIn 0 (RestrictionBlocks.rename (shiftAbove 0 1) p) := by
      rw [freeIn_rename]
      rintro ⟨index,_,eq⟩
      simp [shiftAbove] at eq
    have dropped := drop_typed (inner := []) (outer := Γ) typed unused
    rw [rename_comp] at dropped
    have same : dropIndex 0 ∘ shiftAbove 0 1 = id := by
      funext i
      simp [dropIndex,shiftAbove]
    simpa [same,rename_id] using dropped
  · intro typed
    exact typed.liftBVars_insert (inner := []) (outer := Γ) (inserted := [s])

theorem singleton {σ : Nat → Pattern} :
    (∃ h : TypedBoundAssignment l F [s] Γ, h.assignment = σ) ↔ HasType l F Γ (σ 0) s := by
  constructor
  · rintro ⟨h,rfl⟩
    exact h.typed (index := 0) rfl
  · intro ok
    refine ⟨⟨σ,?_⟩,rfl⟩
    intro i t h
    cases i with
    | zero =>
      obtain rfl := Option.some.inj h
      exact ok
    | succ i => simp at h

theorem single_checker {σ : Nat → Pattern} :
    (∃ h : TypedBoundAssignment l F [s] Γ, h.assignment = σ) ↔
      ∃ n, (OpenTypingSearch.typed l F Γ (σ 0) s).run n := by
  rw [singleton]
  constructor
  · intro ok
    obtain ⟨n,h⟩ := (OpenTypingSearch.typed l F Γ (σ 0) s).complete ok
    exact ⟨n,h n le_rfl⟩
  · rintro ⟨n,h⟩
    exact (OpenTypingSearch.typed l F Γ (σ 0) s).sound n h

def imported (l : LanguageDef.Source) (label : String) : List (String × List TermParam) :=
  (l.terms.filter (fun r => r.label == label)).map (fun r => (r.category,r.params))

theorem constructor_iff {label cat : String} {ps : List TermParam} {xs : List Pattern}
    (exactRow : imported l label = [(cat,ps)])
    (ordinary : ∀ x k t, ps ≠ [.simple x (.collection k t)]) :
    HasType l F Γ (.apply label xs) (.base cat) ↔ ArgumentsHaveTypes l F Γ xs ps := by
  constructor
  · intro typed
    obtain ⟨r,mem,name,_,_,args⟩ := typed.apply_inv
    have hit : (r.category,r.params) ∈ imported l label :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr name⟩,rfl⟩
    rw [exactRow,List.mem_singleton] at hit
    exact (Prod.mk.inj hit).2 ▸ args
  · intro args
    have hit : (cat,ps) ∈ imported l label := exactRow.symm ▸ List.mem_cons_self
    obtain ⟨r,member,eq⟩ := List.mem_map.mp hit
    obtain ⟨mem,name⟩ := List.mem_filter.mp member
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain rfl := beq_iff_eq.mp name
    refine .constructor mem ?_ args
    rintro ⟨x,k,t,shape⟩
    cases mode : r.collectionRepresentation with
    | bare => exact ordinary x k t (by simpa [GrammarRule.bareParams,mode] using shape)
    | wrapped => simp [GrammarRule.bareParams,mode] at shape

end Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments
