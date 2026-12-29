module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSeed

/-!
# Local type witnesses for mutual families

A previously checked family can be interpreted by a function
abstracted over its own index telescope. An index which is itself a type
can provide the witness even when no parameter supplies it. No
such construction is needed for remaining families with empty
indices or the same indices as the current family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ)
open ProductFormation (signature)
open FamilyDomains (staged Uniform InhabitedSort)
open Lean4Lean (VLevel)

namespace FamilyReading

inductive LocalSeeds (U : Nat) (Γ : List Expr) : List InductiveType → Prop where
  | empty : LocalSeeds U Γ []
  | shared {ty ts} : (∀ x ∈ ts, x.indices = [] ∨ x.indices = ty.indices) →
      LocalSeeds U Γ (ty :: ts)
  | indexed {ty ts} : Seed U (ty.indices.reverse ++ Γ) ty.level →
      LocalSeeds U Γ ts → LocalSeeds U Γ (ty :: ts)

variable {U : Nat} {t : Theory} {Γ xs : List Expr} {v : VLevel} {ts : List InductiveType}
    {ty row : InductiveType}

theorem Seed.prepend (seed : Seed U Γ v) (extra : List Expr) : Seed U (extra ++ Γ) v := by
  induction seed with
  | prop => exact .prop
  | successor wf => exact .successor wf
  | @parameter i v found =>
    refine .parameter (i := extra.length + i) ?_
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact found
  | product _ _ left right => exact .product left right
  | convert source target eq _ ih => exact .convert source target eq ih

theorem LocalSeeds.unindexed (empty : ∀ ty ∈ ts, ty.indices = []) : LocalSeeds U Γ ts := by
  cases ts with
  | nil => exact .empty
  | cons => exact .shared fun x h => .inl (empty x (.tail _ h))

theorem LocalSeeds.common (level : v.WF U) (same : Uniform U v ts)
    (seed : 1 < ts.length → Seed U Γ v) : LocalSeeds U Γ ts := by
  induction ts with
  | nil => exact .empty
  | cons ty ts ih =>
    by_cases empty : ts = []
    · subst ts; exact .shared (by nofun)
    have current := seed (by simp [List.length_pos_iff,empty])
    have usual := same ty List.mem_cons_self
    have eq := VLevel.equiv_def.mpr fun ρ => (VLevel.equiv_def.mp usual.2 ρ).symm
    exact .indexed (.convert level usual.1 eq (current.prepend _))
      (ih (fun _ m => same _ (.tail _ m)) (fun _ => current))

theorem LocalSeeds.pair (argument : Expr.sort ty.level ∈ ty.indices) :
    LocalSeeds U Γ [ty,row] := by
  have reached : Expr.sort ty.level ∈ ty.indices.reverse ++ Γ :=
    List.mem_append_left _ (List.mem_reverse.mpr argument)
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp reached
  exact .indexed (.parameter atIndex) (.shared (by nofun))

theorem indexed_family (domains : (familyJ t .safe).TelWF U Γ xs)
    (value : InhabitedSort t .safe U (xs.reverse ++ Γ) v) :
    ∃ f, (familyJ t .safe).HasType U Γ f (Expr.forallTel xs (.sort v)) := by
  induction xs generalizing Γ with
  | nil => exact value
  | cons x xs ih =>
    obtain ⟨⟨_,dom⟩,rest⟩ := domains
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at value
    obtain ⟨f,body⟩ := ih rest value
    exact ⟨.lam x f,Revision.Derives.lamDF dom body⟩

theorem LocalSeeds.separate (guide : LocalSeeds U Γ ts) (valid : t.Valid)
    (products : RevisionProducts.Signature t .safe)
    (typed : (familyJ t .safe).TelWF U Γ (staged 0 ts)) :
    ∀ ty ∈ ts, (familyJ t .safe).TelWF U Γ ty.indices := by
  have first {ty ts} (given : (familyJ t .safe).TelWF U Γ (staged 0 (ty::ts))) :
      (familyJ t .safe).TelWF U Γ ty.indices ∧
      (familyJ t .safe).TelWF U (signature ty :: Γ) (staged 1 ts) := by
    rw [staged,Expr.liftN_zero,Block.Judgment.TelWF] at given
    exact ⟨(RevisionProducts.telescope valid.hidden products
      (ds := ty.indices) (B := .sort ty.level) given.1.choose_spec).1,given.2⟩
  induction guide with
  | empty => exact fun _ h => nomatch h
  | shared same =>
    have head := (first typed).1
    refine List.forall_mem_cons.mpr ⟨head,?_⟩
    intro x hit
    rcases same x hit with empty | eq
    · rw [empty]; exact trivial
    rwa [eq]
  | @indexed ty ts seed _ ih =>
    obtain ⟨head,rest⟩ := first typed
    obtain ⟨_,filled⟩ := indexed_family head (seed.supplies valid)
    refine List.forall_mem_cons.mpr ⟨head,ih ?_⟩
    apply FamilyDomains.remove (base := Γ) (Γ := signature ty :: Γ) (A := signature ty) (i := 0)
      valid.hidden filled .zero
    rw [FamilyDomains.shift ts 0 0 (Nat.le_refl _)]
    exact rest

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
