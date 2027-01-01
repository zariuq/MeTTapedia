module

public import Mettapedia.Machines.Places.SupportShape
public import Mettapedia.Machines.TelescopeDemand

/-!
# Opening a binding tree without shifting its arguments

An argument read at depth zero may be open. A value used under even one
binder must be closed for direct copying to agree with the general image.
Unused arguments have no restriction. The test only needs to consider the
indices that occur in the plan, including repetitions at different depths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms (freeAt supportedAt_iff)
open Mettapedia.Machines.ImageAgreement
open Mettapedia.Machines.Places

variable {H : Type}

/-- Identity of a shift is equivalent to the local support test,
with the zero shift admitted unconditionally. -/
theorem lift_fixed_iff (d k : Nat) (t : Term H) :
    Term.lift d k t = t ↔ k = 0 ∨ Term.supportedAt d t = true := by
  constructor
  · intro eq
    by_cases zero : k = 0
    · exact Or.inl zero
    right
    apply (supportedAt_iff d t).mpr
    intro i used
    have same : Images.read ⟨.lift k, d, t⟩ = Images.read ⟨.lift 0, d, t⟩ :=
      eq.trans (Images.lift_id d t).symm
    have equal := (SupportShape.reuse_iff ⟨.lift k, d, t⟩ ⟨.lift 0, d, t⟩ rfl).mp same
    rw [SupportShape.plan_free] at used
    have bound := List.map_inj_left.mp equal i ((SupportShape.mem_support t i).mpr used)
    by_contra outside
    simp [SupportShape.assignment, outside, zero] at bound
  · rintro (rfl | closed)
    · exact Images.lift_id _ _
    · exact Term.lift_of_supported _ _ _ closed

namespace Plans

mutual
  def direct (σ : Nat → Term H) : Plan H → Term H
    | .keep t => t
    | .argument i _ => σ i
    | .rebuild h ps => .node h (directFields σ ps)

  def directFields (σ : Nat → Term H) : Parts H → Fields H
    | .nil => .nil
    | .cons n p ps => .cons n (direct σ p) (directFields σ ps)
end

mutual
  def buried : Plan H → List Nat
    | .keep _ => []
    | .argument i d => if d = 0 then [] else [i]
    | .rebuild _ ps => buriedFields ps

  def buriedFields : Parts H → List Nat
    | .nil => []
    | .cons _ p ps => buried p ++ buriedFields ps
end

mutual
  theorem direct_iff (σ : Nat → Term H) : ∀ p : Plan H,
      direct σ p = run σ p ↔ ∀ i ∈ buried p, Term.supportedAt 0 (σ i) = true
    | .keep _ => by simp [direct, run, buried]
    | .argument i d => by
      by_cases zero : d = 0
      · simp [direct, run, buried, zero, Images.lift_id]
      · rw [direct, run, eq_comm, lift_fixed_iff]
        simp [buried, zero]
    | .rebuild h ps => by
      simp only [direct, run, Term.node.injEq, true_and, buried, directFields_iff σ ps]

  theorem directFields_iff (σ : Nat → Term H) : ∀ ps : Parts H,
      directFields σ ps = runFields σ ps ↔
        ∀ i ∈ buriedFields ps, Term.supportedAt 0 (σ i) = true
    | .nil => by simp [directFields, runFields, buriedFields]
    | .cons n p rest => by
      rw [directFields, runFields, Fields.cons.injEq, buriedFields, List.forall_mem_append,
        direct_iff σ p, directFields_iff σ rest]
      simp
end

mutual
  theorem buried_reads : ∀ p : Plan H, buried p ⊆ requests p
    | .keep _ => by simp [buried]
    | .argument i d => by by_cases h : d = 0 <;> simp [h, buried, requests]
    | .rebuild _ ps => buriedFields_reads ps
  theorem buriedFields_reads : ∀ ps : Parts H, buriedFields ps ⊆ fieldRequests ps
    | .nil => by simp [buriedFields]
    | .cons _ p ps => by
      intro i hit
      rcases List.mem_append.mp hit with used | used
      · exact List.mem_append_left _ (buried_reads p used)
      · exact List.mem_append_right _ (buriedFields_reads ps used)
end

theorem direct_fill_iff (args : List (Term H)) (d : Nat) (t : Term H) :
    direct (slots args) (prepare d t) = fill args d t ↔
      ∀ i ∈ buried (prepare d t), Term.supportedAt 0 (slots args i) = true := by
  rw [fill, ← correct, direct_iff]

/-- Every assignment listed from the outermost slot to the innermost
can be read in reverse. No argument count or depth threshold is required. -/
theorem direct_closed (args : Array (Term H)) (d : Nat) (t : Term H)
    (fits : Term.supportedAt (args.size + d) t = true)
    (closed : ∀ a ∈ args, Term.supportedAt 0 a = true) :
    direct (slots args.toList.reverse) (prepare d t) = fill args.toList.reverse d t := by
  apply (direct_fill_iff _ _ _).mpr
  intro i hit
  have free := (support d i t).mp (buried_reads _ hit)
  have size := (supportedAt_iff _ t).mp fits (i + d) free
  have inside : i < args.toList.reverse.length := by simpa using size
  rw [slots, List.getElem?_eq_getElem inside, Option.getD_some]
  apply closed
  simp

/-- Two closed rows may disagree at unused positions. The converse
shows why discarding even one actually read position loses exactness. -/
theorem direct_reuse_iff (σ τ : Nat → Term H) (p : Plan H)
    (first : ∀ i ∈ buried p, Term.supportedAt 0 (σ i) = true)
    (second : ∀ i ∈ buried p, Term.supportedAt 0 (τ i) = true) :
    direct σ p = direct τ p ↔ ∀ i ∈ requests p, σ i = τ i := by
  rw [(direct_iff σ p).mpr first, (direct_iff τ p).mpr second, equal]

/-- A row kept in a cache may be used at another depth if the
entire assignments coincide on corresponding free positions. -/
theorem depth_reuse_iff (ρ σ : List (Term H)) (a b : Nat) (t : Term H) :
    fill ρ a t = fill σ b t ↔
      ∀ i, freeAt t i = true →
        SupportShape.assignment ⟨.apply ρ, a, t⟩ i =
          SupportShape.assignment ⟨.apply σ, b, t⟩ i := by
  change Images.read ⟨.apply ρ, a, t⟩ = Images.read ⟨.apply σ, b, t⟩ ↔ _
  rw [SupportShape.reuse_iff ⟨.apply ρ, a, t⟩ ⟨.apply σ, b, t⟩ rfl,
    SupportShape.images, SupportShape.images,
    List.map_inj_left]
  simp only [SupportShape.mem_support, SupportShape.plan_free]

end Plans

end Mettapedia.Machines.Delayed.BindingTrees
