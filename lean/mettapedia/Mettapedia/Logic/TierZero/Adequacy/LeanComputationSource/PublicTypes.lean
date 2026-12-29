module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicQuestions
public import Mettapedia.Languages.Lean.Spec.FamilyReconstruction

/-!
# Discharging local type-former variables in mixed signatures

A mutual group needs one inhabitant of its common sort in the
parameter context to remove earlier family variables from later
arity derivations. The parameter and index telescopes then stand in
the original library. Product formation in that library suffices,
including when record projections are available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ)
open ProductFormation (signature)
open FamilyDomains (staged Uniform InhabitedSort)
open PublicFormation (Stated publicTypes)
open FieldUniverses (Assignment group)
open Lean4Lean (VLevel)

namespace FamilyReading

variable {N : Type} {t : Theory} {d : InductDecl} {U : Nat}
    {v : VLevel} {ts : List InductiveType} {Γ : List Expr}
    {R : CoreReadback.Book N U} {mark : Nat → Option Bool} {a : Features}

theorem separate (valid : t.Valid) (products : RevisionProducts.Signature t .safe)
    (level : v.WF U) (same : Uniform U v ts)
    (seed : 1 < ts.length → InhabitedSort t .safe U Γ v)
    (typed : (familyJ t .safe).TelWF U Γ (staged 0 ts)) :
    ∀ ty ∈ ts, (familyJ t .safe).TelWF U Γ ty.indices := by
  induction ts with
  | nil => exact fun _ mem => nomatch mem
  | cons ty ts ih =>
    rw [staged,Expr.liftN_zero,Block.Judgment.TelWF] at typed
    have usual := same ty List.mem_cons_self
    have indices := (RevisionProducts.telescope valid.hidden products
      (ds := ty.indices) (B := .sort ty.level) typed.1.choose_spec).1
    refine List.forall_mem_cons.mpr ⟨indices,?_⟩
    by_cases empty : ts = []
    · subst ts; exact fun _ h => nomatch h
    have inhabited := seed (by simp [List.length_pos_iff,empty])
    have atHead := FamilyDomains.InhabitedSort.convert level usual.1
      (VLevel.equiv_def.mpr fun ρ => (VLevel.equiv_def.mp usual.2 ρ).symm) inhabited
    obtain ⟨_,chosen⟩ := atHead
    obtain ⟨f,filled⟩ := FamilyDomains.family valid.hidden chosen indices
    apply ih (fun _ m => same _ (.tail _ m)) (fun _ => inhabited)
    apply FamilyDomains.remove (base := Γ) (Γ := signature ty :: Γ) (A := signature ty) (i := 0)
      valid.hidden filled .zero
    rw [FamilyDomains.shift ts 0 0 (Nat.le_refl _)]
    exact typed.2

structure Heading (t : Theory) (d : InductDecl) : Prop where
  valid : t.Valid
  products : RevisionProducts.Signature t .safe
  positive : 0 < d.norig
  plain : d.norig = d.ntypes
  literal : Stated d
  parameters : (familyJ t .safe).TelWF d.uvars [] d.params
  levels : Uniform d.uvars d.resultLevel d.types
  indices : ∀ ty ∈ d.types, (familyJ t .safe).TelWF d.uvars d.params.reverse ty.indices
  fresh : ∀ ci ∈ Block.typeInfos d false, t.env.lookup ci.name = none
  distinct : ((Block.typeInfos d false).map ConstInfo.name).Nodup

theorem Questions.heading (q : Questions R d mark a)
    (safe : R.safety = .safe) (width : U = d.uvars) (valid : R.theory.Valid)
    (products : RevisionProducts.Signature R.theory .safe)
    (positive : 0 < d.norig) (plain : d.norig = d.ntypes) (stated : Stated d)
    (seed : 1 < d.norig → InhabitedSort R.theory .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Block.typeInfos d false, R.theory.env.lookup ci.name = none)
    (distinct : ((Block.typeInfos d false).map ConstInfo.name).Nodup) : Heading R.theory d := by
  subst U
  have common := q.levels
  have ordered := q.telescope
  rw [safe,binders,FamilyDomains.split,List.append_nil] at ordered
  have heads : publicTypes d = d.types := by rw [publicTypes,plain,InductDecl.ntypes,List.take_length]
  have level := (PublicFormation.same_level positive (v := d.resultLevel) (heads.symm ▸ common)).1
  exact ⟨valid,products,positive,plain,stated,ordered.1,common,
    separate valid products level common (fun h => seed (plain.symm ▸ h)) ordered.2,fresh,distinct⟩

namespace Heading

variable (s : Heading t d)
include s

theorem public_part : publicTypes d = d.types := by
  rw [publicTypes,s.plain,InductDecl.ntypes,List.take_length]

theorem member_type {ty : InductiveType} (present : ty ∈ d.types) :
    (familyJ t .safe).IsType d.uvars [] ty.type := by
  have step := s.levels ty present
  rw [s.literal ty (s.public_part.symm ▸ present),Expr.forallTel_append]
  apply FamilyDomains.close s.parameters
  rw [List.append_nil]
  apply FamilyDomains.close (s.indices ty present)
  exact ⟨_,.sortDF step.1 step.1 rfl⟩

theorem declared : PublicFormation.Formed t d := by
  refine ⟨s.parameters,?_⟩
  intro old ty mem
  have present := s.public_part ▸ mem
  have level := s.levels ty present
  refine ⟨level.1,level.2,s.indices ty present,?_⟩
  rw [d.container_of_take mem,← s.literal ty mem]
  exact s.member_type present

theorem annotate (pick : Assignment) : Heading t (group pick d) := by
  refine ⟨s.valid,s.products,by rw [FieldUniverses.originals]; exact s.positive,
    (FieldUniverses.originals pick d).trans (s.plain.trans (FieldUniverses.arity pick d).symm),
    ?_,s.parameters,?_,?_,?_,?_⟩
  · intro ty mem
    rw [FamilyReconstruction.publicTypes] at mem
    obtain ⟨old,prior,rfl⟩ := List.mem_map.mp mem
    exact s.literal old prior
  · intro ty mem
    obtain ⟨old,prior,rfl⟩ := List.mem_map.mp mem
    rw [FieldUniverses.level]
    exact s.levels old prior
  · intro ty mem
    obtain ⟨old,prior,rfl⟩ := List.mem_map.mp mem
    exact s.indices old prior
  · rw [FieldUniverses.headers]; exact s.fresh
  · rw [FieldUniverses.headers]; exact s.distinct

end Heading
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
