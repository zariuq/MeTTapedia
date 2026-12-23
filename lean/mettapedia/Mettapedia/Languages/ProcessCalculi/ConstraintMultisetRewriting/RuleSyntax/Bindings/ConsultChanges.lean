module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Competition
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultDecisions

/-!
# An update test derived from the two expert menus

An incumbent consulted the first desk. Replace the second menu by
retaining any subcollection and inserting a batch. Permutations and
duplicates are allowed. The old proof of maximality discharges all
surviving priorities. Only the added eligible answers need comparing.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets

open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (execute consistent evaluate Event best)
open Decisions
open Preparation (validates reuse)
open Preparation.Competition (field)

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type} (X : Frames Tm Hom)
  (a : Obj) (xs ys : List Offer)

def contest (s : World Tm) (f g : Event (D X) s) :=
  f.input.1 = g.input.1 ∧ ∃ i, g.input = input i

def key : Preparation.Competition.Key (D X) (pricing X 1) (Args × ℕ) where
  identify s e := (e.input, evaluate (D X) s (pricing X 1) e)
  value := Prod.snd
  factors _ _ := rfl

variable (o : Offer) (m : o ∈ xs) (ok : o.eligible = true)

def incumbent : Locality.Choice (extend X Row) (consistent (extend X Row))
    (D X) (WorldAt a xs ys) :=
  ⟨offer X a xs ys o m ok,admissible X a xs ys o m ok⟩

abbrev competitors :=
  field (extend X Row) (consistent (extend X Row)) (D X) (pricing X 1) (contest X)
    (key X) _ (incumbent X a xs ys o m ok)

def atDesk (i : Side) (p : Offer) := (input i,p.priority)

theorem competitors_iff (k : Args × ℕ) :
    competitors X a xs ys o m ok k ↔
      ∃ i, ∃ p ∈ menuAt xs ys i, p.eligible = true ∧ atDesk i p = k := by
  constructor
  · rintro ⟨e,⟨_,i,h⟩,rfl⟩
    obtain ⟨p,hp,eligible,eq⟩ := exact_replies X a xs ys i e.val h
    refine ⟨i,p,hp,eligible,?_⟩
    rw [eq]
    exact Prod.ext rfl (priority X a xs ys i p hp eligible).symm
  · rintro ⟨i,p,hp,eligible,rfl⟩
    refine ⟨⟨_,allowed X a xs ys i p hp eligible⟩,⟨?_,i,rfl⟩,?_⟩
    · cases i <;> rfl
    exact Prod.ext rfl (priority X a xs ys i p hp eligible)

variable (zs : List Offer)

theorem valid :
    validates (extend X Row) (consistent (extend X Row)) (D X) _
      (incumbent X a xs ys o m ok) []
      (WorldAt (Tm := Tm) a xs zs).present (WorldAt a xs zs).label :=
  (Preparation.publishable ..).mp ⟨incumbent X a xs zs o m ok,rfl,rfl,rfl,rfl⟩

def updates (batch : List Offer) :=
  (batch.filter Offer.eligible).map (atDesk .second)

def elected := best (extend X Row) (consistent (extend X Row)) (D X) (pricing X 1) (contest X)

theorem added (batch : List Offer)
    (previous : (elected X).allows (offer X a xs ys o m ok))
    (real : batch ⊆ zs) (covered : zs ⊆ ys ++ batch) :
    (updates batch).all (fun k => decide (k.2 ≤ o.priority)) = true ↔
      (elected X).allows (offer X a xs zs o m ok) := by
  have current : ∀ k ∈ updates batch, competitors X a xs zs o m ok k := by
    intro k hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    obtain ⟨mem,h⟩ := List.mem_filter.mp hp
    exact (competitors_iff ..).mpr ⟨.second,p,real mem,h,rfl⟩
  have covers : ∀ k, competitors X a xs zs o m ok k →
      competitors X a xs ys o m ok k ∨ k ∈ updates batch := by
    intro k now
    obtain ⟨i,p,hp,eligible,rfl⟩ := (competitors_iff ..).mp now
    cases i with
    | first => exact Or.inl ((competitors_iff ..).mpr ⟨.first,p,hp,eligible,rfl⟩)
    | second =>
      rcases List.mem_append.mp (covered hp) with old | more
      · exact Or.inl ((competitors_iff ..).mpr ⟨.second,p,old,eligible,rfl⟩)
      exact Or.inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨more,eligible⟩,rfl⟩)
  have checked := Preparation.Competition.check_changes
    (extend X Row) (consistent (extend X Row)) (D X) (pricing X 1) (contest X)
    (key X) _ (incumbent X a xs ys o m ok) _ _ _ (valid X a xs ys o m ok zs)
    previous (updates batch) current covers
  change (updates batch).all (fun k => decide
    (¬ evaluate (D X) (WorldAt a xs ys) (pricing X 1) (offer X a xs ys o m ok) < k.2)) = true ↔
      (elected X).allows (offer X a xs zs o m ok) at checked
  simpa only [strength,not_lt] using checked

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets
