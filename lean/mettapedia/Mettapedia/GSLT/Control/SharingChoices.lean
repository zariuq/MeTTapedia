module

public import Mettapedia.GSLT.Dynamics.ProofRelevantNeedSharing
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# When committing once changes a result

Each key of a sharing scheme receives one possible reply. The observer
samples a family of demand sites, possibly with repetitions, and reads
each reply through the same function. We compare sets of observations.
The observer may ignore costs, publication order or proof identities.

Merging keys always saves or preserves the number of cells. It preserves
the set of visible answer vectors exactly when all replies look alike,
or the merge identifies no new pair of sampled sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.SharingChoices

open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.Dynamics.ProofRelevantNeed

universe u v w
variable {Site : Type u} {A B I : Type*}
variable (sites : I → Site) (read : A → B)

/-- A reply can carry its certificate of admissibility in its type.
Separate cells choose independently. -/
def observations (scheme : SharingScheme.{u,v} Site) : Set (I → B) :=
  Set.range fun choices : scheme.Key → A => fun i => read (choices (scheme.key (sites i)))

variable {fine : SharingScheme.{u,v} Site} {coarse : SharingScheme.{u,w} Site}

theorem included (merge : fine.Coarsening coarse) :
    observations sites read coarse ⊆ observations sites read fine := by
  rintro _ ⟨answers,rfl⟩
  exact ⟨answers ∘ merge.mapKey,funext fun i => by simp [merge.commutes]⟩

/-- Two distinct observations and a newly merged pair of sites give
an explicit vector that the shared evaluation loses. -/
theorem separates (x y : A) (diff : read x ≠ read y)
    (i j : I) (apart : ¬fine.Shares (sites i) (sites j))
    (joined : coarse.Shares (sites i) (sites j)) :
    ∃ out ∈ observations sites read fine, out i = read x ∧ out j = read y ∧
      out ∉ observations sites read coarse := by
  let := fine.decEq
  let answers := fun k : fine.Key => if k = fine.key (sites j) then y else x
  have split : fine.key (sites i) ≠ fine.key (sites j) := apart
  refine ⟨_,⟨answers,rfl⟩,?_,?_,?_⟩
  · simp [answers,split]
  · simp [answers]
  · rintro ⟨reply,h⟩
    have eq := (congrFun h i).symm.trans
      ((congrArg (fun k => read (reply k)) joined).trans (congrFun h j))
    exact diff (by simpa [answers,split] using eq)

theorem lossless_iff [Nonempty A] (merge : fine.Coarsening coarse) :
    observations sites read fine = observations sites read coarse ↔
      (∀ a b, read a = read b) ∨ ∀ i j, coarse.Shares (sites i) (sites j) →
        fine.Shares (sites i) (sites j) := by
  classical
  constructor
  · intro eq
    by_cases constant : ∀ a b, read a = read b
    · exact .inl constant
    push Not at constant
    obtain ⟨a,b,diff⟩ := constant
    refine .inr fun i j joined => ?_
    by_contra apart
    obtain ⟨out,hit,_,_,miss⟩ := separates sites read a b diff i j apart joined
    exact miss (eq ▸ hit)
  · intro h
    refine Set.Subset.antisymm ?_ (included sites read merge)
    rintro _ ⟨answers,rfl⟩
    rcases h with constant | reflect
    · obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨fun _ => a,funext fun _ => constant _ _⟩
    · have factors : ConstantOnFibers (coarse.key ∘ sites) (answers ∘ fine.key ∘ sites) :=
        fun i j eq => congrArg answers (reflect i j eq)
      obtain ⟨shared,ok⟩ := (factors_iff_constantOnFibers_of_nonempty _ _).mpr factors
      exact ⟨shared,funext fun i => congrArg read (ok i)⟩

namespace Example

/-- Two sites, each with a separate key, and the same two sites
sharing the one cell created by a single evaluation. -/
def separate : SharingScheme.{0,0} Bool :=
  ⟨Bool,inferInstance,id⟩

def shared : SharingScheme.{0,0} Bool :=
  ⟨Fin 1,inferInstance,fun _ => 0⟩

def commit : separate.Coarsening shared :=
  ⟨fun _ => (0 : Fin 1),fun _ => rfl⟩

theorem two_draws :
    observations id (@id Bool) separate ≠ observations id id shared := by
  intro eq
  obtain ⟨answer,yes,_,_,no⟩ := separates (fine := separate) (coarse := shared)
    id id false true (by decide) false true (by simp [separate,SharingScheme.Shares]) rfl
  exact no (eq ▸ yes)

theorem one_draw :
    observations (fun _ : Bool => true) (@id Bool) separate =
      observations (fun _ : Bool => true) id shared :=
  (lossless_iff _ _ commit).mpr (.inr fun _ _ _ => rfl)

theorem cost :
    (separate.allocatedKeys {false,true}).card = 2 ∧
    (shared.allocatedKeys {false,true}).card = 1 := by decide

end Example

end Mettapedia.GSLT.Control.SharingChoices
