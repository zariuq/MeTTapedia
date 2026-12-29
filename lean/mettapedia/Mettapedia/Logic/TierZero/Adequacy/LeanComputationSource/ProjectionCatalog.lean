module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionChecks
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeHistory

/-!
# Stability along an arbitrary declaration sequence

A declaration can settle its projection conditions once. If it
uses a constructor with independent fields, the declaration also
supplies that constructor. Subsequent extensions cannot replace
the record or its constructor. The order and the actual types of
the other declarations are immaterial.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event result)
open LeanDeclarations.Revised (Admits records)
open IndependentFamilies (Sequence)
open _root_.Lean (Name)

namespace ProjectionUniverses

def Published (t : Theory) (ctor : Name) :=
  ∃ U T tn i np nf risk,
    t.visible.lookup ctor = some (.ctorInfo ctor U T tn i np nf risk) ∧ Independent np nf T

def Catalog (t : Theory) :=
  ∀ ⦃tn iu ty np ni nn all ctor recFlag reflFlag risk⦄,
    t.visible.lookup tn = some (.inductInfo tn iu ty np ni nn all [ctor] recFlag reflFlag risk) →
    ∀ ⦃Δ l⦄, ty.ArityForm iu (np+ni) Δ l → Fixed l ∨ Published t ctor

def checked (t : Theory) (es : List Event) := es.all fun e => check (records t e)

variable {p : AxiomPolicy} {t u : Theory} {e : Event} {es : List Event} {ctor : Name}

theorem Published.grow (found : Published t ctor) (more : Grows t u) : Published u ctor := by
  obtain ⟨_,_,_,_,_,_,_,seen,fields⟩ := found
  exact ⟨_,_,_,_,_,_,_,more.visible.lookup seen,fields⟩

theorem Published.issue (valid : t.Valid) (step : Admits p t e)
    (test : (records t e).any (byFields ctor) = true) : Published (e.commit t) ctor := by
  obtain ⟨U,T,tn,i,np,nf,risk,mem,fields⟩ := (byFields_iff ..).mp test
  refine ⟨U,T,tn,i,np,nf,risk,?_,fields⟩
  rw [Theory.visible,(step.step.preserves valid).2.revision]
  exact Env.lookup_hideProofs (step.lookup_iff.mpr (.inl ⟨mem,rfl⟩))

theorem Catalog.initial : Catalog .empty := by
  intro _ _ _ _ _ _ _ _ _ _ _ impossible
  cases impossible

theorem Catalog.stable (ok : Catalog t) : Stable t := by
  intro _ _ _ _ _ _ _ _ _ _ _ hit _ _ _ _ _ constructor _ _ arity
  rcases ok hit arity with fixedSort | ⟨_,_,_,_,_,_,_,read,fields⟩
  · exact .inl fixedSort
  cases Option.some.inj (read.symm.trans constructor)
  exact .inr fields

theorem Catalog.extend (prior : Catalog t) (valid : t.Valid) (step : Admits p t e)
    (checkedStep : check (records t e) = true) : Catalog (e.commit t) := by
  intro tn iu ty np ni nn all ctor recFlag reflFlag risk hit Δ l arity
  rcases TypeFormation.origin valid step hit with old | ⟨c,mem,same⟩
  · exact (prior old arity).imp_right fun h => h.grow (step.step.preserves valid).1
  have item := List.all_eq_true.mp checkedStep c mem
  rw [← same,accepts] at item
  exact (Bool.or_eq_true_iff.mp item).imp (fun ok => bySort_sound ok arity)
    (Published.issue valid step)

theorem Catalog.sequence (prior : Catalog t) (valid : t.Valid) (run : Sequence p t es)
    (input : checked t es = true) : Catalog (result t es) := by
  induction run with
  | empty => exact prior
  | @next t e es here rest ih =>
    rw [result,List.foldl_cons,Event.next_eq]
    obtain ⟨more,next⟩ := here.step.preserves valid
    obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp input
    refine ih (prior.extend valid here one) next ?_
    have eq : records (e.commit t) = records t := funext (PublicationOrder.same_records more)
    rwa [checked,eq]

theorem stable_sequence (run : Sequence p .empty es) (input : checked .empty es = true) :
    Stable (result .empty es) :=
  (Catalog.initial.sequence Theory.init run input).stable

end ProjectionUniverses
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
