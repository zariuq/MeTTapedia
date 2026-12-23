module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaStationarySearch
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Interpretation

/-!
# Ordered Transform premises in PeTTa's search semantics

This is an interpretation of the higher-order body, independent of the
surface pattern matcher. Primitive computations use PeTTa's existing
world-passing search. If they preserve the world at every answer boundary,
fixed-world collection gives the same ordered transcripts as running the
ordinary body over the lists of primitive answers. If the primitive lists
present the relations, the outputs are precisely the conclusions of
derivations. The hypotheses do not license restarting a suspended body
after changing its environment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaBoundPremises

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Bindings
open RuleSyntax.Bindings.Interpretation
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open PeTTaStationarySearch (Stable Query effect observe)
open PeTTaTransformDemand (select)
open PeTTaWorldSemantics.Search (pure)
open Mettapedia.GSLT.Dynamics.AnswerEffects

variable {Op : Type → Type → Type 1} {Γ R S : Type}

/-- Ordinary world-passing search, without assuming any law about
what failure erases. -/
@[instance_reducible] def shared (S : Type) : Monad (Search S) where
  pure := pure
  bind := Search.bind

abbrev perform (H : Handler Op (Search S)) (p : Body Op Γ R) (g : Γ) :=
  run (shared S) H p g

variable (H : Handler Op (Query S)) (p : Body Op Γ R) (g : Γ)

def live : Handler Op (Search S) := fun op x => (H op x).val

def atEntry (w : S) : Handler Op List := fun op x => ((H op x).val w).drain.1

theorem forget :
    (run (sequencing (effect S)) H p g).val = perform (live H) p g :=
  transport (sequencing (effect S)) (shared S) H (live H)
    (fun x => x.val) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) p g

theorem stationary : Stable (perform (live H) p g) := by
  rw [← forget]
  exact (run (sequencing (effect S)) H p g).property

theorem drain (w : S) :
    (perform (live H) p g w).drain = (listed (atEntry H w) p g,w) := by
  refine Prod.ext ?_ (stationary H p g w).final
  rw [← forget]
  exact natural (observe w) H p g

/-- After an arbitrary finite quota the remaining search is still
needed. The latter equality reads it in the same world. -/
theorem pause (n : Nat) (w : S) :
    let step := select n (perform (live H) p g) w
    step.1 = (listed (atEntry H w) p g).take n ∧ step.2.1 = w ∧
      (step.2.2 w).drain = ((listed (atEntry H w) p g).drop n,w) := by
  have h := Mettapedia.Machines.ScopedCommit.selectFrom_stationary n
    (PeTTaTransformDemand.search (perform (live H) p g)) w (stationary H p g w)
  rw [PeTTaTransformDemand.selection_exact] at h
  simp only [PeTTaTransformDemand.encodedSelection,Mettapedia.Machines.ScopedCommit.resume,
    PeTTaTransformDemand.search,PeTTaTransformDemand.observe_encode,drain] at h
  exact ⟨h.2.1,h.1,h.2.2⟩

/-- Completeness of the primitive answer lists is needed for the
reverse implication. No selection policy for the whole body is assumed. -/
theorem yields (w : S) (I : Meaning Op)
    (primitive : ∀ {U V} (op : Op U V) (x : U) (v : V), v ∈ atEntry H w op x ↔ I op x v)
    (z : R) :
    z ∈ (perform (live H) p g w).drain.1.map (RuleSyntax.Bindings.Search.Last p) ↔
      Nonempty (Derivation I p g z) := by
  rw [drain]
  exact answers _ _ primitive p g z

section Publication

variable {Obj O Q A : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Ops : Obj → Type → Type → Type 1} [DecidableEq O]
  (X : Interface.Frames Tm Hom) (L : Language Ops Tm Hom O Q A)
  (s : Snapshot Tm O Q)
  (provider : Handler (Ops s.frame) (Query (Snapshot Tm O Q)))
  (primitive : ∀ {U V} (op : Ops s.frame U V) (x : U) (v : V),
    v ∈ atEntry provider s op x ↔ L.meaning s op x v)
include primitive

/-- Agreement at the actual publication interface. No claim is made
about the result of fetching or guiding a surface-language proposal. -/
theorem transitions (t : Snapshot Tm O Q) :
    (L.execution X).Moves s t ↔
      ∃ (i : L.Site s) (a : A),
        let r := L.lookup s i
        ∃ c ∈ (perform (live provider) r.code (r.capture,a) s).drain.1.map
          (RuleSyntax.Bindings.Search.Last r.code), c.Legal s ∧ publish X s c = t := by
  rw [moves]
  apply exists_congr
  intro i
  apply exists_congr
  intro a
  apply exists_congr
  intro c
  rw [yields _ _ _ _ _ primitive,derives_iff]

end Publication
end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaBoundPremises
