module

public import Mettapedia.GSLT.Compilation.Correctness.FillerTransport
import Mettapedia.GSLT.Compilation.Correctness.ScopedInputs

/-!
# Changing the local context of a compiled rule

The final assignment determines whether the entire premise trace can be
used at another site with the same code and ordered demands. A child
may introduce a new binding, but cannot overwrite an existing one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedFirings

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence
open TypedOccurrences (Completion Residual Fillers)

variable {n : Nat} {P : Program n} {J : Typing} {Γ : List TypeExpr}
  {xs ys : TypedOccurrences.Context} {before after : Bindings}

/-- Only an ordinary step or relation can add to the incoming bindings. -/
theorem Performs.retains {Ω test d w visits}
    (used : Performs P J Γ Ω before test d w after visits)
    {x : String} {v : Pattern} (given : before.lookup x = some v) :
    after.lookup x = some v := by
  cases used with
  | fresh ok =>
    simp only [Inspection.results] at ok
    split at ok
    · split at ok
      · cases List.mem_singleton.mp ok
        exact given
      · contradiction
    · contradiction
  | relation ok _ =>
    obtain ⟨_,_,accepted⟩ := List.mem_flatMap.mp ok
    obtain ⟨_,_,merged⟩ := List.mem_filterMap.mp accepted
    exact ScopedInputs.keep merged given
  | call _ _ _ _ received =>
    obtain ⟨_,entered,combined⟩ := Option.bind_eq_some_iff.mp received
    obtain ⟨_,_,merged⟩ := Option.bind_eq_some_iff.mp entered
    rw [DeclaredInstantiation.lookup_of_mergeBindingsWith_eq_some combined,
      ScopedInputs.keep merged given]
    rfl
  | each => exact given

theorem Sequence.retains {ps ds ws ids}
    (run : Sequence P J Γ xs before ps ds ws after ids)
    {x : String} {v : Pattern} (given : before.lookup x = some v) :
    after.lookup x = some v := by
  induction ws generalizing before ps ds ids with
  | nil => cases run; exact given
  | cons _ _ ih =>
    cases run with
    | cons first _ rest => exact ih rest (first.retains given)

theorem Sequence.availableAtEntry {ps ds ws ids}
    (run : Sequence P J Γ xs before ps ds ws after ids)
    (last : available J Γ ys after) : available J Γ ys before :=
  fun x Δ a h t lookup => last x Δ a h t (run.retains lookup)

theorem Sequence.withLocals {ps ds ws ids}
    (run : Sequence P J Γ xs before ps ds ws after ids)
    (last : available J Γ ys after) (needs : Residual J Γ ys after) :
    Sequence P J Γ ys before ps ds ws after ids := by
  induction ws generalizing before ps ds ids with
  | nil => cases run; exact .nil needs
  | cons _ _ ih =>
    cases run with
    | cons first _ rest => exact .cons first (rest.availableAtEntry last) (ih rest)

/-- Only the root visit changes. All intermediate matches and returns,
including the separately chosen derivations for each member, survive. -/
theorem change_site_iff {a b s t i ws ids} {k l : P.Site}
    (used : Fires P J Γ a b s (.rule i before ws) t (k :: ids))
    (code : P.code l = P.code k)
    (input : (P.formation l).input = (P.formation k).input)
    (output : (P.formation l).output = (P.formation k).output)
    (calls : (P.formation l).premises = (P.formation k).premises)
    (unique : ((P.formation l).locals.map Prod.fst).Nodup) :
    Fires P J Γ a b s (.rule (P.index l).val before ws) t (l :: ids) ↔
      Completion J Γ (P.formation l).locals (ModuleReplay.finish before ws) := by
  refine ⟨fun h => TypedOccurrences.firing_completion h unique, fun h => ?_⟩
  obtain ⟨⟨_,ha,hb⟩,typed,matched,_,run,emitted,result⟩ := ModuleReplay.rule_iff.mp used
  rw [ModuleReplay.rule_iff,code,input,output,calls]
  exact ⟨⟨rfl,ha,hb⟩,typed,matched,run.availableAtEntry h.assigned,
    run.withLocals h.assigned h.residual,emitted,result⟩

/-- A structural check on local declarations and returned names alone.
The same receipt can use a differently numbered rule without running
the premises again. -/
theorem change_site {a b s t i ws ids} {k l : P.Site}
    (used : Fires P J Γ a b s (.rule i before ws) t (k :: ids))
    (code : P.code l = P.code k)
    (input : (P.formation l).input = (P.formation k).input)
    (output : (P.formation l).output = (P.formation k).output)
    (calls : (P.formation l).premises = (P.formation k).premises)
    (assigned : ∀ x Δ c, (x,Δ,c) ∈ (P.formation l).locals →
      (ModuleReplay.finish before ws).lookup x ≠ none → (x,Δ,c) ∈ (P.formation k).locals)
    (cover : Fillers.covers id (ModuleReplay.finish before ws) (P.formation k).locals
      (ModuleReplay.finish before ws) (P.formation l).locals = true) :
    Fires P J Γ a b s (.rule (P.index l).val before ws) t (l :: ids) := by
  obtain ⟨⟨_,ha,hb⟩,typed,matched,first,run,emitted,result⟩ := ModuleReplay.rule_iff.mp used
  have final := ModuleReplay.finalAvailable P first run
  have active : available J Γ (P.formation l).locals (ModuleReplay.finish before ws) := by
    intro x Δ c h p seen
    exact final x Δ c (assigned x Δ c h (by simp [seen])) p seen
  have needs := (Fillers.select cover).residual (List.map_id Γ)
    (K := J) (F := fun _ p => p) (fun _ _ _ h => by simpa using h)
    (TypedOccurrences.exit_domains run)
  rw [ModuleReplay.rule_iff,code,input,output,calls]
  exact ⟨⟨rfl,ha,hb⟩,typed,matched,run.availableAtEntry active,
    run.withLocals active needs,emitted,result⟩

#print axioms change_site
#print axioms change_site_iff

end Mettapedia.GSLT.Compilation.Correctness.TypedFirings
