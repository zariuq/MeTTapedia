module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedExchange

/-!
# The source and reference signatures at each cut

The actual library may interleave ordinary lines with generated
entries. A permutation puts the generated entries first without
changing the available declarations. Reserved names have the
same reference bindings as in the scheduled projection.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {n : Name} {e : Entry}

structure State (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (all xs : List Command) (old : Library N) (t : Theory) : Prop where
  prepared : Prepared D f large all
  cut : List.IsPrefix xs all
  names : ∀ n ∈ vocabulary all, t.env.lookup n = (finalTheory large xs).env.lookup n
  sorted : ∃ stored, old.Perm stored ∧ Published M D f large xs stored t

theorem flag (run : Published M D f large xs old t) :
    t.env.quotInit = (finalTheory large xs).env.quotInit := by
  induction run with
  | start => rfl
  | add _ _ _ ih => exact ih

theorem recorded (valid : t.Valid) (seen : Active t n) : ∃ ci, t.env.lookup n = some ci := by
  obtain ⟨_,hit,_⟩ := seen
  rw [Theory.visible,valid.revision] at hit
  change (t.env.lookup _).map ConstInfo.hideProof = some _ at hit
  obtain ⟨_,used,_⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨_,used⟩

namespace State

theorem initial (M : Places N) (prepared : Prepared D f large all) :
    State M D f large all [] [] .empty := by
  have cut : List.IsPrefix [] all := ⟨all,rfl⟩
  exact ⟨prepared,cut,fun _ _ => rfl,[],.refl _,.start (prepared.prefix_labels cut) rfl⟩

variable (site : State M D f large all xs old t)
include site

theorem good : ordered [] xs = true := by
  obtain ⟨_,_,stored⟩ := site.sorted
  exact stored.state.order

theorem agrees {k : Key} (covered : k ∈ keys all) :
    (∃ ci, t.env.lookup (owner k) = some ci) ↔ k ∈ past xs := by
  rw [site.names _ (List.mem_append_right _ (List.mem_map_of_mem covered)),present]
  have clear := unused_name (n := owner k) large site.good
  constructor
  · rintro ⟨_,hit⟩
    by_contra missing
    rw [clear.mp missing] at hit
    cases hit
  · intro active
    cases hit : (finalTheory large xs).env.lookup (owner k) with
    | none => exact (clear.mpr hit active).elim
    | some => exact ⟨_,rfl⟩

theorem standard : CanonicalSchedule.Known t (standards (past xs)) :=
  fun i => (site.agrees (standard_key all i)).trans (BranchSchedule.present i _).symm

theorem source {k : Key} (covered : k ∈ keys all) :
    f k ∈ old.map Prod.fst ↔ k ∈ past xs := by
  obtain ⟨stored,swap,run⟩ := site.sorted
  rw [(swap.map Prod.fst).mem_iff]
  constructor
  · intro used
    have active := run.state.active used
    rw [site.prepared.fixed _ site.cut,site.prepared.assigned.1 k covered] at active
    exact (site.agrees covered).mp (recorded run.state.history.valid active)
  · intro hit
    obtain ⟨e,member,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
    exact List.mem_map_of_mem (run.state.retains (present_line [] f large member))

theorem retains : after [] (article f large xs) ⊆ old := by
  obtain ⟨_,swap,run⟩ := site.sorted
  exact fun _ h => swap.mem_iff.mpr (run.state.retains h)

theorem ordinary (free : ci.name ∉ vocabulary all) (binding : Binding M D (Active t) i S ci)
    (step : Admits .standard t (.constant ci)) :
    State M D f large all xs ((i,S)::old) (t.append [ci]) := by
  obtain ⟨stored,perm,run⟩ := site.sorted
  refine ⟨site.prepared,site.cut,?_,(i,S)::stored,.cons _ perm,.add run ?_ step⟩
  · intro n present
    have ne : n ≠ ci.name := by rintro rfl; exact free present
    exact (Env.lookup_extend_ne _ _ ne).trans (site.names n present)
  · rw [site.prepared.fixed _ site.cut]
    exact binding

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
