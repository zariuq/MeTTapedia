module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoSourceRounds
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence

/-! # Snapshot rounds of the direct and compiled closed ρ calculi

The two-sided statement concerns the specified source redexes and target
inventory, not equality of fresh allocations, trace cost, or arbitrary
sequential runs that communicate with newly produced agents. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-- All the recorded communications are transitions of the compiled program;
the proof of their participant identities is not inferred from reachability. -/
theorem compiled_steps {s t : State} {es : List Event} (run : Round s es t) :
    Relation.ReflTransGen rhoTarget.Step s t := by
  induction run with
  | nil => exact .refl
  | cons sel _ ih =>
    obtain ⟨f,code,ok,_,rfl⟩ := sel
    exact ih.head (rhoTarget_step.mpr (.inl ⟨f,code,ok,rfl⟩))

theorem snapshot_iff {s : State} {P : RhoProcess} {v : ReadValue} (rep : RepresentsBy s P v)
    (hot : ∀ o ∈ s.present, spine (v o) = 0) (rs : List GroundComm) (out : Multiset Pattern) :
    (∃ rest, (fromProcess P).1 = inputs rs + rest ∧ out = outputs rs + rest) ↔
      ∃ (es : List Event) (t : State) (Q : RhoProcess), es.map Event.rule = rs ∧ es.Pairwise Apart ∧
        (∀ e ∈ es, Ready s v e) ∧ Round s es t ∧ Represents t Q ∧ (fromProcess Q).1 = out := by
  constructor
  · rintro ⟨rest,split_,rfl⟩
    obtain ⟨es,eq,apart,ready,_⟩ := assignFromInventory rep hot rs rest split_
    obtain ⟨t,run⟩ := round_exists rep es apart ready
    obtain ⟨Q,ends,balance⟩ := round_account rep apart ready run
    have ki : taken es = inputs rs := by rw [← eq]; simp [taken,inputs,List.map_map,Function.comp_def]
    have ko : made es = outputs rs := by rw [← eq]; simp [made,outputs,List.map_map,Function.comp_def]
    rw [ki,ko,split_] at balance
    refine ⟨es,t,Q,eq,apart,ready,run,ends,add_right_cancel (b := inputs rs) ?_⟩
    rw [←balance]; ac_rfl
  · rintro ⟨es,t,Q,rfl,apart,rd,run,at_,rfl⟩
    obtain ⟨R,ends,eq⟩ := exact_result rep apart rd run
    have same := (fromProcess_eq_iff Q R).mpr (represents_functional at_ ends)
    have split_ := source_split es apart rd
    refine ⟨inventoryOf (s.present \ used es) v,?_,?_⟩
    · rw [←rep.inventory_eq,split_,add_comm]; simp [taken,inputs,List.map_map,Function.comp_def]
    · rw [same,eq,resultInventory,add_comm]; simp [made,outputs,List.map_map,Function.comp_def]

/-- A common reachable state gives all these equivalences, not one
hand-picked heated representation per query. -/
theorem compiled_snapshot_iff {s : State} {P : RhoProcess} (start : Represents s P) :
    ∃ mid v, Relation.ReflTransGen Administers s mid ∧ RepresentsBy mid P v ∧
      ∀ rs out, (∃ rest, (fromProcess P).1 = inputs rs + rest ∧ out = outputs rs + rest) ↔
        ∃ (es : List Event) (t : State) (Q : RhoProcess), es.map Event.rule = rs ∧ es.Pairwise Apart ∧
          (∀ e ∈ es, Ready mid v e) ∧ Round mid es t ∧ Represents t Q ∧ (fromProcess Q).1 = out := by
  obtain ⟨_,rep⟩ := start
  obtain ⟨mid,v,pre,observed,hot⟩ := heats_to_primes rep
  exact ⟨mid,v,pre,observed,snapshot_iff observed hot⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
