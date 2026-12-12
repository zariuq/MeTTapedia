module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoChannelCapacity

/-! # Realizing whole direct bag rounds after one common heating prefix

The source specifies ground communications and leaves a multiset of
unmatched primes. Occurrence identifiers are allocated from the heated
inventory, without assuming the existence of compiled selections. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def inputs (rs : List GroundComm) : Multiset Pattern := (rs.map fun r => r.redex.1).sum
def outputs (rs : List GroundComm) : Multiset Pattern := (rs.map fun r => r.reactum.1).sum

variable {s : State} {P : RhoProcess} {v : ReadValue}

private theorem assign (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (rs : List GroundComm) (rest : Multiset Pattern) (pool : Finset ℕ) (sub : pool ⊆ s.present)
    (inv : pool.val.map (fun o => canonicalize (read (v o))) = inputs rs + rest) :
    ∃ es : List Event, es.map Event.rule = rs ∧ es.Pairwise Apart ∧
      (∀ e ∈ es, Ready s v e) ∧ used es ⊆ pool := by
  induction rs generalizing pool with
  | nil => exact ⟨[],rfl,.nil,by simp,Finset.empty_subset _⟩
  | cons r rs ih =>
    let f := fun o => canonicalize (read (v o))
    have list_ : pool.val.map f = input r.inputChannel r.body ::ₘ
        output r.outputChannel r.payload ::ₘ (inputs rs + rest) := by
      rw [inv]; change (([_,_] : List Pattern) : Multiset Pattern) + inputs rs + rest = _
      simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, zero_add]
    obtain ⟨i,hi,readI,si⟩ := (Multiset.map_eq_cons ..).mpr list_
    obtain ⟨j,hj,readJ,sj⟩ := (Multiset.map_eq_cons ..).mpr si
    change j ∈ pool.erase i at hj
    have ne := (Finset.mem_erase.mp hj).1.symm
    let smaller := (pool.erase i).erase j
    have ss : smaller ⊆ pool := fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    obtain ⟨es,eq,apart,ready,held⟩ := ih smaller (ss.trans sub) sj
    let e : Event := ⟨i,j,r⟩
    have mi := sub hi
    have mj := sub (Finset.mem_of_mem_erase hj)
    have rd : Ready s v e := ⟨mi,mj,ne,hot _ mi,hot _ mj,readI,readJ⟩
    refine ⟨e::es,by simp [e,eq],List.pairwise_cons.mpr ⟨?_,apart⟩,?_,?_⟩
    · intro d hd
      apply Finset.disjoint_left.mpr
      intro o hit hit'
      have small := held ((mem_used es).mpr ⟨d,hd,hit'⟩)
      rcases (by simpa [e,ports] using hit : o = i ∨ o = j) with rfl | rfl
      · exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase small)
      · exact Finset.notMem_erase _ _ small
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hd
      · exact rd
      · exact ready d hd
    · intro o mem
      rcases Finset.mem_union.mp mem with taken_ | old
      · rcases (by simpa [e,ports] using taken_ : o = i ∨ o = j) with rfl | rfl
        · exact hi
        · exact Finset.mem_of_mem_erase hj
      · exact ss (held old)

theorem assignFromInventory (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (rs : List GroundComm) (rest : Multiset Pattern) (split_ : (fromProcess P).1 = inputs rs + rest) :
    ∃ es : List Event, es.map Event.rule = rs ∧ es.Pairwise Apart ∧
      (∀ e ∈ es, Ready s v e) ∧ used es ⊆ s.present :=
  assign hot rs rest s.present (fun _ x => x)
    ((inventory_heated rep.closed hot).symm.trans (rep.inventory_eq.trans split_))

/-- All permutations are physically realizable; every such realization
has precisely the unmatched source inventory and the semantic reacta. -/
theorem scheduled (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (rs : List GroundComm) (rest : Multiset Pattern) (split_ : (fromProcess P).1 = inputs rs + rest) :
    ∃ es : List Event, es.map Event.rule = rs ∧ es.Pairwise Apart ∧
      ∀ ds, es.Perm ds → (∃ t, Round s ds t) ∧
        ∀ t, Round s ds t → ∃ Q, Represents t Q ∧ (fromProcess Q).1 = outputs rs + rest := by
  obtain ⟨es,eq,apart,ready,_⟩ := assignFromInventory rep hot rs rest split_
  refine ⟨es,eq,apart,fun ds perm => ?_⟩
  obtain ⟨execute,sound⟩ := permutation_round rep es apart ready perm
  refine ⟨execute,fun t run => ?_⟩
  obtain ⟨Q,ends,calculated⟩ := sound t run
  have ki : taken es = inputs rs := by rw [← eq]; simp [taken,inputs,List.map_map,Function.comp_def]
  have ko : made es = outputs rs := by rw [← eq]; simp [made,outputs,List.map_map,Function.comp_def]
  have old := source_split es apart ready
  rw [rep.inventory_eq,split_,ki,add_comm (inputs rs)] at old
  have same := add_right_cancel old
  exact ⟨Q,ends,by rw [calculated,resultInventory,ko,←same,add_comm]⟩

/-- All direct rounds of a closed process share one administrative prefix.
The prefix is chosen before the source round or its ordering is known. -/
theorem shared_prefix (start : Represents s P) :
    ∃ mid v, Relation.ReflTransGen Administers s mid ∧ RepresentsBy mid P v ∧
      ∀ (rs : List GroundComm) (rest : Multiset Pattern), (fromProcess P).1 = inputs rs + rest →
        ∃ es : List Event, es.map Event.rule = rs ∧ es.Pairwise Apart ∧
          ∀ ds, es.Perm ds → (∃ t, Round mid ds t) ∧
            ∀ t, Round mid ds t → ∃ Q, Represents t Q ∧ (fromProcess Q).1 = outputs rs + rest := by
  obtain ⟨_,rep⟩ := start
  obtain ⟨mid,v,pre,observed,hot⟩ := heats_to_primes rep
  exact ⟨mid,v,pre,observed,scheduled observed hot⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
