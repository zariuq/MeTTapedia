module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoParticipantRounds

/-! # What every permutation of a selected compiled round leaves behind

The surviving inventory is calculated from the original occurrence IDs,
before any communication, and the reacta of the selected redexes. This
does not say that all maximal matchings select the same redexes. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def used : List Event → Finset ℕ
  | [] => ∅
  | e :: es => ports e ∪ used es

theorem mem_used {o : ℕ} (es : List Event) : o ∈ used es ↔ ∃ e ∈ es, o ∈ ports e := by
  induction es with
  | nil => simp [used]
  | cons e es ih => simp [used,ih]

variable {s t : State} {P Q : RhoProcess} {v w : ReadValue}

theorem source_split (es : List Event) (sep : es.Pairwise Apart) (readys : ∀ e ∈ es, Ready s v e) :
    inventoryOf s.present v = inventoryOf (s.present \ used es) v + taken es := by
  have within : used es ⊆ s.present := by
    intro o inside
    obtain ⟨e,mem,hit⟩ := (mem_used es).mp inside
    rcases (by simpa [ports] using hit : o = e.receiver ∨ o = e.sender) with rfl | rfl
    · exact (readys e mem).receiver_mem
    · exact (readys e mem).sender_mem
  have sum_ports : inventoryOf (used es) v = taken es := by
    clear within
    induction es with
    | nil => simp [used,taken,inventoryOf]
    | cons e es ih =>
      obtain ⟨sep_,rest⟩ := List.pairwise_cons.mp sep
      have disj : Disjoint (ports e) (used es) := by
        apply Finset.disjoint_left.mpr
        intro o hit inside
        obtain ⟨d,m,other⟩ := (mem_used es).mp inside
        exact Finset.disjoint_left.mp (sep_ d m) hit other
      have rd := readys e (.head _)
      have terms : inventoryOf (ports e) v = e.rule.redex.1 := by
        rw [inventoryOf, ports, Finset.sum_pair rd.distinct,
          primes_of_canonical_prime rd.receiver_read e.rule.inputPrime,
          primes_of_canonical_prime rd.sender_read e.rule.outputPrime]
        rfl
      calc inventoryOf (used (e::es)) v = inventoryOf (ports e) v + inventoryOf (used es) v :=
             Finset.sum_union disj
           _ = _ := by rw [terms,ih rest (fun d hd => readys d (.tail _ hd))]; rfl
  rw [← sum_ports]
  exact (Finset.sum_sdiff within).symm

def resultInventory (s : State) (v : ReadValue) (es : List Event) : Multiset Pattern :=
  inventoryOf (s.present \ used es) v + made es

theorem exact_result {es : List Event} (rep : RepresentsBy s P v) (sep : es.Pairwise Apart)
    (readys : ∀ e ∈ es, Ready s v e) (run : Round s es t) :
    ∃ Q, Represents t Q ∧ (fromProcess Q).1 = resultInventory s v es := by
  obtain ⟨R,done_,balance⟩ := round_account rep sep readys run
  have split_ := source_split es sep readys
  rw [← rep.inventory_eq,split_] at balance
  refine ⟨R,done_,add_right_cancel (b := taken es) ?_⟩
  rw [← balance]; unfold resultInventory; ac_rfl

theorem permuted_result {es ds : List Event} (perm : es.Perm ds) :
    resultInventory s v es = resultInventory s v ds := by
  have occ : used es = used ds := Finset.ext fun _ => by
    simp only [mem_used]; exact exists_congr fun _ => and_congr_left fun _ => perm.mem_iff
  unfold resultInventory made
  rw [occ,(perm.map _).sum_eq]

/-- Every interleaving exists with no administrative steps. Every actual
endpoint of *each* interleaving reads back to the same specified inventory. -/
theorem permutation_round (rep : RepresentsBy s P v) (es : List Event) (sep : es.Pairwise Apart)
    (readys : ∀ e ∈ es, Ready s v e) {ds : List Event} (perm : es.Perm ds) :
    (∃ t, Round s ds t) ∧ ∀ t, Round s ds t →
      ∃ Q, Represents t Q ∧ (fromProcess Q).1 = resultInventory s v es := by
  have apart := perm.pairwise sep (fun h => Disjoint.symm h)
  have rd : ∀ d ∈ ds, Ready s v d := fun d mem => readys d (perm.mem_iff.mpr mem)
  refine ⟨round_exists rep ds apart rd,fun t run => ?_⟩
  rw [permuted_result (s := s) (v := v) perm]
  exact exact_result rep apart rd run

/-- A nonparticipant survives at its *original identifier* even if fresh
names for the produced processes differ between schedules. -/
theorem survivor {es : List Event} (rep : RepresentsBy s P v) (sep : es.Pairwise Apart)
    (readys : ∀ e ∈ es, Ready s v e) (run : Round s es t) (after_ : RepresentsBy t Q w)
    {o : ℕ} (live : o ∈ s.present) (outside : o ∉ used es) :
    o ∈ t.present ∧ Similar (v o) (w o) := by
  induction run generalizing P v with
  | nil =>
    obtain ⟨g,ok⟩ := rep.solvable
    obtain ⟨u,first,hu⟩ := rep.determined _ ok o live
    obtain ⟨z,second,hz⟩ := after_.determined _ ok o live
    have eq_ := first.symm.trans second
    have close_ : ObsSimilar ⟨[], .pr, u⟩ ⟨[], .pr, z⟩ := eq_ ▸ obsSimilar_refl _
    exact ⟨live,similar_trans (similar_symm hu) (similar_trans (obsSimilar_closed.mp close_) hz)⟩
  | @cons s mid t e es fires _ ih =>
    obtain ⟨single,tail_⟩ := List.pairwise_cons.mp sep
    obtain ⟨S,u,nowRep,_⟩ := account rep (readys e (.head _)) fires
    have stay := kept fires rep nowRep live (fun h => outside (Finset.mem_union_left _ h))
    obtain ⟨end_,eq⟩ := ih nowRep tail_ (fun d mem =>
      ready_after rep nowRep fires (single d mem) (readys d (.tail _ mem))) after_ stay.1
      (fun h => outside (Finset.mem_union_right _ h))
    exact ⟨end_,similar_trans stay.2 eq⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
