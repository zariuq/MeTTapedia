module

public import Mettapedia.GSLT.Core.SearchMultiplicity
public import Mettapedia.Languages.MeTTa.MeTTaAuthoredProgramExecution

/-!
# Unfinished search of an authored MeTTa query

For a fixed source environment, compare any multiplicity-clearing
controller with the ordinary search. Every finite family of distinct
source articles can be obtained together. In particular a single
three-declaration theory yields arbitrarily many proofs with the same
conclusion. This is neither a result about an arbitrary live edit nor
an instruction to count those proofs as independent observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.AuthoredSearchFairness

open Mettapedia.GSLT.Core
open InferenceControl SearchMultiplicity
open BranchingTemporal (Scheduler eventBag)
open MeTTaAuthoredProgramExecution.Search
open MeTTaRevisionedQueryBindEval.AuthoredActivation.AtomCommands.Conditional

variable {M : Type*} (e : Environment) (g : Goal) (c : Controller Task Observation M)

theorem fifo (n : ℕ) :
    issued (system e g) (Controller.fixed Scheduler.breadthFirst) [g.start] n =
      eventBag (run e g n (start g)).events := by
  unfold issued cut Snapshot.initial
  rw [Snapshot.fixed_run_search]
  rfl

theorem finite_tests (live : clears (system e g) c [g.start]) (p : Multiset Observation) :
    (∃ n, p ≤ issued (system e g) c [g.start] n) ↔
    ∃ n, p ≤ eventBag (run e g n (start g)).events := by
  change p ∈ observations (issued (system e g) c [g.start]) ↔ _
  rw [same_as_fifo _ _ _ live]
  exact exists_congr fun n => by rw [fifo]

/-- No termination or scheduler hypothesis is needed to check an article. -/
theorem faithful (n : ℕ) {v : Value}
    (mem : Observation.found v ∈ issued (system e g) c [g.start] n) : Meaning e g v := by
  have bounded : {Observation.found v} ∈ meaning (system e g) [g.start] :=
    output_sound _ c _ ⟨n,Multiset.singleton_le.mpr mem⟩
  rw [← output_exact _ _ _ (fifo_clears (system e g) [g.start])] at bounded
  obtain ⟨k,h⟩ := bounded
  rw [fifo,Multiset.singleton_le,eventBag,Multiset.mem_coe,List.mem_map] at h
  obtain ⟨event,member,found⟩ := h
  exact found_source e g k event v member found

theorem reached (live : clears (system e g) c [g.start]) (v : Value) :
    (∃ n, Observation.found v ∈ issued (system e g) c [g.start] n) ↔ Meaning e g v := by
  refine ⟨fun ⟨n,h⟩ => faithful e g c n h,?_⟩
  intro valid
  obtain ⟨k,appears⟩ := source_discovered e g v valid
  simp_rw [← Multiset.singleton_le]
  apply (finite_tests _ _ _ live _).mpr
  exact ⟨k,Multiset.singleton_le.mpr (List.mem_map.mpr ⟨_,appears,rfl⟩)⟩

theorem monotone : Monotone (issued (system e g) c [g.start]) := by
  intro m n le
  rw [(balance ..).2,(balance ..).2]
  exact bind_mono (served_mono _ _ _ le) _

/-- A common cut exists for any finite list of valid articles.
Repetition of the same article is not inferred from mere validity. -/
theorem together (live : clears (system e g) c [g.start]) (want : List Value)
    (distinct : want.Nodup) :
    (∃ n, (want.map Observation.found : Multiset Observation) ≤
      issued (system e g) c [g.start] n) ↔ ∀ v ∈ want, Meaning e g v := by
  constructor
  · rintro ⟨n,h⟩ v mem
    exact faithful e g c n (Multiset.subset_of_le h (List.mem_map.mpr ⟨v,mem,rfl⟩))
  intro all
  have one_cut : ∃ n, ∀ v ∈ want, Observation.found v ∈ issued (system e g) c [g.start] n := by
    clear distinct
    induction want with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨i,hx⟩ := (reached e g c live x).mpr (all x (by simp))
      obtain ⟨j,hxs⟩ := ih (fun v mem => all v (.tail _ mem))
      refine ⟨max i j,?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl|mem
      · exact Multiset.subset_of_le (monotone e g c (le_max_left ..)) hx
      · exact Multiset.subset_of_le (monotone e g c (le_max_right ..)) (hxs v mem)
  obtain ⟨n,done⟩ := one_cut
  have simple : (want.map Observation.found : Multiset Observation).Nodup :=
    distinct.map fun _ _ h => Observation.found.inj h
  refine ⟨n,(Multiset.le_iff_subset simple).mpr ?_⟩
  intro o member
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp member
  exact done v mem

namespace Recursion

open MeTTaFiniteRevisionedKernel.AuthoredActivation.AtomCommands.Conditional.ExpansionBoundary
open OSLFCore (Atom)

def result (n : ℕ) := Value.root (finalArticle n) a

theorem different_proofs : Function.Injective result := by
  intro n k eq
  have sizes := congrArg sizeOf (Value.root.inj eq).1
  rw [final_article_size,final_article_size] at sizes
  omega

theorem same_conclusion (n : ℕ) :
    Meaning environment (.root done) (result n) := final_source n

abbrev askDone := Goal.root done
abbrev machine := system environment askDone
abbrev requests := [askDone.start]

/-- Retain whether an answer is a root success with its resulting Atom,
but discard which proof produced it. -/
def target : Observation → Option Atom
  | .found (.root _ t) => some t
  | _ => none

theorem same_printed_answer (i j : ℕ) :
    target (.found (result i)) = target (.found (result j)) := rfl

theorem cannot_recover :
    ¬ ∃ decode : Option Atom → Value,
      ∀ v, Meaning environment askDone v → decode (target (.found v)) = v := by
  rintro ⟨decode,works⟩
  have wrong := (works (result 0) (same_conclusion 0)).symm.trans
    ((congrArg decode (same_printed_answer 0 1)).trans (works (result 1) (same_conclusion 1)))
  exact Nat.zero_ne_one (different_proofs wrong)

theorem any_number (live : clears machine c requests) (n : ℕ) :
    ∃ k, Multiset.replicate n (some a) ≤ (issued machine c requests k).map target := by
  have simple := (List.nodup_range (n := n)).map different_proofs
  obtain ⟨k,le⟩ := (together environment askDone c live _ simple).mpr (by
    intro v member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact same_conclusion i)
  refine ⟨k,?_⟩
  have pushed := Multiset.map_le_map (f := target) le
  have rewrite : (fun i => target (Observation.found (result i))) = fun _ => some a := rfl
  simp only [Multiset.map_coe,List.map_map,Function.comp_def,rewrite] at pushed
  simpa [Multiset.coe_replicate] using pushed

theorem never_finished (live : clears machine c requests) (n : ℕ) :
    (cut machine c requests n).search.frontier ≠ [] := by
  intro closed
  obtain ⟨k,le⟩ := any_number c live ((issued machine c requests n).card + 1)
  have impossible := Multiset.card_le_card le
  rw [Multiset.card_replicate,Multiset.card_map] at impossible
  rcases le_total k n with before|after
  · have bound := Multiset.card_le_card (monotone environment askDone c before)
    exact (Nat.not_succ_le_self _) (impossible.trans bound)
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le after
  have stable : cut machine c requests (n+extra) = cut machine c requests n := by
    rw [cut,Snapshot.run_add]
    exact Snapshot.completion_persists _ _ _ _ _ closed
  unfold issued at impossible
  rw [stable] at impossible
  exact Nat.not_succ_le_self _ impossible

theorem fifo_witness (n : ℕ) :
    ∃ k, Multiset.replicate n (some a) ≤
      (eventBag (run environment askDone k (start askDone)).events).map target := by
  obtain ⟨k,le⟩ := any_number _ (fifo_clears machine requests) n
  exact ⟨k,by rw [← fifo]; exact le⟩

end Recursion

end Mettapedia.Languages.MeTTa.AuthoredSearchFairness
