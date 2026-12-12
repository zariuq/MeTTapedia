module

public import Mettapedia.Machines.ConjunctionPlanning
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality

/-! # Join orders for occurrence selections

A port is an original pattern position, never a row label. Distinct ports
write distinct coordinates. At a fixed model, a port probes the occurrence
fibre of its opened pattern. We enumerate these candidates, not solver
models. Resource checks, guards and the exact firing test are not removed.
The observation is the complete bag, not a first witness or a budget prefix.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SelectionPlans
open Mettapedia.Machines
open ConjunctionOrder
variable {I O : Type*} [DecidableEq I]

abbrev Slots (I O : Type*) := I → Option O

noncomputable def leg (rows : I → Finset O) (i : I) : Leg (Slots I O) O where
  rows := (rows i).toList
  extend := fun o s => some (Function.update s i (some o))

theorem apart (rows : I → Finset O) {i j : I} (ne : i ≠ j) :
    Commute (leg rows i) (leg rows j) := by
  intro o _ p _ s
  apply congrArg some
  exact Function.update_comm ne ..

noncomputable def reference (rows : I → Finset O) : List I → Slots I O → List (Slots I O)
  | [], s => [s]
  | i :: is, s => (rows i).toList.flatMap fun o => reference rows is (Function.update s i (some o))

theorem conj_reference (rows : I → Finset O) (ports : List I) (s : Slots I O) :
    conj (ports.map (leg rows)) s = (reference rows ports s : Multiset _) := by
  induction ports generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp [conj, Leg.run, leg, optionMs, reference, ih, Multiset.bind_map]
    simpa only [Finset.coe_toList] using Multiset.coe_bind (rows i).toList
      (fun o => reference rows is (Function.update s i (some o)))

theorem unchanged (rows : I → Finset O) (ports : List I) (s : Slots I O)
    {t : Slots I O} (m : t ∈ reference rows ports s) {j : I} (absent : j ∉ ports) : t j = s j := by
  induction ports generalizing s with
  | nil => simpa [reference] using congrArg (· j) (List.mem_singleton.mp m)
  | cons i is ih =>
    obtain ⟨o,_,later⟩ := List.mem_flatMap.mp m
    exact (ih _ later (fun h => absent (List.mem_cons_of_mem _ h))).trans
      (Function.update_of_ne (fun eq : j = i => absent (List.mem_cons.mpr (.inl eq))) ..)

theorem nodup (rows : I → Finset O) (ports : List I) (unique : ports.Nodup) (s : Slots I O) :
    (reference rows ports s).Nodup := by
  induction ports generalizing s with
  | nil => simp [reference]
  | cons i is ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => ih tail _, (rows i).nodup_toList.imp ?_⟩
    intro x y ne t hx hy
    have left := unchanged _ _ _ hx absent
    have right := unchanged _ _ _ hy absent
    exact ne (by simpa using left.symm.trans right)

theorem estimated_exact (rows : I → Finset O) (ports : List I) (unique : ports.Nodup)
    (score : Slots I O → Leg (Slots I O) O → Nat) (s : Slots I O) :
    dynamic (ConjunctionPlanning.estimateStrategy score) (ports.map (leg rows)) s =
      (reference rows ports s : Multiset _) ∧ (reference rows ports s).Nodup := by
  refine ⟨?_, nodup rows ports unique s⟩
  rw [ConjunctionPlanning.estimate_eq_conj, conj_reference]
  exact List.pairwise_map.mpr (unique.imp fun ne => apart rows ne)

theorem realizes (rows : I → Finset O) (ports : List I) (chosen : I → O)
    (eligible : ∀ i ∈ ports, chosen i ∈ rows i) (s : Slots I O) :
    ∃ t ∈ reference rows ports s, ∀ i ∈ ports, t i = some (chosen i) := by
  induction ports generalizing s with
  | nil => exact ⟨s, by simp [reference], by simp⟩
  | cons i is ih =>
    obtain ⟨t,mt,ht⟩ := ih (fun j hj => eligible j (List.mem_cons_of_mem _ hj))
      (Function.update s i (some (chosen i)))
    refine ⟨t, List.mem_flatMap.mpr ⟨chosen i, Finset.mem_toList.mpr (eligible i List.mem_cons_self), mt⟩, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · by_cases inside : j ∈ is
      · exact ht j inside
      · simpa using unchanged _ _ _ mt inside
    · exact ht _ hj

open Interface (Frames)
variable {Obj : Type*} {Tm : Obj → Type*} {Hom : Obj → Obj → Type*}
  {E : Extensions Hom} {P : Program Tm} [DecidableEq O]

/-- Every taken and read occurrence of an admitted firing is in the
corresponding model-resolved probe. An estimate may order these probes but
cannot turn an empty estimate into an exclusion. -/
theorem probes_cover (X : Frames Tm Hom) (s : State Tm O) (f : Firing O E P s.frame)
    (h : f.Admits X s) {b : Obj} {σ : Hom (E.target f.ext) b} (sol : X.Models σ (f.information X s)) :
    ∀ pair ∈ ((f.opened X).take.zip f.selection.taken ++ (f.opened X).read.zip f.selection.read),
      pair.2 ∈ matchesAt X σ (f.row X s) s.present pair.1 := by
  intro pair mem
  apply (mem_matchesAt ..).mpr
  rcases List.mem_append.mp mem with take | read
  · exact ⟨h.2.1.taken_subset (List.mem_toFinset.mpr (List.of_mem_zip take).2), f.take_solved sol take⟩
  · exact ⟨h.2.1.kept_subset (List.mem_toFinset.mpr (List.of_mem_zip read).2), f.read_solved sol read⟩

#print axioms estimated_exact
/-- The planner can reconstruct every member's original take/read word at
every solution of that member, exactly once as a slot assignment. Post-tests
for fresh outputs, guards and conflict-free consumption are separate. -/
theorem planned_firing (X : Frames Tm Hom) (s : State Tm O) (f : Firing O E P s.frame)
    (h : f.Admits X s) {b : Obj} {σ : Hom (E.target f.ext) b} (sol : X.Models σ (f.information X s)) :
    let pairs := (f.opened X).take.zip f.selection.taken ++ (f.opened X).read.zip f.selection.read
    let ports := List.finRange pairs.length
    ∀ score : Slots (Fin pairs.length) O → Leg (Slots (Fin pairs.length) O) O → Nat,
    let rows := fun i : Fin pairs.length => matchesAt X σ (f.row X s) s.present pairs[i].1
    let outputs := dynamic (ConjunctionPlanning.estimateStrategy score) (ports.map (leg rows)) (fun _ => none)
    outputs.Nodup ∧ (fun i : Fin pairs.length => some pairs[i].2) ∈ outputs := by
  intro pairs ports score rows outputs
  obtain ⟨eq,nd⟩ := estimated_exact rows ports (List.nodup_finRange _) score (fun _ => none)
  change outputs = _ at eq
  rw [eq]
  obtain ⟨t,mt,ht⟩ := realizes rows ports (fun i => pairs[i].2)
    (fun i _ => probes_cover X s f h sol pairs[i] (List.getElem_mem ..)) (fun _ => none)
  have this : t = fun i => some pairs[i].2 := funext fun i => ht i (List.mem_finRange i)
  exact ⟨nd, this ▸ mt⟩

#print axioms planned_firing
#print axioms probes_cover
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SelectionPlans
