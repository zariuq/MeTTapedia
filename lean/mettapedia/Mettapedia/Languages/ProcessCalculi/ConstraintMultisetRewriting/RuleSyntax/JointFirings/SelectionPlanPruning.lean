module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SelectionPlans

/-! # Exact prefix probes for open conjunctions
A partial assignment can be thrown away if none of its extensions can
succeed. Solvability of the simultaneous pattern/row equations has this
property. No final substitution is supplied to the enumerator. This does
not license moving a positional absence, effect or committed choice. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SelectionPlans
open Mettapedia.Machines
open ConjunctionOrder
variable {I O : Type*} [DecidableEq I]

def Extends (s t : Slots I O) := ∀ i o, s i = some o → t i = some o

private theorem extended (s : Slots I O) (i : I) (o : O) (free : s i = none) :
    Extends s (Function.update s i (some o)) := by
  intro j p hp
  by_cases eq : j = i
  · subst j; simp [free] at hp
  · simpa [Function.update_of_ne eq] using hp

noncomputable def guardedLeg (rows : I → Finset O) (ok : Slots I O → Prop) [DecidablePred ok] (i : I) :
    Leg (Slots I O) O where
  rows := (rows i).toList
  extend x s := let t := Function.update s i (some x)
                if (s i).isNone ∧ ok t then some t else none

private theorem guarded_commute (rows : I → Finset O) (ok : Slots I O → Prop) [DecidablePred ok]
    (hered : ∀ {s t}, Extends s t → ok t → ok s) {i j : I} (ne : i ≠ j) :
    Commute (guardedLeg rows ok i) (guardedLeg rows ok j) := by
  intro x _ y _ s
  let a := Function.update s i (some x)
  let b := Function.update s j (some y)
  let both := Function.update a j (some y)
  have swap : both = Function.update b i (some x) := Function.update_comm ne ..
  have foldLeft : Function.update a j (some y) = both := rfl
  have ai : a j = s j := Function.update_of_ne ne.symm ..
  have bj : b i = s i := Function.update_of_ne ne ..
  have l : s j = none → ok both → ok a := fun hj => hered (extended _ _ _ (ai.trans hj))
  have r : s i = none → ok both → ok b := by
    intro hi good
    exact hered (extended _ _ _ (bj.trans hi)) (swap ▸ good)
  change (if (s i).isNone ∧ ok a then some a else none).bind _ =
    (if (s j).isNone ∧ ok b then some b else none).bind _
  cases hi : s i <;> cases hj : s j <;> by_cases final : ok both <;>
    by_cases oa : ok a <;> by_cases ob : ok b <;>
    simp_all [guardedLeg, ← swap]

theorem reference_extends (rows : I → Finset O) (ports : List I) (s : Slots I O) (t : Slots I O)
    (free : ∀ i ∈ ports, s i = none) (m : t ∈ reference rows ports s) : Extends s t := by
  intro j o hj
  apply Eq.trans _ hj
  exact unchanged rows ports s m (fun inside => by simp [free j inside] at hj)

private theorem static_guarded (rows : I → Finset O) (ports : List I) (s : Slots I O)
    (ok : Slots I O → Prop) [DecidablePred ok] (hered : ∀ {s t}, Extends s t → ok t → ok s)
    (nodup : ports.Nodup) (free : ∀ i ∈ ports, s i = none) (good : ok s) :
    conj (ports.map (guardedLeg rows ok)) s = ((reference rows ports s).filter ok : Multiset _) := by
  induction ports generalizing s with
  | nil => simp [conj,reference,good]
  | cons i is ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons,conj,Leg.run,guardedLeg,Multiset.bind_assoc,reference,List.filter_flatMap]
    rw [← Multiset.coe_bind]
    apply Multiset.bind_congr
    intro x _
    let t := Function.update s i (some x)
    have ft (j : I) (h : j ∈ is) : t j = none := by
      have ne : j ≠ i := fun eq => absent (eq ▸ h)
      simpa [t,Function.update_of_ne ne] using free j (List.mem_cons_of_mem _ h)
    by_cases allowed : ok t
    · simpa [free i List.mem_cons_self,allowed,optionMs, t] using ih t nd ft allowed
    · have none : (reference rows is t).filter ok = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simpa using fun h => allowed (hered (reference_extends rows is t z ft hz) h)
      simp [free i List.mem_cons_self, show ¬ ok (Function.update s i (some x)) from allowed,
        optionMs, none, t] at *

theorem prefix_plan_exact (rows : I → Finset O) (ports : List I) (s : Slots I O) (ok : Slots I O → Prop)
    [DecidablePred ok] (hered : ∀ {s t}, Extends s t → ok t → ok s)
    (nd : ports.Nodup) (free : ∀ i ∈ ports, s i = none) (good : ok s)
    (score : Slots I O → Leg (Slots I O) O → Nat) :
    dynamic (ConjunctionPlanning.estimateStrategy score) (ports.map (guardedLeg rows ok)) s =
      ((reference rows ports s).filter ok : Multiset _) := by
  rw [ConjunctionPlanning.estimate_eq_conj, static_guarded rows ports s ok hered nd free good]
  exact List.pairwise_map.mpr (nd.imp fun ne => guarded_commute rows ok hered ne)

open Interface (Frames)
variable {Obj : Type*} {Tm : Obj → Type*} {Hom : Obj → Obj → Type*} (X : Frames Tm Hom) {a : Obj}

/-- Existence of a common solution of the known facts and all currently
chosen pattern/row pairs; the model is a witness in the proof, not an input. -/
def Soluble (known : EquationStore (Tm a)) (pat : I → Tm a) (lab : O → Tm a) (s : Slots I O) : Prop :=
  ∃ (b : Obj) (σ : Hom a b), X.Models σ known ∧ ∀ i o, s i = some o → X.E (X.act σ (pat i)) (X.act σ (lab o))

omit [DecidableEq I] in
theorem soluble_hereditary (known : EquationStore (Tm a)) (pat : I → Tm a) (lab : O → Tm a)
    {s t : Slots I O} (h : Extends s t) : Soluble X known pat lab t → Soluble X known pat lab s := by
  rintro ⟨b,σ,model,pairs⟩
  exact ⟨b,σ,model,fun i o mem => pairs i o (h i o mem)⟩

#print axioms prefix_plan_exact

open scoped Classical in
/-- No oracle for future variable bindings: the score can depend on the
current partial assignment; the exact probe refuses only an unsolvable
extension. The declarative reference decides that once, on the full word. -/
theorem open_plan [DecidableEq O] (world : Finset O) (ports : List I) (nd : ports.Nodup)
    (known : EquationStore (Tm a)) (pat : I → Tm a) (lab : O → Tm a) (consistent : X.Solvable known)
    (score : Slots I O → Leg (Slots I O) O → Nat) :
    let ok := Soluble X known pat lab
    dynamic (ConjunctionPlanning.estimateStrategy score)
        (ports.map (guardedLeg (fun _ => world) ok)) (fun _ => none) =
      ((reference (fun _ => world) ports (fun _ => none)).filter ok : Multiset _) ∧
      ((reference (fun _ => world) ports (fun _ => none)).filter ok).Nodup := by
  classical
  dsimp only
  refine ⟨prefix_plan_exact _ _ _ _ (fun h => soluble_hereditary X known pat lab h) nd
    (fun _ _ => rfl) ?_ score, (nodup _ _ nd _).filter _⟩
  obtain ⟨b,σ,model⟩ := consistent
  exact ⟨b,σ,model,by simp⟩
#print axioms open_plan

open scoped Classical in
/-- The open solver plan starting from scratch retains the original
take/read word of every admitted firing. No externally supplied solution or
candidate ranking assumption is needed. The remaining admission checks
(e.g. distinct consumed identities) are not inferred from solvability. -/
theorem open_covers_firing {E : Extensions Hom} {P : Program Tm} [DecidableEq O]
    (world : State Tm O) (f : Firing O E P world.frame) (admitted : f.Admits X world) :
    let pairs := (f.opened X).take.zip f.selection.taken ++ (f.opened X).read.zip f.selection.read
    let base := X.applyStore (E.weaken f.ext) world.knowledge ++ (f.opened X).tell
    let ok := Soluble X base (fun i : Fin pairs.length => pairs[i].1) (f.row X world)
    ∀ score : Slots (Fin pairs.length) O → Leg (Slots (Fin pairs.length) O) O → Nat,
    (fun i : Fin pairs.length => some pairs[i].2) ∈ dynamic (ConjunctionPlanning.estimateStrategy score)
      ((List.finRange pairs.length).map (guardedLeg (fun _ => world.present) ok)) (fun _ => none) := by
  classical
  intro pairs base ok score
  obtain ⟨b,σ,model⟩ := admitted.2.2.1
  have root : X.Models σ base := by
    intro eq mem
    rcases List.mem_append.mp mem with old | tell
    · exact model _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ old)))
    · exact model _ (List.mem_append_right _ tell)
  have rows (i : Fin pairs.length) := probes_cover X world f admitted model pairs[i] (List.getElem_mem ..)
  obtain ⟨all,mt,whereAt⟩ := realizes (fun _ => world.present) (List.finRange pairs.length)
    (fun i => pairs[i].2) (fun i _ => (mem_matchesAt ..).mp (rows i) |>.1) (fun _ => none)
  have eq : all = fun i => some pairs[i].2 := funext fun i => whereAt i (List.mem_finRange i)
  have output : ok (fun i => some pairs[i].2) := by
    refine ⟨b,σ,root,?_⟩
    intro i o selected
    cases selected
    exact ((mem_matchesAt ..).mp (rows i)).2
  rw [(open_plan X _ _ (List.nodup_finRange _) base _ _ ⟨b,σ,root⟩ score).1]
  exact List.mem_filter.mpr ⟨eq ▸ mt,decide_eq_true output⟩

#print axioms open_covers_firing

open ConjunctionPlanning.FlatPattern in
/-- A guard that asks *now* is not a commuting positive leg. The same row
matches the unbound variable but not its later binding to 2. -/
theorem positional_absence_cannot_move :
    testView emptyEnvironment [.var 0] [1] = true ∧
      testView (Function.update emptyEnvironment 0 (some 2)) [.var 0] [1] = false := by decide

#print axioms positional_absence_cannot_move
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SelectionPlans
