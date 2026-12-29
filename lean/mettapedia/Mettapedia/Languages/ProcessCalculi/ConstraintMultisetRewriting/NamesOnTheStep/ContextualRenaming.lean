module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ContextualAction

/-!
# Replay for contextual frame extensions

Unused slots have arbitrary labels in the underlying state. This relation
compares exactly the labels of present occurrences and the entire bag of
equations, retaining its multiplicities. Port declarations may also
require canonical openings. Renaming is proved for arbitrary admitted
openings of the underlying program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
set_option backward.isDefEq.respectTransparency false
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations canonicalOpening weakenNames)

namespace RigidNames

variable {S : Signature} {sort : S.Srt} {N : Type}

open RuleSyntax.Equivalence.LivePermutation (At)
open RuleSyntax.Equivalence.NameRenaming (renameStore)

variable {a b : Frame (withAtoms sort N)} {O : Type} {P : Program (Terms (withAtoms sort N))} {s : State (Terms (withAtoms sort N)) O}


/-- The compared states have the same declaration frame and present
occurrences. Knowledge can be reordered, with no equation discarded. -/
def Related (π : Equiv.Perm N) (s t : State (Terms (withAtoms sort N)) O) : Prop :=
  ∃ (K : EquationStore (Terms (withAtoms sort N) s.frame)) (l : O → Terms (withAtoms sort N) s.frame),
    At (onState π s) K l ∧ t = ⟨s.frame, K, s.present, l⟩

theorem related_refl (s : State (Terms (withAtoms sort N)) O) : Related (Equiv.refl N) s s := by
  refine ⟨s.knowledge, s.label, ⟨?_, ?_⟩, rfl⟩
  · have eq : renameStore (act (Equiv.refl N)) s.knowledge = s.knowledge := by
      unfold renameStore
      conv_rhs => rw [← List.map_id s.knowledge]
      apply List.map_congr_left
      intro e _
      exact Prod.ext (act_fixed _ _ fun _ _ => rfl) (act_fixed _ _ fun _ _ => rfl)
    exact List.Perm.of_eq eq
  · exact fun o _ => act_fixed _ _ fun _ _ => rfl

variable {π ρ : Equiv.Perm N} {t : State (Terms (withAtoms sort N)) O}

theorem Related.symm (h : Related π s t) : Related π.symm t s := by
  obtain ⟨K, l, ⟨eq, labels⟩, rfl⟩ := h
  refine ⟨s.knowledge, s.label, ⟨?_, ?_⟩, rfl⟩
  · have back := eq.symm.map (fun x => (act π.symm x.1, act π.symm x.2))
    simpa only [onState, renameStore, List.map_map, Function.comp_def, act_inverse,
      Prod.mk.eta, List.map_id'] using back
  · intro o present
    exact (congrArg (act (a := s.frame) π.symm) (labels o present).symm).trans
      (act_inverse π (s.label o))

theorem Related.names (h : Related π s t) : live t = π '' live s := by
  obtain ⟨K, l, compared, rfl⟩ := h
  rw [← live_onState]
  ext n
  exact exists_congr fun v => and_congr_left fun _ => (compared.mentions v).symm

theorem Related.agree (h : Related π s t) (same : ∀ n ∈ live s, ρ n = π n) :
    Related ρ s t := by
  obtain ⟨K, l, compared, rfl⟩ := h
  have act_eq (v : Terms (withAtoms sort N) s.frame) (appears : s.Mentions v) :
      act ρ v = act π v := act_agree _ _ v fun n hn => same n ⟨v, appears, hn⟩
  refine ⟨K, l, ⟨?_, ?_⟩, rfl⟩
  · have eq : renameStore (act ρ) s.knowledge = renameStore (act π) s.knowledge := by
      refine List.map_congr_left fun e he => Prod.ext ?_ ?_
      · exact act_eq e.1 (Or.inl (List.mem_map_of_mem he))
      · exact act_eq e.2 (Or.inr (Or.inl (List.mem_map_of_mem he)))
    exact (List.Perm.of_eq eq).trans compared.equations
  · intro o ho
    exact (act_eq _ (Or.inr (Or.inr ⟨o, ho, rfl⟩))).trans (compared.labels_eq o ho)

/-- A declaration tells which names instantiate the ordered ports of
each rule occurrence. The rule family and its port instances must be
closed under permutations together. -/
structure Declaration (P : Program (Terms (withAtoms sort N))) where
  ports : Rule (Terms (withAtoms sort N)) → List N → Prop
  transport : ∀ (π : Equiv.Perm N) (r : Rule (Terms (withAtoms sort N))), r ∈ P → ∀ xs, ports r xs →
    onRule π r ∈ P ∧ ports (onRule π r) (xs.map π)

variable (D : Declaration P)

def allOpenings (O : Type) (D : Declaration P) :
    Ports (fun s : State (Terms (withAtoms sort N)) O => Firing O (declarations (withAtoms sort N)) P s.frame) N :=
  fun f xs => D.ports f.rule xs

def canonicalPorts (O : Type) (D : Declaration P) :
    Ports (fun s : State (Terms (withAtoms sort N)) O => Firing O (declarations (withAtoms sort N)) P s.frame) N :=
  fun {s} f xs => D.ports f.rule xs ∧ ∃ (r : Rule (Terms (withAtoms sort N))) (occ : P.Occurrences r)
    (sel : Selection O) (seen : List (Finset O)),
    f = Contextual.canonical (F := s.frame) r occ sel seen

theorem canonicalPorts_transport {xs : List N} (f : Firing O (declarations (withAtoms sort N)) P s.frame)
    (h : canonicalPorts O D (s := s) f xs) (i : P.Occurrences (onRule π f.rule)) :
    canonicalPorts O D (s := s) (onFiring π f i) (xs.map π) := by
  obtain ⟨port, r, occ, sel, seen, rfl⟩ := h
  refine ⟨(D.transport π r ⟨occ.1, occ.2⟩ xs port).2, onRule π r, i, sel, seen, ?_⟩
  simp only [onFiring, Contextual.canonical, onRule, on_opening]

variable [DecidableEq O]

/-- Lift the action to live spaces and then through a firing. -/
theorem move_related (h : Related π s t)
    (f : Firing O (declarations (withAtoms sort N)) P s.frame) (ok : f.Admits (contextual (withAtoms sort N)) s)
    (i : P.Occurrences (onRule π f.rule)) :
    ∃ (g : Firing O (declarations (withAtoms sort N)) P t.frame), g.Admits (contextual (withAtoms sort N)) t ∧ g.rule = onRule π f.rule ∧
      g.selection = f.selection ∧ written g ⊆ π '' written f ∧
      Related π (f.result (contextual (withAtoms sort N)) s) (g.result (contextual (withAtoms sort N)) t) ∧
      ∀ xs, canonicalPorts O D (s := s) f xs → canonicalPorts O D (s := t) g (xs.map π) := by
  obtain ⟨K, l, atLive, rfl⟩ := h
  obtain ⟨ok', step⟩ := RuleSyntax.Equivalence.LivePermutation.step atLive (onFiring π f i)
    (admits_onFiring π f i ok)
  let same (x y : State (Terms (withAtoms sort N)) O) := ∃ K l, At x K l ∧ y = ⟨x.frame, K, x.present, l⟩
  have next : same ((onFiring π f i).result (contextual (withAtoms sort N)) (onState π s))
      ((onFiring π f i).result (contextual (withAtoms sort N)) ⟨s.frame, K, s.present, l⟩) := ⟨_, _, step, rfl⟩
  rw [result_onFiring π f i] at next
  exact ⟨onFiring π f i, ok', rfl, rfl, written_onFiring π f i, next,
    fun _ ports => canonicalPorts_transport D f ports i⟩

/-- All fresh openings can be transported. The use check can still
reject a noncanonical opening that adds a hidden name. -/
def renames (O : Type) [DecidableEq O] (D : Declaration P) :
    Renames (naming O P) (allOpenings O D) where
  rel := Related
  refl := related_refl
  symm h := h.symm
  names h := h.names
  agree h := h.agree
  move := by
    intro π s t h f ok xs port
    obtain ⟨⟨j, hj⟩, mapped⟩ := D.transport π f.rule f.member xs port
    obtain ⟨g, admitted, rule, selection, writes, results, _⟩ :=
      move_related D h f ok ⟨j, hj⟩
    exact ⟨g, admitted, (congrArg (fun r => D.ports r (xs.map π)) rule).mpr mapped, selection, writes, results⟩

def canonicalRenames (O : Type) [DecidableEq O] (D : Declaration P) :
    Renames (naming O P) (canonicalPorts O D) where
  rel := Related
  refl := related_refl
  symm h := h.symm
  names h := h.names
  agree h := h.agree
  move := by
    intro π s t h f ok xs port
    obtain ⟨⟨j, hj⟩, _⟩ := D.transport π f.rule f.member xs port.1
    obtain ⟨g, admitted, _, selection, writes, results, canonical⟩ :=
      move_related D h f ok ⟨j, hj⟩
    exact ⟨g, admitted, canonical xs port, selection, writes, results⟩

#print axioms Related.agree
#print axioms move_related
#print axioms renames
#print axioms canonicalRenames

end RigidNames

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
