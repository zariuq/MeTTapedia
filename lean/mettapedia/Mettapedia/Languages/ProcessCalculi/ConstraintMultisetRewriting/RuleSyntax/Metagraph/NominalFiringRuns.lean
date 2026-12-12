module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiniteOpeningObservation

/-! # Replay arbitrary finite continuations under one ambient renaming
Occurrence IDs, selection order and every claimed collection stay fixed.
Knowledge may be permuted but cannot lose duplicate equations. Actions
are actual firings, not just unlabelled successor existence. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalFiringRuns
open OneFrame (Terms frames ext)
open MeTTaCalculus.OccurrenceCommits (Enabled)
variable {T S O : Type} {A : SubstitutionAction T S} {P : Program (Terms T)}
abbrev World (T O : Type) := State (Terms T) O
abbrev Event (A : SubstitutionAction T S) (O : Type) (P : Program (Terms T)) := Firing O (ext A) P PUnit.unit

structure Same (s t : World T O) : Prop where
  knowledge : s.knowledge.Perm t.knowledge
  present : s.present = t.present
  label : ∀ o ∈ s.present, s.label o = t.label o

theorem Same.congruent {s t : World T O} (h : Same s t) : Scope.Congruent s t :=
  ⟨fun _ => h.knowledge.mem_iff,h.present,h.label⟩

theorem Same.symm {s t : World T O} (h : Same s t) : Same t s :=
  ⟨h.knowledge.symm,h.present.symm,h.congruent.symm.label⟩

theorem Same.trans {s t u : World T O} (h : Same s t) (next : Same t u) : Same s u :=
  ⟨h.knowledge.trans next.knowledge,h.present.trans next.present,(h.congruent.trans next.congruent).label⟩

theorem fixed {s : World T O} (π : Scope.Renaming A) (keep : ∀ t, s.Mentions t → A.apply π.forward t = t) :
    Same (Scope.renameState π s) s := by
  have eq := Scope.renameState_congruent_of_fixed π keep
  have words : Scope.renameStore π s.knowledge = s.knowledge := by
    conv_rhs => rw [← List.map_id s.knowledge]
    apply List.map_congr_left; intro p hp
    exact Prod.ext (keep p.1 (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
      (keep p.2 (.inr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))))
  exact ⟨words ▸ List.Perm.refl _,eq.present,eq.label⟩

theorem renamed (π : Scope.Renaming A) {s t : World T O} (same : Same s t) :
    Same (Scope.renameState π s) (Scope.renameState π t) :=
  ⟨same.knowledge.map _,same.present,fun o ho => congrArg _ (same.label o ho)⟩

variable [DecidableEq O]

theorem advance {s t : World T O} (f : Event A O P) (same : Same s t) (ready : f.Admits (frames A) s) :
    Same (f.result (frames A) s) (f.result (frames A) t) := by
  have reduced := Scope.result_congruent same.congruent ready
  have own : Scope.ownInformation f s = Scope.ownInformation f t := by
    unfold Scope.ownInformation Firing.matching
    rw [Scope.zipWith_congr_right _ _ _ f.selection.taken (fun o mem _ => by
          rw [Scope.row_congruent same.congruent f (Scope.selected_of_enabled ready.2.1 o (.inl mem))]),
      Scope.zipWith_congr_right _ _ _ f.selection.read (fun o mem _ => by
          rw [Scope.row_congruent same.congruent f (Scope.selected_of_enabled ready.2.1 o (.inr mem))])]
  refine ⟨?_,reduced.present,reduced.label⟩
  change (f.information (frames A) s).Perm (f.information (frames A) t)
  rw [Scope.information_eq_append,Scope.information_eq_append,own]
  exact same.knowledge.append_right _

def Relative (π : Scope.Renaming A) (s t : World T O) := Same (Scope.renameState π s) t

theorem admission (π : Scope.Renaming A) {s t : World T O} (same : Relative π s t) (f : Event A O P) :
    f.Admits (frames A) s ↔ (Scope.renameFiring π f).Admits (frames A) t := by
  exact (Scope.admits_rename_iff π f s).symm.trans (Scope.admits_iff_of_congruent same.congruent _)

theorem transport (π : Scope.Renaming A) {s t : World T O} (same : Relative π s t) (f : Event A O P)
    (ready : f.Admits (frames A) s) :
    Relative π (f.result (frames A) s) ((Scope.renameFiring π f).result (frames A) t) := by
  unfold Relative; rw [← Scope.result_rename]
  exact advance _ same ((Scope.admits_rename_iff π f s).mpr ready)

def EnabledRun (s : World T O) : List (Event A O P) → Prop
  | [] => True
  | f::fs => f.Admits (frames A) s ∧ EnabledRun (f.result (frames A) s) fs

def finish (s : World T O) : List (Event A O P) → World T O
  | [] => s
  | f::fs => finish (f.result (frames A) s) fs

theorem run (π : Scope.Renaming A) {s t : World T O} (same : Relative π s t) (fs : List (Event A O P)) :
    (EnabledRun s fs ↔ EnabledRun t (fs.map (Scope.renameFiring π))) ∧
      (EnabledRun s fs → Relative π (finish s fs) (finish t (fs.map (Scope.renameFiring π)))) := by
  induction fs generalizing s t with
  | nil => exact ⟨Iff.rfl,fun _ => same⟩
  | cons f fs ih =>
    have adm := admission π same f
    constructor
    · constructor
      · rintro ⟨ok,tail⟩; exact ⟨adm.mp ok,(ih (transport π same f ok)).1.mp tail⟩
      · rintro ⟨ok,tail⟩; exact ⟨adm.mpr ok,(ih (transport π same f (adm.mpr ok))).1.mpr tail⟩
    · rintro ⟨ok,tail⟩; exact (ih (transport π same f ok)).2 tail

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalFiringRuns
