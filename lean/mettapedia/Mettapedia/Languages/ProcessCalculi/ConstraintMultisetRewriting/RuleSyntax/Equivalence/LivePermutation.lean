module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Modulo

/-!
# Continuing from the same labelled space with reordered equations

The live labels must agree, not the unused payload at a dead address.
The equations keep their multiplicities. Reuse the support-sensitive
modulo theorem for admission; its weaker relation alone does not say
that the next equation lists are permutations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.LivePermutation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

universe uO uT uH uE uOcc

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom} {P : Program Tm}

structure At (s : State Tm O) (k : EquationStore (Tm s.frame)) (labels : O → Tm s.frame) : Prop where
  equations : s.knowledge.Perm k
  labels_eq : ∀ o ∈ s.present, s.label o = labels o

theorem At.mentions {s : State Tm O} {K : EquationStore (Tm s.frame)} {ℓ : O → Tm s.frame}
    (compared : At s K ℓ) (v : Tm s.frame) :
    s.Mentions v ↔ (State.mk s.frame K s.present ℓ).Mentions v := by
  have fst := (compared.equations.map Prod.fst).mem_iff (a := v)
  have snd := (compared.equations.map Prod.snd).mem_iff (a := v)
  change (_ ∨ _ ∨ ∃ o ∈ s.present, s.label o = v) ↔ (_ ∨ _ ∨ ∃ o ∈ s.present, ℓ o = v)
  exact or_congr fst (or_congr snd (exists_congr fun o => and_congr_right fun live => by rw [compared.labels_eq o live]))

theorem At.modulo {s : State Tm O} {K : EquationStore (Tm s.frame)} {ℓ : O → Tm s.frame}
    (compared : At s K ℓ) :
    ModuloAt X s K ℓ where
  equivalent := fun _ _ => ⟨fun h e hit => h e (compared.equations.mem_iff.mpr hit),
    fun h e hit => h e (compared.equations.mem_iff.mp hit)⟩
  labels := by
    intro o live b ρ _
    rw [compared.labels_eq o live]
    exact (X.equivalence b).refl _
  support := by
    intro _ _ _
    exact ⟨fun h v hit => h v ((compared.mentions v).mpr hit),
      fun h v hit => h v ((compared.mentions v).mp hit)⟩

private theorem matching_labels {s : State Tm O} {K : EquationStore (Tm s.frame)} {ℓ : O → Tm s.frame}
    (compared : At s K ℓ) (f : Firing O E P s.frame)
    (qs : List (Tm (E.target f.ext))) (chosen : List O)
    (live : ∀ o ∈ chosen, o ∈ s.present) :
    f.matching X s qs chosen = f.matching X ⟨s.frame,K,s.present,ℓ⟩ qs chosen := by
  induction chosen generalizing qs with
  | nil => simp [Firing.matching]
  | cons o tail ih =>
    cases qs with
    | nil => rfl
    | cons p ps =>
      have here : f.row X s o = f.row X ⟨s.frame,K,s.present,ℓ⟩ o :=
        congrArg (X.act (E.weaken f.ext)) (compared.labels_eq o (live o List.mem_cons_self))
      simp only [Firing.matching,List.zipWith_cons_cons] at *
      rw [here,ih ps (fun q mem => live q (List.mem_cons_of_mem _ mem))]

variable [DecidableEq O]

/-- Admission and exact equation multiplicities survive a reordering of
the entry ledger with identical live labels. -/
theorem step {s : State Tm O} {K : EquationStore (Tm s.frame)} {ℓ : O → Tm s.frame}
    (compared : At s K ℓ) (f : Firing O E P s.frame) (ok : f.Admits X s) :
    let t : State Tm O := ⟨s.frame,K,s.present,ℓ⟩
    f.Admits X t ∧ At (f.result X s) (f.result X t).knowledge (f.result X t).label := by
  intro t
  refine ⟨(modulo_step compared.modulo f ok).1,⟨?_,?_⟩⟩
  · have takes := matching_labels (X := X) compared f (f.opened X).take f.selection.taken
      (fun o hit => ok.2.1.taken_subset (by simpa [Selection.commit] using hit))
    have reads := matching_labels (X := X) compared f (f.opened X).read f.selection.read
      (fun o hit => ok.2.1.kept_subset (by simpa [Selection.commit] using hit))
    change (f.information X s).Perm (f.information X t)
    unfold Firing.information
    rw [takes,reads]
    exact ((((compared.equations.map _).append_right _).append_right _).append_right _)
  · intro o present
    by_cases made : o ∈ f.selection.made
    · have length : f.selection.made.length = (f.opened X).produce.length := by
        simpa [Firing.opened,RuleInstance.map] using ok.1.2.2.2.2.2.1.symm
      exact relabel_eq_of_mem (f.row X s) (f.row X t) _ _ _ length made
    · have old : o ∈ s.present := by
        rcases mem_fire.mp present with kept | fresh
        · exact kept.1
        · exact (made (by simpa [Selection.commit] using fresh)).elim
      exact (Firing.result_label_other f made).trans
        ((congrArg (X.act (E.weaken f.ext)) (compared.labels_eq o old)).trans
          (Firing.result_label_other (s:=t) f made).symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.LivePermutation
