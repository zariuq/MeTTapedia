module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BagCoordinates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Singletons
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RegionalReplay
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProtectedTermVariants

/-! # Compare only the part of an opening that its selected rule can use
The rule, ordered selection and collected occurrence sets stay fixed.
Finite readback suffices even for compound openings or substitutions
that differ arbitrarily on variables unused by this rule. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiniteOpeningObservation
open Mettapedia.Logic.LP
open JointFirings JointFirings.SymmetricMatches
open OneFrame (Terms frames ext)
variable {σ : LPSignature} {O : Type} {P : Program (Terms (Term σ))}
abbrev FO (σ : LPSignature) := FirstOrder.action σ
abbrev Event (σ : LPSignature) (O : Type) (P : Program (Terms (Term σ))) := OneMember (FO σ) O P
abbrev World (σ : LPSignature) (O : Type) := State (Terms (Term σ)) O

def opening (m : Event σ O P) (θ : Subst σ) : Event σ O P := {m with opening := θ}
def image (m : Event σ O P) (θ : Subst σ) := m.rule.terms.map θ.applyTerm

theorem coordinates (m : Event σ O P) (θ η : Subst σ) (eq : image m θ = image m η) :
    Nonempty (MemberCoordinates (opening m θ) (opening m η)) := by
  have same := List.map_inj_left.mp eq
  have body := RuleOccurrences.map_congr_terms (frames (FO σ)) m.rule (c := PUnit.unit) θ η same
  refine ⟨⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,body.1,body.2,id,id,?_,?_⟩⟩
  · intro l b ok t mem; change b.applyTerm (η.applyTerm t) = l.applyTerm t
    rw [← same t mem]; exact ok t mem
  · intro l b ok t mem; change b.applyTerm (θ.applyTerm t) = l.applyTerm t
    rw [same t mem]; exact ok t mem

theorem replace_opening [DecidableEq O] (s : World σ O) (m : Event σ O P) (θ η : Subst σ)
    (eq : image m θ = image m η) :
    ((opening m θ).firing.Admits (frames (FO σ)) s ↔ (opening m η).firing.Admits (frames (FO σ)) s) ∧
      (opening m θ).firing.result (frames (FO σ)) s = (opening m η).firing.result (frames (FO σ)) s := by
  have both := coordinates_admission_result (s := s) (List.Forall₂.cons (coordinates m θ η eq) List.Forall₂.nil)
  have l := Bag.admitsOwn_single (frames (FO σ)) s (opening m θ)
  have r := Bag.admitsOwn_single (frames (FO σ)) s (opening m η)
  exact ⟨l.symm.trans (both.1.trans r),(Bag.result_single (frames (FO σ)) s (opening m θ)).symm.trans
    (both.2.trans (Bag.result_single (frames (FO σ)) s (opening m η)))⟩

def renamed (e : Equiv.Perm σ.vars) (m : Event σ O P) : Event σ O P :=
  opening m (Subst.comp (Scope.permSubst e) m.opening)

theorem renamed_firing (e : Equiv.Perm σ.vars) (m : Event σ O P) :
    (renamed e m).firing = Scope.renameFiring (Scope.permutation e) m.firing := rfl

theorem renamed_image (e : Equiv.Perm σ.vars) (m : Event σ O P) :
    image m (renamed e m).opening = (image m m.opening).map (UnificationRenaming.rename e) := by
  simp only [image,List.map_map]; apply List.map_congr_left; intro t _
  exact Subst.applyTerm_comp ..

/-- Two ordered field lists are compared with a single permutation; no
substitution function equality, and no separate choice per rule. -/
def compare [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (s : World σ O) (caller : Finset σ.vars) (u v : Event σ O P) (θ η : Subst σ) :=
  ProtectedTermVariants.align (ProtectedTermVariants.protectedNames s caller)
    (image u u.opening ++ image v v.opening) (image u θ ++ image v η)

theorem observes [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (s : World σ O) (caller : Finset σ.vars) (u v : Event σ O P) (θ η : Subst σ)
    {moves} (ok : compare s caller u v θ η = some moves) :
    let e := NameAlignment.perm moves
    image u (renamed e u).opening = image u θ ∧ image v (renamed e v).opening = image v η ∧
      NameAlignment.Fixes e (ProtectedTermVariants.protectedNames s caller) := by
  intro e
  obtain ⟨same,fixed⟩ := ProtectedTermVariants.sound _ _ _ ok
  rw [List.map_append,← renamed_image,← renamed_image] at same
  have len : (image u (renamed e u).opening).length = (image u θ).length := by simp [image]
  exact ⟨(List.append_inj same len).1,(List.append_inj same len).2,fixed⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiniteOpeningObservation
