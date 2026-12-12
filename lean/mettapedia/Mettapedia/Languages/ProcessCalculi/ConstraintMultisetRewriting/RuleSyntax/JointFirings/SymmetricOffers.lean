module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricTransport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricBatchResults

/-!
# Ambient rule presentations offer the same symmetric CMR matches

Profile: one first-order occurrence-bag store, ambient rule sets, guards after
tells. Renamed copies do not add operational match classes. This does not
erase named rule occurrences or establish an arbitrary raw-code observer law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricMatches

open Mettapedia.Logic.LP
open OneFrame (Terms frames ext)

variable {signature : LPSignature} {O : Type} [DecidableEq O]
  {P P' Q : Program (Terms (Term signature))}

def offered (P : Program (Terms (Term signature))) (s : State (Terms (Term signature)) O)
    (key : Class signature O) : Prop :=
  ∃ f : Firing O (ext (FirstOrder.action signature)) P s.frame,
    f.Admits (frames (FirstOrder.action signature)) s ∧ identity.key f = key

omit [DecidableEq O] in
/-- Moving a firing to another site of its rule keeps its symmetric key. -/
theorem relocate_key {a : PUnit} (f : Firing O (ext (FirstOrder.action signature)) P a)
    (occurrence : P'.Occurrences f.rule) : identity.key (f.relocate occurrence) = identity.key f := rfl

theorem offered_add (s : State (Terms (Term signature)) O) (key : Class signature O) :
    offered (P + Q) s key ↔ offered P s key ∨ offered Q s key := by
  constructor
  · rintro ⟨⟨rule, ⟨i | i, atSite⟩, ext, opening, selection, seen⟩, admitted, same⟩
    · exact Or.inl ⟨⟨rule, ⟨i, atSite⟩, ext, opening, selection, seen⟩, admitted, same⟩
    · exact Or.inr ⟨⟨rule, ⟨i, atSite⟩, ext, opening, selection, seen⟩, admitted, same⟩
  · rintro (⟨f, admitted, same⟩ | ⟨f, admitted, same⟩)
    · exact ⟨f.relocate ⟨Sum.inl f.site, f.rule_site⟩, admitted, same⟩
    · exact ⟨f.relocate ⟨Sum.inr f.site, f.rule_site⟩, admitted, same⟩

/-- **The renamed copy of a program**: each site holds the renaming of its rule. -/
def renamedProgram (names : Names signature.vars) (P : Program (Terms (Term signature))) :
    Program (Terms (Term signature)) :=
  ⟨P.Site, fun i => renameRule names.forward (P.rule i)⟩

/-- The site of the renamed copy of a rule, at the site of the rule. -/
def renamedOccurrence (names : Names signature.vars) {rule : Rule (Terms (Term signature))}
    (site : P.Occurrences rule) : (renamedProgram names P).Occurrences (renameRule names.forward rule) :=
  ⟨site.1, congrArg (renameRule names.forward) site.2⟩

theorem renamedProgram_member (names : Names signature.vars)
    {rule : Rule (Terms (Term signature))} (member : rule ∈ P) :
    renameRule names.forward rule ∈ renamedProgram names P :=
  let ⟨i, atSite⟩ := member
  ⟨i, congrArg (renameRule names.forward) atSite⟩

def pullFiring (names : Names signature.vars) {a : PUnit}
    (f : Firing O (ext (FirstOrder.action signature)) P' a)
    (rule : Rule (Terms (Term signature))) (member : P.Occurrences rule) :
    Firing O (ext (FirstOrder.action signature)) P a :=
  ⟨rule, member, f.ext, fun v => f.opening (names.forward v), f.selection, f.seen⟩

theorem pullFiring_admission (names : Names signature.vars)
    (s : State (Terms (Term signature)) O)
    (f : Firing O (ext (FirstOrder.action signature)) P' s.frame)
    (rule : Rule (Terms (Term signature))) (member : P.Occurrences rule)
    (same : f.rule = renameRule names.forward rule) :
    f.Admits (frames (FirstOrder.action signature)) s ↔
      (pullFiring names f rule member).Admits (frames (FirstOrder.action signature)) s := by
  cases f with
  | mk source sourceMember extension opening selection seen =>
    dsimp at same
    subst source
    exact (RuleOccurrences.renamed_firing (frames (FirstOrder.action signature)) rule
      (fun v => Term.var (names.forward v)) (fun v => Term.var (names.backward v))
      (fun term _ => UnificationRenaming.rename_leftInverse _ _ names.inverse term)
      member sourceMember s extension opening selection seen).1

omit [DecidableEq O] in
theorem pullFiring_key (names : Names signature.vars) {a : PUnit}
    (f : Firing O (ext (FirstOrder.action signature)) P' a)
    (rule : Rule (Terms (Term signature))) (member : P.Occurrences rule)
    (same : f.rule = renameRule names.forward rule) :
    identity.key f = identity.key (pullFiring names f rule member) := by
  let inTarget : P'.Occurrences (renameRule names.forward rule) := ⟨f.site, f.rule_site.trans same⟩
  have presentations : presentation f =
      presentation (renameFiring names (pullFiring names f rule member) inTarget) := by
    simp only [presentation, renameFiring, pullFiring]
    rw [same]
  rw [show identity.key f = identity.key
      (renameFiring names (pullFiring names f rule member) inTarget) from congrArg Presentation.key presentations]
  exact renameFiring_key names _ inTarget

theorem offered_renamed (names : Names signature.vars) (s : State (Terms (Term signature)) O)
    (key : Class signature O) : offered (renamedProgram names P) s key ↔ offered P s key := by
  constructor
  · rintro ⟨f, admitted, keyEq⟩
    have ruleEq : renameRule names.forward (P.rule f.site) = f.rule := f.rule_site
    refine ⟨pullFiring names f (P.rule f.site) (P.occurrence f.site),
      (pullFiring_admission names s f (P.rule f.site) (P.occurrence f.site) ruleEq.symm).mp admitted, ?_⟩
    exact (pullFiring_key names f (P.rule f.site) (P.occurrence f.site) ruleEq.symm).symm.trans keyEq
  · rintro ⟨f, admitted, keyEq⟩
    let inTarget := renamedOccurrence names f.occurrence
    exact ⟨renameFiring names f inTarget, (renameFiring_admission_result names s f inTarget).1.mp admitted,
      (renameFiring_key names f inTarget).trans keyEq⟩

theorem offered_with_renamed_copies (names : Names signature.vars)
    (s : State (Terms (Term signature)) O) (key : Class signature O) :
    offered (P + renamedProgram names P) s key ↔ offered P s key := by
  rw [offered_add, offered_renamed]
  exact ⟨fun h => h.elim id id, Or.inl⟩

/-- **Duplicated rules offer no new symmetric class**: the sum of a program with itself has every
firing twice, at two sites, with the same symmetric key. -/
theorem offered_duplicate (s : State (Terms (Term signature)) O) (key : Class signature O) :
    offered (P + P) s key ↔ offered P s key := by
  rw [offered_add]
  exact ⟨fun h => h.elim id id, Or.inl⟩

theorem complete_keys_perm_of_offers (s : State (Terms (Term signature)) O)
    (region : Class signature O → Prop)
    (first : Bag O (ext (FirstOrder.action signature)) P s.frame)
    (second : Bag O (ext (FirstOrder.action signature)) P' s.frame)
    (firstComplete : first.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region)
    (secondComplete : second.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region)
    (same : ∀ key, offered P s key ↔ offered P' s key) :
    (first.keysBy identity).Perm (second.keysBy identity) := by
  apply (List.perm_ext_iff_of_nodup firstComplete.2.2.1 secondComplete.2.2.1).mpr
  intro key
  constructor
  · intro member
    obtain ⟨m, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨f, admitted, keyEq⟩ := (same _).mp ⟨m.firing,
      Bag.admits_member _ (fun _ _ => ⟨Subst.id signature⟩) firstComplete.1 inside, rfl⟩
    rw [← keyEq]
    exact secondComplete.2.2.2 f (keyEq.symm ▸ firstComplete.2.1 _ member) admitted
  · intro member
    obtain ⟨m, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨f, admitted, keyEq⟩ := (same _).mpr ⟨m.firing,
      Bag.admits_member _ (fun _ _ => ⟨Subst.id signature⟩) secondComplete.1 inside, rfl⟩
    rw [← keyEq]
    exact firstComplete.2.2.2 f (keyEq.symm ▸ secondComplete.2.1 _ member) admitted

theorem complete_results_of_offers (s : State (Terms (Term signature)) O)
    (region : Class signature O → Prop)
    (first : Bag O (ext (FirstOrder.action signature)) P s.frame)
    (second : Bag O (ext (FirstOrder.action signature)) P' s.frame)
    (firstComplete : first.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region)
    (secondComplete : second.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region)
    (same : ∀ key, offered P s key ↔ offered P' s key)
    (source : Subst signature) (produced : Multiset (Term signature)) :
    BatchResultModel s first source produced ↔ BatchResultModel s second source produced := by
  rw [batchResultModel_iff s first firstComplete.1, batchResultModel_iff s second secondComplete.1]
  exact and_congr_right fun _ => emissions_perm_iff
    (complete_keys_perm_of_offers s region first second firstComplete secondComplete same) produced

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricMatches
