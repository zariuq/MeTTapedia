module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricBagTransport

/-!
# Duplicate and renamed ambient presentations preserve symmetric CMR admission

Profile: one first-order occurrence-bag store, ambient rule sets, jointly fresh
finite bags, own-information guards after tells. Both directions transport
actual bags; equality of offered classes alone is not used as an existence
claim. Choosing a source presentation is noncomputable, not native code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricMatches

open Mettapedia.Logic.LP
open OneFrame (Terms frames ext)

variable {signature : LPSignature} {O : Type}
  {P P' : Program (Terms (Term signature))} {a : PUnit}
  {x : (ext (FirstOrder.action signature)).Ext a}

/-- A member, moved to another site of its rule. -/
def relocateMember (m : Member O (ext (FirstOrder.action signature)) P x)
    (member : P'.Occurrences m.rule) : Member O (ext (FirstOrder.action signature)) P' x :=
  ⟨m.rule, member, m.opening, m.selection, m.seen⟩

def pullMember (names : Names signature.vars)
    (m : Member O (ext (FirstOrder.action signature)) P' x)
    (rule : Rule (Terms (Term signature))) (member : P.Occurrences rule) :
    Member O (ext (FirstOrder.action signature)) P x :=
  ⟨rule, member, fun v => m.opening (names.forward v), m.selection, m.seen⟩

def coordinates_relocate (m : Member O (ext (FirstOrder.action signature)) P x)
    (member : P'.Occurrences m.rule) :
    MemberCoordinates m (relocateMember m member) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, id, id,
    fun _ _ values => values, fun _ _ values => values⟩

def coordinates_pull (names : Names signature.vars)
    (m : Member O (ext (FirstOrder.action signature)) P' x)
    (rule : Rule (Terms (Term signature))) (member : P.Occurrences rule)
    (same : m.rule = renameRule names.forward rule) :
    MemberCoordinates m (pullMember names m rule member) := by
  apply MemberCoordinates.symm
  apply coordinates_of_renaming names (pullMember names m rule member) m same rfl rfl
  intro term _
  let forward : Subst signature := fun v => .var (names.forward v)
  change m.opening.applyTerm (forward.applyTerm term) = (m.opening.comp forward).applyTerm term
  exact (Subst.applyTerm_comp _ _ _).symm

theorem alias_member (names : Names signature.vars)
    (m : Member O (ext (FirstOrder.action signature)) (P + renamedProgram names P) x) :
    ∃ n : Member O (ext (FirstOrder.action signature)) P x,
      Nonempty (MemberCoordinates m n) ∧ identity.key m.firing = identity.key n.firing := by
  rcases m with ⟨rule, ⟨i | i, atSite⟩, opening, selection, seen⟩
  · let m : Member O (ext (FirstOrder.action signature)) (P + renamedProgram names P) x :=
      ⟨rule, ⟨Sum.inl i, atSite⟩, opening, selection, seen⟩
    let site : P.Occurrences m.rule := ⟨i, atSite⟩
    exact ⟨relocateMember m site, ⟨coordinates_relocate m site⟩, rfl⟩
  · let m : Member O (ext (FirstOrder.action signature)) (P + renamedProgram names P) x :=
      ⟨rule, ⟨Sum.inr i, atSite⟩, opening, selection, seen⟩
    exact ⟨pullMember names m (P.rule i) (P.occurrence i),
      ⟨coordinates_pull names m (P.rule i) (P.occurrence i) atSite.symm⟩,
      pullFiring_key names m.firing (P.rule i) (P.occurrence i) atSite.symm⟩

noncomputable def forgetCopies (names : Names signature.vars)
    (bag : Bag O (ext (FirstOrder.action signature)) (P + renamedProgram names P) a) :
    Bag O (ext (FirstOrder.action signature)) P a :=
  ⟨bag.ext, bag.members.map fun m => Classical.choose (alias_member names m)⟩

theorem forgetCopies_coordinates (names : Names signature.vars)
    (bag : Bag O (ext (FirstOrder.action signature)) (P + renamedProgram names P) a) :
    List.Forall₂ (fun m n => Nonempty (MemberCoordinates m n)) bag.members
      (forgetCopies names bag).members := by
  apply List.forall₂_map_right_iff.mpr
  exact List.forall₂_same.mpr fun m _ => (Classical.choose_spec (alias_member names m)).1

theorem forgetCopies_keys (names : Names signature.vars)
    (bag : Bag O (ext (FirstOrder.action signature)) (P + renamedProgram names P) a) :
    (forgetCopies names bag).keysBy identity = bag.keysBy identity := by
  change (bag.members.map _).map (fun m : Member O (ext (FirstOrder.action signature)) P bag.ext =>
    identity.key m.firing) = bag.members.map _
  rw [List.map_map]
  exact List.map_congr_left fun m _ => (Classical.choose_spec (alias_member names m)).2.symm

/-- A bag of members, moved along a map of sites that keeps each rule. -/
def embedBag (bag : Bag O (ext (FirstOrder.action signature)) P a)
    (inclusion : ∀ i : P.Site, P'.Occurrences (P.rule i)) : Bag O (ext (FirstOrder.action signature)) P' a :=
  ⟨bag.ext, bag.members.map fun m =>
    relocateMember m ⟨(inclusion m.site).1, (inclusion m.site).2.trans m.occurrence.2⟩⟩

theorem embedBag_coordinates (bag : Bag O (ext (FirstOrder.action signature)) P a)
    (inclusion : ∀ i : P.Site, P'.Occurrences (P.rule i)) :
    List.Forall₂ (fun m n => Nonempty (MemberCoordinates m n)) bag.members
      (embedBag bag inclusion).members := by
  apply List.forall₂_map_right_iff.mpr
  exact List.forall₂_same.mpr fun m _ =>
    ⟨coordinates_relocate m ⟨(inclusion m.site).1, (inclusion m.site).2.trans m.occurrence.2⟩⟩

theorem embedBag_keys (bag : Bag O (ext (FirstOrder.action signature)) P a)
    (inclusion : ∀ i : P.Site, P'.Occurrences (P.rule i)) :
    (embedBag bag inclusion).keysBy identity = bag.keysBy identity := by
  dsimp only [embedBag, Bag.keysBy]
  rw [List.map_map]
  rfl

variable [DecidableEq O] {s : State (Terms (Term signature)) O}

theorem forgetCopies_every_unique (names : Names signature.vars)
    (bag : Bag O (ext (FirstOrder.action signature)) (P + renamedProgram names P) s.frame)
    (region : Class signature O → Prop) :
    (bag.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region ↔
      (forgetCopies names bag).AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region) ∧
    (bag.AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region ↔
      (forgetCopies names bag).AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region) :=
  coordinates_every_unique (forgetCopies_coordinates names bag) (forgetCopies_keys names bag).symm
    (offered_with_renamed_copies names s) region

theorem copies_exist_every_unique (names : Names signature.vars) (region : Class signature O → Prop) :
    ((∃ bag : Bag O (ext (FirstOrder.action signature)) P s.frame,
        bag.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region) ↔
      ∃ bag : Bag O (ext (FirstOrder.action signature)) (P + renamedProgram names P) s.frame,
        bag.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region) ∧
    ((∃ bag : Bag O (ext (FirstOrder.action signature)) P s.frame,
        bag.AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region) ↔
      ∃ bag : Bag O (ext (FirstOrder.action signature)) (P + renamedProgram names P) s.frame,
        bag.AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region) := by
  let inclusion : ∀ i : P.Site, (P + renamedProgram names P).Occurrences (P.rule i) :=
    fun i => ⟨Sum.inl i, rfl⟩
  have embedded := fun bag => coordinates_every_unique (embedBag_coordinates bag inclusion)
    (embedBag_keys bag inclusion).symm (fun key => (offered_with_renamed_copies names s key).symm) region
  constructor
  · constructor
    · rintro ⟨bag, admitted⟩
      exact ⟨embedBag bag inclusion, (embedded bag).1.mp admitted⟩
    · rintro ⟨bag, admitted⟩
      exact ⟨forgetCopies names bag, (forgetCopies_every_unique names bag region).1.mp admitted⟩
  · constructor
    · rintro ⟨bag, admitted⟩
      exact ⟨embedBag bag inclusion, (embedded bag).2.mp admitted⟩
    · rintro ⟨bag, admitted⟩
      exact ⟨forgetCopies names bag, (forgetCopies_every_unique names bag region).2.mp admitted⟩

theorem duplicate_every_unique (bag : Bag O (ext (FirstOrder.action signature)) P s.frame)
    (region : Class signature O → Prop) :
    (bag.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region ↔
      (embedBag bag (P' := P + P) (fun i => ⟨Sum.inl i, rfl⟩)).AdmitsEveryBy
        (frames (FirstOrder.action signature)) s identity region) ∧
    (bag.AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region ↔
      (embedBag bag (P' := P + P) (fun i => ⟨Sum.inl i, rfl⟩)).AdmitsUniqueBy
        (frames (FirstOrder.action signature)) s identity region) :=
  coordinates_every_unique (P' := P + P)
    (embedBag_coordinates (P' := P + P) bag (fun i => ⟨Sum.inl i, rfl⟩))
    (embedBag_keys (P' := P + P) bag (fun i => ⟨Sum.inl i, rfl⟩)).symm
    (fun key => (offered_duplicate (P := P) s key).symm) region

theorem renamed_exist_every_unique (names : Names signature.vars) (region : Class signature O → Prop) :
    ((∃ bag : Bag O (ext (FirstOrder.action signature)) P s.frame,
        bag.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region) ↔
      ∃ bag : Bag O (ext (FirstOrder.action signature)) (renamedProgram names P) s.frame,
        bag.AdmitsEveryBy (frames (FirstOrder.action signature)) s identity region) ∧
    ((∃ bag : Bag O (ext (FirstOrder.action signature)) P s.frame,
        bag.AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region) ↔
      ∃ bag : Bag O (ext (FirstOrder.action signature)) (renamedProgram names P) s.frame,
        bag.AdmitsUniqueBy (frames (FirstOrder.action signature)) s identity region) := by
  let inclusion : ∀ i : (renamedProgram names P).Site,
      (P + renamedProgram names P).Occurrences ((renamedProgram names P).rule i) :=
    fun i => ⟨Sum.inr i, rfl⟩
  have embedded := fun bag => coordinates_every_unique (embedBag_coordinates bag inclusion)
    (embedBag_keys bag inclusion).symm
    (fun key => (offered_renamed names s key).trans (offered_with_renamed_copies names s key).symm) region
  constructor
  · constructor
    · rintro ⟨bag, admitted⟩
      exact ⟨renameBag names bag, (renameBag_every_unique names bag region).1.mp admitted⟩
    · rintro ⟨bag, admitted⟩
      exact (copies_exist_every_unique names region).1.mpr
        ⟨embedBag bag inclusion, (embedded bag).1.mp admitted⟩
  · constructor
    · rintro ⟨bag, admitted⟩
      exact ⟨renameBag names bag, (renameBag_every_unique names bag region).2.mp admitted⟩
    · rintro ⟨bag, admitted⟩
      exact (copies_exist_every_unique names region).2.mpr
        ⟨embedBag bag inclusion, (embedded bag).2.mp admitted⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricMatches
