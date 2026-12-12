module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedFiringDiamond
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundDomain

/-! # A finite read-side admission test
For the ground, identity-action region, all-model guard checks reduce to
tests over the finite exposed addresses. Leaf payloads, constructor tags
and child order are compared structurally in this reference checker. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.Ground
open Publication RulePositions Interface
open RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
mutual
def treeSame : Tree → Tree → Bool
  | .leaf l,.leaf r => l == r
  | .node i xs,.node j ys => i == j && childrenSame xs ys
  | _,_ => false
def childrenSame : List Tree → List Tree → Bool
  | [],[] => true
  | l::ls,r::rs => treeSame l r && childrenSame ls rs
  | _,_ => false
end
mutual
theorem treeSame_iff (l r : Tree) : treeSame l r = true ↔ l = r := by
  cases l <;> cases r <;> simp [treeSame,childrenSame_iff]
private theorem childrenSame_iff (ls rs : List Tree) : childrenSame ls rs = true ↔ ls = rs := by
  cases ls <;> cases rs <;> simp [childrenSame,treeSame_iff,childrenSame_iff]
end
/-- Structural equality for the closed-value reference. This does not
supply a global equality for every hosted dialect. -/
def structuralEq : DecidableEq Tree := fun v w => decidable_of_iff _ (treeSame_iff v w)
local instance : DecidableEq Tree := structuralEq

abbrev S := Store Nat
variable {ds : Rules Unit}

abbrev view (m : Policy) (s : S) := entered m () [] s

def sameSlot (m : Policy) (s t : S) (i : Slot Nat) : Bool :=
  (decide (i ∈ (view m s).present) == decide (i ∈ (view m t).present)) &&
    (if i ∈ (view m s).present then decide ((view m s).label i = (view m t).label i) else true)

def sameAnchor (s t : S) (sel : Selection (Slot Nat)) (input : Input) : Bool :=
  match input.slot sel with
  | some (.site (o,_)) => if o ∈ s.live then decide (o ∈ t.live ∧ t.label o = s.label o) else true
  | _ => true

/-- Membership of just the selected slot. Nothing here enumerates
possible addresses inside any other atom. -/
def hasSlot (m : Policy) (s : S) : Slot Nat → Bool
  | .site (o,p) => decide (o ∈ s.live) && (probe m (s.label o) p).isSome
  | .output _ => false

theorem hasSlot_exact (m : Policy) (s : S) (i : Slot Nat) :
    hasSlot m s i = decide (i ∈ (view m s).present) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases i with
  | site a =>
    rcases a with ⟨o,p⟩
    rw [show (Slot.site (o,p) ∈ (view m s).present) ↔ _ from (site_iff m (state () [] s) o p)]
    simp [hasSlot,state,Bool.and_eq_true]
  | output a => simp [hasSlot,view,entered,output_not_present]

def validateAt (m : Policy) (s : S) (sel : Selection (Slot Nat)) : Bool :=
  sel.taken.all (hasSlot m s) &&
    sel.read.all (fun o => hasSlot m s o && decide (o ∉ sel.taken)) &&
    sel.made.all (fun o => !(hasSlot m s o))

theorem validateAt_exact (m : Policy) (s : S) (sel : Selection (Slot Nat)) :
    validateAt m s sel = RootCommit.validate (view m s).present sel := by
  apply Bool.eq_iff_iff.mpr
  simp [validateAt,RootCommit.validate,hasSlot_exact,Bool.and_eq_true,List.all_eq_true]

/-- With no query pattern, no value outside the selection is relevant
to this part of the interchange check. Keep the two visible spaces
inside the guarded branch rather than producing them on this path. -/
def queryAudit (m : Policy) (s t : S) (p : Prepared ground ds Nat ()) : Bool :=
  if (p.event.queryPatterns ground).isEmpty then true
  else
    let l := view m s; let r := view m t
    decide (∀ i ∈ l.present ∪ r.present, sameSlot m s t i = false →
      ∀ pat ∈ p.event.queryPatterns ground,
        (i ∈ l.present → pat ≠ l.label i) ∧ (i ∈ r.present → pat ≠ r.label i))

theorem queryAudit_exact (m : Policy) (s t : S) (p : Prepared ground ds Nat ()) :
    queryAudit m s t p = true ↔
      ∀ i ∈ (view m s).present ∪ (view m t).present, sameSlot m s t i = false →
        ∀ pat ∈ p.event.queryPatterns ground,
          (i ∈ (view m s).present → pat ≠ (view m s).label i) ∧
          (i ∈ (view m t).present → pat ≠ (view m t).label i) := by
  unfold queryAudit
  split
  · rename_i empty
    have none : p.event.queryPatterns ground = [] := by simpa using empty
    simp [none]
  · simp

def audit (m : Policy) (s t : S) (p : Prepared ground ds Nat ()) : Bool :=
  let l := view m s; let r := view m t
  validateAt m t p.event.selection &&
    (p.event.selection.taken ++ p.event.selection.read).all (fun i => decide (l.label i = r.label i)) &&
    (anchors p.clause).all (sameAnchor s t p.event.selection) &&
    queryAudit m s t p

/-- The guarded branch and the empty-query shortcut compute the
same result as the direct full audit. -/
theorem audit_reference (m : Policy) (s t : S) (p : Prepared ground ds Nat ()) :
    audit m s t p =
      (RootCommit.validate (view m t).present p.event.selection &&
        (p.event.selection.taken ++ p.event.selection.read).all
          (fun i => decide ((view m s).label i = (view m t).label i)) &&
        (anchors p.clause).all (sameAnchor s t p.event.selection) &&
        decide (∀ i ∈ (view m s).present ∪ (view m t).present, sameSlot m s t i = false →
          ∀ pat ∈ p.event.queryPatterns ground,
            (i ∈ (view m s).present → pat ≠ (view m s).label i) ∧
            (i ∈ (view m t).present → pat ≠ (view m t).label i))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [audit,validateAt_exact,Bool.and_eq_true,queryAudit_exact,decide_eq_true_eq]

theorem fresh (s : State T (Slot Nat)) (f : Event ground ds Nat s.frame) : f.Fresh ground s := by
  intro b g h; exact ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩

theorem audit_sound (m : Policy) (s t : S) (p : Prepared ground ds Nat ())
    (k more : EquationStore Tree) (ok : audit m s t p = true) :
    Retains ground m k more s t p {i | sameSlot m s t i = false} := by
  simp only [audit,validateAt_exact,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,queryAudit_exact] at ok
  obtain ⟨⟨⟨enabled,selected⟩,watched⟩,misses⟩ := ok
  refine ⟨fresh (entered m () (k++more) s) p.event,fresh (entered m () (k++more) t) p.event,enabled,selected,?_,?_,?_⟩
  · intro input hi o path atO live
    have chk := watched input hi
    simpa [sameAnchor,atO,live] using chk
  · intro i outside
    change ¬ sameSlot m s t i = false at outside
    have yes : sameSlot m s t i = true := by cases h : sameSlot m s t i <;> simp_all
    simp only [sameSlot,Bool.and_eq_true,beq_iff_eq,decide_eq_decide] at yes
    refine ⟨yes.1,?_⟩
    intro live
    have seen : i ∈ (view m s).present := live
    simpa [seen] using yes.2
  · intro b σ _ pat tested i changed
    by_cases inside : i ∈ (view m s).present ∪ (view m t).present
    · exact misses i inside changed pat tested
    · simp only [Finset.mem_union,not_or] at inside
      exact ⟨fun h => (inside.1 h).elim,fun h => (inside.2 h).elim⟩

def consistent (es : EquationStore Tree) : Bool := es.all fun e => decide (e.1 = e.2)

theorem consistent_exact (es : EquationStore Tree) :
    consistent es = true ↔ ground.Solvable (a := ()) es := by
  simp only [consistent,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨(),(),h⟩,fun ⟨_,_,h⟩ => h⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.Ground
