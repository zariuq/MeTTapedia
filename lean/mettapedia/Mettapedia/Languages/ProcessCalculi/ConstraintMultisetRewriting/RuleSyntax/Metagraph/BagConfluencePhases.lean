module

public import Mettapedia.Logic.Relation.TerminalPhase
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredBagConfluenceEdits

/-! # Does it matter when a catalogue is replaced?
A phase change is an always available update of the selected code, *not*
a rewrite of its data. Every phase may reach a final, closed phase.
To certify finite-run confluence it suffices to check confluence of the
last catalogue and reconcile each retired rule's minimum input with its
output under the last rules. This is stronger than separately certifying
each individual catalogue. Earlier catalogues need not terminate. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits.Phases
open GroundBagConfluence _root_.Relation
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.Logic.Relation.TerminalPhase (confluent_iff)
variable {A P : Type} [DecidableEq A]
def Runs (change : P → P → Prop) (codes : P → List (GroundBagConfluence.Rule A)) :=
  Mettapedia.Logic.Relation.TerminalPhase.Step change (fun p => GroundBagConfluence.Step (codes p))

omit [DecidableEq A] in
/-- The survivor frame may contain additional copies of either input or
output. Rejoining the minimal step in the last catalogue also rejoins
that step in its actual frame. -/
theorem reconcile_iff (old last : List (GroundBagConfluence.Rule A)) :
    (∀ x y, GroundBagConfluence.Step old x y → Join (ReflTransGen (GroundBagConfluence.Step last)) x y) ↔
      ∀ r ∈ old, Join (ReflTransGen (GroundBagConfluence.Step last)) (r.1 : Bag A) r.2 := by
  constructor
  · intro all_ r hr; apply all_
    exact ⟨r,hr,0,by simp,by simp⟩
  · rintro minimal x y ⟨r,hr,extra,rfl,rfl⟩
    obtain ⟨z,left,right⟩ := minimal r hr
    exact ⟨z+extra,frame_run left extra,frame_run right extra⟩

def reconcile (w : A → Nat) (last : List (GroundBagConfluence.Rule A)) (r : GroundBagConfluence.Rule A) :=
  if last.contains r then true else joinableBy w last r.1 r.2

theorem reconcile_exact {last : List (GroundBagConfluence.Rule A)} {w : A → Nat}
    (ranked : decreasesBy w last=true) (r : GroundBagConfluence.Rule A) :
    reconcile w last r=true ↔ Join (ReflTransGen (GroundBagConfluence.Step last)) (r.1 : Bag A) r.2 := by
  by_cases kept : r ∈ last
  · have step : GroundBagConfluence.Step last (r.1 : Bag A) r.2 :=
      ⟨r,kept,0,by simp,by simp⟩
    simp [reconcile,kept,show Join (ReflTransGen (GroundBagConfluence.Step last)) (r.1 : Bag A) r.2 from
      ⟨_,.single step,.refl⟩]
  · simpa [reconcile,kept] using joinable_exact last ranked (r.1 : Bag A) r.2

def check (w : A → Nat) (phases : List P) (final : P) (codes : P → List (GroundBagConfluence.Rule A)) :=
  checkBy w (codes final) && phases.all fun p => (codes p).all (reconcile w (codes final))

theorem exact_result (w : A → Nat) (worlds : List P) (complete : ∀ i, i ∈ worlds)
    (codes : P → List (GroundBagConfluence.Rule A)) (change : P → P → Prop) (final : P)
    (reachable : ∀ i, ReflTransGen change i final) (closed : ∀ j, change final j → j=final) :
    check w worlds final codes=true ↔ decreasesBy w (codes final)=true ∧ Confluent (Runs change codes) := by
  rw [Runs,confluent_iff reachable closed]
  simp only [check,Bool.and_eq_true,check_by_exact,List.all_eq_true]
  constructor
  · rintro ⟨⟨ranked,conf⟩,qs⟩
    exact ⟨ranked,conf,fun i => (reconcile_iff ..).mpr (fun r mem =>
      (reconcile_exact ranked r).mp (qs i (complete i) r mem))⟩
  · rintro ⟨ranked,conf,qs⟩
    exact ⟨⟨ranked,conf⟩,fun i _ r mem => (reconcile_exact ranked r).mpr ((reconcile_iff ..).mp (qs i) r mem)⟩

/-- An authored finite edit order: index zero is the final catalogue. -/
def countdown {n : Nat} (i j : Fin (n+1)) : Prop := i.val=j.val+1

theorem reaches_zero {n : Nat} (i : Fin (n+1)) : ReflTransGen countdown i 0 := by
  obtain ⟨v,h⟩ := i
  induction v with
  | zero => exact .refl
  | succ k ih =>
    let j : Fin (n+1) := ⟨k,by omega⟩
    exact .head (b:=j) rfl (ih j.isLt)

theorem countdown_exact {n : Nat} (w : A → Nat) (codes : Fin (n+1) → List (GroundBagConfluence.Rule A)) :
    check w (List.finRange (n+1)) 0 codes=true ↔
      decreasesBy w (codes 0)=true ∧ Confluent (Runs countdown codes) := by
  apply exact_result w _ List.mem_finRange codes countdown 0 reaches_zero
  intro j no
  change 0=j.val+1 at no; omega

theorem positive_schedule {n : Nat} (w : A → Nat) (codes : Fin (n+1) → List (PositiveBagOverlaps.Law A)) :
    check w (List.finRange (n+1)) 0 (fun i => (codes i).map PositiveBagOverlaps.lower)=true ↔
      PositiveBagOverlaps.ranked w (codes 0)=true ∧ Confluent
        (Mettapedia.Logic.Relation.TerminalPhase.Step countdown (fun i => PositiveBagOverlaps.Step (codes i))) := by
  rw [countdown_exact,PositiveBagOverlaps.ranks_agree]
  have eq : (fun i => PositiveBagOverlaps.Step (codes i)) =
      (fun i => GroundBagConfluence.Step ((codes i).map PositiveBagOverlaps.lower)) :=
    funext fun i => funext₂ fun s t => propext (PositiveBagOverlaps.step_exact (codes i) s t)
  rw [eq]; rfl

namespace Reflected
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open StoredBagRules (decode)
theorem selected_schedule {n : Nat} (w : Pattern → Nat) (sites : Fin (n+1) → List Pattern) :
    check w (List.finRange (n+1)) 0 (fun i => (sites i).filterMap decode)=true ↔
      decreasesBy w ((sites 0).filterMap decode)=true ∧
        Confluent (Mettapedia.Logic.Relation.TerminalPhase.Step countdown (fun i => BagConfluenceEdits.Reflected.SelectedStep (sites i))) := by
  rw [countdown_exact]
  have eq : (fun i => BagConfluenceEdits.Reflected.SelectedStep (sites i)) =
      (fun i => GroundBagConfluence.Step ((sites i).filterMap decode)) :=
    funext fun i => funext₂ fun s t => propext (BagConfluenceEdits.Reflected.decoded_step (sites i) s t)
  rw [eq]; rfl
end Reflected
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits.Phases
