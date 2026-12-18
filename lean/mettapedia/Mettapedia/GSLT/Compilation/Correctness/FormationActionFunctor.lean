module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionDiagonals

/-!
# The partial action of signature maps on checked receipts
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open _root_.CategoryTheory
open Mettapedia.TypeTheory.JudgmentDerivation (SignatureMap Derivation)
open Mettapedia.TypeTheory
open Judgments.Meaning (Instance)
open Patterns.Closed (Checked)

variable {P Q R : Stage}

namespace Arrow

theorem unit_left (f : Arrow P Q) : (identity P).comp f = f := Category.id_comp (X := P) (Y := Q) f

theorem unit_right (f : Arrow P Q) : f.comp (identity Q) = f := Category.comp_id (X := P) (Y := Q) f

theorem keepsIdentity {q : P.goal} (r : P.source.Rule q) : (identity P).keeps r := by
  rcases r with pos | ⟨i,u⟩
  · rfl
  · apply ((identity P).checked_iff (r := P.rules.get i) (a := u.assign) u.conditions).mp
    change ∀ c ∈ checks (inference .id (P.rules.get i)), Satisfied P (assignment .id u.assign) c
    erw [inference_id,assignment_id]
    exact u.conditions

def includeIdentity (P : Stage) : SignatureMap P.source (identity P).domain where
  judgment := id
  rule r := ⟨r,keepsIdentity _⟩
  position _ := id
  hypothesis _ _ := rfl

theorem all_proofs {q : P.goal} (d : Derivation P.source q) :
    HEq ((identity P).push.translate ((includeIdentity P).translate d)) d := by
  apply HEq.trans (identity_action ((includeIdentity P).translate d))
  apply heq_of_eq
  erw [JudgmentPresentationTransport.translate_comp]
  exact JudgmentPresentationTransport.translate_identity d

theorem all_receipts {q : P.goal} {c : P.receipt} (seen : P.replay c q) :
    (identity P).enabled c := by
  induction c using forward.induct (P := P) generalizing q with
  | case1 => rw [enabled]
  | case2 i a k cs ih =>
    obtain ⟨hi,u,rfl,_⟩ := Replay.entered (test := P.tests) (q := q)
      (ds := P.heads) (rs := P.rules) seen
    obtain ⟨_,v,_,kids⟩ := Replay.selected (test := P.tests) (q := q)
      (ds := P.heads) (rs := P.rules) seen
    erw [enabled,List.getElem?_eq_getElem hi]
    refine Bool.and_eq_true_iff.mpr ⟨keepsIdentity (P := P) (q := q) (.inr ⟨⟨i,hi⟩,u⟩),
      List.all_eq_true.mpr ?_⟩
    intro x member
    have aligned := Replay.ordered kids
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    exact ih _ member (aligned.get j.isLt (j.isLt.trans_eq aligned.length_eq))

end Arrow

/-- Schedulers are normalized to zero in the stored proof. Validation
requires an actual counter at which that same proof replays. -/
structure Certified (P : Stage) where
  context : List TypeExpr
  goal : P.goal
  width : goal.vars = context.length
  proof : P.receipt
  sorted : Checked P.program .empty context proof
  normalized : (Arrow.identity P).forward 0 proof = proof
  replay : ∃ n, P.replay ((Arrow.identity P).forward n proof) goal

namespace Certified

@[ext] theorem ext {x y : Certified P} (ctx : x.context = y.context)
    (q : x.goal = y.goal) (p : x.proof = y.proof) : x = y := by
  cases x
  cases y
  cases ctx
  cases q
  cases p
  rfl

open Arrow (identity unit_left unit_right)

def ofReceipt (Γ : List TypeExpr) (q : P.goal) (c : P.receipt)
    (size : q.vars = Γ.length) (typed : Checked P.program .empty Γ c) (seen : P.replay c q) :
    Certified P where
  context := Γ
  goal := q
  width := size
  proof := (identity P).forward 0 c
  sorted := by
    have ok := (identity P).typed_tree 0 typed
    have same : (identity P).sort = id := funext LanguageDef.mapTypeExpr_id
    rw [same,List.map_id] at ok
    exact ok
  normalized := by rw [Arrow.forward_comp,unit_left]
  replay := by
    obtain ⟨n,ok⟩ := ((identity P).replay_iff seen).mpr (Arrow.all_receipts seen)
    rw [Arrow.goal_id] at ok
    exact ⟨n,by rw [Arrow.forward_comp,unit_left]; exact ok⟩

theorem present (x : Certified P) : (identity P).enabled x.proof := by
  obtain ⟨n,ok⟩ := x.replay
  have yes := Arrow.all_receipts ok
  have enabled := ((identity P).enabled_comp (identity P) 0 _).mp
    (by rw [unit_left]; exact yes)
  have again := enabled.2
  rw [Arrow.forward_comp,unit_left,x.normalized] at again
  exact again

variable (f : Arrow P Q) (g : Arrow Q R) (x : Certified P)

def image (pass : f.enabled x.proof) : Certified Q where
  context := x.context.map f.sort
  goal := f.goal x.goal
  width := x.width.trans (List.length_map _).symm
  proof := f.forward 0 x.proof
  sorted := f.typed_tree 0 x.sorted
  normalized := by rw [Arrow.forward_comp,unit_right]
  replay := by
    obtain ⟨n,ok⟩ := x.replay
    have next := ((identity P).enabled_comp f n _).mp (by rw [unit_left]; exact pass)
    obtain ⟨m,ran⟩ := (f.replay_iff ok).mpr next.2
    rw [Arrow.forward_comp,unit_left] at ran
    exact ⟨m,by rw [Arrow.forward_comp,unit_right]; exact ran⟩

def move : Option (Certified Q) :=
  if h : f.enabled x.proof then some (x.image f h) else none

theorem move_id : x.move (identity P) = some x := by
  rw [move,dite_eq_left x.present]
  apply congrArg some
  refine ext ?_ (Arrow.goal_id x.goal) x.normalized
  change x.context.map (identity P).sort = _
  rw [show (identity P).sort = id from funext LanguageDef.mapTypeExpr_id,List.map_id]

theorem move_comp : x.move (f.comp g) = (x.move f).bind (move g) := by
  by_cases kept : f.enabled x.proof
  · rw [move,move,dite_eq_left kept,Option.bind_some,move]
    by_cases next : g.enabled (f.forward 0 x.proof)
    · erw [dite_eq_left ((f.enabled_comp g 0 _).mpr ⟨kept,next⟩),dite_eq_left next]
      apply congrArg some
      refine ext ?_ (f.goal_comp g x.goal) (f.forward_comp g 0 0 x.proof).symm
      change x.context.map (f.comp g).sort = (x.context.map f.sort).map g.sort
      rw [List.map_map]
      exact List.map_congr_left fun A _ => LanguageDef.mapTypeExpr_comp _ _ _
    · have failed := fun h => next (((f.enabled_comp g 0 _).mp h).2)
      erw [dite_eq_right failed,dite_eq_right next]
  · have failed := fun h => kept (((f.enabled_comp g 0 _).mp h).1)
    rw [move,move,dite_eq_right failed,dite_eq_right kept]
    rfl

theorem move_iff : (x.move f).isSome ↔
    ∃ n, Q.replay (f.forward n x.proof) (f.goal x.goal) := by
  obtain ⟨m,known⟩ := x.replay
  have equivalent := f.replay_iff known
  have domain := (identity P).enabled_comp f m x.proof
  simp only [Arrow.forward_comp,unit_left] at equivalent domain
  rw [and_iff_right x.present] at domain
  rw [equivalent,← domain]
  unfold move
  by_cases ok : f.enabled x.proof <;> simp [ok]

theorem ofReceipt_iff (Γ : List TypeExpr) (q : P.goal) (c : P.receipt)
    (size : q.vars = Γ.length) (typed : Checked P.program .empty Γ c) (seen : P.replay c q) :
    ((ofReceipt Γ q c size typed seen).move f).isSome ↔ ∃ n, f.check q c n := by
  rw [move_iff]
  simp only [ofReceipt,Arrow.forward_comp,unit_left,Arrow.check,seen,Bool.true_and]

end Certified

/-- A partial proof action represented by functions preserving failure.
The extra point records a collapsed, actually used inequality. -/
def proofs : Stage ⥤ Type where
  obj P := Option (Certified P)
  map f := TypeCat.ofHom fun x => x.bind (Certified.move f)
  map_id P := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    cases x with
    | none => rfl
    | some x => exact x.move_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    cases x with
    | none => rfl
    | some x => exact x.move_comp f g

#print axioms Arrow.all_proofs
#print axioms Arrow.all_receipts
#print axioms Certified.move_comp
#print axioms Certified.ofReceipt_iff
#print axioms proofs

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
