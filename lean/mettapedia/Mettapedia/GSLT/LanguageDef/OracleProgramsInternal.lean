module

public import Mettapedia.GSLT.LanguageDef.OracleProgramsExecution

/-!
# Internal computation and open oracle controls

A recursive machine may take an internal step, perform an admitted call,
or finish. Its public transcript contains only external calls. A bounded
unfolding retains its residual on exhaustion, including after silent work.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.OraclePrograms.Internal

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open OracleExtension OracleRealization OracleTraces

universe u v w
variable {L : LanguageDef.Source} {lib : AdmittedLibrary L}

def Reply : Option (Request lib) → Type
  | none => Unit
  | some _ => Pattern

abbrev Machine (lib : AdmittedLibrary L) (A : Type u) (C : Type v) :=
  C → View (Option (Request lib)) Reply A C

variable {A : Type u} {C : Type v} {W : Type w}

/-- Erase internal unit-reply operations from a finite observed tree,
retaining the actual continuation of every public request. -/
def publicTree : Computation (Option (Request lib)) Reply A → Program lib A :=
  fold pure fun op k => match op with
    | none => k ()
    | some q => perform q k

theorem public_bind {B : Type*} (p : Computation (Option (Request lib)) Reply A)
    (k : A → Computation (Option (Request lib)) Reply B) :
    publicTree (bind p k) = bind (publicTree p) (fun a => publicTree (k a)) := by
  induction p with
  | mk shape children ih =>
    cases shape with
    | inl _ => rfl
    | inr op =>
      cases op with
      | none => exact ih ()
      | some q =>
        change perform q (fun r => publicTree (bind (children r) k)) =
          perform q (fun r => bind (publicTree (children r)) (fun a => publicTree (k a)))
        exact congrArg (perform q) (funext ih)

def bounded (see : Machine lib A C) (fuel : Nat) (c : C) := publicTree (unfold see fuel c)

/-- Successive observation budgets concatenate while retaining the current
world and the accumulated log. Real internal steps use no public receipt. -/
theorem split_budget (h : Handler lib W) (see : Machine lib A C) (first later : Nat) (c : C)
    (st : W × List (Receipt lib)) :
    execute h (bounded see (first+later) c) st = (execute h (bounded see first c) st).bind
      (fun (result,after) => execute h (publicTree (resume see later result)) after) := by
  rw [bounded,unfold_add,public_bind,execute_bind]
  rfl

/-- A public operation carries its receipt. A silent transition preserves
both the environment and the public log. -/
def system (see : Machine lib A C) (allows : Behavior lib W) : GSLT where
  Term := C × W × List (Receipt lib)
  equations := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  rewrites x y := match see x.1 with
    | .returned _ => False
    | .request none k => y.1 = k () ∧ y.2 = x.2
    | .request (some q) k => ∃ r : Pattern, y.1 = k r ∧ allows x.2.1 (q.record r) y.2.1 ∧ y.2.2 = q.record r :: x.2.2
  rewrites_resp_left := fun eq edge => eq ▸ ⟨_, edge, rfl⟩
  rewrites_resp_right := fun edge eq => eq ▸ edge

theorem forget_internal (see : Machine lib A C) {allows : Behavior lib W} {x y : (system see allows).Term}
    (path : (system see allows).MultiStep x y) : (OracleTraces.system allows).MultiStep x.2 y.2 := by
  induction path with
  | refl => exact .refl _
  | @step x u v edge rest ih =>
    cases observed : see x.1 with
    | returned => simp [GSLT.Step,system,observed] at edge
    | request op k =>
      cases op with
      | none =>
        have same : u.2 = x.2 := ((by simpa [GSLT.Step,system,observed] using edge) :
          u.1 = k () ∧ u.2 = x.2).2
        exact same ▸ ih
      | some q =>
        simp only [GSLT.Step,system,observed] at edge
        obtain ⟨r,_,allowed,logEq⟩ := edge
        exact .step ⟨q.record r,allowed,logEq⟩ ih

def AtBoundary (see : Machine lib A C) : A ⊕ C → C → Prop
  | .inl answer,d => see d = .returned answer
  | .inr residual,d => d = residual

theorem bounded_sound (h : Handler lib W) {allows : Behavior lib W}
    (sound : ∀ w e v, h e.declaration e.arguments w = some (e.result,v) → allows w e v)
    (see : Machine lib A C) (fuel : Nat) (c : C) (w v : W) (log log' : List (Receipt lib)) (out : A ⊕ C)
    (ok : execute h (bounded see fuel c) (w,log) = some (out,(v,log'))) :
    ∃ d, AtBoundary see out d ∧ (system see allows).MultiStep (c,w,log) (d,v,log') := by
  induction fuel generalizing c w log with
  | zero =>
    change some (Sum.inr c,(w,log)) = some (out,(v,log')) at ok
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok) |>.imp_right Prod.mk.inj
    exact ⟨c,rfl,.refl _⟩
  | succ n ih =>
    cases layer : see c with
    | returned a =>
      have same : (Sum.inl a,(w,log)) = (out,(v,log')) := by
        apply Option.some.inj; simpa only [bounded,unfold,layer,publicTree,fold_pure,execute_pure] using ok
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
      exact ⟨c,layer,.refl _⟩
    | request op k =>
      cases op with
      | none =>
        have done : execute h (bounded see n (k ())) (w,log) = some (out,(v,log')) := by
          simpa only [bounded,unfold,layer,publicTree,fold_perform] using ok
        obtain ⟨d,finished,path⟩ := ih _ _ _ done
        refine ⟨d,finished,@GSLT.MultiStep.step (system see allows) (c,w,log) (k (),w,log) _ ?_ path⟩
        simp [GSLT.Step,system,layer]
      | some q =>
        have run : invoke h q (fun r => execute h (bounded see n (k r))) (w,log) = some (out,(v,log')) := by
          simp only [bounded,unfold,layer,publicTree,fold_perform] at ok
          exact ok
        cases answer : h q.op q.args w with
        | none => simp [invoke,answer] at run
        | some pair =>
          obtain ⟨r,w'⟩ := pair
          obtain ⟨d,finished,path⟩ := ih (k r) w' (q.record r :: log) (by simpa [invoke,answer] using run)
          refine ⟨d,finished,@GSLT.MultiStep.step (system see allows) (c,w,log) (k r,w',q.record r :: log) _ ?_ path⟩
          simp only [GSLT.Step,system,layer]
          exact ⟨r,rfl,sound w (q.record r) w' answer,rfl⟩


/-- Each authorized finite path appears exactly at some budget with its
last control still open. Completeness is a property of the supplied handler. -/
theorem prefix_at_some_budget (h : Handler lib W) {allows : Behavior lib W}
    (complete : ∀ w e v, allows w e v → h e.declaration e.arguments w = some (e.result,v))
    (see : Machine lib A C) {x y : (system see allows).Term}
    (path : (system see allows).MultiStep x y) :
    ∃ n, execute h (bounded see n x.1) x.2 = some (.inr y.1,y.2) := by
  induction path with
  | refl => exact ⟨0,rfl⟩
  | @step x mid last edge _ ih =>
    obtain ⟨n,ran⟩ := ih
    obtain ⟨c,w,log⟩ := x
    obtain ⟨d,v,log'⟩ := mid
    change execute h (bounded see n d) (v,log') = _ at ran
    refine ⟨n+1,?_⟩
    cases layer : see c with
    | returned a => simp [GSLT.Step,system,layer] at edge
    | request op k =>
      cases op with
      | none =>
        simp only [GSLT.Step,system,layer,Prod.mk.injEq] at edge
        obtain ⟨rfl,rfl,rfl⟩ := edge
        simpa only [bounded,unfold,layer,publicTree,fold_perform] using ran
      | some q =>
        simp only [GSLT.Step,system,layer] at edge
        obtain ⟨r,rfl,allowed,rfl⟩ := edge
        have answer := complete w (q.record r) v allowed
        change h q.op q.args w = some (r,v) at answer
        simp only [bounded,unfold,layer,publicTree,fold_perform]
        change invoke h q (fun t => execute h (bounded see n (k t))) (w,log) = _
        simpa only [invoke,answer] using ran

/-- Positive termination of an unbounded machine is witnessed by a finite budget,
even if there are arbitrarily long silent runs on other initial controls. -/
theorem eventual_return_iff (h : Handler lib W) {allows : Behavior lib W}
    (meets : ∀ w e v, h e.declaration e.arguments w = some (e.result,v) ↔ allows w e v)
    (see : Machine lib A C) (c : C) (a : A) (w v : W) (log log' : List (Receipt lib)) :
    (∃ n, execute h (bounded see n c) (w,log) = some (.inl a,(v,log'))) ↔
      ∃ d, see d = .returned a ∧ (system see allows).MultiStep (c,w,log) (d,v,log') := by
  constructor
  · rintro ⟨n,ok⟩
    exact bounded_sound h (fun s e t => (meets s e t).mp) see n c w v log log' (.inl a) ok
  · rintro ⟨d,stopped,path⟩
    obtain ⟨n,ran⟩ := prefix_at_some_budget h (fun s e t => (meets s e t).mpr) see path
    change execute h (bounded see n c) (w,log) = some (.inr d,(v,log')) at ran
    refine ⟨n+1,?_⟩
    rw [split_budget,ran]
    simp only [Option.bind_some, resume, unfold, stopped, publicTree, fold_pure, execute_pure]

end Mettapedia.GSLT.LanguageDef.OraclePrograms.Internal
