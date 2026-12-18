module

public import Mettapedia.OSLF.MeTTaIL.ScopedCongruence

/-!
# When a premise can use its captures directly

Opening a contextual variable on every available binder recovers its
value. Applying it again to that spine under additional binders is
weakening. This gives a finite test at the actual addresses of a
premise, including the rest of a collection. The test only licenses
this substitution calculation. Other arguments still have their full
contextual meaning.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.ArgumentSpines

open Syntax Match RuleBinding CaptureBindingSpec Substitution

theorem spine (f : Frame) (bs : Bindings) (n d : Nat) :
    f.expressions bs d (captureSpine n d) = some (captureSpine n d) := by
  unfold captureSpine
  induction List.range n with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,Frame.expressions,Frame.expression,ih]; rfl

theorem weakening (ds : List TypeExpr) {d e : Nat} (arity : ds.length = d)
    (fits : d ≤ e) (outer : Nat) (t : Pattern) :
    (Passage.apply ds d (captureSpine d d) e (captureSpine d e) outer).act t = moveBVars d e t := by
  subst d
  let n := max outer (t.looseBVarRange - ds.length)
  have bounded : t.isWellScopedAt (ds.length + n) :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by unfold n; omega)
  have read := recoverValue?_captureSpine rfl bounded (dependencies := ds)
  rw [moveBVars,ite_eq_left fits]
  exact Option.bind_eq_some_iff.mpr ⟨_,read,instantiateValue?_captureSpine
    ⟨ds,n,t⟩ n e rfl fits bounded⟩

def sameMove (origin use : Nat) : Passage → Bool
  | .keep => origin == use
  | .move d e => origin == d && use == e
  | .apply ds d args e params _ =>
    origin == d && use == e && ds.length == d && decide (d ≤ e) &&
      args == captureSpine d d && params == captureSpine d e
  | .blocked => false

theorem apply (f : Frame) (bs : Bindings) (p : Passage) {origin use : Nat} (ok : sameMove origin use p)
    (v : Pattern) : (f.resolveUse bs p).act v = moveBVars origin use v := by
  cases p with
  | keep =>
    cases beq_iff_eq.mp ok
    simp [Frame.resolveUse,Passage.act,moveBVars,liftBVars_zero]
  | move d e =>
    obtain ⟨rfl,rfl⟩ := by simpa [sameMove] using ok
    rfl
  | apply ds d args e params outer =>
    simp only [sameMove,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,arity⟩,fits⟩,rfl⟩,rfl⟩ := ok
    rw [Frame.resolveUse,spine]
    exact weakening ds arity fits _ v
  | blocked => cases ok

def active (f : Frame) (sites : Pattern) (x : String) (path : List Nat) (d : Nat) :=
  sameMove ((captureDepth x 0 sites).getD d) d (f.forward 0 x path d)

variable {f : Frame} {sites : Pattern} {x : String} {path : List Nat} {d : Nat}

theorem moved (bs : Bindings) (ok : active f sites x path d) (v : Pattern) :
    (f.sending bs 0 x path d).act v =
      match captureDepth x 0 sites with
      | some n => moveBVars n d v
      | none => some v := by
  unfold Frame.sending
  rw [apply _ _ _ ok]
  cases captureDepth x 0 sites <;> simp [moveBVars,liftBVars_zero]

theorem spliced (bs : Bindings) (k : CollType) (ok : active f sites x path d) :
    f.rest 0 bs k path d (some x) = restSpliceMoved? sites bs d k (some x) := by
  rw [Frame.rest,restSpliceMoved?]
  cases bs.find? (·.1 == x) with
  | none => rfl
  | some p =>
    obtain ⟨_,v⟩ := p
    cases v <;> try rfl
    rename_i kind items rest
    cases rest <;> try rfl
    have how : (f.sending bs 0 x path d).act = fun v =>
        match captureDepth x 0 sites with
        | some n => moveBVars n d v
        | none => some v := funext (moved bs ok)
    rw [how]
    cases captureDepth x 0 sites with
    | some => rfl
    | none =>
      have same : items.mapM (m := Option) (fun v => some v) = some items := by
        induction items <;> simp only [List.mapM_nil,List.mapM_cons, *] <;> rfl
      simp [same]

abbrev Uses (f : Frame) (sites : Pattern) (os : List SpineOccurrence) :=
  ∀ o ∈ os, active f sites o.occurrence.name o.occurrence.path o.depth = true

mutual
theorem instantiate (bs : Bindings) : ∀ (path : List Nat) (d : Nat) (p : Pattern),
    Uses f sites (spineOccurrences (fun _ => 0) .left path d p) →
    f.instantiate 0 bs path d p = applyBindingsMoved? sites bs d p
  | path,d,.fvar x,h => by
    rw [Frame.instantiate,applyBindingsMoved?]
    cases bs.find? (·.1 == x) with
    | none => rfl
    | some a =>
      cases a
      rw [spineOccurrences] at h
      exact moved (x := x) (path := path) (d := d) bs (h _ List.mem_cons_self) _
  | _,_,.bvar _,_ => by rw [Frame.instantiate,applyBindingsMoved?]
  | path,d,.apply c ps,h => by
    rw [Frame.instantiate,applyBindingsMoved?]
    exact congrArg (Option.map (Pattern.apply c)) (arguments bs path d 0 ps h)
  | path,d,.lambda label p,h => by
    rw [Frame.instantiate,applyBindingsMoved?,instantiate bs _ _ p h]
  | path,d,.multiLambda n labels p,h => by
    rw [Frame.instantiate,applyBindingsMoved?,instantiate bs _ _ p h]
  | path,d,.subst p v,h => by
    rw [spineOccurrences] at h
    rw [Frame.instantiate,applyBindingsMoved?,
      instantiate bs _ _ p (fun o m => h o (List.mem_append.mpr (.inl m))),
      instantiate bs _ _ v (fun o m => h o (List.mem_append.mpr (.inr m)))]
    simp [Option.map_eq_bind]
  | path,d,.collection k ps rest,h => by
    rw [spineOccurrences] at h
    rw [Frame.instantiate,applyBindingsMoved?,arguments bs _ _ _ ps
      (fun o m => h o (List.mem_append.mpr (.inl m)))]
    have same : f.rest 0 bs k (path ++ [ps.length]) d rest = restSpliceMoved? sites bs d k rest := by
      cases rest with
      | none => rfl
      | some x =>
        exact spliced bs k (h _ (List.mem_append.mpr (.inr List.mem_cons_self)))
    rw [same]
    simp [Option.map_eq_bind]
termination_by structural _ _ p _ => p

theorem arguments (bs : Bindings) : ∀ (path : List Nat) (d i : Nat) (ps : List Pattern),
    Uses f sites (spineOccurrencesList (fun _ => 0) .left path d i ps) →
    f.arguments 0 bs path d i ps = applyBindingsMovedList? sites bs d ps
  | _,_,_,[],_ => by rw [Frame.arguments,applyBindingsMovedList?]
  | path,d,i,p::ps,h => by
    rw [spineOccurrencesList] at h
    rw [Frame.arguments,applyBindingsMovedList?,
      instantiate bs _ _ p (fun o m => h o (List.mem_append.mpr (.inl m))),
      arguments bs _ _ _ ps (fun o m => h o (List.mem_append.mpr (.inr m)))]
    simp [Option.map_eq_bind]
termination_by structural _ _ _ ps _ => ps
end

#print axioms instantiate

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.ArgumentSpines
