module

public import Mettapedia.GSLT.Control.SestoftReduction

/-! # The finite derivations of the seven natural semantics

The rules distinguish arguments evaluated before substitution, arguments
retained untouched, and neutral applications finished in one or two passes.
The proof shows that a finite derivation exists exactly when some bounded
unfolding of the independent equations returns. No bound is imposed on the
terms, traces, or derivations.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.Sestoft
open Mettapedia.OSLF.MeTTaIL Syntax Substitution
variable {E : Type}

inductive Derives (s : Bool) (event : Record E) : Reading → Pattern → List E → Pattern → Prop where
  | free {m} (x) : Derives s event m (.fvar x) [] (.fvar x)
  | bound {m} (i) : Derives s event m (.bvar i) [] (.bvar i)
  | ok {m} : Derives s event m (.apply "Ok" []) [] (.apply "Ok" [])
  | weak {m d b} (weak : m.underBinder = false) : Derives s event m (lam d b) [] (lam d b)
  | strong {m d b w b'} (strong : m.underBinder = true) (body : Derives s event m b w b') :
      Derives s event m (lam d b) w (lam d b')
  | lazyBeta {m f a d b x w v} (lazy_ : m.strictBeta = false)
      (fn : Derives s event m.subsidiary f x (lam d b)) (body : Derives s event m (instantiateBVar a b) w v) :
      Derives s event m (app s f a) (x ++ event d b a :: w) v
  | eagerBeta {m f a d b a' x y w v} (strict : m.strictBeta = true)
      (fn : Derives s event m.subsidiary f x (lam d b)) (arg : Derives s event m a y a')
      (body : Derives s event m (instantiateBVar a' b) w v) :
      Derives s event m (app s f a) (x ++ (y ++ event d b a' :: w)) v
  | neutralLazy {m f a x g} (lazy_ : m.finishArg = false)
      (fn : Derives s event m.subsidiary f x g) (neutral : abs? g = none) :
      Derives s event m (app s f a) x (app s g a)
  | neutralArg {m f a x y g a'} (one : m.finishHead = false) (strict : m.finishArg = true)
      (fn : Derives s event m.subsidiary f x g) (neutral : abs? g = none) (arg : Derives s event m a y a') :
      Derives s event m (app s f a) (x ++ y) (app s g a')
  | neutralBoth {m f a x y z g g' a'} (again : m.finishHead = true)
      (fn : Derives s event m.subsidiary f x g) (neutral : abs? g = none)
      (head : Derives s event m g y g') (arg : Derives s event m a z a') :
      Derives s event m (app s f a) (x ++ (y ++ z)) (app s g' a')

private theorem head_implies_arg {m : Reading} (yes : m.finishHead = true) : m.finishArg = true := by
  cases m <;> first | rfl | cases yes

private theorem eq_app (s : Bool) (event : Record E) (call : Calls E) (m : Reading) (f a) :
    equation s event call m (app s f a) = application s event call m f a := by cases s <;> rfl

private theorem resume_iff (r : Answer E) (k : Pattern → Answer E) (w : List E) (v : Pattern) :
    resume r k = some (w,v) ↔ ∃ x u y, r = some (x,u) ∧ k u = some (y,v) ∧ x ++ y = w := by
  cases r with
  | none => simp [resume]
  | some pair =>
    obtain ⟨x,u⟩ := pair
    cases h : k u with
    | none => simp [resume,h]
    | some second => obtain ⟨y,z⟩ := second; simp [resume,h,and_comm,and_left_comm]

private theorem body_sound {s : Bool} {event : Record E} {c : Calls E}
    (sound : ∀ m t w v, Term s t → c m t = some (w,v) → Derives s event m t w v)
    (cert : Admissible s c) (m : Reading) {t w v} (term : Term s t)
    (h : equation s event c m t = some (w,v)) : Derives s event m t w v := by
  cases term with
  | free | bound | ok => cases h; constructor
  | abs d bt =>
    simp only [equation,lam] at h
    split at h
    next strong =>
      obtain ⟨⟨ws,b⟩,got,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; exact .strong strong (sound _ _ _ _ bt got)
    next weak => cases h; exact .weak (by simpa using weak)
  | @apply f a ft at_ =>
    rw [eq_app] at h
    obtain ⟨x,g,z,fn,branch,rfl⟩ := (resume_iff ..).mp h
    dsimp only at branch
    have head := sound _ _ _ _ ft fn
    have gt := (cert _ _ _ _ ft fn).1
    cases viewed : abs? g with
    | some pair =>
      obtain ⟨d,b⟩ := pair
      rw [viewed] at branch
      obtain rfl := abs?_eq.mp viewed
      obtain ⟨y,a',ws,arg,body,rfl⟩ := (resume_iff ..).mp branch
      obtain ⟨⟨w',v'⟩,done_,eq⟩ := Option.map_eq_some_iff.mp body
      cases eq
      cases strict : m.strictBeta with
      | false =>
        simp only [Sestoft.optional,strict,Bool.false_eq_true,ite_false,inject,Option.some.injEq,Prod.mk.injEq] at arg
        obtain ⟨rfl,rfl⟩ := arg
        exact .lazyBeta strict head (sound _ _ _ _ (gt.body.substitute at_ 0) done_)
      | true =>
        have aRun : c m a = some (y,a') := by simpa [Sestoft.optional,strict] using arg
        have at' := (cert _ _ _ _ at_ aRun).1
        exact .eagerBeta strict head (sound _ _ _ _ at_ aRun) (sound _ _ _ _ (gt.body.substitute at' 0) done_)
    | none =>
      rw [viewed] at branch
      obtain ⟨y,g',ws,go,body,rfl⟩ := (resume_iff ..).mp branch
      obtain ⟨⟨w',a'⟩,arg,eq⟩ := Option.map_eq_some_iff.mp body
      cases eq
      cases again : m.finishHead with
      | true =>
        exact .neutralBoth again head viewed (sound _ _ _ _ gt (by simpa [Sestoft.optional,again] using go))
          (sound _ _ _ _ at_ (by simpa [Sestoft.optional,head_implies_arg again] using arg))
      | false =>
        obtain ⟨rfl,rfl⟩ := (by simpa [Sestoft.optional,again,inject] using go : [] = y ∧ g = g')
        cases strict : m.finishArg with
        | true => simpa using Derives.neutralArg again strict head viewed (sound _ _ _ _ at_ (by simpa [Sestoft.optional,strict] using arg))
        | false =>
          obtain ⟨rfl,rfl⟩ := (by simpa [Sestoft.optional,strict,inject] using arg : [] = w' ∧ a = a')
          simpa using Derives.neutralLazy strict head viewed

theorem evaluate_sound (s : Bool) (event : Record E) (n : Nat) (m : Reading) {t w v} (term : Term s t)
    (yes : evaluate s event n m t = some (w,v)) : Derives s event m t w v := by
  induction n generalizing m t w v with
  | zero => cases yes
  | succ n ih =>
    exact body_sound (fun mode _ _ _ typed read => ih mode typed read) (evaluate_admissible s event n) m term yes

private theorem later {P : Nat → Prop} (n : Nat) (f : ∀ k, n ≤ k → P (k+1)) :
    ∀ k, n+1 ≤ k → P k := by
  intro k le
  cases k with
  | zero => omega
  | succ k => exact f k (Nat.le_of_succ_le_succ le)

/-- One finite derivation fixes an answer and trace at every sufficiently
large unfolding depth. The bound is obtained from the derivation tree. -/
theorem Derives.stable {s : Bool} {event : Record E} {m t w v} (h : Derives s event m t w v) :
    ∃ n, ∀ k, n ≤ k → evaluate s event k m t = some (w,v) := by
  induction h with
  | free | bound | ok => exact ⟨1,later 0 (fun _ _ => rfl)⟩
  | weak weak => exact ⟨1,later 0 (fun _ _ => by simp [evaluate,equation,lam,weak,inject])⟩
  | strong strong _ ih =>
    obtain ⟨i,child⟩ := ih
    exact ⟨i+1,later i (fun k sufficient => by simp [evaluate,equation,lam,strong,child k sufficient])⟩
  | lazyBeta lazy_ _ _ fn step =>
    obtain ⟨i,one⟩ := fn
    obtain ⟨j,two⟩ := step
    refine ⟨max i j + 1,later _ (fun k enough => ?_)⟩
    simp [evaluate,eq_app,application,resume,one k (by omega),lam,abs?,Sestoft.optional,lazy_,inject,two k (by omega)]
  | eagerBeta strict _ _ _ fn arg step =>
    obtain ⟨i,one⟩ := fn
    obtain ⟨j,two⟩ := arg
    obtain ⟨q,three⟩ := step
    refine ⟨max i (max j q)+1,later _ (fun k enough => ?_)⟩
    simp [evaluate,eq_app,application,resume,one k (by omega),lam,abs?,Sestoft.optional,strict,two k (by omega),three k (by omega)]
  | @neutralLazy m f a x g lazy_ _ neutral fn =>
    obtain ⟨i,one⟩ := fn
    have head : m.finishHead = false := by cases m <;> first | rfl | cases lazy_
    refine ⟨i+1,later _ (fun k enough => ?_)⟩
    simp [evaluate,eq_app,application,resume,one k enough,neutral,Sestoft.optional,head,lazy_,inject]
  | neutralArg head strict _ neutral _ fn arg =>
    obtain ⟨i,one⟩ := fn
    obtain ⟨j,two⟩ := arg
    refine ⟨max i j+1,later _ (fun k enough => ?_)⟩
    simp [evaluate,eq_app,application,resume,one k (by omega),neutral,Sestoft.optional,head,strict,inject,two k (by omega)]
  | neutralBoth again _ neutral _ _ fn repeat_ arg =>
    obtain ⟨i,one⟩ := fn
    obtain ⟨j,two⟩ := repeat_
    obtain ⟨q,three⟩ := arg
    refine ⟨max i (max j q)+1,later _ (fun k enough => ?_)⟩
    simp [evaluate,eq_app,application,resume,one k (by omega),neutral,Sestoft.optional,again,head_implies_arg again,
      two k (by omega),three k (by omega)]

theorem derives_iff {s : Bool} {event : Record E} {m t w v} (term : Term s t) :
    Derives s event m t w v ↔ Returns s event m t w v := by
  constructor
  · intro h
    obtain ⟨k,sufficient⟩ := h.stable
    exact ⟨k,sufficient k (Nat.le_refl _)⟩
  · rintro ⟨n,yes⟩; exact evaluate_sound s event n m term yes

theorem Derives.unique {s : Bool} {event : Record E} {m t w w' v v'} (first : Derives s event m t w v)
    (second : Derives s event m t w' v') : w = w' ∧ v = v' := by
  obtain ⟨i,one⟩ := first.stable
  obtain ⟨j,two⟩ := second.stable
  have observed := (one (max i j) (Nat.le_max_left ..)).symm.trans (two (max i j) (Nat.le_max_right ..))
  exact Prod.mk.inj (Option.some.inj observed)

/-- A strategy's choices are independent of what a caller records at a beta step.
Replay the same derivation and relate the two histories occurrence by occurrence. -/
theorem Derives.replay {F : Type} {s : Bool} {from_ : Record E} (to_ : Record F)
    (rel : E → F → Prop) (agree : ∀ d b a, rel (from_ d b a) (to_ d b a)) {m t w v}
    (h : Derives s from_ m t w v) : ∃ z, Derives s to_ m t z v ∧ List.Forall₂ rel w z := by
  induction h with
  | free x => exact ⟨[],.free x,.nil⟩
  | bound i => exact ⟨[],.bound i,.nil⟩
  | ok => exact ⟨[],.ok,.nil⟩
  | weak weak => exact ⟨[],.weak weak,.nil⟩
  | strong strong _ body =>
    obtain ⟨w,h,r⟩ := body
    exact ⟨w,.strong strong h,r⟩
  | lazyBeta lazy_ _ _ fn body =>
    obtain ⟨x,hx,rx⟩ := fn
    obtain ⟨w,hw,rw⟩ := body
    exact ⟨_,.lazyBeta lazy_ hx hw,List.rel_append rx (.cons (agree ..) rw)⟩
  | eagerBeta strict _ _ _ fn arg body =>
    obtain ⟨x,hx,rx⟩ := fn
    obtain ⟨y,hy,ry⟩ := arg
    obtain ⟨w,hw,rw⟩ := body
    exact ⟨_,.eagerBeta strict hx hy hw,List.rel_append rx (List.rel_append ry (.cons (agree ..) rw))⟩
  | neutralLazy lazy_ _ neutral fn =>
    obtain ⟨x,hx,rx⟩ := fn
    exact ⟨_,.neutralLazy lazy_ hx neutral,rx⟩
  | neutralArg one strict _ neutral _ fn arg =>
    obtain ⟨x,hx,rx⟩ := fn
    obtain ⟨y,hy,ry⟩ := arg
    exact ⟨_,.neutralArg one strict hx neutral hy,List.rel_append rx ry⟩
  | neutralBoth again _ neutral _ _ fn head arg =>
    obtain ⟨x,hx,rx⟩ := fn
    obtain ⟨y,hy,ry⟩ := head
    obtain ⟨z,hz,rz⟩ := arg
    exact ⟨_,.neutralBoth again hx neutral hy hz,List.rel_append rx (List.rel_append ry rz)⟩

private theorem mapped_eq {F : Type} {f : E → F} {xs ys}
    (h : List.Forall₂ (fun x y => f x = y) xs ys) : xs.map f = ys := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h,ih]

/-- Every derivation for the projected observer lifts, even when the projection
forgets labels or sends multiple different beta steps to the same event. -/
theorem projected_iff {F : Type} (fine : Record E) (f : E → F) {s m t z v} :
    Derives s (fun d b a => f (fine d b a)) m t z v ↔
      ∃ w, Derives s fine m t w v ∧ w.map f = z := by
  constructor
  · intro h
    obtain ⟨w,derivation,rel⟩ := h.replay fine (fun y x => f x = y) (fun _ _ _ => rfl)
    exact ⟨w,derivation,mapped_eq rel.flip⟩
  · rintro ⟨w,h,rfl⟩
    obtain ⟨z,derivation,rel⟩ := h.replay (fun d b a => f (fine d b a)) (fun x y => f x = y) (fun _ _ _ => rfl)
    exact (mapped_eq rel).symm ▸ derivation

end Mettapedia.GSLT.Control.Sestoft
