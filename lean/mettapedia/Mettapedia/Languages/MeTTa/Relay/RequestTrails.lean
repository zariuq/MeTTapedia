module

public import Mettapedia.Languages.MeTTa.Relay.RequestPublication
public import Mettapedia.Languages.MeTTa.Relay.MaterialOccurrence

/-!
# One selected path rather than all alternatives

A trail carries a reason at each reply. A finite menu uses an
occurrence witness, not membership as a proposition. Other families
of replies need not be enumerable. The two directions of policy
checking have different hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths

open Handler
variable {Q A : Type} {R : Q → Type}

abbrev Evidence (R : Q → Type) := (q : Q) → R q → Type

variable (E : Evidence R)

def Trail : Program Q R A → Type
  | .ret _ => Unit
  | .fail => Empty
  | .choose p q => Trail p ⊕ Trail q
  | .ask q k => Σ r : R q, E q r × Trail (k r)

def trace : (p : Program Q R A) → Trail E p → Row R A
  | .ret a,_ => ([],a)
  | .fail,t => (show Empty from t).elim
  | .choose p q,t => Sum.elim (trace p) (trace q) t
  | .ask q k,t => record q t.1 (trace (k t.1) t.2.2)

def along {P : A → Type} : (p : Program Q R A) → AllResults.Reasons P p →
    (t : Trail E p) → P (trace E p t).2
  | .ret _,h,_ => h
  | .fail,_,t => (show Empty from t).elim
  | .choose p q,h,t =>
    match
        (show Trail E p ⊕ Trail E q from t) with
    | .inl a => along p h.1 a
    | .inr b => along q h.2 b
  | .ask _ k,h,t => along (k t.1) (h t.1) t.2.2

def liftTest {P : A → Type} (all : ∀ q r, E q r) :
    (p : Program Q R A) → ((t : Trail E p) → P (trace E p t).2) → AllResults.Reasons P p
  | .ret _,test => test ()
  | .fail,_ => ()
  | .choose p q,test =>
    (liftTest all p (fun t => test (.inl t)),liftTest all q (fun t => test (.inr t)))
  | .ask q k,test => fun r => liftTest all (k r) (fun t => test ⟨r,all q r,t⟩)

theorem lift_along {P : A → Type} (all : ∀ q r, E q r)
    (p : Program Q R A) (h : AllResults.Reasons P p) :
    liftTest E all p (along E p h) = h := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => exact Prod.ext (ip h.1) (iq h.2)
  | ask q k ih => exact funext fun r => ih r (h r)

def canonical (all : ∀ q r, E q r) : (p : Program Q R A) → Trail E p → Trail E p
  | .ret _,t => t
  | .fail,t => (show Empty from t).elim
  | .choose p q,t => Sum.map (canonical all p) (canonical all q) t
  | .ask q k,t => ⟨t.1,all q t.1,canonical all (k t.1) t.2.2⟩

theorem same_trace (all : ∀ q r, E q r) (p : Program Q R A) (t : Trail E p) :
    trace E p (canonical E all p t) = trace E p t := by
  induction p with
  | ret => rfl
  | fail => exact (show Empty from t).elim
  | choose p q ip iq =>
    change Trail E p ⊕ Trail E q at t
    cases t with
    | inl a => exact ip a
    | inr b => exact iq b
  | ask q k ih =>
    exact congrArg (record q t.1) (ih t.1 t.2.2)

theorem along_lift {P : A → Type} (all : ∀ q r, E q r)
    (p : Program Q R A) (test : (t : Trail E p) → P (trace E p t).2) (t : Trail E p) :
    HEq (along E p (liftTest E all p test) t) (test (canonical E all p t)) := by
  induction p with
  | ret a => cases (show Unit from t); exact HEq.rfl
  | fail => exact (show Empty from t).elim
  | choose p q ip iq =>
    change Trail E p ⊕ Trail E q at t
    cases t with
    | inl a => exact ip (fun x => test (.inl x)) a
    | inr b => exact iq (fun x => test (.inr x)) b
  | ask q k ih =>
    exact ih t.1 (fun t' => test ⟨t.1,all q t.1,t'⟩) t.2.2

/-- A proof per reply is exactly a proof per trail that does not
distinguish the choice of evidence for the same replies. There is
no assumption that the proof family has at most one inhabitant. -/
theorem along_iff {P : A → Type} (all : ∀ q r, E q r)
    (p : Program Q R A) (test : (t : Trail E p) → P (trace E p t).2) :
    (∃ h : AllResults.Reasons P p, along E p h = test) ↔
      ∀ t, HEq (test t) (test (canonical E all p t)) := by
  constructor
  · rintro ⟨h,rfl⟩ t
    have read := along_lift E all p (along E p h) t
    rw [lift_along] at read
    exact read
  · intro respect
    refine ⟨liftTest E all p test,?_⟩
    funext t
    exact eq_of_heq ((along_lift E all p test t).trans (respect t).symm)

theorem canonical_twice (all : ∀ q r, E q r) (p : Program Q R A) (t : Trail E p) :
    canonical E all p (canonical E all p t) = canonical E all p t := by
  induction p with
  | ret => rfl
  | fail => exact (show Empty from t).elim
  | choose p q ip iq =>
    change Trail E p ⊕ Trail E q at t
    cases t with
    | inl a => exact congrArg Sum.inl (ip a)
    | inr b => exact congrArg Sum.inr (iq b)
  | ask q k ih =>
    exact congrArg (fun u => (⟨t.1,all q t.1,u⟩ : Σ r, E q r × Trail E (k r))) (ih t.1 t.2.2)

theorem respects_fibres {P : A → Type} (all : ∀ q r, E q r)
    (p : Program Q R A) (test : (t : Trail E p) → P (trace E p t).2) :
    (∃ h : AllResults.Reasons P p, along E p h = test) ↔
      ∀ t u, canonical E all p t = canonical E all p u → HEq (test t) (test u) := by
  rw [along_iff E all]
  constructor
  · intro respect t u same
    have mid : HEq (test (canonical E all p t)) (test (canonical E all p u)) :=
      by rw [same]
    exact (respect t).trans (mid.trans (respect u).symm)
  · intro equal t
    exact equal _ _ (canonical_twice E all p t).symm

variable (menu : Menu R)

/-- For finite choices the witness names a position in the actual
menu, not just a reply that happens to occur in it. -/
def Listed : Evidence R := fun q r => MaterialOccurrence.Position r (menu q)

def select : {p : Program Q R A} → Visit menu p → Trail (Listed menu) p
  | _,.ret _ => ()
  | _,.left d => Sum.inl (select d)
  | _,.right d => Sum.inr (select d)
  | _,.ask (q := q) i d =>
    ⟨(menu q).get i,⟨i.val,List.getElem?_eq_getElem i.isLt⟩,select d⟩

theorem select_injective {p : Program Q R A} :
    Function.Injective (select menu (p := p)) := by
  intro d
  induction d with
  | ret a => intro e _; cases e; rfl
  | left d ih =>
    intro e eq
    cases e with
    | left f => exact congrArg Visit.left (ih (Sum.inl.inj eq))
    | right f => cases eq
  | right d ih =>
    intro e eq
    cases e with
    | left f => cases eq
    | right f => exact congrArg Visit.right (ih (Sum.inr.inj eq))
  | @ask q k i d ih =>
    intro e eq
    cases e with
    | ask j f =>
      have same : i = j := Fin.ext
        (congrArg (fun t : Trail (Listed menu) (.ask q k) => t.2.1.val) eq)
      subst j
      exact congrArg (Visit.ask i) (ih (Prod.mk.inj (eq_of_heq (Sigma.mk.inj eq).2)).2)

theorem select_surjective (p : Program Q R A) :
    Function.Surjective (select menu (p := p)) := by
  induction p with
  | ret a => exact fun _ => ⟨.ret _,rfl⟩
  | fail => intro t; exact (show Empty from t).elim
  | choose p q ip iq =>
    intro t
    change Trail (Listed menu) p ⊕ Trail (Listed menu) q at t
    cases t with
    | inl a => obtain ⟨d,rfl⟩ := ip a; exact ⟨.left d,rfl⟩
    | inr b => obtain ⟨d,rfl⟩ := iq b; exact ⟨.right d,rfl⟩
  | ask q k ih =>
    rintro ⟨r,⟨i,h⟩,t⟩
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨d,rfl⟩ := ih _ t
    exact ⟨.ask ⟨i,bound⟩ d,rfl⟩

theorem trace_select {p : Program Q R A} (v : Visit menu p) :
    trace (Listed menu) p (select menu v) = row menu v := by
  induction v with
  | ret => rfl
  | left _ ih | right _ ih => exact ih
  | ask i _ ih => exact congrArg (record _ ((menu _).get i)) ih

noncomputable def index (p : Program Q R A) :
    Fin (table menu p).length ≃ Trail (Listed menu) p :=
  (positions menu p).trans
    (Equiv.ofBijective _ ⟨select_injective menu,select_surjective menu p⟩)

theorem at_index (p : Program Q R A) (i : Fin (table menu p).length) :
    trace (Listed menu) p (index menu p i) = (table menu p).get i :=
  (trace_select menu (visitAt menu p i)).trans (at_iff menu p i)

namespace TwoGrounds

def reports : Menu (Q := Nat) (fun _ => Bool) := fun _ => [true,true,false]

def one : Program Nat (fun _ => Bool) Bool :=
  .ask 0 (fun r => .ret r)

def original (t : Trail (Listed reports) one) :
    MaterialOccurrence.Position (trace (Listed reports) one t).2 (reports 0) := t.2.1

def atFirst : Trail (Listed reports) one := ⟨true,⟨0,rfl⟩,()⟩
def atSecond : Trail (Listed reports) one := ⟨true,⟨1,rfl⟩,()⟩

theorem same_report : trace (Listed reports) one atFirst =
    trace (Listed reports) one atSecond := by
  simp [trace,one,atFirst,atSecond]

theorem no_reply_only_reason :
    ¬ ∃ h : AllResults.Reasons (fun v => MaterialOccurrence.Position v (reports 0)) one,
       along (Listed reports) one h = original := by
  rintro ⟨h,same⟩
  have l : (h true).val = 0 := congrArg Subtype.val (congrFun same atFirst)
  have r : (h true).val = 1 := congrArg Subtype.val (congrFun same atSecond)
  exact Nat.zero_ne_one (l.symm.trans r)

end TwoGrounds

open Mettapedia.GSLT.Causality.ResourceInteraction

variable {X J : Type} (use : Use R X)

abbrev Guided := Perform use (A := A) (fun q r => Nonempty (E q r))

theorem guided_iff (p : Program Q R A) (M N : Multiset X) (u : Row R A) :
    Guided E use p M u N ↔
      (∃ t : Trail E p, trace E p t = u) ∧ Request.Runs (requests use u.1) M N := by
  constructor
  · intro j
    induction j with
    | done a M => exact ⟨⟨(),rfl⟩,rfl⟩
    | left _ ih =>
      obtain ⟨⟨t,rfl⟩,run⟩ := ih
      exact ⟨⟨.inl t,rfl⟩,run⟩
    | right _ ih =>
      obtain ⟨⟨t,rfl⟩,run⟩ := ih
      exact ⟨⟨.inr t,rfl⟩,run⟩
    | ask r allow step _ ih =>
      obtain ⟨⟨t,rfl⟩,run⟩ := ih
      obtain ⟨e⟩ := allow
      exact ⟨⟨⟨r,e,t⟩,rfl⟩,_,step,run⟩
  · rintro ⟨⟨t,rfl⟩,run⟩
    induction p generalizing M with
    | ret a =>
      change N = M at run
      exact run.symm ▸ Perform.done a M
    | fail => exact (show Empty from t).elim
    | choose p q ip iq =>
      change Trail E p ⊕ Trail E q at t
      cases t with
      | inl a => exact .left (ip _ a run)
      | inr b => exact .right (iq _ b run)
    | ask q k ih =>
      obtain ⟨U,step,more⟩ := run
      exact .ask t.1 ⟨t.2.1⟩ step (ih _ _ t.2.2 more)

variable [DecidableEq X] (clients : J → Program Q R A)
  (ready : J → X) (send : J → A → X)

def guided : System X :=
  machine use ready (F := fun j => Trail E (clients j))
    (fun j => trace E (clients j)) (fun j _ => send j)

theorem guided_firing (M N : Multiset X) :
    (guided E use clients ready send).theory.rewrites M N ↔
      ∃ (j : J) (u : Row R A) (U V : Multiset X),
       M = {ready j} + U ∧ Guided E use (clients j) U u V ∧ N = {send j u.2} + V := by
  have law := machine_iff use ready (F := fun j => Trail E (clients j))
    (fun j => trace E (clients j)) (fun j _ => send j)
  constructor
  · rintro ⟨j,t,step⟩
    obtain ⟨U,V,input,run,output⟩ := (law j t M N).mp step
    exact ⟨j,trace E (clients j) t,U,V,input,
      (guided_iff _ _ _ _ _ _).mpr ⟨⟨t,rfl⟩,run⟩,output⟩
  · rintro ⟨j,u,U,V,input,ok,output⟩
    obtain ⟨⟨t,rfl⟩,run⟩ := (guided_iff _ _ _ _ _ _).mp ok
    exact ⟨j,t,(law j t M N).mpr ⟨U,V,input,run,output⟩⟩

theorem finite_firing (M N : Multiset X) :
    (guided (Listed menu) use clients ready send).theory.rewrites M N ↔
    (live menu use clients ready (fun j _ => send j)).theory.rewrites M N := by
  rw [guided_firing,firing_iff]
  constructor
  · rintro ⟨j,u,U,V,input,ok,output⟩
    obtain ⟨⟨t,rfl⟩,run⟩ := (guided_iff _ _ _ _ _ _).mp ok
    obtain ⟨i,rfl⟩ := (index menu (clients j)).surjective t
    rw [at_index] at run output
    exact ⟨j,i,U,V,input,(journey_iff _ _ _ _ _ _).mpr ⟨List.get_mem _ _,run⟩,output⟩
  · rintro ⟨j,i,U,V,input,ok,output⟩
    have run := (journey_iff _ _ _ _ _ _).mp ok
    exact ⟨j,_,U,V,input,(guided_iff _ _ _ _ _ _).mpr
      ⟨⟨_,at_index menu _ i⟩,run.2⟩,output⟩

end Mettapedia.Languages.MeTTa.Relay.RequestPaths
