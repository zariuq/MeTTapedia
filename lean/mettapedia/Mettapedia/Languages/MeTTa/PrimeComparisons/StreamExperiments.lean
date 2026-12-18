module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Stream.Joined
public import Mettapedia.Computability.ContextualExperiments
public import Mettapedia.Coalgebra.ComputationalTrinity
public import Mathlib.CategoryTheory.Yoneda

/-!
# Finite interactions with the declared stream equations

The only operation offered is one clock tick. The client can reindex its
whole input environment and choose a different position in it each time.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.StreamExperiments
open _root_.CategoryTheory Mettapedia.Computability ComputationalTrinity
open ContextualExperiments
open Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Stream

def tail : StreamExpr → StreamExpr
  | .numbersFrom n => .numbersFrom (n+1)
  | .scons _ s => s

theorem tick (p : StreamExpr) (k : Nat) : (tail p).observe k = p.observe (k+1) := by
  cases p <;> rfl

abbrev streams : Face (Type) := yoneda.obj StreamExpr
def step : streams ⟶ streams := yoneda.map (TypeCat.ofHom tail)
def readout : streams ⟶ yoneda.obj (Nat → Nat) :=
  yoneda.map (TypeCat.ofHom StreamExpr.observe)

variable {a : (Type)ᵒᵖ}
abbrev atInput (s : streams.obj a) (i : a.unop) :=
  (show a.unop ⟶ StreamExpr from s) i

abbrev clock : Interface streams where
  Request a b := a.unop × (a ⟶ b)
  Label := Nat
  act r s := some [((atInput s r.1).observe 0, streams.map r.2 (step.app _ s))]

abbrev quiet : Tests streams := fun _ _ => False

theorem advance (x y : streams.obj a) (h : readout.app a x = readout.app a y) :
    readout.app a (step.app a x) = readout.app a (step.app a y) := by
  apply ConcreteCategory.hom_ext
  intro i
  funext k
  change (tail (atInput x i)).observe k = (tail (atInput y i)).observe k
  rw [tick, tick]
  exact congrArg (fun g : a.unop ⟶ (Nat → Nat) => g i (k+1)) h

theorem suffices_for_clock : Supports clock quiet readout where
  now _ _ bad := bad.elim
  offer := by
    intro a b r x y h
    have e := congrArg (fun g : a.unop ⟶ (Nat → Nat) => g r.1 0) h
    exact congrArg (fun n => some [n]) e
  next := by
    intro a b r i x y h
    cases i with
    | zero =>
      have e := congrArg (fun g : a.unop ⟶ (Nat → Nat) => r.2.unop ≫ g) (advance x y h)
      exact congrArg some e
    | succ i => rfl

theorem exact (s t : streams.obj a) :
    kernel clock quiet a s t ↔ readout.app a s = readout.app a t := by
  refine ⟨fun h => ?_, greatest _ _ suffices_for_clock⟩
  apply ConcreteCategory.hom_ext
  intro i
  funext k
  change (atInput s i).observe k = (atInput t i).observe k
  induction k generalizing s t with
  | zero =>
    have e := menu_eq h (b := a) (i, 𝟙 a)
    exact (List.cons.inj (Option.some.inj e)).1
  | succ k ih =>
    rw [← tick, ← tick]
    exact ih (step.app a s) (step.app a t)
      (child_eq h (b := a) (i, 𝟙 a) 0 rfl rfl)

open Mettapedia.Logic.HOL.Embedding ZFSetTraceProducts
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation
universe u

/-- This comparison needs no inaccessible cardinal. The additional
comparison with the typed universe interpretation below does. -/
theorem graph_iff (p q : StreamExpr) :
    direct.{u} p = direct q ↔ p.observe = q.observe := by
  constructor
  · intro h
    funext k
    have read := congrArg (fun z => natOf (traceApp z (numeral k))) h
    unfold direct at read
    rw [traceApp_graph_beta _ (numeral_mem_omega _), traceApp_graph_beta _ (numeral_mem_omega _),
      natOf_numeral, natOf_numeral, natOf_numeral] at read
    exact read
  · intro h
    unfold direct
    rw [h]

theorem model_iff (h : ZFSetUniverseClosure.CofinalInaccessibles.{u})
    (s t : streams.obj a) :
    kernel clock quiet a s t ↔
      ∀ i, meaning h (typing (atInput s i)) = meaning h (typing (atInput t i)) := by
  simp only [StreamExperiments.exact, meaning_typing, graph_iff]
  exact ⟨fun e i => congrArg (fun g : a.unop ⟶ (Nat → Nat) => g i) e,
    fun eq => ConcreteCategory.hom_ext _ _ eq⟩

theorem cons_congruent (n : Nat) (s t : StreamExpr) :
    direct.{u} (.scons n s) = direct (.scons n t) ↔ direct.{u} s = direct t := by
  rw [graph_iff, graph_iff]
  constructor
  · exact fun h => funext fun i => congrFun h (i+1)
  · intro h
    funext k
    cases k with
    | zero => rfl
    | succ i => exact congrFun h i

theorem no_fixed_prefix (n : Nat) :
    ∃ p q : StreamExpr, (∀ k < n, p.observe k = q.observe k) ∧ direct.{u} p ≠ direct q := by
  induction n with
  | zero =>
    refine ⟨.numbersFrom 0, .numbersFrom 1, by simp, ?_⟩
    exact fun eq => Nat.zero_ne_one (congrFun ((graph_iff ..).mp eq) 0)
  | succ n ih =>
    obtain ⟨s,t,h,ne⟩ := ih
    refine ⟨.scons 0 s, .scons 0 t, ?_, mt (cons_congruent ..).mp ne⟩
    rintro (_|k) hk
    · rfl
    · exact h k (Nat.lt_of_succ_lt_succ hk)

/-- Exact image of the source grammar inside the final behaviour.
An arbitrary finite prefix is allowed, but eventually the stream counts. -/
theorem definable (f : Nat → Nat) :
    (∃ p : StreamExpr, p.observe = f) ↔ ∃ k n, ∀ j, f (k+j) = n+j := by
  constructor
  · rintro ⟨p,rfl⟩
    induction p with
    | numbersFrom n => exact ⟨0,n,by simp [observe_numbersFrom]⟩
    | scons a p ih =>
      obtain ⟨k,n,h⟩ := ih
      refine ⟨k+1,n,fun j => ?_⟩
      rw [Nat.succ_add, StreamExpr.observe, h]
  · rintro ⟨k,n,h⟩
    induction k generalizing f with
    | zero => exact ⟨.numbersFrom n, funext fun j => by simpa [observe_numbersFrom] using (h j).symm⟩
    | succ k ih =>
      obtain ⟨p,e⟩ := ih (fun i => f (i+1)) (by intro j; simpa [Nat.succ_add] using h j)
      refine ⟨.scons (f 0) p, ?_⟩
      funext i
      cases i with
      | zero => rfl
      | succ i => exact congrFun e i

open ZFSetDependentProducts (graph)
open Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity

noncomputable def encode (f : Nat → Nat) : ZFSet.{u} :=
  traceLam (graph ZFSet.omega (fun x => numeral (f (natOf x))))

theorem encode_member (f : Nat → Nat) : encode.{u} f ∈ Stream.streams :=
  traceLam_graph_mem fun _ _ => numeral_mem_omega _

theorem read_encode (f : Nat → Nat) (k : Nat) :
    natOf (traceApp (encode.{u} f) (numeral k)) = f k := by
  rw [encode, traceApp_graph_beta _ (numeral_mem_omega _), natOf_numeral, natOf_numeral]

theorem expressible_iff (f : Nat → Nat) :
    (∃ p : StreamExpr, direct.{u} p = encode f) ↔ ∃ k n, ∀ j, f (k+j) = n+j := by
  rw [← definable]
  refine exists_congr fun p => ⟨fun h => ?_, fun h => congrArg encode h⟩
  funext k
  change encode p.observe = encode.{u} f at h
  rw [← read_encode.{u} p.observe, h, read_encode]

theorem member_without_program :
    encode.{u} (fun _ => 0) ∈ Stream.streams ∧
    ¬ ∃ p : StreamExpr, direct p = encode.{u} (fun _ => 0) := by
  refine ⟨encode_member _, ?_⟩
  rw [expressible_iff]
  rintro ⟨k,n,h⟩
  exact Nat.zero_ne_add_one _ (h 1)

noncomputable def sample (s : ZFSet.{u}) (k : Nat) := natOf (traceApp s (numeral k))

theorem reconstruct {s : ZFSet.{u}} (hs : s ∈ Stream.streams) : encode (sample s) = s := by
  apply tracePiSet_ext (encode_member _) hs
  intro x hx
  have within : traceApp s x ∈ ZFSet.omega := traceApp_mem_fibre hs hx
  rw [encode, traceApp_graph_beta _ hx, sample, numeral_natOf hx, numeral_natOf within]

theorem member_exact {s : ZFSet.{u}} (hs : s ∈ Stream.streams) :
    (∃ p : StreamExpr, direct p = s) ↔ ∃ k n, ∀ j, sample s (k+j) = n+j := by
  rw [← expressible_iff.{u}, reconstruct hs]

open Mettapedia.Coalgebra

def generator : StreamFinality.Coalgebra Nat :=
  ⟨StreamExpr, fun p => p.observe 0, tail⟩

theorem final_readout : StreamFinality.unfold generator = StreamExpr.observe := by
  let f : StreamFinality.Hom generator (StreamFinality.streamCoalgebra Nat) :=
    ⟨StreamExpr.observe, fun _ => rfl, fun p => funext fun k => (tick p k).symm⟩
  exact (StreamFinality.hom_to_stream_eq_unfold generator f).symm

theorem two_failures :
    (Mettapedia.Coalgebra.ComputationalTrinity.comparison generator).LosesProgramInformation ∧
    ¬ Mettapedia.Coalgebra.ComputationalTrinity.BehaviorallyComplete generator := by
  constructor
  · rw [Mettapedia.Coalgebra.ComputationalTrinity.comparison_loses_iff_behavior_collision,
      final_readout]
    exact ⟨StreamExpr.scons 0 (.numbersFrom 1), StreamExpr.numbersFrom 0,
      (by decide : StreamExpr.scons 0 (.numbersFrom 1) ≠ StreamExpr.numbersFrom 0),
      funext (observe_unfolded 0)⟩
  · unfold Mettapedia.Coalgebra.ComputationalTrinity.BehaviorallyComplete
    rw [final_readout]
    intro all
    obtain ⟨k,n,h⟩ := (definable _).mp (all fun _ => 0)
    exact Nat.zero_ne_add_one _ (h 1)

end Mettapedia.Languages.MeTTa.PrimeComparisons.StreamExperiments
