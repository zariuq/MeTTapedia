module

public import Mettapedia.GSLT.Control.StructuralEvaluationTransport
public import Mettapedia.GSLT.Control.StructuralContractionFrontiers
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-! # Ordered successor occurrences under a field permutation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues.Layout
variable {V : TermView} {E : Type}

inductive Frames (p : Slots V) : Frame V → Frame V → Prop where
  | atSlot {c xs ys i rest} (args : Args (p c) (Related p) xs ys)
      (source : i < xs.length) (target : p c i < ys.length) :
      Frames p ⟨c,xs,i,rest⟩ ⟨c,ys,p c i,rest.map (p c)⟩

inductive States (p : Slots V) : State V → State V → Prop where
  | run {job job' k k'} (jobs : Jobs p job job') (stack : List.Forall₂ (Frames p) k k') :
      States p (.run job k) (.run job' k')
  | ret {v v' k k'} (value : Related p v v') (stack : List.Forall₂ (Frames p) k k') :
      States p (.ret v k) (.ret v' k')

def PairBy {α β γ δ : Type} (label : γ → δ → Prop) (R : α → β → Prop) (x : γ × α) (y : δ × β) :=
  label x.1 y.1 ∧ R x.2 y.2

abbrev Labeled {α β γ : Type} (R : α → β → Prop) := @PairBy α β γ γ Eq R

structure Ordered (p : Slots V) (s d : Strategy V E) (scan scan' : Scanner V E)
    (event : E → E → Prop := Eq) : Prop where
  data : ∀ c, (s.values c).isSome = (d.values c).isSome
  order : ∀ c, (s.demand c).map (p c) = d.demand c
  guest : ∀ {t u}, Related p t u → List.Forall₂ (PairBy event (Related p)) (scan t) (scan' u)

theorem ordered_next {p : Slots V} {s d : Strategy V E} {scan scan' event} (law : Ordered p s d scan scan' event)
    {q r} (pair : States p q r) : List.Forall₂ (PairBy (List.Forall₂ event) (States p)) (next s scan q) (next d scan' r) := by
  cases pair with
  | ret val stack =>
    cases stack with
    | nil => exact .nil
    | cons hd tail =>
      cases hd with
      | atSlot args one two => exact .cons ⟨.nil,.run (.fields (args.set one two val)) tail⟩ .nil
  | run jobs stack =>
    cases jobs with
    | term pair =>
      cases pair with
      | leaf opaqueTerm => simp [next,opaqueTerm]
      | @node c xs ys args =>
        simp only [next,V.view_build,←law.order]
        exact .cons ⟨.nil,.run (.fields args) stack⟩ .nil
    | @fields c xs ys rest args =>
      cases rest with
      | nil =>
        have data := law.data c
        cases one : s.values c <;> cases two : d.values c <;> simp [one,two] at data
        · simp only [next,List.map_nil,one,two]
          apply List.rel_map _ (law.guest (Related.node args))
          intro x y pair
          exact ⟨.cons pair.1 .nil,.run (.term pair.2) stack⟩
        · simp only [next,List.map_nil,one,two]
          exact .cons ⟨.nil,.ret (.node args) stack⟩ .nil
      | cons i rest =>
        have pair := args i
        cases x : xs[i]? <;> cases y : ys[p c i]? <;> simp [x,y] at pair
        · simp [next,x,y]
        · simp only [next,List.map_cons,x,y]
          exact .cons ⟨.nil,.run (.term pair) (.cons (.atSlot args
            (List.getElem?_eq_some_iff.mp x).choose (List.getElem?_eq_some_iff.mp y).choose) stack)⟩ .nil

inductive Cuts (p : Slots V) (event : E → E → Prop := Eq) : Cut V E → Cut V E → Prop where
  | value {v u} (pair : Related p v u) : Cuts p event (.value v) (.value u)
  | branches {xs ys} (pairs : List.Forall₂
      (PairBy (List.Forall₂ event) (fun (x y : {q : State V // Safe q}) => States p x.val y.val)) xs ys) :
      Cuts p event (.branches xs) (.branches ys)

private theorem atCut_noSilent {s : Strategy V E} {scan q} {cut : Cut V E} (stop : AtCut s scan q cut) (r) :
    ([],r) ∉ next s scan q := by
  cases cut with
  | value v =>
    change q = .ret v [] at stop
    subst q
    simp [next]
  | branches => exact stop.2.1 r

private theorem silent_ends {p : Slots V} {s d : Strategy V E} {scan scan' event} (law : Ordered p s d scan scan' event)
    {q r x y m n cu cv} (pair : States p q r) (first : Silent s scan q m x) (second : Silent d scan' r n y)
    (one : AtCut s scan x cu) (two : AtCut d scan' y cv) : States p x y := by
  induction first generalizing r n with
  | nil =>
    cases second with
    | nil => exact pair
    | cons only _ =>
      have rel := ordered_next law pair
      rw [only] at rel
      obtain ⟨hd,tail,h,_,shape⟩ := List.forall₂_cons_right_iff.mp rel
      have empty : hd.1 = [] := List.forall₂_nil_right_iff.mp h.1
      exact False.elim (atCut_noSilent one hd.2 (by rw [shape,←empty]; exact List.mem_cons_self))
  | cons only _ ih =>
    have rel := ordered_next law pair
    rw [only] at rel
    cases second with
    | nil =>
      obtain ⟨hd,tail,h,_,shape⟩ := List.forall₂_cons_left_iff.mp rel
      have empty : [] = hd.1 := (List.forall₂_nil_left_iff.mp h.1).symm
      exact False.elim (atCut_noSilent two hd.2 (by rw [shape,empty]; exact List.mem_cons_self))
    | cons other rest =>
      rw [other] at rel
      cases rel with
      | cons h => exact ih h.2 rest one

private theorem at_return {p : Slots V} {u : V.Term} {r : State V} (pair : States p (.ret u []) r) :
    ∃ v, r = .ret v [] ∧ Related p u v := by
  cases pair with
  | ret h ks => cases ks; exact ⟨_,rfl,h⟩

private theorem returns_at {p : Slots V} {v : V.Term} {r : State V} (pair : States p r (.ret v [])) :
    ∃ u, r = .ret u [] ∧ Related p u v := by
  cases pair with
  | ret h ks => cases ks; exact ⟨_,rfl,h⟩

theorem ordered_cut {p : Slots V} {s d : Strategy V E} {scan scan' event} (law : Ordered p s d scan scan' event)
    {good good' order order'} {q r : {x : State V // Safe x}} (pair : States p q.val r.val) :
    Cuts p event (settleGuest s scan good order q) (settleGuest d scan' good' order' r) := by
  obtain ⟨x,_,a,atX⟩ := settleGuest_spec s scan good order q
  obtain ⟨y,_,b,atY⟩ := settleGuest_spec d scan' good' order' r
  have ends := silent_ends law pair a b atX atY
  cases h : settleGuest s scan good order q with
  | value v =>
    rw [h] at atX
    obtain ⟨u,rfl,rel⟩ := at_return (atX ▸ ends : States p (.ret v []) y)
    cases k : settleGuest d scan' good' order' r with
    | value u' =>
      rw [k] at atY
      have eq : u = u' := (State.ret.inj atY).1
      exact .value (eq ▸ rel)
    | branches =>
      rw [k] at atY
      exact False.elim (by cases atY.1)
  | branches xs =>
    rw [h] at atX
    cases k : settleGuest d scan' good' order' r with
    | value u =>
      rw [k] at atY
      obtain ⟨v,rfl,_⟩ := returns_at (atY ▸ ends : States p x (.ret u []))
      exact False.elim (by cases atX.1)
    | branches ys =>
      rw [k] at atY
      have rows := ordered_next law ends
      rw [← atX.2.2,← atY.2.2,List.forall₂_map_left_iff,List.forall₂_map_right_iff] at rows
      exact .branches rows

open AuthoredEvaluation (AnswerDemand AnswerResult)
open FairOccurrenceEnumeration (layer status prefixAnswers)
open Mettapedia.GSLT.Distinction (OrderedSimulation)

/-- Relational form of an ordered query, including the completion status
for zero demand, an exhausted search or a budget-limited live frontier. -/
theorem ordered_query {S T A B : Type} {states : S → T → Prop} {answers : A → B → Prop}
    {nextS : S → List S} {nextT : T → List T} {pubS : S → Option A} {pubT : T → Option B}
    (steps : ∀ {s t}, states s t → List.Forall₂ states (nextS s) (nextT t))
    (report : ∀ {s t}, states s t → Option.Rel answers (pubS s) (pubT t))
    {xs ys} (roots : List.Forall₂ states xs ys) (n : Nat) (q : AnswerDemand) :
    let a := q.run nextS pubS n xs
    let b := q.run nextT pubT n ys
    a.status = b.status ∧ List.Forall₂ answers a.answers b.answers := by
  have layers : ∀ m, List.Forall₂ states (layer nextS m xs) (layer nextT m ys) := by
    intro m
    induction m with
    | zero => exact roots
    | succ m ih => exact OrderedSimulation.forall₂_flatMap ih steps
  have sameStatus : status nextS xs n = status nextT ys n := by
    have size := (layers n).length_eq
    simp only [status,List.isEmpty_iff_length_eq_zero,size]
  have ordered : List.Forall₂ answers (prefixAnswers nextS pubS xs n) (prefixAnswers nextT pubT ys n) := by
    exact OrderedSimulation.forall₂_flatMap (List.forall₂_refl (Rₐ := Eq) (List.range n)) (by
      rintro x y rfl
      exact List.rel_filterMap (fun {_ _} h => report h) (layers x))
  dsimp only
  rw [AnswerDemand.run_exact,AnswerDemand.run_exact,sameStatus]
  cases q with
  | all => exact ⟨rfl,ordered⟩
  | take k =>
    by_cases enough : k ≤ (prefixAnswers nextT pubT ys n).length
    · simpa only [AnswerDemand.observe,ordered.length_eq,enough,↓reduceIte,true_and] using List.forall₂_take k ordered
    · simpa only [AnswerDemand.observe,ordered.length_eq,enough,↓reduceIte,true_and] using ordered

end Mettapedia.GSLT.Control.StructuralValues.Layout
