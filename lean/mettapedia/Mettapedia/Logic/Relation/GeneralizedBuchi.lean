module

public import Mettapedia.Logic.Relation.FiniteReachability
public import Mettapedia.Logic.Arithmetic.BuchiAutomaton

/-! # Finite graphs with several recurring observations

An accepting run visits every requested set infinitely often on a single
path. A reachable pivot must lie on a nonempty cycle and have a round
trip to each acceptance set. The tests use finite graph closures. The
positive direction constructs one lasso by joining all the visits.
-/

@[expose] public section

namespace Mettapedia.Logic.Relation.GeneralizedBuchi

open _root_.Relation (ReflTransGen)
open Mettapedia.Logic.Arithmetic.BuchiAutomaton
variable {X I : Type}

def Accepts (edge : X → X → Prop) (initial : Set X) (good : I → X → Bool) : Prop :=
  ∃ path : Nat → X, path 0 ∈ initial ∧ (∀ n, edge (path n) (path (n+1))) ∧
    ∀ i N, ∃ t ≥ N, good i (path t) = true

def Pivot (edge : X → X → Prop) (initial : Set X) (good : I → X → Bool) : Prop :=
  ∃ p, (∃ s ∈ initial, ReflTransGen edge s p) ∧
    (∃ r, edge p r ∧ ReflTransGen edge r p) ∧
    ∀ i, ∃ y, ReflTransGen edge p y ∧ good i y = true ∧ ReflTransGen edge y p

private theorem segment {edge : X → X → Prop} (path : Nat → X) (legal : ∀ t, edge (path t) (path (t+1)))
    {i j : Nat} (order : i ≤ j) : ReflTransGen edge (path i) (path j) := by
  induction j, order using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact ih.tail (legal j)

private theorem accepts_pivot [Fintype X] (edge : X → X → Prop) (initial : Set X) (good : I → X → Bool)
    (accepted : Accepts edge initial good) : Pivot edge initial good := by
  classical
  obtain ⟨path,starts,legal,often⟩ := accepted
  have recurring : ∃ p, ∀ N, ∃ t ≥ N, path t = p := by
    by_contra! absent
    choose last misses using absent
    let endTime := Finset.univ.sup last
    exact misses (path endTime) endTime (Finset.le_sup (Finset.mem_univ _)) rfl
  obtain ⟨p,visits⟩ := recurring
  obtain ⟨a,_,atP⟩ := visits 0
  obtain ⟨b,later,back⟩ := visits (a+1)
  refine ⟨p,⟨_,starts,atP ▸ segment path legal (Nat.zero_le a)⟩,
    ⟨_,atP ▸ legal a,back ▸ segment path legal later⟩,?_⟩
  intro i
  obtain ⟨u,forward,mark⟩ := often i a
  obtain ⟨v,after,again⟩ := visits u
  exact ⟨_,atP ▸ segment path legal forward,mark,again ▸ segment path legal after⟩

section Graph
variable [DecidableEq X] (next : X → Finset X)

private def graph : NBA Unit X where
  start _ := true
  step x _ y := decide (y ∈ next x)
  accept _ := true

private abbrev Steps := List (Unit × X)

private theorem chain_of_reach {a b : X} (reach : ReflTransGen (fun x y => y ∈ next x) a b) :
    ∃ es : Steps (X := X), chainValid (graph next) a es ∧ chainEnd a es = b := by
  induction reach using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],by simp [chainValid,chainEnd]⟩
  | @head x y first _ ih =>
    obtain ⟨es,legal,ends⟩ := ih
    exact ⟨((),y)::es,⟨by simpa [graph] using first,legal⟩,ends⟩

section Positions
omit [DecidableEq X]

private theorem nth_left (es fs : Steps (X := X)) (a : X) {j : Nat} (bounded : j ≤ es.length) :
    chainNth a (es++fs) j = chainNth a es j := by
  induction es generalizing j a with
  | nil =>
    have eq : j = 0 := by simpa using bounded
    simp [eq]
  | cons e es ih =>
    cases j with
    | zero => simp
    | succ j => exact ih _ (Nat.le_of_succ_le_succ bounded)

private theorem nth_right (es fs : Steps (X := X)) (a : X) (j : Nat) :
    chainNth a (es++fs) (es.length+j) = chainNth (chainEnd a es) fs j := by
  induction es generalizing a with
  | nil => simp [chainEnd]
  | cons e es ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih e.2

private theorem end_append (es fs : Steps (X := X)) (a : X) :
    chainEnd a (es++fs) = chainEnd (chainEnd a es) fs := by
  induction es generalizing a with
  | nil => rfl
  | cons e _ ih => exact ih e.2

end Positions

private theorem pivot_accepts [Fintype I] [DecidableEq I] (initial : Set X) (good : I → X → Bool)
    (certificate : Pivot (fun x y => y ∈ next x) initial good) : Accepts (fun x y => y ∈ next x) initial good := by
  obtain ⟨p,⟨s,start,reach⟩,⟨r,edge,back⟩,visits⟩ := certificate
  obtain ⟨stem,stemOK,toP⟩ := chain_of_reach next reach
  obtain ⟨suffix,suffixOK,closed⟩ := chain_of_reach next back
  have tour (marks : Finset I) : ∃ es : Steps (X := X), es ≠ [] ∧ chainValid (graph next) p es ∧
      chainEnd p es = p ∧ ∀ i ∈ marks, ∃ j ≤ es.length, good i (chainNth p es j) = true := by
    induction marks using Finset.induction_on with
    | empty =>
      exact ⟨((),r)::suffix,List.cons_ne_nil _ _,⟨by simpa [graph] using edge,suffixOK⟩,closed,by simp⟩
    | @insert i previous fresh ih =>
      obtain ⟨es,nonempty,valid,returned,marked⟩ := ih
      obtain ⟨x,there,seen,home⟩ := visits i
      obtain ⟨out,outOK,toX⟩ := chain_of_reach next there
      obtain ⟨again,againOK,toHome⟩ := chain_of_reach next home
      have tripOK := (chainValid_append (graph next) outOK (toX.symm ▸ againOK)).1
      have tripEnd : chainEnd p (out++again) = p := by rw [end_append,toX,toHome]
      refine ⟨es++(out++again),by simp [nonempty],(chainValid_append (graph next) valid (returned.symm ▸ tripOK)).1,
        by rw [end_append,returned,tripEnd],?_⟩
      intro g mem
      rcases Finset.mem_insert.mp mem with rfl | earlier
      · refine ⟨es.length+out.length,by simp,?_⟩
        rw [nth_right,returned,nth_left out again p le_rfl,chainNth_length,toX]
        exact seen
      · obtain ⟨j,le,yes⟩ := marked g earlier
        exact ⟨j,by simp; omega,by rwa [nth_left es _ p le]⟩
  obtain ⟨loop,nonempty,loopOK,loopEnd,allMarks⟩ := tour Finset.univ
  have lengthPos := List.length_pos_iff.mpr nonempty
  refine ⟨lassoState s stem loop,by simpa [lassoState] using start,?_,?_⟩
  · intro j
    have step := lasso_step (graph next) stemOK nonempty (toP.symm ▸ loopOK)
      (by rw [toP,loopEnd]) j
    simpa only [graph,decide_eq_true_eq] using step
  · intro i N
    obtain ⟨j,bound,marked⟩ := allMarks i (Finset.mem_univ _)
    have modAt : chainNth p loop (j % loop.length) = chainNth p loop j := by
      rcases lt_or_eq_of_le bound with smaller | rfl
      · rw [Nat.mod_eq_of_lt smaller]
      · simp [chainNth_length,loopEnd]
    let t := stem.length + (N+1)*loop.length + j % loop.length
    have enough := Nat.le_mul_of_pos_right (N+1) lengthPos
    have large : N ≤ t := by dsimp [t]; omega
    refine ⟨t,large,?_⟩
    rw [lassoState_onLoop nonempty (by dsimp [t]; omega),toP]
    have offset : (t-stem.length) % loop.length = j % loop.length := by
      dsimp [t]
      rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mod]
      simp
    rwa [offset,modAt]

variable [Fintype X]

def check [Fintype I] (initial : Finset X) (good : I → X → Bool) : Bool :=
  let reach := Mettapedia.Logic.Relation.reachSet next
  decide ((reach initial).filter (fun p =>
    (∃ r ∈ next p, p ∈ reach {r}) ∧ ∀ i ∈ (Finset.univ : Finset I),
      ∃ y ∈ reach {p}, good i y = true ∧ p ∈ reach {y})).Nonempty

theorem check_iff [Fintype I] [DecidableEq I] (initial : Finset X) (good : I → X → Bool) :
    check next initial good = true ↔ Accepts (fun x y => y ∈ next x) (↑initial) good := by
  have pivot : check next initial good = true ↔ Pivot (fun x y => y ∈ next x) (↑initial) good := by
    simp only [check,decide_eq_true_eq,Finset.Nonempty,Finset.mem_filter,mem_reachSet_iff,
      Finset.mem_singleton,exists_eq_left,Finset.mem_univ,forall_true_left,Pivot]
    rfl
  exact pivot.trans ⟨pivot_accepts next initial good,accepts_pivot _ _ _⟩

/-- A list of observed constraints, one per tick starting at time zero. -/
def Fits : List (X → Bool) → (Nat → X) → Prop
  | [], _ => True
  | test :: rest, path => test (path 0) = true ∧ Fits rest (fun n => path (n+1))

def residualStarts (next : X → Finset X) : List (X → Bool) → Finset X → Finset X
  | [], starts => starts
  | test :: rest, starts => residualStarts next rest ((starts.filter (fun x => test x = true)).biUnion next)

omit [Fintype X] in
theorem residual_iff (initial : Finset X) (good : I → X → Bool) (tests : List (X → Bool)) :
    Accepts (fun x y => y ∈ next x) (↑(residualStarts next tests initial)) good ↔
      ∃ path : Nat → X, path 0 ∈ initial ∧ (∀ n, path (n+1) ∈ next (path n)) ∧
        (∀ i N, ∃ t ≥ N, good i (path t) = true) ∧ Fits tests path := by
  induction tests generalizing initial with
  | nil => simp [residualStarts,Accepts,Fits]
  | cons test rest ih =>
    rw [residualStarts,ih]
    constructor
    · rintro ⟨tail,start,edges,fair,seen⟩
      obtain ⟨x,mem,first⟩ := Finset.mem_biUnion.mp start
      obtain ⟨starts,valid⟩ := Finset.mem_filter.mp mem
      let path : Nat → X := fun t => match t with | 0 => x | n+1 => tail n
      refine ⟨path,starts,?_,?_,⟨valid,seen⟩⟩
      · intro n; cases n with | zero => exact first | succ n => exact edges n
      · intro i N
        obtain ⟨t,large,yes⟩ := fair i N
        exact ⟨t+1,by omega,yes⟩
    · rintro ⟨path,start,edges,fair,now,later⟩
      refine ⟨fun n => path (n+1),Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨start,now⟩,edges 0⟩,
        fun n => edges (n+1),?_,later⟩
      intro i N
      obtain ⟨t,large,yes⟩ := fair i (N+1)
      cases t with
      | zero => omega
      | succ t => exact ⟨t,by omega,yes⟩

end Graph

end Mettapedia.Logic.Relation.GeneralizedBuchi
