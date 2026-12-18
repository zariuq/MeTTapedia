module

public import Mettapedia.GSLT.Core.UnaryBinaryGeneration
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# Age slices of an evolving given-clause store

An activation discharges a passive occurrence, retains it as active,
and makes younger children. A simplification, forward or backward,
can replace its subject by finitely many pending clauses at the same
age if each is smaller. Project to ages at most h. Each change there
strictly decreases a multiset in a well-founded order. This proves
progress at every finite height, not global termination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance

open Mettapedia.GSLT.Core WeightedOccurrenceControl Generation

universe u v
variable {C : Type u}

structure Board (C : Type u) where
  active : List (Entry C)
  passive : List (Entry C)

def Board.total (s : Board C) : Set C :=
  {c | c ∈ s.active.map Entry.clause ∨ c ∈ s.passive.map Entry.clause}

/-- Remove one occurrence, with its source collection retained.
Order among unrelated occurrences is not a logical observation. -/
inductive Remove (g : Entry C) : Bool → Board C → Board C → Prop
  | passive {P R A} (queue : P.Perm (g :: R)) : Remove g true ⟨A,P⟩ ⟨A,R⟩
  | active {P R A} (old : A.Perm (g :: R)) : Remove g false ⟨A,P⟩ ⟨R,P⟩

abbrev Reduction (C : Type u) := C → List C → List C → Prop

inductive Move (rules : Rules C) (reduce : Reduction C) (s : Board C) :
    Option (Entry C) → Board C → Prop
  | idle (empty : s.passive = []) : Move rules reduce s none s
  | activate {g rest} (take : Remove g true s rest) (children : List (Entry C))
      (result : children.map Entry.clause = expand rules g.clause (s.active.map Entry.clause))
      (later : ∀ x ∈ children, g.height < x.height) :
      Move rules reduce s (some g)
        ⟨s.active ++ [g],rest.passive ++ children⟩
  | rewrite {g rest waiting} (take : Remove g waiting s rest)
      (parents : List C) (out : List (Entry C))
      (read : ∀ d ∈ parents, d ∈ rest.total)
      (law : reduce g.clause parents (out.map Entry.clause))
      (ages : ∀ x ∈ out, g.height ≤ x.height) :
      Move rules reduce s (some g) ⟨rest.active,rest.passive ++ out⟩

variable {rules : Rules C} {reduce : Reduction C} {s t : Board C}
  {g : Entry C} {waiting : Bool}

theorem Remove.decompose (take : Remove g waiting s t) :
    s.total = insert g.clause t.total := by
  ext c
  cases take with
  | passive p =>
    simp only [Board.total,Set.mem_ofPred_eq,Set.mem_insert_iff,(p.map Entry.clause).mem_iff,
      List.map_cons,List.mem_cons]
    tauto
  | active p =>
    simp only [Board.total,Set.mem_ofPred_eq,Set.mem_insert_iff,(p.map Entry.clause).mem_iff,
      List.map_cons,List.mem_cons]
    tauto

theorem Remove.same_active (take : Remove g true s t) : s.active = t.active := by
  cases take
  rfl

theorem Move.unchanged (h : Move rules reduce s none t) : t = s ∧ s.passive = [] := by
  cases h with
  | idle empty => exact ⟨rfl,empty⟩

def Descends {B : Type v} [LT B] (reduce : Reduction C) (measure : C → B) :=
  ∀ c parents out, reduce c parents out → ∀ d ∈ out, measure d < measure c

namespace Slice

variable {B : Type v} [LinearOrder B]
variable (measure : C → B) (h : ℕ)

abbrev Key (B : Type v) := ℕ ×ₗ (B ×ₗ ℕ)

def key (pending : Bool) (x : Entry C) : Key B :=
  toLex (h - x.height,toLex (measure x.clause,pending.toNat))

def account (pending : Bool) (items : List (Entry C)) : Multiset (Key B) :=
  ((items.filter (fun x => decide (x.height ≤ h))).map (key measure h pending) : List (Key B))

def debt (s : Board C) := account measure h false s.active + account measure h true s.passive

omit [LinearOrder B] in
theorem mem {x : Key B} {w : Bool} {items : List (Entry C)} :
    x ∈ account measure h w items ↔ ∃ y ∈ items, y.height ≤ h ∧ key measure h w y = x := by
  simp [account,and_assoc]

omit [LinearOrder B] in
theorem append (w : Bool) (xs ys : List (Entry C)) :
    account measure h w (xs ++ ys) = account measure h w xs + account measure h w ys := by
  simp [account,List.filter_append]

omit [LinearOrder B] in
theorem singleton (x : Entry C) (w : Bool) :
    account measure h w [x] = if x.height ≤ h then {key measure h w x} else 0 := by
  by_cases le : x.height ≤ h <;> simp [account,le]

omit [LinearOrder B] in
theorem split {x : Entry C} {P R : List (Entry C)} (perm : P.Perm (x::R)) (w : Bool) :
    account measure h w P = account measure h w R + account measure h w [x] := by
  rw [add_comm,← append]
  exact Multiset.coe_eq_coe.mpr ((perm.filter _).map _)

omit [LinearOrder B] in
theorem removed (take : Remove g waiting s t) :
    debt measure h s = debt measure h t + account measure h waiting [g] := by
  cases take with
  | passive p =>
    unfold debt
    rw [split _ _ p]
    exact (add_assoc ..).symm
  | active p =>
    unfold debt
    rw [split _ _ p,add_right_comm]

omit [LinearOrder B] in
theorem outside {w : Bool} {items : List (Entry C)} (high : ∀ i ∈ items, h < i.height) :
    account measure h w items = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨i,hi,le,_⟩ := (mem ..).mp hx
  exact (not_le_of_gt (high i hi)) le

/-- A step decreases this finite-age multiset exactly when its focus
is in the slice. Here the two conclusions are kept separate to avoid
needing well-foundedness until the liveness proof. -/
theorem descent (drops : Descends reduce measure) (move : Move rules reduce s (some g) t) :
    (g.height ≤ h → (debt measure h t).IsDershowitzMannaLT (debt measure h s)) ∧
    (h < g.height → debt measure h t = debt measure h s) := by
  cases move with
  | @activate g rest take children result later =>
    have after : debt measure h ⟨s.active ++ [g],rest.passive ++ children⟩ =
        debt measure h rest + (account measure h false [g] + account measure h true children) := by
      simp only [debt,take.same_active,append]
      ac_rfl
    rw [after,removed _ _ take]
    constructor
    · intro old
      rw [singleton _ _ g true,ite_eq_left old]
      refine ⟨_,_,_,Multiset.singleton_ne_zero _,rfl,rfl,?_⟩
      intro y hy
      refine ⟨_,Multiset.mem_singleton_self _,?_⟩
      rcases Multiset.mem_add.mp hy with same|generated
      · rw [singleton _ _ g false,ite_eq_left old] at same
        rw [Multiset.mem_singleton.mp same]
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Nat.zero_lt_one⟩)⟩)
      obtain ⟨x,hx,low,rfl⟩ := (mem ..).mp generated
      have := later x hx
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by dsimp only; omega))
    · intro high
      rw [singleton,singleton,outside _ _ (fun x mem => high.trans (later x mem))]
      simp [not_le.mpr high]
  | @rewrite g rest waiting take parents out read law ages =>
    have after : debt measure h ⟨rest.active,rest.passive ++ out⟩ =
        debt measure h rest + account measure h true out := by
      simp only [debt,append,add_assoc]
    rw [after,removed _ _ take,singleton]
    constructor
    · intro old
      rw [ite_eq_left old]
      refine ⟨_,_,_,Multiset.singleton_ne_zero _,rfl,rfl,?_⟩
      intro y hy
      obtain ⟨x,hx,low,rfl⟩ := (mem ..).mp hy
      have age := ages x hx
      have smaller := drops _ _ _ law x.clause (List.mem_map_of_mem hx)
      refine ⟨_,Multiset.mem_singleton_self _,Prod.Lex.toLex_lt_toLex.mpr ?_⟩
      rcases lt_or_eq_of_le age with lt|eq
      · exact Or.inl (by dsimp only; omega)
      exact Or.inr ⟨congrArg (h - ·) eq.symm,Prod.Lex.toLex_lt_toLex.mpr (Or.inl smaller)⟩
    · intro high
      rw [outside _ _ (fun x mem => high.trans_le (ages x mem)),ite_eq_right (not_le.mpr high)]

/-- No global bound on a run is required. The projection ignoring
younger work eventually has no more visits. -/
theorem quiet [WellFoundedLT B] (drops : Descends reduce measure)
    {state : ℕ → Board C} {actions : ℕ → Option (Entry C)}
    (path : ∀ n, Move rules reduce (state n) (actions n) (state (n+1))) :
    ∃ n, ∀ j ≥ n, ∀ x, actions j = some x → h < x.height := by
  let f := fun n => debt measure h (state n)
  have wf : WellFounded (Multiset.IsDershowitzMannaLT (α := Key B)) :=
    Multiset.wellFounded_isDershowitzMannaLT
  obtain ⟨n,minimal⟩ := wf.has_min (Set.range f) (Set.range_nonempty _)
  obtain ⟨i,hi⟩ := minimal.1
  have least (k : ℕ) : ¬ (f k).IsDershowitzMannaLT (f i) := by
    rw [hi]
    exact minimal.2 _ (Set.mem_range_self k)
  have stable (j : ℕ) (le : i ≤ j) :
      f j = f i ∧ ∀ x, actions j = some x → h < x.height := by
    suffices ∀ m ≥ i, f m = f i from by
      refine ⟨this j le,?_⟩
      intro x act
      have step := path j
      rw [act] at step
      by_contra! low
      apply least (j+1)
      rw [← this j le]
      exact (descent measure h drops step).1 low
    intro m ge
    induction m,ge using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      have step := path m
      cases act : actions m with
      | none =>
        rw [act] at step
        exact (congrArg (debt measure h) step.unchanged.1).trans ih
      | some x =>
        rw [act] at step
        have change := descent measure h drops step
        rcases lt_or_ge h x.height with high|low
        · exact (change.2 high).trans ih
        apply False.elim
        apply least (m+1)
        rw [← ih]
        exact change.1 low
  exact ⟨i,fun j le => (stable j le).2⟩

end Slice

def VisitsOld (state : ℕ → Board C) (actions : ℕ → Option (Entry C)) :=
  ∀ i, ∃ n ≥ i, ∀ x ∈ (state n).passive, ∃ g, actions n = some g ∧ g.height ≤ x.height

theorem Move.keep_waiting {x : Entry C} {action : Option (Entry C)}
    (move : Move rules reduce s action t) (live : x ∈ s.passive)
    (miss : action ≠ some x) : x ∈ t.passive := by
  cases move with
  | idle => exact live
  | activate take =>
    apply List.mem_append_left
    cases take with
    | passive p =>
      exact (List.mem_cons.mp (p.subset live)).resolve_left fun e => miss (by rw [e])
  | rewrite take =>
    apply List.mem_append_left
    cases take with
    | active => exact live
    | passive p =>
      exact (List.mem_cons.mp (p.subset live)).resolve_left fun e => miss (by rw [e])

theorem Move.keep_active {x : Entry C} {action : Option (Entry C)}
    (move : Move rules reduce s action t) (live : x ∈ s.active)
    (miss : action ≠ some x) : x ∈ t.active := by
  cases move with
  | idle => exact live
  | activate => exact List.mem_append_left _ live
  | rewrite take =>
    cases take with
    | passive => exact live
    | active p =>
      exact (List.mem_cons.mp (p.subset live)).resolve_left fun e => miss (by rw [e])

variable {B : Type v} [LinearOrder B] [WellFoundedLT B]
variable {state : ℕ → Board C} {actions : ℕ → Option (Entry C)}

/-- Any live occurrence is selected for activation or simplification
at a finite time. This does not assume age is the only priority. -/
theorem receives {measure : C → B} (drops : Descends reduce measure)
    (path : ∀ n, Move rules reduce (state n) (actions n) (state (n+1)))
    (served : VisitsOld state actions) {i : ℕ} (live : g ∈ (state i).passive) :
    ∃ n ≥ i, actions n = some g := by
  by_contra! never
  have stays (j : ℕ) (le : i ≤ j) : g ∈ (state j).passive := by
    induction le with
    | refl => exact live
    | @step n le ih => exact (path n).keep_waiting ih (never n le)
  obtain ⟨k,done⟩ := Slice.quiet measure g.height drops path
  obtain ⟨j,large,seen⟩ := served (max i k)
  obtain ⟨x,yes,le⟩ := seen g (stays j (by omega))
  exact le.not_gt (done j (by omega) x yes)

theorem clears {measure : C → B} (drops : Descends reduce measure)
    (path : ∀ n, Move rules reduce (state n) (actions n) (state (n+1)))
    (served : VisitsOld state actions) (h : ℕ) :
    ∃ i, ∀ n ≥ i, ∀ x ∈ (state n).passive, h < x.height := by
  obtain ⟨i,done⟩ := Slice.quiet measure h drops path
  refine ⟨i,?_⟩
  intro n large x live
  obtain ⟨j,le,yes⟩ := receives drops path served live
  exact done j (large.trans le) x yes

end Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance
