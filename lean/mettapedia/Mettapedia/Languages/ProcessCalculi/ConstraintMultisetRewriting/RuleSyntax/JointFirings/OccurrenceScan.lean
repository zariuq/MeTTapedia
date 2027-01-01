module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OccurrenceGroups
public import Mathlib.Data.List.Sort

/-!
# Grouping a list of occurrence uses by a single scan

Compare physical occurrences first. At equal occurrences put takers
before readers. No further tie break is required. The first taker at
an occurrence suffices to connect the whole block, even with repeated
uses. A block consisting entirely of readers needs no connection.

The algorithm here computes the component partition only. Testing a
joint choice inside one of the components still needs all conflicts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.OccurrenceScan

universe u v w z k a b
variable {O : Type z} {I : Type a} {B : Type b}

structure Use (O : Type z) (I : Type a) where
  place : O
  who : I
  takes : Bool

/-- Only takers at an occurrence reserve it. -/
def Respects (group : I → B) (xs : List (Use O I)) :=
  ∀ r ∈ xs, r.takes = true → ∀ s ∈ xs, r.place = s.place → group r.who = group s.who

def Agrees (group : I → B) (edges : List (I × I)) :=
  ∀ p ∈ edges, group p.1 = group p.2

theorem respects_perm {group : I → B} {xs ys : List (Use O I)} (perm : xs.Perm ys) :
    Respects group xs ↔ Respects group ys :=
  ⟨fun h r hr t s hs => h r (perm.mem_iff.mpr hr) t s (perm.mem_iff.mpr hs),
    fun h r hr t s hs => h r (perm.mem_iff.mp hr) t s (perm.mem_iff.mp hs)⟩

section Scan
variable [LinearOrder O]

def Before (r s : Use O I) :=
  r.place ≤ s.place ∧ (r.place = s.place → s.takes = true → r.takes = true)

instance : DecidableRel (@Before O I _) :=
  fun x y => by unfold Before; infer_instance

theorem transitive (r s t : Use O I) (h : Before r s) (k : Before s t) : Before r t := by
  refine ⟨le_trans h.1 k.1,fun e takes => ?_⟩
  have same := le_antisymm h.1 (k.1.trans_eq e.symm)
  exact h.2 same (k.2 (same.symm.trans e) takes)

/-- An implementation may order the users within either kind of access.
Finding no adjacent inversion is enough to omit a sort altogether. -/
def Earlier (tie : I → I → Prop) (s r : Use O I) :=
  s.place < r.place ∨ (s.place = r.place ∧
    ((s.takes = true ∧ r.takes = false) ∨ (s.takes = r.takes ∧ tie s.who r.who)))

theorem no_inversion (tie : I → I → Prop) {xs : List (Use O I)}
    (ok : xs.IsChain (fun r s => ¬ Earlier tie s r)) : xs.Pairwise Before := by
  let _ : IsTrans (Use O I) Before := ⟨transitive⟩
  apply List.isChain_iff_pairwise.mp
  apply ok.imp
  intro r s h
  refine ⟨le_of_not_gt (fun lt => h (.inl lt)),fun eq yes => ?_⟩
  cases t : r.takes with
  | true => rfl
  | false => exact False.elim (h (.inr ⟨eq.symm,.inl ⟨yes,t⟩⟩))

/-- A canonical way to make the rows ready. The later results also
accept any other sorted permutation of the same rows. -/
def ordered (xs : List (Use O I)) :=
  xs.mergeSort fun x y => decide (Before x y)

theorem ready (xs : List (Use O I)) : (ordered xs).Pairwise Before := by
  have total : ∀ r s : Use O I, Before r s ∨ Before s r := by
    intro r s
    rcases lt_trichotomy r.place s.place with l | e | g
    · exact .inl ⟨l.le,fun h => False.elim (l.ne h)⟩
    · by_cases yes : r.takes = true
      · exact .inl ⟨e.le,fun _ _ => yes⟩
      · exact .inr ⟨e.ge,fun _ h => False.elim (yes h)⟩
    · exact .inr ⟨g.le,fun h => False.elim (g.ne h)⟩
  simpa only [ordered, decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun x y : Use O I => decide (Before x y))
    (fun x y z => by simpa using transitive x y z)
    (fun x y => by simpa using total x y) xs

def fromRow (r : Use O I) : List (Use O I) → List (I × I)
  | [] => []
  | s :: more =>
    if r.takes = true ∧ r.place = s.place
    then (r.who,s.who) :: fromRow r more
    else fromRow s more

def links : List (Use O I) → List (I × I)
  | [] => []
  | r :: more => fromRow r more

theorem linear (xs : List (Use O I)) : (links xs).length ≤ xs.length - 1 := by
  cases xs with
  | nil => simp [links]
  | cons r more =>
    simp only [links,List.length_cons,Nat.add_sub_cancel]
    induction more generalizing r with
    | nil => simp [fromRow]
    | cons s more ih =>
      rw [fromRow]
      split
      · exact Nat.succ_le_succ (ih r)
      · exact (ih s).trans (Nat.le_succ _)

variable {r s : Use O I} {more : List (Use O I)} {group : I → B}

omit [LinearOrder O] in
private theorem joined (takes : r.takes = true) (same : r.place = s.place) :
    Respects group (r :: s :: more) ↔
      group r.who = group s.who ∧ Respects group (r :: more) := by
  have sub : r :: more ⊆ r :: s :: more := by
    intro x h
    rcases List.mem_cons.mp h with eq | m
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  constructor
  · intro h
    exact ⟨h r (by simp) takes s (by simp) same,
      fun x hx t y hy e => h x (sub hx) t y (sub hy) e⟩
  · rintro ⟨equal,h⟩ x hx t y hy e
    have recover (a : Use O I) (ha : a ∈ r :: s :: more) :
        ∃ b ∈ r :: more, b.place = a.place ∧ group b.who = group a.who ∧
          (a.takes = true → b.takes = true) := by
      rcases List.mem_cons.mp ha with rfl | rest
      · exact ⟨_,List.mem_cons_self,rfl,rfl,id⟩
      rcases List.mem_cons.mp rest with rfl | mem
      · exact ⟨r,List.mem_cons_self,same,equal,fun _ => takes⟩
      · exact ⟨a,List.mem_cons_of_mem _ mem,rfl,rfl,id⟩
    obtain ⟨a,ma,ea,ga,ta⟩ := recover x hx
    obtain ⟨b,mb,eb,gb,_⟩ := recover y hy
    exact ga.symm.trans ((h a ma (ta t) b mb (ea.trans (e.trans eb.symm))).trans gb)

private theorem separate (order : (r :: s :: more).Pairwise Before)
    (skip : ¬ (r.takes = true ∧ r.place = s.place)) :
    Respects group (r :: s :: more) ↔ Respects group (s :: more) := by
  obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
  have apart (p : Use O I) (hp : p ∈ s :: more) (same : r.place = p.place) :
      r.takes ≠ true ∧ p.takes ≠ true := by
    have le : s.place ≤ p.place := by
      rcases List.mem_cons.mp hp with rfl | h
      · exact le_rfl
      · exact ((List.pairwise_cons.mp tail).1 p h).1
    have eq := le_antisymm (first s List.mem_cons_self).1 (le.trans_eq same.symm)
    have no : r.takes ≠ true := fun yes => skip ⟨yes,eq⟩
    exact ⟨no,fun yes => no ((first p hp).2 same yes)⟩
  constructor
  · exact fun h x hx t y hy e =>
      h x (List.mem_cons_of_mem _ hx) t y (List.mem_cons_of_mem _ hy) e
  · intro h x hx t y hy e
    rcases List.mem_cons.mp hx with rfl | a <;> rcases List.mem_cons.mp hy with rfl | b
    · rfl
    · exact False.elim ((apart y b e).1 t)
    · exact False.elim ((apart x a e.symm).2 t)
    · exact h x a t y b e

theorem agrees_iff {xs : List (Use O I)} (sorted : xs.Pairwise Before) :
    Agrees group (links xs) ↔ Respects group xs := by
  cases xs with
  | nil => simp [links,Agrees,Respects]
  | cons r xs =>
    simp only [links]
    induction xs generalizing r with
    | nil => simp [fromRow,Agrees,Respects]
    | cons s xs ih =>
      rw [fromRow]
      split
      · next h =>
        have orderedTail : (r :: xs).Pairwise Before :=
          List.pairwise_cons.mpr ⟨fun x hx =>
            (List.pairwise_cons.mp sorted).1 x (List.mem_cons_of_mem _ hx), sorted.tail.tail⟩
        rw [joined h.1 h.2, ← ih r orderedTail]
        exact List.forall_mem_cons
      · next h => rw [separate sorted h,ih s sorted.tail]

end Scan

section Rows

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {E : Extensions.{u,w,k} Hom} {P : Program Tm} {frame : Obj} {x : E.Ext frame}
    (matchAt : I → Member O E P x) (ids : List I)

def events : List (Use O I) :=
  ids.flatMap fun i =>
    (Cut.takes matchAt i).map (fun o => ⟨o,i,true⟩) ++
    (Cut.reads matchAt i).map (fun o => ⟨o,i,false⟩)

theorem event (r : Use O I) : r ∈ events matchAt ids ↔
    r.who ∈ ids ∧ (if r.takes then r.place ∈ Cut.takes matchAt r.who
      else r.place ∈ Cut.reads matchAt r.who) := by
  rcases r with ⟨o,i,(_ | _)⟩ <;> simp [events,List.mem_flatMap,List.mem_map]

variable [DecidableEq I] {matchAt ids}

theorem conflict_iff (group : I → B) :
    Respects group (events matchAt ids) ↔ (Cut.plan matchAt).Separates ids.toFinset group := by
  constructor
  · intro respect
    have link (i : I) (hi : i ∈ ids.toFinset) (j : I) (hj : j ∈ ids.toFinset)
        {o : O} (taken : o ∈ Cut.takes matchAt i) (used : o ∈ Cut.takes matchAt j ∨ o ∈ Cut.reads matchAt j) :
        group i = group j := by
      have h : Use.mk o i true ∈ events matchAt ids :=
        (event _ _ _).mpr ⟨List.mem_toFinset.mp hi,taken⟩
      rcases used with take | read
      · exact respect _ h rfl ⟨o,j,true⟩
          ((event _ _ _).mpr ⟨List.mem_toFinset.mp hj,take⟩) rfl
      · exact respect _ h rfl ⟨o,j,false⟩
          ((event _ _ _).mpr ⟨List.mem_toFinset.mp hj,read⟩) rfl
    intro i hi j hj diff
    exact ⟨fun eq => diff (congrArg group eq),
      fun {_} a b => diff (link i hi j hj a (.inl b)),
      fun {_} a b => diff (link i hi j hj a (.inr b)),
      fun {_} a b => diff (link j hj i hi a (.inr b)).symm⟩
  · intro valid a ha t b hb e
    obtain ⟨i,u⟩ := (event _ _ _).mp ha
    obtain ⟨j,w⟩ := (event _ _ _).mp hb
    rw [ite_eq_left t] at u
    by_contra diff
    have fit := valid _ (List.mem_toFinset.mpr i) _ (List.mem_toFinset.mpr j) diff
    rw [e] at u
    split at w
    · exact fit.2.1 u w
    · exact fit.2.2.1 u w

variable [LinearOrder O]

/-- Every sufficient ordering gives exactly the allowable partitions.
The choice of centre and the order of the links need not agree. -/
theorem partition_iff {xs : List (Use O I)} (perm : xs.Perm (events matchAt ids))
    (sorted : xs.Pairwise Before) (group : I → B) :
    Agrees group (links xs) ↔ (Cut.plan matchAt).Separates ids.toFinset group := by
  rw [agrees_iff sorted,← conflict_iff]
  exact respects_perm perm

theorem computed (group : I → B) :
    Agrees group (links (ordered (events matchAt ids))) ↔
      (Cut.plan matchAt).Separates ids.toFinset group :=
  partition_iff (List.mergeSort_perm _ _) (ready _) group

/-- The scan can decide whether to skip choice altogether. If no
link connects different keys, returning the whole set is exact. Conversely,
if the whole set is a maximal answer then no such link could exist.
An empty answer set of keys still needs the caller's nonempty firing test. -/
theorem whole_iff {xs : List (Use O I)} (perm : xs.Perm (events matchAt ids))
    (sorted : xs.Pairwise Before) :
    Agrees id (links xs) ↔
      ∀ t, (Cut.plan matchAt).Completes ids.toFinset ∅ t ↔ t = ids.toFinset := by
  rw [partition_iff perm sorted]
  change (Cut.plan matchAt).Feasible ids.toFinset ↔ _
  constructor
  · intro fit
    exact ((Cut.plan matchAt).independent fit).2
  · intro only
    have full := (only ids.toFinset).mpr rfl
    exact (((Cut.plan matchAt).maximal_iff _ _).mp full).2.1

end Rows

namespace Examples

def reader : Use Nat Nat := ⟨10,2,false⟩
def taker : Use Nat Nat := ⟨10,1,true⟩
def other : Use Nat Nat := ⟨11,3,true⟩

theorem together :
    links [taker,reader,other] = [(1,2)] ∧ links [reader,reader] = [] := by
  decide

theorem shuffled (group : Nat → B) :
    Agrees group (links (ordered [reader,other,taker])) ↔ group 1 = group 2 := by
  have perm : (ordered [reader,other,taker]).Perm [reader,other,taker] :=
    List.mergeSort_perm _ _
  rw [agrees_iff (ready _), respects_perm perm]
  simp [Respects,reader,other,taker]

theorem repeated_reader : Agrees id (links [reader,reader]) ∧
    Agrees id (links [taker,taker]) ∧ ¬ Agrees id (links [taker,reader]) := by
  simp [Agrees,links,fromRow,taker,reader]

theorem wrong_first :
    links [reader,taker] = [] ∧ ¬Respects id [reader,taker] := by
  refine ⟨by decide,fun h => ?_⟩
  exact (by decide : (1 : Nat) ≠ 2) (h taker (by simp) rfl reader (by simp) rfl)

theorem interrupted_group :
    links [taker,other,reader] = [] ∧ ¬Respects id [taker,other,reader] := by
  refine ⟨by decide,fun h => ?_⟩
  exact (by decide : (1 : Nat) ≠ 2) (h taker (by simp) rfl reader (by simp) rfl)

end Examples

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.OccurrenceScan
