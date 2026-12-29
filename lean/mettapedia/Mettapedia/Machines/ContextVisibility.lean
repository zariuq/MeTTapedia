module

public import Mettapedia.Machines.CellHeapPacking

/-!
# When a question can use an entire context unchanged

A question starts with a finite set of visible names. A fact is
reachable if its judgment can be read and all its input names are
reachable. Its outputs then extend the set of names. A request for
a whole context also takes facts without waiting for their inputs.

Selection and compact numbering are different operations. All inputs
can be reachable while the rank of one changes. The test below is exact
for keeping the names of the question and every occurrence of every
fact unchanged. It can be applied to a cached part and an extension
without iterating the reachability relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ContextVisibility

open CellHeapPacking

universe u

/-- Only the interface visible to the question is recorded. Bindings
have no judgment. Keeping both lists retains order and multiplicity. -/
structure Fact (J : Type u) where
  judgment : Option J
  inputs : List Nat
  outputs : List Nat

structure Request (J : Type u) where
  names : Finset Nat
  reads : J → Prop
  whole : Bool

variable {J : Type u} {r : Request J} {fs : List (Fact J)} {f : Fact J} {n : Nat}

def Fact.names (f : Fact J) : List Nat := f.inputs ++ f.outputs

def Selected (r : Request J) (f : Fact J) : Prop :=
  r.whole = true ∨ ∀ j, f.judgment = some j → r.reads j

inductive Reaches (r : Request J) (fs : List (Fact J)) : Nat → Prop
  | start {n : Nat} : n ∈ r.names → Reaches r fs n
  | fact {f : Fact J} {n : Nat} : f ∈ fs → Selected r f →
      (r.whole = false → ∀ i ∈ f.inputs, Reaches r fs i) → n ∈ f.names → Reaches r fs n

def Enabled (r : Request J) (fs : List (Fact J)) (f : Fact J) : Prop :=
  Selected r f ∧ (r.whole = false → ∀ i ∈ f.inputs, Reaches r fs i)

def rename (keys : Finset Nat) (f : Fact J) : Fact J :=
  { f with inputs := f.inputs.map (rank keys), outputs := f.outputs.map (rank keys) }

open scoped Classical in
noncomputable def reached (r : Request J) (fs : List (Fact J)) :=
  (r.names ∪ (fs.flatMap Fact.names).toFinset).filter (Reaches r fs)

open scoped Classical in
noncomputable def project (r : Request J) (fs : List (Fact J)) :=
  (fs.filter (fun f => decide (Enabled r fs f))).map (rename (reached r fs))

theorem reached_iff : n ∈ reached r fs ↔ Reaches r fs n := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  cases h with
  | start m => exact Finset.mem_union.mpr (.inl m)
  | fact m _ _ occurs =>
    exact Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,m,occurs⟩)))

/-- Being below the first gap is equivalent to being present and
retaining one's rank. The endpoint must be included. -/
def Fixed (keys : Finset Nat) (n : Nat) := ∀ i ≤ n, i ∈ keys

theorem fixed_iff {keys : Finset Nat} : Fixed keys n ↔ n ∈ keys ∧ rank keys n = n := by
  have sub : keys.filter (· < n) ⊆ Finset.range n :=
    fun _ m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2
  constructor
  · intro h
    have eq : keys.filter (· < n) = Finset.range n := by
      exact Finset.Subset.antisymm sub fun i m =>
        Finset.mem_filter.mpr ⟨h i (Nat.le_of_lt (Finset.mem_range.mp m)),Finset.mem_range.mp m⟩
    exact ⟨h n (Nat.le_refl n),by rw [rank,eq,Finset.card_range]⟩
  · rintro ⟨kept,same⟩ i order
    rcases Nat.eq_or_lt_of_le order with rfl | earlier
    · exact kept
    · have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_range]; exact Nat.le_of_eq same.symm)
      have found := Finset.mem_range.mpr earlier
      rw [← eq] at found
      exact (Finset.mem_filter.mp found).1

def Ready (r : Request J) (fs : List (Fact J)) : Prop :=
  ∀ f ∈ fs, Selected r f ∧ ∀ i ∈ f.names, Fixed r.names i

theorem Ready.enabled (h : Ready r fs) (mem : f ∈ fs) : Enabled r fs f := by
  obtain ⟨sel,stable⟩ := h f mem
  exact ⟨sel,fun _ i input => .start
    ((fixed_iff.mp (stable i (List.mem_append_left _ input))).1)⟩

theorem Ready.closed (h : Ready r fs) : reached r fs = r.names := by
  ext i
  rw [reached_iff]
  constructor
  · intro reach
    cases reach with
    | start m => exact m
    | fact m _ _ seen => exact (fixed_iff.mp ((h _ m).2 _ seen)).1
  · exact fun known => .start known

private theorem map_same {α : Type u} {a : α → α} {xs : List α} :
    xs.map a = xs ↔ ∀ x ∈ xs, a x = x := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons,List.cons.injEq,ih,List.forall_mem_cons]

theorem rename_iff {keys : Finset Nat} :
    rename keys f = f ↔ ∀ i ∈ f.names, rank keys i = i := by
  obtain ⟨j,ins,outs⟩ := f
  simp only [rename,Fact.names,Fact.mk.injEq,true_and,map_same,List.forall_mem_append]

theorem project_iff :
    project r fs = fs ↔
      (∀ a ∈ fs, Enabled r fs a) ∧ (∀ a ∈ fs, ∀ i ∈ a.names, rank (reached r fs) i = i) := by
  classical
  have keep : fs.filter (fun f => decide (Enabled r fs f)) = fs ↔ ∀ a ∈ fs, Enabled r fs a := by
    simp [List.filter_eq_self]
  unfold project
  constructor
  · intro h
    have equality : fs.filter (fun f => decide (Enabled r fs f)) = fs :=
      List.filter_sublist.eq_of_length (by simpa only [List.length_map] using congrArg List.length h)
    rw [equality] at h
    exact ⟨keep.mp equality,fun a m => rename_iff.mp (map_same.mp h a m)⟩
  · rintro ⟨all,stable⟩
    rw [keep.mpr all]
    exact map_same.mpr fun a m => rename_iff.mpr (stable a m)

/-- This condition is also necessary when the question must observe
the same name set and the same ordered occurrences. -/
theorem reuse_iff :
    reached r fs = r.names ∧ project r fs = fs ↔ Ready r fs := by
  rw [project_iff]
  constructor
  · rintro ⟨same,enabled,stable⟩ a m
    obtain ⟨select,inputs⟩ := enabled a m
    refine ⟨select,fun n seen => fixed_iff.mpr ?_⟩
    rw [← same]
    exact ⟨reached_iff.mpr (.fact m select inputs seen),stable a m n seen⟩
  · intro ok
    rw [ok.closed]
    exact ⟨rfl,fun _ m => ok.enabled m,fun a m n seen => (fixed_iff.mp ((ok a m).2 n seen)).2⟩

theorem append_iff {xs ys : List (Fact J)} :
    Ready r (xs ++ ys) ↔ Ready r xs ∧ Ready r ys := by
  simp only [Ready,List.forall_mem_append]

theorem extend_iff {xs : List (Fact J)} :
    Ready r (xs ++ [f]) ↔ Ready r xs ∧ Selected r f ∧ ∀ i ∈ f.names, Fixed r.names i := by
  rw [append_iff]
  simp [Ready]

/-- Split the comparison into the two tests that can be answered by
summaries. No ordering of the occurrences is needed for either test. -/
def bound (fs : List (Fact J)) : Nat :=
  (fs.flatMap Fact.names).foldr (fun n high => max (n+1) high) 0

def judgments (fs : List (Fact J)) := fs.filterMap Fact.judgment

def FirstGap (keys : Finset Nat) (gap : Nat) : Prop :=
  gap ∉ keys ∧ ∀ n < gap, n ∈ keys

theorem fixed_at {keys : Finset Nat} {gap : Nat} (h : FirstGap keys gap) :
    Fixed keys n ↔ n < gap := by
  constructor
  · intro yes
    exact Nat.lt_of_not_ge (fun ge => h.1 (yes gap ge))
  · exact fun lt i smaller => h.2 i (Nat.lt_of_le_of_lt smaller lt)

theorem bound_iff {k : Nat} :
    bound fs ≤ k ↔ ∀ f ∈ fs, ∀ n ∈ f.names, n < k := by
  have high (xs : List Nat) :
      xs.foldr (fun n current => max (n+1) current) 0 ≤ k ↔ ∀ n ∈ xs, n < k := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons,max_le_iff,ih,List.forall_mem_cons,Nat.succ_le_iff]
  rw [bound,high]
  simp only [List.mem_flatMap,forall_exists_index,and_imp]
  exact ⟨fun h a ha n hn => h n a ha hn,fun h n a ha hn => h a ha n hn⟩

theorem selected_iff : (∀ f ∈ fs, Selected r f) ↔
    r.whole = true ∨ ∀ j ∈ judgments fs, r.reads j := by
  by_cases all : r.whole = true
  · exact iff_of_true (fun _ _ => .inl all) (.inl all)
  simp only [Selected,all,Bool.false_eq_true,false_or,judgments,List.mem_filterMap,forall_exists_index,and_imp]
  exact ⟨fun h j a ha eq => h a ha j eq,fun h a ha j eq => h j a ha eq⟩

theorem summary_iff {gap : Nat} (first : FirstGap r.names gap) :
    reached r fs = r.names ∧ project r fs = fs ↔
      (r.whole = true ∨ ∀ j ∈ judgments fs, r.reads j) ∧ bound fs ≤ gap := by
  rw [reuse_iff,← selected_iff,bound_iff]
  exact ⟨fun h => ⟨fun a m => (h a m).1,
      fun a m i seen => (fixed_at first).mp ((h a m).2 i seen)⟩,
    fun h a m => ⟨h.1 a m,fun i seen => (fixed_at first).mpr (h.2 a m i seen)⟩⟩

theorem all_nameless (plain : ∀ a ∈ fs, a.names = []) (kept : ∀ a ∈ fs, Selected r a) :
    reached r fs = r.names ∧ project r fs = fs := by
  refine reuse_iff.mpr fun a m => ⟨kept a m,?_⟩
  simp [plain a m]

/-- Independently of which cached context is tried, the same test
applies on both parts, including repeated occurrences. -/
theorem reuse_parts {xs ys : List (Fact J)} :
    reached r (xs ++ ys) = r.names ∧ project r (xs ++ ys) = xs ++ ys ↔
      (reached r xs = r.names ∧ project r xs = xs) ∧
      (reached r ys = r.names ∧ project r ys = ys) := by
  rw [reuse_iff,append_iff,reuse_iff,reuse_iff]

namespace Examples

def sparse : Request Nat := ⟨{0,3},fun j => j = 1,false⟩
def visible : Fact Nat := ⟨some 1,[0],[0,0]⟩
def side : Fact Nat := ⟨some 2,[0],[]⟩
def one : Fact Nat := ⟨none,[0],[1]⟩
def two : Fact Nat := ⟨some 1,[1],[2]⟩
def late : Fact Nat := ⟨some 1,[3],[]⟩

theorem gap : FirstGap sparse.names 1 := by
  refine ⟨by decide,fun n h => ?_⟩
  have : n = 0 := by omega
  subst n
  decide

theorem repeats :
    reached sparse [visible,visible] = sparse.names ∧
    project sparse [visible,visible] = [visible,visible] := by
  apply (summary_iff gap).mpr
  exact ⟨.inr (by simp [judgments,visible,sparse]),by decide⟩

theorem later : 2 ∈ reached sparse [two,one] := by
  have first : Reaches sparse [two,one] 1 := .fact (f := one)
    (by simp) (.inr (by simp [one]))
    (by intro _ i h; simp [one] at h; subst i; exact .start (by decide)) (by simp [Fact.names,one])
  exact reached_iff.mpr (.fact (f := two) (by simp) (.inr (by simp [two,sparse]))
    (by intro _ i h; simp [two] at h; subst i; exact first) (by simp [Fact.names,two]))

theorem renamed : Enabled sparse [late] late ∧ project sparse [late] ≠ [late] := by
  have enabled : Enabled sparse [late] late :=
    ⟨.inr (by simp [sparse,late]),by intro _ i m; simp [late] at m; subst i; exact .start (by decide)⟩
  refine ⟨enabled,fun same => ?_⟩
  have fixed := (project_iff.mp same).2 late List.mem_cons_self 3 (by decide)
  have no : 1 ∉ reached sparse [late] := by
    rw [reached_iff]
    intro h
    cases h with
    | start m => exact (by decide : 1 ∉ sparse.names) m
    | fact m _ _ seen =>
      obtain rfl := List.mem_singleton.mp m
      exact (by decide : 1 ∉ late.names) seen
  exact no ((fixed_iff.mpr ⟨reached_iff.mpr (.start (by decide)),fixed⟩) 1 (by decide))

theorem hidden : project sparse [side] = [] := by
  have unavailable : ¬ Enabled sparse [side] side := by
    intro ok
    have impossible := ok.1
    simp [Selected,side,sparse] at impossible
  simp [project,unavailable]

end Examples

end Mettapedia.Machines.ContextVisibility
