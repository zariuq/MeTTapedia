module

public import Mettapedia.Computability.RegularLanguages.Lexer

/-!
# Stable selection of lexical alternatives

Candidates are already ordered by the lexical policy. Each token
definition keeps its first candidate, including the original payload.
The output is a sublist of the input. Equal payloads from distinct
definitions remain distinct occurrences.

The combination operation gives the ordered result on an earlier block
priority over that on a later block. Its associativity allows arbitrary
rebracketing, but exchanging two blocks need not preserve selection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

universe u v
variable {α : Type u} {κ : Type v}

section

open List

variable [DecidableEq κ] (key : α → κ)

/-- Selection in the presence of already reported kinds. -/
def visit : List κ → List α → List α
  | _,[] => []
  | seen,a :: as =>
    if key a ∈ seen then visit seen as else a :: visit (key a :: seen) as

def select (xs : List α) := visit key [] xs

def First (x : α) (xs : List α) : Prop :=
  ∃ before after, xs = before ++ x :: after ∧ key x ∉ before.map key

omit [DecidableEq κ] in
theorem first_cons {x y : α} {xs : List α} :
    First key x (y :: xs) ↔ x = y ∨ key x ≠ key y ∧ First key x xs := by
  constructor
  · rintro ⟨before,after,e,new⟩
    cases before with
    | nil =>
      cases e
      exact .inl rfl
    | cons a rest =>
      cases e
      exact .inr ⟨fun h => new (by simp [h]),
        rest,after,rfl,fun mem => new (List.mem_cons_of_mem _ mem)⟩
  · rintro (rfl | ⟨ne,before,after,rfl,new⟩)
    · exact ⟨[],xs,rfl,by simp⟩
    · exact ⟨y :: before,after,rfl,by simp [ne,new]⟩

theorem mem_visit {x : α} {seen : List κ} {xs : List α} :
    x ∈ visit key seen xs ↔ key x ∉ seen ∧ First key x xs := by
  induction xs generalizing seen with
  | nil => simp [visit,First]
  | cons y ys ih =>
    rw [visit,first_cons]
    split
    · rename_i old
      rw [ih]
      by_cases same : key x = key y
      · simp [same,old]
      · have diff : x ≠ y := fun e => same (congrArg _ e)
        simp [same,diff]
    · rename_i fresh
      rw [List.mem_cons,ih,List.mem_cons]
      by_cases e : x = y
      · subst y; simp [fresh]
      · simp [e]; tauto

theorem mem_select {x : α} {xs : List α} :
    x ∈ select key xs ↔ First key x xs := by simp [select,mem_visit]

theorem visit_sublist (xs : List α) (seen : List κ) : visit key seen xs <+ xs := by
  induction xs generalizing seen with
  | nil => exact .slnil
  | cons y ys ih =>
    rw [visit]
    split
    · exact .cons _ (ih _)
    · exact .cons_cons _ (ih _)

theorem sublist (xs : List α) : select key xs <+ xs := visit_sublist key xs []

theorem visit_distinct (xs : List α) (seen : List κ) :
    ((visit key seen xs).map key).Nodup := by
  induction xs generalizing seen with
  | nil => simp [visit]
  | cons y ys ih =>
    rw [visit]
    split
    · exact ih _
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih _⟩
      intro h
      obtain ⟨x,mem,e⟩ := List.mem_map.mp h
      exact ((mem_visit key).mp mem).1 (by simp [e])

theorem distinct (xs : List α) : ((select key xs).map key).Nodup :=
  visit_distinct key xs []

theorem keys_visit {k : κ} {seen : List κ} {xs : List α} :
    k ∈ (visit key seen xs).map key ↔ k ∉ seen ∧ k ∈ xs.map key := by
  induction xs generalizing seen with
  | nil => simp [visit]
  | cons x xs ih =>
    rw [visit]
    split
    · rename_i old
      rw [ih]
      by_cases same : k = key x <;> simp [same,old]
    · rename_i fresh
      rw [List.map_cons,List.mem_cons,ih,List.mem_cons,List.map_cons,List.mem_cons]
      by_cases same : k = key x
      · subst k; simp [fresh]
      · simp [same]

theorem keys {k : κ} {xs : List α} :
    k ∈ (select key xs).map key ↔ k ∈ xs.map key := by simp [select,keys_visit]

/-- Merge ordered blocks without disturbing the order in either block. -/
def merge (left right : List α) :=
  left ++ right.filter (fun x => decide (key x ∉ left.map key))

theorem mem_merge {x : α} {left right : List α} :
    x ∈ merge key left right ↔ x ∈ left ∨ x ∈ right ∧ key x ∉ left.map key := by
  simp [merge]

theorem keys_merge {k : κ} {left right : List α} :
    k ∈ (merge key left right).map key ↔ k ∈ left.map key ∨ k ∈ right.map key := by
  by_cases h : k ∈ left.map key
  · simp [merge,h]
  · simp only [List.mem_map,mem_merge]
    constructor
    · rintro ⟨a,ha|⟨ha,_⟩,e⟩
      · exact .inl ⟨a,ha,e⟩
      · exact .inr ⟨a,ha,e⟩
    · rintro (⟨a,ha,e⟩ | ⟨a,ha,e⟩)
      · exact ⟨a,.inl ha,e⟩
      · exact ⟨a,.inr ⟨ha,fun bad => h (List.mem_map.mpr (e.symm ▸ bad))⟩,e⟩

@[simp] theorem merge_nil (xs : List α) : merge key xs [] = xs := by simp [merge]
@[simp] theorem nil_merge (xs : List α) : merge key [] xs = xs := by simp [merge]

theorem merge_assoc (a b c : List α) :
    merge key (merge key a b) c = merge key a (merge key b c) := by
  have eq : (fun x => decide (key x ∉ (merge key a b).map key)) =
      (fun x => decide (key x ∉ a.map key) && decide (key x ∉ b.map key)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.and_eq_true,keys_merge,not_or]
  unfold merge at *
  rw [eq,List.filter_append,List.filter_filter,List.append_assoc]

theorem visit_ext {a b : List κ} {xs : List α} (e : ∀ i, i ∈ a ↔ i ∈ b) :
    visit key a xs = visit key b xs := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    rw [visit,visit]
    by_cases h : key x ∈ a
    · rw [ite_eq_left h,ite_eq_left ((e _).mp h)]
      exact ih e
    · rw [ite_eq_right h,ite_eq_right (mt (e _).mpr h)]
      exact congrArg (x :: ·) (ih (fun i => by simp [e]))

theorem visit_append (a b : List α) (seen : List κ) :
    visit key seen (a ++ b) = visit key seen a ++ visit key (seen ++ a.map key) b := by
  induction a generalizing seen with
  | nil => simp [visit]
  | cons x xs ih =>
    rw [List.cons_append,visit,visit]
    split
    · rename_i old
      rw [ih]
      congr 1
      refine visit_ext key fun i => ?_
      simp only [List.mem_append,List.map_cons,List.mem_cons]
      by_cases e : i = key x
      · subst i; simp [old]
      · simp [e]
    · rw [ih,List.cons_append]
      exact congrArg (fun tail => x :: (visit key (key x :: seen) xs ++ tail))
        (visit_ext key (fun i => by simp [or_left_comm]))

theorem visit_filter (blocked seen : List κ) (xs : List α) :
    visit key (blocked ++ seen) xs =
      (visit key seen xs).filter (fun x => decide (key x ∉ blocked)) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [visit,visit]
    by_cases prior : key x ∈ seen
    · rw [ite_eq_left prior,ite_eq_left (List.mem_append_right _ prior),ih]
    rw [ite_eq_right prior,List.filter_cons]
    by_cases stop : key x ∈ blocked
    · rw [ite_eq_left (List.mem_append_left _ stop),ite_eq_right (by simp [stop]),← ih]
      refine visit_ext key fun i => ?_
      by_cases e : i = key x
      · subst i; simp [stop]
      · simp [e]
    · rw [ite_eq_right (by simp [stop,prior]),ite_eq_left (by simp [stop]),← ih]
      exact congrArg (x :: ·) (visit_ext key (fun i => by simp [or_left_comm]))

theorem select_append (a b : List α) :
    select key (a ++ b) = merge key (select key a) (select key b) := by
  change visit key [] (a ++ b) = _
  rw [visit_append,List.nil_append,merge]
  have first : visit key (a.map key) b =
      (visit key [] b).filter (fun x => decide (key x ∉ a.map key)) := by
    simpa only [List.append_nil] using visit_filter key (a.map key) [] b
  rw [first]
  refine congrArg (visit key [] a ++ ·) ?_
  refine List.filter_congr fun x _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,keys]


theorem ordered {R : α → α → Prop} (asymmetric : ∀ a b, R a b → ¬ R b a)
    {x : α} {xs : List α} (sorted : xs.Pairwise R) :
    x ∈ select key xs ↔ x ∈ xs ∧ ∀ y ∈ xs, key y = key x → x = y ∨ R x y := by
  rw [mem_select]
  induction xs with
  | nil => simp [First]
  | cons y ys ih =>
    obtain ⟨prior,tail⟩ := List.pairwise_cons.mp sorted
    rw [first_cons,ih tail,List.mem_cons,List.forall_mem_cons]
    by_cases same : x = y
    · subst y
      exact iff_of_true (.inl rfl) ⟨.inl rfl,fun _ => .inl rfl,fun a h _ => .inr (prior a h)⟩
    constructor
    · rintro (eq | ⟨diff,mem,wins⟩)
      · exact (same eq).elim
      · exact ⟨.inr mem,fun e => (diff e.symm).elim,wins⟩
    · rintro ⟨member,priority,wins⟩
      have mem := member.resolve_left same
      refine .inr ⟨fun e => ?_,mem,wins⟩
      exact asymmetric _ _ (prior x mem) ((priority e.symm).resolve_left same)

@[simp] theorem head_select (xs : List α) : (select key xs).head? = xs.head? := by
  cases xs <;> simp [select,visit]

@[simp] theorem select_empty {xs : List α} : select key xs = [] ↔ xs = [] := by
  cases xs <;> simp [select,visit]

end

end Mettapedia.Computability.RegularLanguages.Lexical
