module

public import Std.Data.HashSet.Lemmas
public import Init.Data.List.Lemmas

/-! # Stable first representatives of a list under a key -/

@[expose] public section
set_option autoImplicit false

namespace List.FirstByKey

universe u v
variable {α : Type u} {κ : Type v} [BEq κ] [Hashable κ]

/-- Emit the first item with each key, preserving the original item and order. -/
def select (key : α → κ) (items : List α) : List α :=
  scan items {} []
where
  scan : List α → Std.HashSet κ → List α → List α
    | [], _, reversed => reversed.reverse
    | item :: rest, seen, reversed =>
      let (known, next) := seen.containsThenInsert (key item)
      scan rest next (if known then reversed else item :: reversed)

private theorem scan_eq [LawfulBEq κ] (key : α → κ) (items : List α)
    (seen : Std.HashSet κ) (reversed : List α)
    (represents : ∀ k, seen.contains k = reversed.any (fun item => k == key item)) :
    select.scan key items seen reversed =
      List.eraseDupsBy.loop (fun a b => key a == key b) items reversed := by
  induction items generalizing seen reversed with
  | nil => rfl
  | cons item rest ih =>
    simp only [select.scan, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd,
      List.eraseDupsBy.loop]
    rw [← represents (key item)]
    cases known : seen.contains (key item) with
    | false =>
      apply ih
      intro k
      simp [Std.HashSet.contains_insert, List.any_cons, represents, BEq.comm]
    | true =>
      apply ih
      intro k
      by_cases same : k = key item
      · subst k
        simp [Std.HashSet.contains_insert, ← represents, known]
      · simp [Std.HashSet.contains_insert, represents, Ne.symm same]

theorem select_eq_eraseDupsBy [LawfulBEq κ] (key : α → κ) (items : List α) :
    select key items = items.eraseDupsBy (fun a b => key a == key b) :=
  scan_eq key items {} [] (by simp)

theorem select_id [LawfulBEq κ] (items : List κ) :
    select id items = items.eraseDups :=
  select_eq_eraseDupsBy id items

/-- A property can be checked on the first representatives when it transports
between equal keys on the actual input. -/
theorem forall_select [LawfulBEq κ] (key : α → κ) (items : List α) (P : α → Prop)
    (transport : ∀ a ∈ items, ∀ b ∈ items, key a = key b → P a → P b) :
    (∀ a ∈ select key items, P a) ↔ ∀ a ∈ items, P a := by
  match items with
  | [] => simp [select_eq_eraseDupsBy]
  | first :: rest =>
    let tail := rest.filter (fun b => !(key b == key first))
    have step : select key (first :: rest) = first :: select key tail := by
      simp [select_eq_eraseDupsBy, List.eraseDupsBy_cons, tail]
    have inside {b : α} (member : b ∈ tail) : b ∈ first :: rest :=
      List.mem_cons_of_mem _ (List.mem_filter.mp member).1
    rw [step, List.forall_mem_cons, List.forall_mem_cons,
      forall_select key tail P (fun a ha b hb => transport a (inside ha) b (inside hb))]
    constructor
    · rintro ⟨atFirst, later⟩
      refine ⟨atFirst, fun b hb => ?_⟩
      by_cases same : key first = key b
      · exact transport first List.mem_cons_self b (List.mem_cons_of_mem _ hb) same atFirst
      · exact later b (List.mem_filter.mpr ⟨hb, by simp [Ne.symm same]⟩)
    · rintro ⟨atFirst, later⟩
      exact ⟨atFirst, fun b hb => later b (List.mem_filter.mp hb).1⟩
termination_by items.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Test representatives as they are encountered, stopping at the first rejection. -/
def all (key : α → κ) (test : α → Bool) (items : List α) : Bool :=
  scan items {}
where
  scan : List α → Std.HashSet κ → Bool
    | [], _ => true
    | item :: rest, seen =>
      let (known, next) := seen.containsThenInsert (key item)
      (known || test item) && scan rest next

private theorem all_scan (key : α → κ) (test : α → Bool) (items : List α)
    (seen : Std.HashSet κ) (reversed : List α) :
    (select.scan key items seen reversed).all test =
      (reversed.all test && all.scan key test items seen) := by
  induction items generalizing seen reversed with
  | nil => simp [select.scan, all.scan]
  | cons item rest ih =>
    simp only [select.scan, all.scan, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd]
    cases seen.contains (key item) <;> simp [ih, Bool.and_assoc, Bool.and_left_comm]

theorem all_eq_select (key : α → κ) (test : α → Bool) (items : List α) :
    all key test items = (select key items).all test := by
  simpa [all, select] using (all_scan key test items {} []).symm

end List.FirstByKey
