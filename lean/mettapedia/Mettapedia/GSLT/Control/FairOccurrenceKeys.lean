module

public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Core.KeyOrder

/-! # Recovering guest order at a completed answer frontier

Each advance records the key of its occurrence in the current menu.
Sorted menus give shortlex order on complete histories. A reordered
delivery of the same occurrences can recover the source prefix by
sorting these histories. Every completed report retains its own key.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.FairOccurrenceEnumeration

open Mettapedia.GSLT.Control.AuthoredEvaluation (AnswerDemand)

variable {S K A : Type*}

def keyedNext (menu : S → List (K × S)) (q : List K × S) : List (List K × S) :=
  (menu q.2).map fun child => (q.1 ++ [child.1], child.2)

def keyedReport (report : S → Option A) (q : List K × S) : Option (List K × A) :=
  (report q.2).map (q.1, ·)

def keyedPrefix (menu : S → List (K × S)) (report : S → Option A) (start : S) (rounds : Nat) :
    List (List K × A) :=
  prefixAnswers (keyedNext menu) (keyedReport report) [([], start)] rounds

private theorem append_lex_of_equal_length {r : K → K → Prop} {first second : List K}
    (before : List.Lex r first second) (same : first.length = second.length) (x y : K) :
    List.Lex r (first ++ [x]) (second ++ [y]) := by
  induction before with
  | nil => simp at same
  | rel edge => exact .rel edge
  | cons _ ih => exact .cons (ih (by simpa using same))

theorem keyed_depth (menu : S → List (K × S)) (start : S) (n : Nat)
    {q : List K × S} (found : q ∈ layer (keyedNext menu) n [([], start)]) : q.1.length = n := by
  induction n generalizing q with
  | zero => obtain rfl := List.mem_singleton.mp found; rfl
  | succ n ih =>
    change q ∈ (layer (keyedNext menu) n [([], start)]).flatMap (keyedNext menu) at found
    obtain ⟨parent, earlier, added⟩ := List.mem_flatMap.mp found
    obtain ⟨child, _, rfl⟩ := List.mem_map.mp added
    simp [ih earlier]

theorem keyed_layer_order {r : K → K → Prop} (menu : S → List (K × S))
    (ordered : ∀ s, (menu s).Pairwise (fun a b => r a.1 b.1)) (start : S) (n : Nat) :
    (layer (keyedNext menu) n [([], start)]).Pairwise (fun a b => List.Lex r a.1 b.1) := by
  induction n with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
    rw [layer, List.pairwise_flatMap]
    constructor
    · intro parent _
      rw [keyedNext, List.pairwise_map]
      exact (ordered parent.2).imp fun {a b} before => List.Lex.append_left r (.rel before) parent.1
    · apply ih.imp_of_mem
      intro a b aHere bHere order x xHere y yHere
      obtain ⟨child, _, rfl⟩ := List.mem_map.mp xHere
      obtain ⟨other, _, rfl⟩ := List.mem_map.mp yHere
      exact append_lex_of_equal_length order ((keyed_depth menu start n aHere).trans
        (keyed_depth menu start n bHere).symm) child.1 other.1

private theorem batch_depth (menu : S → List (K × S)) (report : S → Option A) (start : S) (n : Nat)
    {a : List K × A} (found : a ∈ batch (keyedNext menu) (keyedReport report) [([], start)] n) :
    a.1.length = n := by
  obtain ⟨parent, earlier, visible⟩ := List.mem_filterMap.mp found
  obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp visible
  exact keyed_depth menu start n earlier

private theorem batch_key_order {r : K → K → Prop} (menu : S → List (K × S))
    (ordered : ∀ s, (menu s).Pairwise (fun a b => r a.1 b.1))
    (report : S → Option A) (start : S) (n : Nat) :
    (batch (keyedNext menu) (keyedReport report) [([], start)] n).Pairwise
      (fun a b => List.Shortlex r a.1 b.1) := by
  have lex : (batch (keyedNext menu) (keyedReport report) [([], start)] n).Pairwise
      (fun a b => List.Lex r a.1 b.1) := by
    rw [batch, List.pairwise_filterMap]
    apply (keyed_layer_order menu ordered start n).imp
    intro p q before a readA b readB
    obtain ⟨first, _, rfl⟩ := Option.map_eq_some_iff.mp readA
    obtain ⟨second, _, rfl⟩ := Option.map_eq_some_iff.mp readB
    exact before
  exact lex.imp_of_mem fun {a b} ha hb before => List.Shortlex.of_lex
    ((batch_depth menu report start n ha).trans (batch_depth menu report start n hb).symm) before

theorem keyed_prefix_order {r : K → K → Prop} (menu : S → List (K × S))
    (ordered : ∀ s, (menu s).Pairwise (fun a b => r a.1 b.1))
    (report : S → Option A) (start : S) (rounds : Nat) :
    (keyedPrefix menu report start rounds).Pairwise (fun a b => List.Shortlex r a.1 b.1) := by
  induction rounds with
  | zero => exact .nil
  | succ rounds ih =>
    change (prefixAnswers (keyedNext menu) (keyedReport report) [([],start)] (rounds + 1)).Pairwise _
    rw [prefix_succ, List.pairwise_append]
    refine ⟨ih, batch_key_order menu ordered report start rounds, ?_⟩
    intro earlier before later latest
    obtain ⟨depth, within, found⟩ := List.mem_flatMap.mp before
    have smaller := List.mem_range.mp within
    apply List.Shortlex.of_length_lt
    rw [batch_depth menu report start depth found, batch_depth menu report start rounds latest]
    exact smaller

/-- A completed frontier with exactly the source occurrences has a unique
ordered reading. This preserves even equal answers from distinct paths. -/
theorem completed_prefix_exact {r : K → K → Prop} [Std.Asymm r] (menu : S → List (K × S))
    (ordered : ∀ s, (menu s).Pairwise (fun a b => r a.1 b.1)) (report : S → Option A) (start : S)
    (rounds : Nat) {actual : List (List K × A)}
    (occurrences : actual.Perm (keyedPrefix menu report start rounds))
    (sorted : actual.Pairwise (fun a b => List.Shortlex r a.1 b.1)) :
    actual = keyedPrefix menu report start rounds := by
  apply List.Perm.eq_of_pairwise _ sorted (keyed_prefix_order menu ordered report start rounds) occurrences
  intro a b _ _ ab ba
  exact False.elim (asymm ab ba)

/-- Completeness of an occurrence-indexed table suffices for ordered
readback when its published keys are distinct and in order. -/
theorem completed_support_exact {r : K → K → Prop} [Std.Asymm r] (menu : S → List (K × S))
    (ordered : ∀ s, (menu s).Pairwise (fun a b => r a.1 b.1)) (report : S → Option A) (start : S)
    (rounds : Nat) {actual : List (List K × A)}
    (supports : ∀ a, a ∈ actual ↔ a ∈ keyedPrefix menu report start rounds)
    (sorted : actual.Pairwise (fun a b => List.Shortlex r a.1 b.1)) :
    actual = keyedPrefix menu report start rounds := by
  have unique {rows : List (List K × A)}
      (read : rows.Pairwise (fun a b => List.Shortlex r a.1 b.1)) : rows.Nodup := by
    apply read.imp
    intro a b ordered equal
    subst b
    exact asymm ordered ordered
  have perm := (List.perm_ext_iff_of_nodup (unique sorted)
    (unique (keyed_prefix_order menu ordered report start rounds))).mpr supports
  exact completed_prefix_exact menu ordered report start rounds perm sorted

theorem keyed_prefix_extension (menu : S → List (K × S)) (report : S → Option A) (start : S)
    (completed later : Nat) : ∃ tail,
      keyedPrefix menu report start (completed + later) = keyedPrefix menu report start completed ++ tail := by
  induction later with
  | zero => exact ⟨[], by simp⟩
  | succ later ih =>
    obtain ⟨tail, read⟩ := ih
    refine ⟨tail ++ batch (keyedNext menu) (keyedReport report) [([], start)] (completed + later), ?_⟩
    unfold keyedPrefix at read ⊢
    rw [← Nat.add_assoc, prefix_succ, read, List.append_assoc]

/-- Later waves preserve a finite quota satisfied in a completed prefix,
independently of the completion status reported for the remaining work. -/
theorem keyed_quota_stable (menu : S → List (K × S)) (report : S → Option A) (start : S)
    (completed later quota : Nat) (earlyStatus lateStatus : Status)
    (enough : quota ≤ (keyedPrefix menu report start completed).length) :
    (AnswerDemand.take quota).observe (keyedPrefix menu report start (completed + later)) lateStatus =
      (AnswerDemand.take quota).observe (keyedPrefix menu report start completed) earlyStatus := by
  obtain ⟨tail, extension⟩ := keyed_prefix_extension menu report start completed later
  have enoughLater : quota ≤ (keyedPrefix menu report start completed ++ tail).length := by simp; omega
  rw [extension]
  simp only [AnswerDemand.observe, enough, enoughLater, ite_true, List.take_append_of_le_length enough]

end Mettapedia.GSLT.Control.FairOccurrenceEnumeration
