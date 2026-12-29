module

public import Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa
public import Mettapedia.GSLT.Compilation.AnswerSearch.Fusion

/-!
# Sharing the condition in Small PeTTa

Two complementary inferences may ask the very same question. For pure
completed searches with a unique condition bag, each condition occurrence
can be sent to its selected arm immediately. All result occurrences survive,
including repetitions. The order can change. If a producer can make
inconsistent choices on the two calls, the transformation is unsound.

The proof works at the least relation of finite reports. In particular
the use of `Loop` in a losing branch does not require a termination proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa.Sharing

open Search Bags

abbrev Bag := Multiset Term
abbrev Oracle := Replies Term Term

def together (c a b : Term) : Clause Term Term :=
  .use c fun v => if v = .yes then ask a else ask b

theorem distribute (ρ : Oracle) (c a b : Term) (stable : Stable (ρ c)) (m : Bag) :
    ends ((Clause.alt (guardYes c a) (guardOther c b)).read .written ρ) m ↔
      ends ((together c a b).read .written ρ) m := by
  apply fuse ρ c stable
    (fun v => if v = .yes then ask a else .fail)
    (fun v => if v = .yes then .fail else ask b)
    (fun v => if v = .yes then ask a else ask b)
  intro x n
  rw [Clause.read, ends_choice]
  by_cases eq : x = .yes <;> simp [eq, ends_fail]

def sharedValue (swap : Bool) : Definition Term Term :=
  valueWhen fun c a b => together c (if swap then b else a) (if swap then a else b)

theorem shared_positive (swap : Bool) (q : Term) : Positive (sharedValue swap q) := by
  unfold sharedValue
  apply positiveWhen
  intro c a b
  refine .use fun v => ?_
  split <;> exact .use fun _ => .give

theorem local_share (swap : Bool) (ρ : Oracle) (stable : ∀ q, Stable (ρ q)) (q : Term) (m : Bag) :
    ends ((value swap q).read .written ρ) m ↔
      ends ((sharedValue swap q).read .written ρ) m := by
  cases q with
  | cond => exact distribute _ _ _ _ (stable _) _
  | _ => rfl

/-! ## Lifting the local exchange through all recursive calls -/

theorem share_iff (swap : Bool) (q : Term) (m : Bag) :
    (value swap).Ends .written q m ↔ (sharedValue swap).Ends .written q m :=
  ⟨refinement (positive swap) (shared_positive swap)
     (fun ρ stable q m => (local_share swap ρ stable q m).mp) q m,
   refinement (shared_positive swap) (positive swap)
     (fun ρ stable q m => (local_share swap ρ stable q m).mpr) q m⟩

/-! ## Why the condition must have a stable completed bag -/

/-- A first answer can come from either traversal. The remaining questions
are pure singletons. This is a local environment for the two conditionals. -/
def unstable : Oracle
  | .loop => once (fun r => r = .done [.yes, .no] ∨ r = .done [.no, .yes])
  | x => exactList [x]

theorem unstable_answers (vs : List Term) :
    unstable .loop (.done vs) ↔ vs = [.yes] ∨ vs = [.no] := by
  constructor
  · rintro ⟨_, rfl | rfl, result⟩
    · exact .inl (Report.done.inj result)
    · exact .inr (Report.done.inj result)
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

theorem not_stable : ¬ Stable (unstable .loop) := by
  intro stable
  have bad := stable [.yes] [.no] ((unstable_answers _).mpr (.inl rfl))
    ((unstable_answers _).mpr (.inr rfl))
  simp at bad

private theorem passthrough (t : Term) (ordinary : unstable t = exactList [t]) (xs : List Term) :
    (ask t).read .written unstable (.done xs) ↔ xs = [t] := by
  rw [ask, Clause.read, bind_done]
  simp [ordinary, start, exactList, series, append, Clause.read]

/-- Asking twice can take both arms even though every *single* first
answer chooses only one. Merely returning the same set of possible values
is insufficient to license sharing. -/
theorem unstable_cannot_share :
    let m : Bag := [Term.red, Term.blue]
    ends ((value false (.cond .loop .red .blue)).read .written unstable) m ∧
    ¬ ends ((sharedValue false (.cond .loop .red .blue)).read .written unstable) m := by
  have chosen : (ask .red).read .written unstable (.done [.red]) :=
    (passthrough .red rfl _).mpr rfl
  have other : (ask .blue).read .written unstable (.done [.blue]) :=
    (passthrough .blue rfl _).mpr rfl
  constructor
  · have a : (guardYes .loop .red).read .written unstable (.done [.red]) :=
      bind_done.mpr ⟨[.yes], Or.inr ((unstable_answers _).mpr (.inl rfl)),
        ⟨[.red], [], chosen, rfl, rfl⟩⟩
    have b : (guardOther .loop .blue).read .written unstable (.done [.blue]) :=
      bind_done.mpr ⟨[.no], Or.inr ((unstable_answers _).mpr (.inr rfl)),
        ⟨[.blue], [], other, rfl, rfl⟩⟩
    exact ⟨[.red, .blue], Or.inl ⟨[.red], [.blue], a, b, rfl⟩, rfl⟩
  · change ¬ ends ((together .loop .red .blue).read .written unstable) _
    rw [together, ends_use]
    rintro ⟨xs, picked, rest⟩
    rcases (unstable_answers xs).mp picked with rfl | rfl
    · obtain ⟨_, _, ⟨as, branch, rfl⟩, empty, eq⟩ := (rows_cons ..).mp rest
      rw [(rows_nil ..).mp empty, add_zero, (passthrough .red rfl as).mp branch] at eq
      have count := congrArg Multiset.card eq
      simp at count
    · obtain ⟨_, _, ⟨as, branch, rfl⟩, empty, eq⟩ := (rows_cons ..).mp rest
      rw [(rows_nil ..).mp empty, add_zero, (passthrough .blue rfl as).mp branch] at eq
      have count := congrArg Multiset.card eq
      simp at count

end Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa.Sharing
