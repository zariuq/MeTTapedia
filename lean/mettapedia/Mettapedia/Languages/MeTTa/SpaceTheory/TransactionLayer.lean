module

public import Mettapedia.Machines.OrderedDependencyOverlay

/-!
# A transaction's layer over a space

A transaction works on a space of its own until it commits.  That space need not be a
copy: it can be an overlay (`OrderedDependencyOverlay.Layer`), which keeps the places of the
space beneath that it no longer shows, and the rows that came through it.  A space is a
sequence here, since programs see the order of its rows.

* `view_run`: whatever a transaction adds and takes, choosing what it takes by what it sees, a
  layer shows after it exactly the rows that a copy would hold, in the same order.
* `commit_eq_view`: carried out on the space itself, the changes that a layer keeps give what
  the layer shows, when nobody else has changed the space meanwhile.
* `view_nested`: a layer over a layer commits into it as into any other space.
* `view_filled`: a layer that becomes a whole copy shows what it showed, whatever happens
  beneath it afterwards.
* `view_trimmed`: hidden places at the end can be forgotten by lowering the ceiling.

What a failing transaction does to the space needs no theorem: a layer never writes it.  How a
shown place is found beneath without walking is `OverlayIndexedReadback`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.TransactionLayer

open Mettapedia.Machines.OrderedDependencyOverlay (Layer)

universe u

variable {A : Type u}

/-! ## Rows kept by place -/

/-- The rows at the places that `p` keeps, in their order. -/
def keep (p : ℕ → Bool) : List A → List A
  | [] => []
  | x :: rest => if p 0 then x :: keep (fun i => p (i + 1)) rest
                 else keep (fun i => p (i + 1)) rest

/-- How many places before `i` are kept: where the row at `i` stands among the kept ones. -/
def rank (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (if p 0 then 1 else 0) + rank (fun j => p (j + 1)) i

@[simp] theorem keep_nil (p : ℕ → Bool) : keep p ([] : List A) = [] := rfl

theorem keep_congr {p q : ℕ → Bool} (rows : List A) (same : ∀ i < rows.length, p i = q i) :
    keep p rows = keep q rows := by
  induction rows generalizing p q with
  | nil => rfl
  | cons x rest ih =>
      have head := same 0 (Nat.succ_pos _)
      have tail := ih (p := fun i => p (i + 1)) (q := fun i => q (i + 1))
        (fun i h => same (i + 1) (Nat.succ_lt_succ h))
      simp only [keep, head, tail]

@[simp] theorem keep_all (rows : List A) : keep (fun _ => true) rows = rows := by
  induction rows with
  | nil => rfl
  | cons x rest ih => simp only [keep, ite_true, ih]

theorem keep_append (p : ℕ → Bool) (front back : List A) :
    keep p (front ++ back) = keep p front ++ keep (fun i => p (front.length + i)) back := by
  induction front generalizing p with
  | nil => simp only [List.nil_append, keep_nil, List.length_nil, Nat.zero_add]
  | cons x rest ih =>
      have shift : (fun i => p (rest.length + i + 1)) =
          fun i => p ((x :: rest).length + i) := by
        funext i
        congr 1
        simp only [List.length_cons]
        omega
      by_cases first : p 0
      · simp only [List.cons_append, keep, first, ite_true, ih, shift]
      · simp only [List.cons_append, keep, first, ite_false, Bool.false_eq_true, ih, shift]

/-- Keeping among the kept rows is keeping by the place that a row has among them. -/
theorem keep_keep (p q : ℕ → Bool) (rows : List A) :
    keep q (keep p rows) = keep (fun i => p i && q (rank p i)) rows := by
  induction rows generalizing p q with
  | nil => rfl
  | cons x rest ih =>
      cases first : p 0 with
      | true =>
          have place : ∀ i, rank p (i + 1) = rank (fun j => p (j + 1)) i + 1 := by
            intro i
            simp only [rank, first, ite_true, Nat.add_comm]
          have inner : (fun i => p (i + 1) && q (rank p (i + 1))) =
              fun i => p (i + 1) && q (rank (fun j => p (j + 1)) i + 1) := by
            funext i
            rw [place]
          have zero : (p 0 && q (rank p 0)) = q 0 := by simp only [first, Bool.true_and, rank]
          show keep q (if p 0 then x :: keep (fun i => p (i + 1)) rest
              else keep (fun i => p (i + 1)) rest) =
            if (p 0 && q (rank p 0)) then x :: keep (fun i => p (i + 1) && q (rank p (i + 1))) rest
              else keep (fun i => p (i + 1) && q (rank p (i + 1))) rest
          rw [inner, zero, first, ite_eq_left rfl, ← ih (fun i => p (i + 1)) (fun i => q (i + 1))]
          rfl
      | false =>
          have place : ∀ i, rank p (i + 1) = rank (fun j => p (j + 1)) i := by
            intro i
            simp only [rank, first, Bool.false_eq_true, ite_false, Nat.zero_add]
          have inner : (fun i => p (i + 1) && q (rank p (i + 1))) =
              fun i => p (i + 1) && q (rank (fun j => p (j + 1)) i) := by
            funext i
            rw [place]
          have zero : (p 0 && q (rank p 0)) = false := by simp only [first, Bool.false_and]
          show keep q (if p 0 then x :: keep (fun i => p (i + 1)) rest
              else keep (fun i => p (i + 1)) rest) =
            if (p 0 && q (rank p 0)) then x :: keep (fun i => p (i + 1) && q (rank p (i + 1))) rest
              else keep (fun i => p (i + 1) && q (rank p (i + 1))) rest
          rw [inner, zero, first, ite_eq_right Bool.false_ne_true,
            ite_eq_right Bool.false_ne_true, ih]

/-! ## What a program does to a space -/

/-- A change of a space: an atom comes, at the end, or the rows leave that the program chooses
by what it sees.  `remove-atom` of every language is a `take`: of all rows that fit a pattern,
or of the first that is equal. -/
inductive Change (A : Type u) where
  | add (x : A)
  | take (chosen : List A → ℕ → Bool)

/-- A change carried out on the rows themselves. -/
def Change.on : Change A → List A → List A
  | .add x, rows => rows ++ [x]
  | .take chosen, rows => keep (fun i => !chosen rows i) rows

/-- A sequence of changes carried out on the rows themselves: what a copy goes through. -/
def runOn (changes : List (Change A)) (rows : List A) : List A :=
  changes.foldl (fun now change => change.on now) rows

/-! ## Changes through a layer -/

/-- The places beneath that a layer shows. -/
def shows (layer : Layer A) (i : ℕ) : Bool := decide (i < layer.ceiling ∧ i ∉ layer.hidden)

/-- The rows beneath that a layer shows. -/
def beneath (layer : Layer A) (base : List A) : List A := keep (shows layer) base

/-- What a layer shows: the rows beneath that it doesn't hide, and then its own. -/
theorem view_eq (layer : Layer A) (base : List A) :
    layer.view base = beneath layer base ++ layer.own := by
  have walked : ∀ (rows : List A) (from_ ceiling : ℕ) (hidden : Finset ℕ),
      ((rows.take ceiling).zipIdx from_).filterMap
          (fun row => if row.2 ∈ hidden then none else some row.1) =
        keep (fun i => decide (i < ceiling ∧ from_ + i ∉ hidden)) rows := by
    intro rows
    induction rows with
    | nil => intro from_ ceiling hidden; simp
    | cons x rest ih =>
        intro from_ ceiling hidden
        cases ceiling with
        | zero =>
            have none_kept : ∀ rows : List A, keep (fun _ => false) rows = [] := by
              intro rows
              induction rows with
              | nil => rfl
              | cons y tail step => simp [keep, step]
            simp [none_kept]
        | succ ceiling =>
            have shift : (fun i => decide (i + 1 < ceiling + 1 ∧ from_ + (i + 1) ∉ hidden)) =
                fun i => decide (i < ceiling ∧ from_ + 1 + i ∉ hidden) := by
              funext i
              have place : from_ + (i + 1) = from_ + 1 + i := by omega
              simp only [place, Nat.succ_lt_succ_iff]
            have here : decide (0 < ceiling + 1 ∧ from_ + 0 ∉ hidden) = decide (from_ ∉ hidden) := by
              simp
            show List.filterMap _ ((x, from_) :: (rest.take ceiling).zipIdx (from_ + 1)) =
              if decide (0 < ceiling + 1 ∧ from_ + 0 ∉ hidden) then
                  x :: keep (fun i => decide (i + 1 < ceiling + 1 ∧ from_ + (i + 1) ∉ hidden)) rest
                else keep (fun i => decide (i + 1 < ceiling + 1 ∧ from_ + (i + 1) ∉ hidden)) rest
            rw [shift, here, ← ih (from_ + 1) ceiling hidden]
            by_cases gone : from_ ∈ hidden <;> simp [gone]
  unfold Layer.view beneath shows
  rw [walked base 0 layer.ceiling layer.hidden]
  simp only [Nat.zero_add]

/-- The layer that has changed nothing yet. -/
def fresh (base : List A) : Layer A := ⟨base.length, ∅, []⟩

theorem view_fresh (base : List A) : (fresh base).view base = base := by
  rw [view_eq]
  have all : beneath (fresh base) base = keep (fun _ => true) base :=
    keep_congr base (fun i h => by simp [shows, fresh, h])
  rw [all, keep_all]
  exact List.append_nil base

/-- A change through a layer.  What it chooses among the rows beneath is hidden by its place
there, and what it chooses among the layer's own rows leaves them. -/
def change (base : List A) (layer : Layer A) : Change A → Layer A
  | .add x => ⟨layer.ceiling, layer.hidden, layer.own ++ [x]⟩
  | .take chosen =>
      let seen := layer.view base
      ⟨layer.ceiling,
        layer.hidden ∪ (Finset.range layer.ceiling).filter
          (fun i => i ∉ layer.hidden ∧ chosen seen (rank (shows layer) i)),
        keep (fun i => !chosen seen ((beneath layer base).length + i)) layer.own⟩

/-- A sequence of changes through a layer. -/
def run (base : List A) (changes : List (Change A)) (layer : Layer A) : Layer A :=
  changes.foldl (change base) layer

/-- One change through a layer is that change of what the layer shows. -/
theorem view_change (base : List A) (layer : Layer A) (c : Change A) :
    (change base layer c).view base = c.on (layer.view base) := by
  cases c with
  | add x =>
      rw [view_eq, view_eq]
      exact (List.append_assoc _ _ _).symm
  | take chosen =>
      have hidden : beneath (change base layer (.take chosen)) base =
          keep (fun i => !chosen (layer.view base) i) (beneath layer base) := by
        unfold beneath
        rw [keep_keep]
        refine keep_congr base (fun i _ => ?_)
        by_cases low : i < layer.ceiling
        · by_cases seen : i ∈ layer.hidden
          · simp [shows, change, low, seen]
          · by_cases picked : chosen (layer.view base) (rank (shows layer) i)
            · simp [shows, change, low, seen, picked]
            · simp [shows, change, low, seen, picked]
        · simp [shows, change, low]
      rw [view_eq, hidden]
      show _ ++ keep (fun i => !chosen (layer.view base) ((beneath layer base).length + i))
          layer.own = keep (fun i => !chosen (layer.view base) i) (layer.view base)
      conv_rhs => rw [view_eq layer base]
      rw [keep_append, ← view_eq]

/-- **A layer answers as a copy**: after any changes it shows, in the same order, the rows
that a copy of what it showed holds after them. -/
theorem view_run (base : List A) (changes : List (Change A)) (layer : Layer A) :
    (run base changes layer).view base = runOn changes (layer.view base) := by
  induction changes generalizing layer with
  | nil => rfl
  | cons c rest ih =>
      show (run base rest (change base layer c)).view base = runOn rest (c.on (layer.view base))
      rw [ih, view_change]

/-- A transaction that begins on a space sees in its layer what it would see in a copy. -/
theorem view_run_fresh (base : List A) (changes : List (Change A)) :
    (run base changes (fresh base)).view base = runOn changes base := by
  rw [view_run, view_fresh]

/-! ## Commit, nesting, filling -/

/-- The changes that a layer keeps, as changes of the space beneath: the rows that it hides
leave, and its own come. -/
def difference (layer : Layer A) : List (Change A) :=
  .take (fun _ i => !shows layer i) :: layer.own.map .add

theorem runOn_adds (rows own : List A) :
    runOn (own.map Change.add) rows = rows ++ own := by
  induction own generalizing rows with
  | nil => exact (List.append_nil rows).symm
  | cons x rest ih =>
      show runOn (rest.map Change.add) (rows ++ [x]) = _
      rw [ih, List.append_assoc]
      rfl

/-- **The commit**: a layer's difference, carried out on the space beneath, gives what the
layer shows. -/
theorem commit_eq_view (layer : Layer A) (base : List A) :
    runOn (difference layer) base = layer.view base := by
  show runOn (layer.own.map Change.add) (keep (fun i => !!shows layer i) base) = _
  rw [runOn_adds, view_eq]
  simp only [Bool.not_not]
  rfl

/-- A transaction carried out through a layer and then committed has done to the space what
its changes do. -/
theorem commit_run (base : List A) (changes : List (Change A)) :
    runOn (difference (run base changes (fresh base))) base = runOn changes base := by
  rw [commit_eq_view, view_run_fresh]

/-- **A transaction inside a transaction**: the inner layer lies over what the outer one
shows, and committing its difference into the outer layer makes that show what the inner one
did. -/
theorem view_nested (base : List A) (outer inner : Layer A) :
    (run base (difference inner) outer).view base = inner.view (outer.view base) := by
  rw [view_run, commit_eq_view]

/-- The layer made into a whole copy: it shows nothing beneath any more, and its own rows are
all that it showed. -/
def filled (layer : Layer A) (base : List A) : Layer A := ⟨0, ∅, layer.view base⟩

/-- Filling a layer changes nothing that it shows, whatever becomes of the space beneath. -/
theorem view_filled (layer : Layer A) (base later : List A) :
    (filled layer base).view later = layer.view base := by
  simp [filled, Layer.view]

/-- Hidden places at the end need not be kept: the ceiling can be lowered past them. -/
theorem view_trimmed (layer : Layer A) (base : List A) (last : ℕ)
    (atEnd : layer.ceiling = last + 1) (gone : last ∈ layer.hidden) :
    (⟨last, layer.hidden.erase last, layer.own⟩ : Layer A).view base = layer.view base := by
  rw [view_eq, view_eq]
  congr 1
  refine keep_congr base (fun i _ => ?_)
  by_cases here : i = last
  · subst here
    simp [shows, gone]
  · have same : i < last ↔ i < layer.ceiling := by omega
    simp [shows, here, same]

/-! ## What the order asks for -/

section Controls

/-- An atom that is taken and added again stands at the end, in a layer as in a copy: a layer
that let the two cancel would keep it in its old place. -/
theorem taken_and_added_again :
    let again : List (Change ℕ) := [.take (fun rows i => rows[i]? == some 1), .add 1]
    (run [1, 2, 3] again (fresh [1, 2, 3])).view [1, 2, 3] = [2, 3, 1] ∧
      runOn again [1, 2, 3] = [2, 3, 1] ∧ (fresh [1, 2, 3]).view [1, 2, 3] ≠ [2, 3, 1] := by
  decide

/-- A layer keeps places, so it needs the space beneath to stay as it was: after somebody else
has taken a row there, the same places name other rows. -/
theorem places_need_the_base_they_were_taken_in :
    let taken := change [1, 2, 3] (fresh [1, 2, 3]) (.take (fun rows i => rows[i]? == some 2))
    taken.view [1, 2, 3] = [1, 3] ∧ taken.view [2, 3] = [2] := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.TransactionLayer
