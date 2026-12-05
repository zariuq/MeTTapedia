module

public import Mettapedia.GSLT.Control.PairedComparison
public import Mathlib.Data.Nat.Pairing

/-!
# Examples for `PairedComparison`

The language of pairs: a projection of a pair computes, every term is the pair of its projections, and names have
definitions. Its comparison reads one side as a pair when the other is one, and unfolds a name when the two sides differ.
Terms that it accepts denote the same number in every environment, pairs being coded by `Nat.pair`.

The negative examples: a question that never gets an answer, a relation that is not respected, and a writing of terms
that identifies two of them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Comparison.Controls

/-! ## Questions -/

/-- A procedure on numbers: is a number even? `n + 2` asks `n`. -/
def even : Procedure ℕ Unit where
  next
    | 0 => .answer true
    | 1 => .answer false
    | n + 2 => .goto n
  resume _ r := .answer r

example : even.run 10 (.goto 4, []) = some true := by decide
example : even.run 10 (.goto 5, []) = some false := by decide

/-- The machine gives the answer of the questions. -/
example : ∃ n, even.Gives n (.goto 4) true := ⟨_, .goto (.goto (.goto (.answer true)))⟩

/-- A question that becomes itself. -/
def again : Procedure Unit Unit where
  next _ := .goto ()
  resume _ r := .answer r

/-- **A question may have no answer.** -/
theorem again_answerless {n : ℕ} {r : Bool} : ¬ again.Gives n (.goto ()) r := by
  induction n with
  | zero => intro gives; cases gives
  | succ n ih => intro gives; cases gives with | goto gives => exact ih gives

/-! ## The language of pairs -/

/-- Terms. -/
inductive Term where
  | var (i : ℕ)
  | name (i : ℕ)
  | pair (a b : Term)
  | fst (a : Term)
  | snd (a : Term)
  deriving DecidableEq

/-- Constructors of values and frames. -/
inductive Key where
  | pair
  | fst
  | snd
  deriving DecidableEq

/-- The language over some definitions. Of two of them, the one declared later unfolds first, unless it is said
otherwise. -/
def pairs (definitions : List (ℕ × ℕ × Term)) (yields : ℕ → ℕ → Bool := fun m n => decide (m < n)) :
    Language Term Key where
  move
    | .fst a, fs => .inl (a, (.fst, []) :: fs)
    | .snd a, fs => .inl (a, (.snd, []) :: fs)
    | .pair a _, (.fst, _) :: fs => .inl (a, fs)
    | .pair _ b, (.snd, _) :: fs => .inl (b, fs)
    | .pair a b, [] => .inr (.value .pair [a, b])
    | t, fs => .inr (.stuck t fs)
  plug t fs := fs.foldl (fun t f => match f.1 with | .fst => .fst t | .snd => .snd t | .pair => t) t
  view
    | .pair, t => some [.fst t, .snd t]
    | _, _ => none
  waiting
    | .name i => (definitions.find? (·.1 = i)).map (·.2)
    | _ => none
  yields := yields

private def x := Term.var 0
private def y := Term.var 1

/-- `d₀ = (x, x)`, declared first, and `d₁ = fst d₀`. -/
private def definitions : List (ℕ × ℕ × Term) := [(0, 0, .pair x x), (1, 1, .fst (.name 0))]

private def answer := (pairs definitions).answer 100

-- a projection computes
example : answer (.fst (.pair x y)) x = some true := by decide
example : answer (.fst (.pair x y)) y = some false := by decide

-- every term is the pair of its projections
example : answer (.pair (.fst x) (.snd x)) x = some true := by decide
example : answer (.pair (.snd x) (.fst x)) x = some false := by decide

-- definitions unfold when the two sides differ
example : answer (.name 0) (.pair x x) = some true := by decide
example : answer (.name 1) x = some true := by decide
example : answer (.name 1) y = some false := by decide

-- two definitions: the one declared later unfolds first, or the earlier one, and the answer is the same
example : (pairs definitions).next (.ends (.stuck (.name 0) []) (.stuck (.name 1) [])) =
    .goto (.right (.stuck (.name 0) []) (.fst (.name 0)) []) := by decide
example : (pairs definitions fun m n => decide (n < m)).next (.ends (.stuck (.name 0) []) (.stuck (.name 1) [])) =
    .goto (.back (.pair x x) [] (.stuck (.name 1) [])) := by decide
example : answer (.name 0) (.name 1) = some false := by decide
example : (pairs definitions fun m n => decide (n < m)).answer 100 (.name 0) (.name 1) = some false := by decide

-- one head under different frames: its definition decides
example : answer (.fst (.name 0)) (.snd (.name 0)) = some true := by decide
example : (pairs []).answer 100 (.fst (.name 0)) (.snd (.name 0)) = some false := by decide

-- a circular definition leaves a question open
example : (pairs [(0, 0, .name 0)]).answer 100 (.name 0) x = none := by decide

/-! ## Soundness in a model -/

/-- The number a term denotes. -/
def denote (values names : ℕ → ℕ) : Term → ℕ
  | .var i => values i
  | .name i => names i
  | .pair a b => Nat.pair (denote values names a) (denote values names b)
  | .fst a => (Nat.unpair (denote values names a)).1
  | .snd a => (Nat.unpair (denote values names a)).2

/-- The term of a value. -/
def form : Key → List Term → Term
  | .pair, [a, b] => .pair a b
  | _, _ => .var 0

/-- The names denote their definitions. -/
def Models (values names : ℕ → ℕ) (definitions : List (ℕ × ℕ × Term)) : Prop :=
  ∀ i c, (definitions.find? (·.1 = i)).map (·.2) = some c → names i = denote values names c.2

variable {values names : ℕ → ℕ} {definitions : List (ℕ × ℕ × Term)}

theorem denote_plug (fs : List (Frame Term Key)) {a b : Term} (same : denote values names a = denote values names b) :
    denote values names ((pairs definitions).plug a fs) = denote values names ((pairs definitions).plug b fs) := by
  induction fs generalizing a b with
  | nil => exact same
  | cons f fs ih =>
      obtain ⟨k, as⟩ := f
      cases k <;> exact ih (by simp [denote, same])

/-- **What the comparison of pairs accepts denotes the same number**, in every environment that models the names. -/
theorem accepted_denote (models : Models values names definitions) {a b : Term}
    (accepted : (pairs definitions).Decides a b true) : denote values names a = denote values names b := by
  refine accepted.sound (good := fun _ => True) (form := form)
    (R := fun a b => denote values names a = denote values names b) ?_ trivial trivial
  exact {
    plug_nil := fun _ => rfl
    kept_move := fun _ _ => trivial
    kept_ended := fun _ _ => trivial
    kept_parts := fun _ _ _ => trivial
    kept_frames := fun _ _ _ _ _ => trivial
    kept_view := fun _ _ _ _ => trivial
    kept_waiting := fun _ _ => trivial
    refl := fun _ => rfl
    symm := Eq.symm
    trans := Eq.trans
    mono := fun _ => id
    move := fun {t u fs gs} _ moved => by
      cases t with
      | fst a => cases moved; rfl
      | snd a => cases moved; rfl
      | var i => cases moved
      | name i => cases moved
      | pair a b =>
          cases fs with
          | nil => cases moved
          | cons f fs =>
              obtain ⟨k, as⟩ := f
              cases k with
              | pair => cases moved
              | fst => cases moved; exact denote_plug gs (a := .fst (.pair u b)) (by simp [denote])
              | snd => cases moved; exact denote_plug gs (a := .snd (.pair a u)) (by simp [denote])
    ended := fun {t fs v} _ moved => by
      cases t with
      | fst a => cases moved
      | snd a => cases moved
      | var i => cases moved; rfl
      | name i => cases moved; rfl
      | pair a b =>
          cases fs with
          | nil => cases moved; rfl
          | cons f fs =>
              obtain ⟨k, as⟩ := f
              cases k <;> cases moved
              rfl
    parts := fun {n k ps qs} related => by
      cases related with
      | nil => rfl
      | cons first rest =>
          cases rest with
          | nil => cases k <;> rfl
          | cons second rest =>
              cases rest with
              | nil => cases k <;> simp [form, denote, first, second]
              | cons => cases k <;> rfl
    frames := fun {n h fs gs} related => by
      suffices ∀ {a b : Term}, denote values names a = denote values names b →
          denote values names ((pairs definitions).plug a fs) = denote values names ((pairs definitions).plug b gs) from
        this rfl
      induction related with
      | nil => exact id
      | @cons _ _ k _ _ _ _ _ _ ih => exact fun same => by cases k <;> exact ih (by simp [denote, same])
    view := fun {k t qs} _ viewed => by
      cases k <;> cases viewed
      simp [form, denote]
    waiting := fun {h u i fs} _ waits => by
      cases h with
      | name j => exact denote_plug fs (models j (i, u) waits)
      | _ => cases waits }

/-- So `x` and `y` are not accepted: some environment tells them apart. -/
example : ¬ (pairs []).Decides x y true := fun accepted => by
  have := accepted_denote (values := id) (names := id) (definitions := []) (fun _ _ found => by simp at found) accepted
  simp [x, y, denote] at this

/-! ## Another writing -/

/-- The same terms with other variables. -/
def rename (f : ℕ → ℕ) : Term → Term
  | .var i => .var (f i)
  | .name i => .name i
  | .pair a b => .pair (rename f a) (rename f b)
  | .fst a => .fst (rename f a)
  | .snd a => .snd (rename f a)

-- different variables may be written differently, and the answer stays
example : (pairs []).answer 100 (rename (· + 1) (.fst (.pair x y))) (rename (· + 1) x) = some true := by decide
example : (pairs []).answer 100 (rename (· + 1) x) (rename (· + 1) y) = some false := by decide

-- a writing that identifies two variables changes answers: equal terms must have equal writings, and conversely
example : (pairs []).answer 100 (rename (fun _ => 0) x) (rename (fun _ => 0) y) = some true := by decide

end Mettapedia.GSLT.Control.Comparison.Controls
