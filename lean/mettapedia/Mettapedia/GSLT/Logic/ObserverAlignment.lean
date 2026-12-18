module

public import Mettapedia.GSLT.Logic.ObserverBubble

/-!
# Comparing canonical results from independently selected observers

An observer's local decision law compares its *own* successful runs.
Crossing observers also requires agreement on the representatives of
overlapping classes. The two sides of a comparison can be assigned
independent teams, for example by separate permissions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.ObserverAlignment

open ObserverBubble

variable {X I : Type*} [DecidableEq X] {R : X → X → Prop}
    (team : I → NormalFormObserver R)

def Aligned := ∀ i j {a b x y u v},
  (team i).normalForm a x = some u → (team j).normalForm b y = some v →
  (R x y ↔ u = v)

def first (roster : List I) (b : ℕ) (x : X) :=
  roster.findSome? (fun i => (team i).normalForm b x)

def covers (roster : List I) (b : ℕ) (x : X) :=
  ∃ i ∈ roster, ((team i).normalForm b x).isSome = true

variable {team} {r s : List I} {m n : ℕ} {x y u v : X}

theorem coverage :
    (first team r n x).isSome = true ↔ covers team r n x := by
  rw [first,List.isSome_findSome?,List.any_eq_true]
  rfl

theorem issued (out : first team r n x = some u) :
    ∃ i ∈ r, (team i).normalForm n x = some u := by
  obtain ⟨_,i,_,rfl,h,_⟩ := List.findSome?_eq_some_iff.mp out
  exact ⟨i,by simp,h⟩

theorem Aligned.compare (h : Aligned team)
    (l : first team r m x = some u) (k : first team s n y = some v) :
    R x y ↔ u = v := by
  obtain ⟨i,_,a⟩ := issued l
  obtain ⟨j,_,b⟩ := issued k
  exact h i j a b

theorem Aligned.exact (h : Aligned team) :
    first team r n x = some u ↔ ∃ i ∈ r, (team i).normalForm n x = some u := by
  refine ⟨issued,?_⟩
  rintro ⟨i,mem,hit⟩
  cases e : first team r n x with
  | none => exact (by simpa [e] using
      (coverage.mpr (show covers team r n x from ⟨i,mem,by simp [hit]⟩)))
  | some z =>
    obtain ⟨j,_,other⟩ := issued e
    exact congrArg some ((h j i other hit).mp (((team i).normalForm_exact hit hit).mpr rfl))

theorem Aligned.more (h : Aligned team) (le : m ≤ n) (incl : r ⊆ s)
    (out : first team r m x = some u) : first team s n x = some u := by
  obtain ⟨i,mem,hit⟩ := issued out
  exact h.exact.mpr ⟨i,incl mem,(team i).normalForm_mono le hit⟩

/-- Different terms may authorize entirely different helpers. -/
def pool (h : Aligned team) (roles : X → List I) : NormalFormObserver R where
  normalForm n x := first team (roles x) n x
  normalForm_mono le := h.more le (fun _ m => m)
  normalForm_exact := h.compare

/-- With independently authorized sides even singleton rosters are
    legal. This makes the cross-observer law necessary as well. -/
theorem alignment_iff :
    Aligned team ↔
      ∀ (r s : List I) (m n : ℕ) (x y u v : X),
        first team r m x = some u → first team s n y = some v → (R x y ↔ u = v) := by
  refine ⟨fun h _ _ _ _ _ _ _ _ => h.compare,?_⟩
  intro valid i j a b x y u v l r
  exact valid [i] [j] a b x y u v (by simp [first,l]) (by simp [first,r])

/-- Every local observer may compare the *same* local samples correctly,
    while its vocabulary differs from a neighbour's. -/
def renamed (e : Equiv.Perm X) : NormalFormObserver (@Eq X) where
  normalForm _ x := some (e x)
  normalForm_mono _ h := h
  normalForm_exact := by
    intro _ _ a b u v p q
    cases p; cases q
    exact e.injective.eq_iff.symm

theorem renamed_iff (d : I → Equiv.Perm X) :
    Aligned (fun i => renamed (d i)) ↔ ∀ i j, d i = d j := by
  constructor
  · intro h i j
    apply Equiv.ext
    intro a
    exact (h i j (a := 0) (b := 0) (x := a) (y := a) rfl rfl).mp rfl
  · intro all i j _ _ a b u v x y
    change some (d i a) = some u at x
    change some (d j b) = some v at y
    cases x; cases y
    rw [all i j]
    exact (d j).injective.eq_iff.symm

def pair (team : I → NormalFormObserver R) (r s : List I) (m n : ℕ) (x y : X) :=
  match first team r m x, first team s n y with
  | some a, some b => some (decide (a = b))
  | _, _ => none

theorem compared :
    (pair team r s m n x y).isSome = true ↔ covers team r m x ∧ covers team s n y := by
  rw [← coverage,← coverage]
  unfold pair
  cases first team r m x <;> cases first team s n y <;> simp

theorem Aligned.sound (h : Aligned team) {result : Bool}
    (answered : pair team r s m n x y = some result) : R x y ↔ result = true := by
  unfold pair at answered
  split at answered
  · rename_i _ _ a b
    rw [h.compare a b,← Option.some.inj answered,decide_eq_true_iff]
  contradiction

namespace Controls

def flip : Equiv.Perm Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩

def team2 (i : Bool) := renamed (if i then flip else Equiv.refl Bool)

theorem incompatible :
    ¬ Aligned team2 ∧
    pair team2 [true] [false] 0 0 true true = some false ∧
    pair team2 [true] [false] 0 0 true false = some true := by
  refine ⟨fun h => ?_,rfl,rfl⟩
  exact (by decide : false ≠ true)
    ((h.sound (r := [true]) (s := [false]) (m := 0) (n := 0)
      (x := true) (y := true) (result := false) rfl).mp rfl)

end Controls

end Mettapedia.GSLT.ObserverAlignment
