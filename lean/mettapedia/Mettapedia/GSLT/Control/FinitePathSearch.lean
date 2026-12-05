module

public import Mathlib.Logic.Relation

/-! # Witnesses for bounded search in a finitely branching transition system

A successor carries a label identifying the selected transition. A successful
search returns the complete label sequence. Its allowance counts transitions.
-/
@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.FinitePathSearch
universe u v
variable {X : Type u} {E : Type v}

inductive Walk (next : X → List (E × X)) : X → List E → X → Prop
  | nil (x) : Walk next x [] x
  | cons {x y z e es} : (e,y) ∈ next x → Walk next y es z → Walk next x (e :: es) z

def find [DecidableEq X] (next : X → List (E × X)) (goal : X) : Nat → X → Option (List E)
  | 0,x => if x = goal then some [] else none
  | n+1,x => if x = goal then some [] else
      (next x).findSome? (fun (e,y) => (find next goal n y).map (e :: ·))

variable [DecidableEq X] {next : X → List (E × X)} {x z : X} {es : List E} {n : Nat}

theorem found (ok : find next z n x = some es) : es.length ≤ n ∧ Walk next x es z := by
  induction n generalizing x es with
  | zero =>
    by_cases h : x = z
    · subst x; simp [find] at ok; subst es; exact ⟨(Nat.le_refl _),.nil _⟩
    · simp [find,h] at ok
  | succ n ih =>
    by_cases h : x = z
    · subst x; simp [find] at ok; subst es; exact ⟨Nat.zero_le _,.nil _⟩
    · simp only [find,h,↓reduceIte] at ok
      obtain ⟨⟨e,y⟩,edge,used⟩ := List.exists_of_findSome?_eq_some ok
      obtain ⟨rest,later,rfl⟩ := Option.map_eq_some_iff.mp used
      obtain ⟨short,path⟩ := ih later
      exact ⟨Nat.succ_le_succ short,.cons edge path⟩

theorem complete (h : Walk next x es z) (le : es.length ≤ n) : (find next z n x).isSome := by
  induction h generalizing n with
  | nil x => cases n <;> simp [find]
  | @cons x y z e es edge _ ih =>
    cases n with
    | zero => simp at le
    | succ m =>
      by_cases end_ : x = z
      · simp [find,end_]
      · simp only [find,end_,↓reduceIte,List.findSome?_isSome_iff]
        exact ⟨(e,y),edge,by simpa using ih (n := m) (by simpa using le)⟩

theorem accepts_iff {n : Nat} : (find next z n x).isSome ↔ ∃ es : List E, es.length ≤ n ∧ Walk next x es z := by
  constructor
  · intro yes; obtain ⟨es,ok⟩ := Option.isSome_iff_exists.mp yes; exact ⟨es,found ok⟩
  · rintro ⟨_,bound,h⟩; exact complete h bound

/-- The order on the menu affects which witness is returned. Its eventual
support is exactly the finite-path relation of that menu. -/
theorem eventually : (∃ n, (find next z n x).isSome) ↔
    Relation.ReflTransGen (fun a b => ∃ e, (e,b) ∈ next a) x z := by
  constructor
  · rintro ⟨n,ok⟩; obtain ⟨es,bound,path⟩ := accepts_iff.mp ok
    clear ok bound n
    induction path with
    | nil => exact .refl
    | cons h _ ih => exact ih.head ⟨_,h⟩
  · intro path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,by simp [find]⟩
    | @head a b edge _ ih =>
      obtain ⟨e,step⟩ := edge
      obtain ⟨n,yes⟩ := ih
      obtain ⟨es,_,tail⟩ := accepts_iff.mp yes
      exact ⟨es.length+1,complete (.cons step tail) (Nat.le_refl _)⟩

/-- A proposal must name an admissible transition at each successive state
and reach the requested endpoint. -/
def tryHints {Hint : Type*} (choose : X → Hint → Option (E × X)) (goal : X) (x : X) : List Hint → Option (List E)
  | [] => if x = goal then some [] else none
  | h :: hs => match choose x h with
    | none => none
    | some (e,y) => (tryHints choose goal y hs).map (e :: ·)

private theorem hints_walk {Hint : Type*} {choose : X → Hint → Option (E × X)}
    (legal : ∀ a h e b, choose a h = some (e,b) → (e,b) ∈ next a) {hints : List Hint}
    (selected : tryHints choose z x hints = some es) : es.length = hints.length ∧ Walk next x es z := by
  induction hints generalizing x es with
  | nil =>
    by_cases same : x = z
    · subst x; simp [tryHints] at selected; subst es; exact ⟨rfl,.nil _⟩
    · simp [tryHints,same] at selected
  | cons h hs ih =>
    cases one : choose x h with
    | none => simp [tryHints,one] at selected
    | some hit =>
      obtain ⟨e,b⟩ := hit
      simp only [tryHints,one] at selected
      obtain ⟨rest,later,rfl⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨count,tail⟩ := ih later
      exact ⟨congrArg (· + 1) count,.cons (legal _ _ _ _ one) tail⟩

/-- Invalid, incomplete and over-budget proposals leave the bounded search
available. A valid proposal may accelerate discovery or select among paths. -/
def guided {Hint : Type*} (next : X → List (E × X)) (choose : X → Hint → Option (E × X))
    (hints : List Hint) (goal : X) (limit : Nat) (x : X) : Option (List E) :=
  if hints.length ≤ limit then (tryHints choose goal x hints).orElse (fun _ => find next goal limit x)
  else find next goal limit x

theorem guided_found {Hint : Type*} {choose : X → Hint → Option (E × X)} {hints : List Hint}
    (legal : ∀ a h e b, choose a h = some (e,b) → (e,b) ∈ next a)
    (selected : guided next choose hints z n x = some es) : es.length ≤ n ∧ Walk next x es z := by
  unfold guided at selected
  split at selected
  · rename_i bound
    cases tried : tryHints choose z x hints with
    | none => exact found (by simpa [tried] using selected)
    | some xs =>
      obtain rfl : xs = es := by simpa [tried] using selected
      obtain ⟨len,walk⟩ := hints_walk legal tried
      exact ⟨len ▸ bound,walk⟩
  · exact found selected

theorem guided_complete {Hint : Type*} (choose : X → Hint → Option (E × X)) (hints : List Hint)
    (path : Walk next x es z) (le : es.length ≤ n) : (guided next choose hints z n x).isSome := by
  have fallback := complete path le
  unfold guided
  split
  · cases h : tryHints choose z x hints <;> simp [fallback]
  · exact fallback

end Mettapedia.GSLT.Control.FinitePathSearch
