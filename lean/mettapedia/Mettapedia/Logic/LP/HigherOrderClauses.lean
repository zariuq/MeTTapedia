module

public import Mettapedia.Logic.LP.ClausalTableau

/-!
# Higher-order instances for a propositional refutation

The assignment interprets atom names in one structure. Premises and
finitely many generated clauses are handed to an arbitrary propositional
refutation. We need the clauses to hold at this assignment, not at every
Boolean assignment. A changed interpretation must re-establish them.

Transport and confrontation have constructive negative forms. They do
not require a procedure deciding equality of functions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.LP.HigherOrderClauses
universe u v
variable {A : Type u} {Atom : Type v}

/-- A predicate separates unequal arguments. -/
theorem mate (P : A → Prop) {x y : A} (positive : P x) (negative : ¬ P y) : x ≠ y :=
  fun same => negative (same ▸ positive)

/-- With s=t, either endpoint may supply each side of the bridge.
Instantiating the bridge with reflexivity, identity, symmetry and
reflexivity at the other endpoint gives the four confrontation clauses. -/
theorem confront {s t u v a b : A} (bridge : s = t → a = b)
    (eq : s = t) (ne : u ≠ v) (left : a = u) (right : b = v) : False :=
  ne (left.symm.trans ((bridge eq).trans right))

/-- A ground instance refers to a particular interpreted atom table. -/
def Valid (read : Atom → Bool) (row : ConnClause Atom) :=
  ∃ l ∈ row, l.eval read = true

variable (read : Atom → Bool)

theorem instance_valid (P : A → Prop) (x : A) (all one : Atom)
    (ha : read all = true ↔ ∀ z, P z) (hx : read one = true ↔ P x) :
    Valid read [.neg all, .pos one] := by
  cases h : read all with
  | false => exact ⟨.neg all,by simp,by simp [Lit.eval,h]⟩
  | true => exact ⟨.pos one,by simp,hx.mpr (ha.mp h x)⟩

theorem mating_valid (P : A → Prop) (x y : A) (pos neg same : Atom)
    (hp : read pos = true ↔ P x) (hn : read neg = true ↔ P y)
    (he : read same = true ↔ x = y) :
    Valid read [.neg pos, .pos neg, .neg same] := by
  cases a : read pos with
  | false => exact ⟨.neg pos,by simp,by simp [Lit.eval,a]⟩
  | true =>
    cases b : read neg with
    | true => exact ⟨.pos neg,by simp,b⟩
    | false =>
      have ne := mate P (hp.mp a) (fun h => Bool.false_ne_true (b.symm.trans (hn.mpr h)))
      cases h : read same with
      | false => exact ⟨.neg same,by simp,by simp [Lit.eval,h]⟩
      | true => exact (ne (he.mp h)).elim

theorem confrontation_valid (s t u v a b : A) (bridge : s = t → a = b)
    (eq ne left right : Atom)
    (h₁ : read eq = true ↔ s = t) (h₂ : read ne = true ↔ u = v)
    (h₃ : read left = true ↔ a = u) (h₄ : read right = true ↔ b = v) :
    Valid read [.neg eq, .pos ne, .neg left, .neg right] := by
  cases i : read eq with
  | false => exact ⟨.neg eq,by simp,by simp [Lit.eval,i]⟩
  | true =>
    cases j : read left with
    | false => exact ⟨.neg left,by simp,by simp [Lit.eval,j]⟩
    | true =>
      cases k : read right with
      | false => exact ⟨.neg right,by simp,by simp [Lit.eval,k]⟩
      | true =>
        have same := (h₃.mp j).symm.trans ((bridge (h₁.mp i)).trans (h₄.mp k))
        exact ⟨.pos ne,by simp,h₂.mpr same⟩

/-- A witness for a negative universal may be chosen locally. It cannot
replace an already constrained name. -/
theorem fresh_extension (P : A → Prop) (fails : ¬ ∀ z, P z)
    (name : Atom) [DecidableEq Atom] (m : ConnCNF Atom)
    (fresh : ∀ c ∈ m, Lit.pos name ∉ c ∧ Lit.neg name ∉ c)
    (model : ConnSatisfies read m) :
    ∃ (x : A) (extended : Atom → Bool),
      (∀ a, a ≠ name → extended a = read a) ∧
      (extended name = true ↔ P x) ∧ ConnSatisfies extended (m ++ [[.neg name]]) := by
  classical
  obtain ⟨x,hx⟩ := not_forall.mp fails
  let extended := fun a => if a = name then false else read a
  refine ⟨x,extended,fun a ne => by simp [extended,ne],by simp [extended,hx],?_⟩
  intro c mem
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨l,hl,t⟩ := model _ old
    refine ⟨l,hl,?_⟩
    cases l with
    | pos a =>
      have ne : a ≠ name := fun h => (fresh c old).1 (h ▸ hl)
      simpa [Lit.eval,extended,ne] using t
    | neg a =>
      have ne : a ≠ name := fun h => (fresh c old).2 (h ▸ hl)
      simpa [Lit.eval,extended,ne] using t
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨.neg name,by simp,by simp [Lit.eval,extended]⟩

/-- Only the instantiated clauses and the final refutation are required.
Search order, fairness and how instances were proposed play no role. -/
theorem refutation [DecidableEq Atom] {m added : ConnCNF Atom}
    (correct : ∀ c ∈ added, Valid read c)
    (proof : ClausalTableau.Closes (m ++ added)) : ¬ ConnSatisfies read m := by
  intro model
  apply ClausalTableau.sound proof read
  intro row mem
  exact (List.mem_append.mp mem).elim (model row) (correct row)

end Mettapedia.Logic.LP.HigherOrderClauses
