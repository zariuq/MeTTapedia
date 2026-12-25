module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseVariants
public import Mettapedia.Tools.Formats.SaturatedModels.ActiveTrace

/-!
# Printed inference steps, checked with witnesses

A prover can print every new clause with its rule and its parents. A `Witness` adds what the
printout leaves out: the substitutions applied to the parents, the literals used and the position
that is rewritten. `conclusion` computes the clause that a witness describes, and `checkStep`
compares it with the printed clause up to renaming, order and orientation (`covers`).

* `conclusion_sound`: the computed clause holds in every structure in which the parents hold.
* `checkHistory_sound`: if every printed step is checked, every printed clause holds in every model
  of the problem.

The witnesses may come from any program; only the check matters. Order restrictions are not
checked: a checked step is a sound inference by its rule, not necessarily one that the calculus of
the prover would make.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

/-! ## Substitutions -/

abbrev Subst := List (Name × Tm)

def Subst.get (σ : Subst) (x : Name) : Tm :=
  match σ.find? (fun p => p.1 == x) with
  | some p => p.2
  | none => .var x

mutual
def subst (σ : Subst) : Tm → Tm
  | .var x => σ.get x
  | .app f args => .app f (substs σ args)
def substs (σ : Subst) : List Tm → List Tm
  | [] => []
  | t :: ts => subst σ t :: substs σ ts
end

def substLiteral (σ : Subst) : Literal → Literal
  | .eq q a b => .eq q (subst σ a) (subst σ b)
  | .rel q p args => .rel q p (substs σ args)

/-! ## Positions and replacement -/

/-- At path `p` of `t`: the subterm found there, and `t` with `r` in its place. -/
def replaceAt (r : Tm) : List ℕ → Tm → Option (Tm × Tm)
  | [], t => some (t, r)
  | i :: p, .app f args =>
      match args[i]? with
      | some a => (replaceAt r p a).map fun x => (x.1, .app f (args.set i x.2))
      | none => none
  | _ :: _, .var _ => none

/-- The same in a literal; the first step of the path is the side of an equation or the argument
of a predicate. -/
def replaceLit (r : Tm) : List ℕ → Literal → Option (Tm × Literal)
  | 0 :: p, .eq q a b => (replaceAt r p a).map fun x => (x.1, .eq q x.2 b)
  | 1 :: p, .eq q a b => (replaceAt r p b).map fun x => (x.1, .eq q a x.2)
  | i :: p, .rel q f args =>
      match args[i]? with
      | some a => (replaceAt r p a).map fun x => (x.1, .rel q f (args.set i x.2))
      | none => none
  | _, _ => none

mutual
/-- Every occurrence of `u` replaced by `r`. -/
def replaceAll (u r : Tm) : Tm → Tm
  | .var x => if same (.var x) u then r else .var x
  | .app f args => if same (.app f args) u then r else .app f (replaceAlls u r args)
def replaceAlls (u r : Tm) : List Tm → List Tm
  | [] => []
  | t :: ts => replaceAll u r t :: replaceAlls u r ts
end

def replaceAllLit (u r : Tm) : Literal → Literal
  | .eq q a b => .eq q (replaceAll u r a) (replaceAll u r b)
  | .rel q p args => .rel q p (replaceAlls u r args)

def complement : Literal → Literal
  | .eq q a b => .eq (!q) a b
  | .rel q p args => .rel (!q) p args

def trivialNeq : Literal → Bool
  | .eq false a b => same a b
  | _ => false

/-- The element at position `i` and the rest of the list. -/
def pick {α : Type} : ℕ → List α → Option (α × List α)
  | 0, x :: xs => some (x, xs)
  | i + 1, x :: xs => (pick i xs).map fun y => (y.1, x :: y.2)
  | _, [] => none

theorem pick_spec {α : Type} : ∀ (i : ℕ) (C : List α) (x : α) (rest : List α), pick i C = some (x, rest) →
    (∀ y ∈ C, y = x ∨ y ∈ rest) ∧ ∀ y ∈ rest, y ∈ C
  | 0, c :: cs, x, rest, h => by
      simp only [pick, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun y hy => by simpa using hy, fun y hy => List.mem_cons_of_mem _ hy⟩
  | i + 1, c :: cs, x, rest, h => by
      simp only [pick, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨y1, y2, h1, rfl, rfl⟩ := h
      obtain ⟨ih1, ih2⟩ := pick_spec i cs y1 y2 h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih1 y hy with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih2 y hy)
  | 0, [], _, _, h => by simp [pick] at h
  | _ + 1, [], _, _, h => by simp [pick] at h

/-! ## Semantics -/

section Semantics

variable (M : Interp) (ρ : Name → M.D)

mutual
theorem eval_subst (σ : Subst) : ∀ t : Tm, eval M ρ (subst σ t) = eval M (fun x => eval M ρ (σ.get x)) t
  | .var x => by simp [subst, eval]
  | .app f args => by simp only [subst, eval, evals_substs σ args]
theorem evals_substs (σ : Subst) :
    ∀ ts : List Tm, evals M ρ (substs σ ts) = evals M (fun x => eval M ρ (σ.get x)) ts
  | [] => rfl
  | t :: ts => by simp only [substs, evals, eval_subst σ t, evals_substs σ ts]
end

theorem holds_subst (σ : Subst) (l : Literal) :
    holds M ρ (substLiteral σ l) ↔ holds M (fun x => eval M ρ (σ.get x)) l := by
  cases l with
  | eq q a b => cases q <;> simp only [substLiteral, holds, eval_subst]
  | rel q p args => cases q <;> simp only [substLiteral, holds, evals_substs]

theorem valid_subst (σ : Subst) {C : List Literal} (h : valid M C) : valid M (C.map (substLiteral σ)) := by
  intro ρ
  obtain ⟨l, hl, hh⟩ := h fun x => eval M ρ (σ.get x)
  exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, (holds_subst M ρ σ l).mpr hh⟩

theorem evals_set : ∀ (ts : List Tm) (i : ℕ) (a a' : Tm), ts[i]? = some a → eval M ρ a' = eval M ρ a →
    evals M ρ (ts.set i a') = evals M ρ ts
  | [], i, _, _, h, _ => by simp at h
  | t :: ts, 0, a, a', h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, evals, he]
  | t :: ts, i + 1, a, a', h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, evals, evals_set ts i a a' h he]

theorem eval_replaceAt (r : Tm) : ∀ (p : List ℕ) (t u t' : Tm), replaceAt r p t = some (u, t') →
    eval M ρ u = eval M ρ r → eval M ρ t' = eval M ρ t
  | [], t, u, t', h, he => by
      simp only [replaceAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he.symm
  | _ :: _, .var _, _, _, h, _ => by simp [replaceAt] at h
  | i :: p, .app f args, u, t', h, he => by
      simp only [replaceAt] at h
      cases ha : args[i]? with
      | none => rw [ha] at h; cases h
      | some a =>
        rw [ha] at h
        simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨u', a', h1, rfl, rfl⟩ := h
        simp only [eval, evals_set M ρ args i a a' ha (eval_replaceAt r p a u' a' h1 he)]

theorem holds_replaceLit (r : Tm) (p : List ℕ) (l l' : Literal) (u : Tm) (h : replaceLit r p l = some (u, l'))
    (he : eval M ρ u = eval M ρ r) : holds M ρ l' ↔ holds M ρ l := by
  match p, l, h with
  | 0 :: p, .eq q a b, h =>
      simp only [replaceLit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨u', a', h1, rfl, rfl⟩ := h
      have e := eval_replaceAt M ρ r p a u' a' h1 he
      cases q <;> simp only [holds, e]
  | 1 :: p, .eq q a b, h =>
      simp only [replaceLit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨u', b', h1, rfl, rfl⟩ := h
      have e := eval_replaceAt M ρ r p b u' b' h1 he
      cases q <;> simp only [holds, e]
  | i :: p, .rel q f args, h =>
      simp only [replaceLit] at h
      cases ha : args[i]? with
      | none => rw [ha] at h; cases h
      | some a =>
        rw [ha] at h
        simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨u', a', h1, rfl, rfl⟩ := h
        have e := evals_set M ρ args i a a' ha (eval_replaceAt M ρ r p a u' a' h1 he)
        cases q <;> simp only [holds, e]
  | [], .eq _ _ _, h => simp [replaceLit] at h
  | [], .rel _ _ _, h => simp [replaceLit] at h
  | (_ + 2) :: _, .eq _ _ _, h => simp [replaceLit] at h

mutual
theorem eval_replaceAll (u r : Tm) (he : eval M ρ u = eval M ρ r) :
    ∀ t : Tm, eval M ρ (replaceAll u r t) = eval M ρ t
  | .var x => by
      by_cases h : same (.var x) u = true
      · simp only [replaceAll, h, ↓reduceIte]
        rw [← he, ← same_sound h]
      · simp only [replaceAll, h, Bool.false_eq_true, ↓reduceIte]
  | .app f args => by
      by_cases h : same (.app f args) u = true
      · simp only [replaceAll, h, ↓reduceIte]
        rw [← he, ← same_sound h]
      · simp only [replaceAll, h, Bool.false_eq_true, ↓reduceIte, eval, evals_replaceAlls u r he args]
theorem evals_replaceAlls (u r : Tm) (he : eval M ρ u = eval M ρ r) :
    ∀ ts : List Tm, evals M ρ (replaceAlls u r ts) = evals M ρ ts
  | [] => rfl
  | t :: ts => by simp only [replaceAlls, evals, eval_replaceAll u r he t, evals_replaceAlls u r he ts]
end

theorem holds_replaceAllLit (u r : Tm) (he : eval M ρ u = eval M ρ r) (l : Literal) :
    holds M ρ (replaceAllLit u r l) ↔ holds M ρ l := by
  cases l with
  | eq q a b => cases q <;> simp only [replaceAllLit, holds, eval_replaceAll M ρ u r he]
  | rel q p args => cases q <;> simp only [replaceAllLit, holds, evals_replaceAlls M ρ u r he]

theorem holds_complement (l : Literal) : holds M ρ (complement l) ↔ ¬ holds M ρ l := by
  cases l with
  | eq q a b => cases q <;> simp [complement, holds]
  | rel q p args => cases q <;> simp [complement, holds]

theorem not_holds_trivial {l : Literal} (h : trivialNeq l = true) : ¬ holds M ρ l := by
  match l, h with
  | .eq false a b, h =>
      simp only [trivialNeq] at h
      rw [same_sound h]
      simp [holds]
  | .eq true _ _, h => simp [trivialNeq] at h
  | .rel _ _ _, h => simp [trivialNeq] at h

end Semantics

/-! ## Witnesses -/

inductive Witness where
  /-- A clause of the problem, possibly turned. -/
  | input
  /-- The parent with an equation turned. -/
  | reorient (c : ℕ)
  /-- Literal `i` of `cσc`, at path `p`, is rewritten with the equation `j` of `dσd`. -/
  | sup (c d : ℕ) (σc σd : Subst) (i : ℕ) (p : List ℕ) (j : ℕ) (left : Bool)
  /-- Literal `i` of `cσc` and literal `j` of `dσd` are complementary. -/
  | res (c d : ℕ) (σc σd : Subst) (i j : ℕ)
  /-- Literal `i` of `cσ` is `s ≠ s`. -/
  | eqres (c : ℕ) (σ : Subst) (i : ℕ)
  /-- Literal `i` of `c`, at path `p`, is rewritten with the unit equation `eσ`. -/
  | demod (c e : ℕ) (σ : Subst) (i : ℕ) (p : List ℕ) (left : Bool)
  /-- Every occurrence of one side of the unit equation `eσ` in `c` is rewritten. -/
  | demodAll (c e : ℕ) (σ : Subst) (left : Bool)
  /-- Literal `i` of `c` is removed: literal `j` of `dσ` is its complement and the other literals of
  `dσ` occur in the rest of `c`. -/
  | subres (c d : ℕ) (σ : Subst) (i j : ℕ)
  /-- Literals `s ≠ s` are removed. -/
  | trivial (c : ℕ)

/-- Clauses known so far, by number. -/
abbrev Known := List (ℕ × List Literal)

def Known.get (k : Known) (n : ℕ) : Option (List Literal) := (k.find? (·.1 == n)).map (·.2)

def orient (left : Bool) (a b : Tm) : Tm × Tm := if left then (a, b) else (b, a)

/-- The clause that a witness describes, from the known clauses. -/
def conclusion (k : Known) : Witness → Option (List Literal)
  | .input => none
  | .reorient c => k.get c
  | .sup c d σc σd i p j left =>
      match k.get c, k.get d with
      | some C, some D =>
          match pick i (C.map (substLiteral σc)), pick j (D.map (substLiteral σd)) with
          | some (L, restC), some (.eq true a b, restD) =>
              match replaceLit (orient left a b).2 p L with
              | some (u, L') => if same u (orient left a b).1 then some (L' :: restC ++ restD) else none
              | none => none
          | _, _ => none
      | _, _ => none
  | .res c d σc σd i j =>
      match k.get c, k.get d with
      | some C, some D =>
          match pick i (C.map (substLiteral σc)), pick j (D.map (substLiteral σd)) with
          | some (L, restC), some (N, restD) => if alike N (complement L) then some (restC ++ restD) else none
          | _, _ => none
      | _, _ => none
  | .eqres c σ i =>
      match k.get c with
      | some C =>
          match pick i (C.map (substLiteral σ)) with
          | some (.eq false a b, rest) => if same a b then some rest else none
          | _ => none
      | none => none
  | .demod c e σ i p left =>
      match k.get c, k.get e with
      | some C, some E =>
          match E.map (substLiteral σ), pick i C with
          | [.eq true a b], some (L, rest) =>
              match replaceLit (orient left a b).2 p L with
              | some (u, L') => if same u (orient left a b).1 then some (L' :: rest) else none
              | none => none
          | _, _ => none
      | _, _ => none
  | .demodAll c e σ left =>
      match k.get c, k.get e with
      | some C, some E =>
          match E.map (substLiteral σ) with
          | [.eq true a b] => some (C.map (replaceAllLit (orient left a b).1 (orient left a b).2))
          | _ => none
      | _, _ => none
  | .subres c d σ i j =>
      match k.get c, k.get d with
      | some C, some D =>
          match pick i C, pick j (D.map (substLiteral σ)) with
          | some (m, rest), some (L, restD) =>
              if alike L (complement m) && restD.all (fun x => rest.any (alike x)) then some rest else none
          | _, _ => none
      | _, _ => none
  | .trivial c => (k.get c).map fun C => C.filter fun l => !trivialNeq l

theorem eval_orient (M : Interp) (ρ : Name → M.D) (left : Bool) {a b : Tm} (h : eval M ρ a = eval M ρ b) :
    eval M ρ (orient left a b).1 = eval M ρ (orient left a b).2 := by
  cases left <;> simp [orient, h]

theorem valid_unit (M : Interp) {l : Literal} (h : valid M [l]) (ρ : Name → M.D) : holds M ρ l := by
  obtain ⟨x, hx, hh⟩ := h ρ
  rw [List.mem_singleton.mp hx] at hh
  exact hh

/-- **A computed conclusion holds wherever its parents hold.** -/
theorem conclusion_sound (M : Interp) {k : Known} (hk : ∀ n C, k.get n = some C → valid M C) :
    ∀ (w : Witness) (E : List Literal), conclusion k w = some E → valid M E
  | .input, _, h => by simp [conclusion] at h
  | .reorient c, E, h => hk c E h
  | .sup c d σc σd i p j left, E, h => by
      simp only [conclusion] at h
      split at h <;> simp at h
      next C D hC hD =>
      split at h <;> try simp at h
      next L restC a b restD hL hE =>
      split at h <;> simp at h
      next u L' hR =>
      obtain ⟨hu, rfl⟩ := h
      have vC := valid_subst M σc (hk c C hC)
      have vD := valid_subst M σd (hk d D hD)
      intro ρ
      obtain ⟨sC, rC⟩ := pick_spec i _ _ _ hL
      obtain ⟨sD, rD⟩ := pick_spec j _ _ _ hE
      obtain ⟨x, hx, hhx⟩ := vD ρ
      rcases sD x hx with rfl | hx
      · have eab : eval M ρ a = eval M ρ b := by simpa [holds] using hhx
        have he : eval M ρ u = eval M ρ (orient left a b).2 := by
          rw [same_sound hu]; exact eval_orient M ρ left eab
        obtain ⟨y, hy, hhy⟩ := vC ρ
        rcases sC y hy with rfl | hy
        · exact ⟨L', List.mem_cons_self .., (holds_replaceLit M ρ _ p y L' u hR he).mpr hhy⟩
        · exact ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ hy), hhy⟩
      · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), hhx⟩
  | .res c d σc σd i j, E, h => by
      simp only [conclusion] at h
      split at h <;> try simp at h
      next C D hC hD =>
      split at h <;> simp at h
      next L restC N restD hL hN =>
      obtain ⟨hc, rfl⟩ := h
      have vC := valid_subst M σc (hk c C hC)
      have vD := valid_subst M σd (hk d D hD)
      intro ρ
      obtain ⟨sC, _⟩ := pick_spec i _ _ _ hL
      obtain ⟨sD, _⟩ := pick_spec j _ _ _ hN
      have comp : holds M ρ N ↔ ¬ holds M ρ L := (holds_alike M ρ hc).trans (holds_complement M ρ L)
      obtain ⟨y, hy, hhy⟩ := vC ρ
      rcases sC y hy with rfl | hy
      · obtain ⟨x, hx, hhx⟩ := vD ρ
        rcases sD x hx with rfl | hx
        · exact absurd hhy (comp.mp hhx)
        · exact ⟨x, List.mem_append_right _ hx, hhx⟩
      · exact ⟨y, List.mem_append_left _ hy, hhy⟩
  | .eqres c σ i, E, h => by
      simp only [conclusion] at h
      split at h <;> try simp at h
      next C hC =>
      split at h <;> simp at h
      next a b rest hL =>
      obtain ⟨hab, rfl⟩ := h
      have vC := valid_subst M σ (hk c C hC)
      intro ρ
      obtain ⟨sC, _⟩ := pick_spec i _ _ _ hL
      obtain ⟨y, hy, hhy⟩ := vC ρ
      rcases sC y hy with rfl | hy
      · simp only [holds, same_sound hab, ne_eq, not_true_eq_false] at hhy
      · exact ⟨y, hy, hhy⟩
  | .demod c e σ i p left, E', h => by
      simp only [conclusion] at h
      split at h <;> try simp at h
      next C E hC hE =>
      split at h <;> try simp at h
      next a b L rest hU hL =>
      split at h <;> simp at h
      next u L' hR =>
      obtain ⟨hu, rfl⟩ := h
      have vE : valid M [Literal.eq true a b] := hU ▸ valid_subst M σ (hk e E hE)
      intro ρ
      have eab : eval M ρ a = eval M ρ b := by simpa [holds] using valid_unit M vE ρ
      have he : eval M ρ u = eval M ρ (orient left a b).2 := by
        rw [same_sound hu]; exact eval_orient M ρ left eab
      obtain ⟨sC, _⟩ := pick_spec i _ _ _ hL
      obtain ⟨y, hy, hhy⟩ := hk c C hC ρ
      rcases sC y hy with rfl | hy
      · exact ⟨L', List.mem_cons_self .., (holds_replaceLit M ρ _ p y L' u hR he).mpr hhy⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hhy⟩
  | .demodAll c e σ left, E', h => by
      simp only [conclusion] at h
      split at h <;> try simp at h
      next C E hC hE =>
      split at h <;> simp at h
      next a b hU =>
      subst h
      have vE : valid M [Literal.eq true a b] := hU ▸ valid_subst M σ (hk e E hE)
      intro ρ
      have eab : eval M ρ a = eval M ρ b := by simpa [holds] using valid_unit M vE ρ
      obtain ⟨y, hy, hhy⟩ := hk c C hC ρ
      exact ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩,
        (holds_replaceAllLit M ρ _ _ (eval_orient M ρ left eab) y).mpr hhy⟩
  | .subres c d σ i j, E, h => by
      simp only [conclusion] at h
      split at h <;> simp at h
      next C D hC hD =>
      split at h <;> simp at h
      next m rest L restD hm hL =>
      obtain ⟨⟨hcomp, hcov⟩, rfl⟩ := h
      have vD := valid_subst M σ (hk d D hD)
      intro ρ
      obtain ⟨sC, _⟩ := pick_spec i _ _ _ hm
      obtain ⟨sD, rD⟩ := pick_spec j _ _ _ hL
      obtain ⟨x, hx, hhx⟩ := vD ρ
      rcases sD x hx with rfl | hx
      · have nm : ¬ holds M ρ m := ((holds_alike M ρ hcomp).trans (holds_complement M ρ m)).mp hhx
        obtain ⟨y, hy, hhy⟩ := hk c C hC ρ
        rcases sC y hy with rfl | hy
        · exact absurd hhy nm
        · exact ⟨y, hy, hhy⟩
      · obtain ⟨y, hy, hxy⟩ := hcov x hx
        exact ⟨y, hy, (holds_alike M ρ hxy).mp hhx⟩
  | .trivial c, E, h => by
      simp only [conclusion, Option.map_eq_some_iff] at h
      obtain ⟨C, hC, rfl⟩ := h
      intro ρ
      obtain ⟨y, hy, hhy⟩ := hk c C hC ρ
      refine ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, hhy⟩
      cases ht : trivialNeq y
      · rfl
      · exact absurd hhy (not_holds_trivial M ρ ht)

/-! ## Steps and histories -/

/-- A printed step: its number, clause, rule and parents. -/
structure Printed where
  num : ℕ
  clause : List Literal
  rule : List Char
  parents : List ℕ

/-! The rules as the prover names them. -/

abbrev nInput : List Char := ['i', 'n', 'p', 'u', 't', '(', 'a', 'x', 'i', 'o', 'm', ')']
abbrev nReorient : List Char :=
  ['r', 'e', 'o', 'r', 'i', 'e', 'n', 't', ' ', 'e', 'q', 'u', 'a', 't', 'i', 'o', 'n', 's']
abbrev nSup : List Char := ['s', 'u', 'p', 'e', 'r', 'p', 'o', 's', 'i', 't', 'i', 'o', 'n']
abbrev nRes : List Char := ['r', 'e', 's', 'o', 'l', 'u', 't', 'i', 'o', 'n']
abbrev nEqres : List Char :=
  ['e', 'q', 'u', 'a', 'l', 'i', 't', 'y', ' ', 'r', 'e', 's', 'o', 'l', 'u', 't', 'i', 'o', 'n']
abbrev nDemod : List Char :=
  ['f', 'o', 'r', 'w', 'a', 'r', 'd', ' ', 'd', 'e', 'm', 'o', 'd', 'u', 'l', 'a', 't', 'i', 'o', 'n']
abbrev nSubres : List Char :=
  ['f', 'o', 'r', 'w', 'a', 'r', 'd', ' ', 's', 'u', 'b', 's', 'u', 'm', 'p', 't', 'i', 'o', 'n', ' ',
   'r', 'e', 's', 'o', 'l', 'u', 't', 'i', 'o', 'n']
abbrev nTrivial : List Char :=
  ['t', 'r', 'i', 'v', 'i', 'a', 'l', ' ', 'i', 'n', 'e', 'q', 'u', 'a', 'l', 'i', 't', 'y', ' ',
   'r', 'e', 'm', 'o', 'v', 'a', 'l']

/-- The printed rule and parents fit the witness. An input that is reoriented at once is printed with
the number of the unprinted input as its parent. -/
def ruleOK : Witness → List Char → List ℕ → Bool
  | .input, r, ps => (r == nInput && ps.isEmpty) || (r == nReorient && ps.length == 1)
  | .reorient c, r, ps => r == nReorient && ps == [c]
  | .sup c d .., r, ps => r == nSup && (ps == [c, d] || ps == [d, c])
  | .res c d .., r, ps => r == nRes && (ps == [c, d] || ps == [d, c])
  | .eqres c .., r, ps => r == nEqres && ps == [c]
  | .demod c e .., r, ps => r == nDemod && ps == [c, e]
  | .demodAll c e .., r, ps => r == nDemod && ps == [c, e]
  | .subres c d .., r, ps => r == nSubres && ps == [c, d]
  | .trivial c, r, ps => r == nTrivial && ps == [c]

def checkStep (problem : List (List Literal)) (k : Known) (w : Witness) (printed : List Literal) : Bool :=
  match w with
  | .input => problem.any fun P => covers P printed
  | w => match conclusion k w with
    | some E => covers E printed
    | none => false

theorem checkStep_sound (M : Interp) {problem : List (List Literal)} {k : Known} {w : Witness}
    {printed : List Literal} (h : checkStep problem k w printed = true) (hp : ∀ P ∈ problem, valid M P)
    (hk : ∀ n C, k.get n = some C → valid M C) : valid M printed := by
  cases w with
  | input =>
      obtain ⟨P, hP, hc⟩ := List.any_eq_true.mp h
      exact valid_of_covers M hc (hp P hP)
  | _ =>
      simp only [checkStep] at h
      split at h
      · next E hE => exact valid_of_covers M h (conclusion_sound M hk _ E hE)
      · cases h

/-- Every step is checked in order; each checked clause becomes known. -/
def checkHistory (problem : List (List Literal)) : Known → List (Printed × Witness) → Bool
  | _, [] => true
  | k, (s, w) :: rest => ruleOK w s.rule s.parents && checkStep problem k w s.clause &&
      checkHistory problem ((s.num, s.clause) :: k) rest

theorem Known.get_cons (k : Known) (n m : ℕ) (C : List Literal) :
    Known.get ((n, C) :: k) m = if n = m then some C else k.get m := by
  by_cases h : n = m
  · subst h; simp [Known.get]
  · simp [Known.get, h]

/-- **A checked history is sound**: every printed clause holds in every model of the problem. -/
theorem checkHistory_sound (M : Interp) {problem : List (List Literal)} (hp : ∀ P ∈ problem, valid M P) :
    ∀ (steps : List (Printed × Witness)) (k : Known), (∀ n C, k.get n = some C → valid M C) →
      checkHistory problem k steps = true → ∀ s ∈ steps, valid M s.1.clause
  | [], _, _, _, _, hs => absurd hs List.not_mem_nil
  | (s, w) :: rest, k, hk, h, x, hx => by
      simp only [checkHistory, Bool.and_eq_true] at h
      obtain ⟨⟨_, hstep⟩, hrest⟩ := h
      have vs := checkStep_sound M hstep hp hk
      rcases List.mem_cons.mp hx with rfl | hx
      · exact vs
      · refine checkHistory_sound M hp rest _ (fun n C hC => ?_) hrest x hx
        rw [Known.get_cons] at hC
        split at hC
        · cases hC; exact vs
        · exact hk n C hC

/-! ## Reading a printed history and its witnesses -/

/-- `[SA] new: ` -/
abbrev newPrefix : List Char := ['[', 'S', 'A', ']', ' ', 'n', 'e', 'w', ':', ' ']

def splitComma : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c = ',' then [] :: splitComma cs
      else match splitComma cs with
        | [] => [[c]]
        | l :: ls => (c :: l) :: ls

def readNumber (ds : List Char) : Option ℕ :=
  if !ds.isEmpty && ds.all isDigit then some (readNat ds) else none

/-- `RULE P1,P2`: the rule and its parents, if there are any. -/
def readHow (s : List Char) : Option (List Char × List ℕ) :=
  match s.dropWhile (fun c => !isDigit c) with
  | [] => some (s, [])
  | ds =>
      match (s.takeWhile (fun c => !isDigit c)).reverse with
      | ' ' :: r => ((splitComma ds).mapM readNumber).map fun ps => (r.reverse, ps)
      | _ => none

/-- A line `[SA] new: N. CLAUSE [RULE P1,P2]`. -/
def readNew (l : List Char) : Option Printed :=
  match strip newPrefix l with
  | none => none
  | some r =>
    match cut '.' r with
    | none => none
    | some (ds, b) =>
      match readNumber ds, strip [' '] b with
      | some num, some b =>
        match cut '[' b with
        | none => none
        | some (body, how) =>
          match cut ']' how with
          | some (how, []) =>
            match lex body, readHow how with
            | some ts, some (rule, ps) =>
              match parseBody (ts.length + 1) ts with
              | some (C, []) => some ⟨num, C, rule, ps⟩
              | _ => none
            | _, _ => none
          | _ => none
      | _, _ => none

/-- All lines of the first kind; if one of them does not have the expected form, reading fails. -/
def readHistory (s : List Char) : Option (List Printed) :=
  ((splitLines s).filter fun l => (strip newPrefix l).isSome).mapM readNew

/-! A witness is written as a term: `step(nN, W)`, where `nN` is the number of the printed step and
`W` is `input`, `reorient(nC)`, `sup(nC, nD, S, S, nI, path(..), nJ, SIDE)`, `res(nC, nD, S, S, nI, nJ)`,
`eqres(nC, S, nI)`, `demod(nC, nE, S, nI, path(..), SIDE)`, `demodall(nC, nE, S, SIDE)`,
`subres(nC, nD, S, nI, nJ)` or `trivial(nC)`. A substitution `S` is `subst(bind(X, t), ..)`, a side
is `left` or `right`. -/

abbrev wStep : List Char := ['s', 't', 'e', 'p']
abbrev wInput : List Char := ['i', 'n', 'p', 'u', 't']
abbrev wReorient : List Char := ['r', 'e', 'o', 'r', 'i', 'e', 'n', 't']
abbrev wSup : List Char := ['s', 'u', 'p']
abbrev wRes : List Char := ['r', 'e', 's']
abbrev wEqres : List Char := ['e', 'q', 'r', 'e', 's']
abbrev wDemod : List Char := ['d', 'e', 'm', 'o', 'd']
abbrev wDemodAll : List Char := ['d', 'e', 'm', 'o', 'd', 'a', 'l', 'l']
abbrev wSubres : List Char := ['s', 'u', 'b', 'r', 'e', 's']
abbrev wTrivial : List Char := ['t', 'r', 'i', 'v', 'i', 'a', 'l']
abbrev wSubst : List Char := ['s', 'u', 'b', 's', 't']
abbrev wBind : List Char := ['b', 'i', 'n', 'd']
abbrev wPath : List Char := ['p', 'a', 't', 'h']
abbrev wLeft : List Char := ['l', 'e', 'f', 't']
abbrev wRight : List Char := ['r', 'i', 'g', 'h', 't']

def readNum : Tm → Option ℕ
  | .app ('n' :: ds) [] => readNumber ds
  | _ => none

def readBind : Tm → Option (Name × Tm)
  | .app f [.var x, t] => if f = wBind then some (x, t) else none
  | _ => none

def readSubst : Tm → Option Subst
  | .app f bs => if f = wSubst then bs.mapM readBind else none
  | .var _ => none

def readPath : Tm → Option (List ℕ)
  | .app f ns => if f = wPath then ns.mapM readNum else none
  | .var _ => none

def readSide : Tm → Option Bool
  | .app f [] => if f = wLeft then some true else if f = wRight then some false else none
  | _ => none

def readWitness : Tm → Option Witness
  | .app f args =>
      if f = wInput then (if args.isEmpty then some .input else none)
      else if f = wReorient then
        match args with
        | [c] => return .reorient (← readNum c)
        | _ => none
      else if f = wSup then
        match args with
        | [c, d, σc, σd, i, p, j, s] =>
            return .sup (← readNum c) (← readNum d) (← readSubst σc) (← readSubst σd) (← readNum i)
              (← readPath p) (← readNum j) (← readSide s)
        | _ => none
      else if f = wRes then
        match args with
        | [c, d, σc, σd, i, j] =>
            return .res (← readNum c) (← readNum d) (← readSubst σc) (← readSubst σd) (← readNum i)
              (← readNum j)
        | _ => none
      else if f = wEqres then
        match args with
        | [c, σ, i] => return .eqres (← readNum c) (← readSubst σ) (← readNum i)
        | _ => none
      else if f = wDemod then
        match args with
        | [c, e, σ, i, p, s] =>
            return .demod (← readNum c) (← readNum e) (← readSubst σ) (← readNum i) (← readPath p)
              (← readSide s)
        | _ => none
      else if f = wDemodAll then
        match args with
        | [c, e, σ, s] => return .demodAll (← readNum c) (← readNum e) (← readSubst σ) (← readSide s)
        | _ => none
      else if f = wSubres then
        match args with
        | [c, d, σ, i, j] =>
            return .subres (← readNum c) (← readNum d) (← readSubst σ) (← readNum i) (← readNum j)
        | _ => none
      else if f = wTrivial then
        match args with
        | [c] => return .trivial (← readNum c)
        | _ => none
      else none
  | .var _ => none

def readStep (l : List Char) : Option (ℕ × Witness) :=
  match lex l with
  | some ts =>
      match parseTm (ts.length + 1) ts with
      | some (.app f [m, w], []) => if f = wStep then return (← readNum m, ← readWitness w) else none
      | _ => none
  | none => none

/-- One witness per line; blank lines and `%` comments are skipped. -/
def readWitnesses (s : List Char) : Option (List (ℕ × Witness)) :=
  ((splitLines s).filter fun l => lex l != some []).mapM readStep

/-! ## The whole check -/

/-- The witnesses are numbered as the printed steps, every step is checked with its witness, and
every clause of the report is a printed clause up to renaming, order and orientation. -/
def historyCheck (problemText historyText witnessText reportText : List Char) : Bool :=
  match parse problemText, readHistory historyText, readWitnesses witnessText, readReport reportText with
  | some P, some H, some W, some R =>
      H.map (·.num) == W.map (·.1) && checkHistory (P.map (·.body)) [] (H.zip (W.map (·.2))) &&
        R.clauses.all fun e => H.any fun s => covers s.clause e.body
  | _, _, _, _ => false

/-- **What a successful check shows.** Each printed step is an instance of its printed rule with its
printed parents; every printed clause, and so every clause of the report, holds in every model of the
problem. -/
theorem historyCheck_sound {pt ht wt rt : List Char} (h : historyCheck pt ht wt rt = true) :
    ∃ P H R, parse pt = some P ∧ readHistory ht = some H ∧ readReport rt = some R ∧
      (∃ W : List Witness, W.length = H.length ∧ checkHistory (P.map (·.body)) [] (H.zip W) = true) ∧
      (∀ e ∈ R.clauses, ∃ s ∈ H, covers s.clause e.body = true) ∧
      ∀ M : Interp, M.satisfies P → (∀ s ∈ H, valid M s.clause) ∧ ∀ e ∈ R.clauses, valid M e.body := by
  unfold historyCheck at h
  split at h
  · next P H W R hP hH _ hR =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hnum, hcheck⟩, hfinal⟩ := h
    have hlen : (W.map (·.2)).length = H.length := by
      have := congrArg List.length hnum
      simp only [List.length_map] at this ⊢
      omega
    refine ⟨P, H, R, hP, hH, hR, ⟨_, hlen, hcheck⟩, hfinal, fun M hM => ?_⟩
    have hp : ∀ Q ∈ P.map (·.body), valid M Q := by
      intro Q hQ
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hQ
      exact hM e he
    have hs := checkHistory_sound M hp _ [] (by simp [Known.get]) hcheck
    have hH : ∀ s ∈ H, valid M s.clause := by
      intro s hsH
      have hz : s ∈ (H.zip (W.map (·.2))).map Prod.fst := by
        rw [List.map_fst_zip (by omega)]; exact hsH
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact hs x hx
    refine ⟨hH, fun e he => ?_⟩
    obtain ⟨s, hsH, hc⟩ := hfinal e he
    exact valid_of_covers M hc (hH s hsH)
  · cases h

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.conclusion_sound
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.checkHistory_sound
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.historyCheck_sound
