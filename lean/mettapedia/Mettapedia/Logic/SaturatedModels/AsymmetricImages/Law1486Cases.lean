module

public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Propositional clauses for small graphs of Law 1486

`clauses n ks r` describes a graph with labels `0, …, n - 1`:

* the first `ks.length` labels are the squares, and `ks` gives the block of each;
* the next `r` labels are nonsquares; label number `i` of these reaches exactly the squares of block `i`,
  and no two of them have a common successor;
* the graph is a net (`Law1486Graph`);
* labels that play the same role are listed in decreasing order of some of their edges.

`coverCases n` lists the block sizes that have to be tried when the `r` labels form a cover. This file does
not depend on Mathlib, so that the same definitions can be compiled to a program; `Law1486Sizes` proves
that every small net gives a satisfiable case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

/-- `edge u w`: there is an edge from `u` to `w`. `walk u w x`: there are edges from `u` to `x` and from
`x` to `w`. `same a i`: the edges compared for `a` and the next label agree up to position `i`. -/
inductive Atom (n : Nat) where
  | edge (u w : Fin n)
  | walk (u w x : Fin n)
  | same (a : Fin n) (i : Nat)

abbrev Lit (n : Nat) := Atom n × Bool

variable {n : Nat}

/-- Clauses saying that the first components, read in order, are at least the second ones. `pre` is
false exactly when all earlier pairs agree. -/
def descend (a : Fin n) : Nat → List (Lit n) → List (Atom n × Atom n) → List (List (Lit n))
  | _, _, [] => []
  | i, pre, (x, y) :: rest =>
    (pre ++ [(x, true), (y, false)]) ::
    (pre ++ [(x, true), (y, true), (.same a i, true)]) ::
    (pre ++ [(x, false), (y, false), (.same a i, true)]) ::
    descend a (i + 1) [(.same a i, false)] rest

/-- Consecutive members of a list. -/
def neighbours {α : Type} (l : List α) : List (α × α) := l.zip l.tail

/-- The clauses that say which labels are joined by a path of length two. -/
def walkClauses (V : List (Fin n)) : List (List (Lit n)) :=
  V.flatMap fun u => V.flatMap fun w =>
    (V.flatMap fun x =>
      [[(.walk u w x, false), (.edge u x, true)],
       [(.walk u w x, false), (.edge x w, true)],
       [(.walk u w x, true), (.edge u x, false), (.edge x w, false)]]) ++
    V.flatMap fun x => (V.filter (· < x)).map fun y => [(.walk u w y, false), (.walk u w x, false)]

/-- `S` are the squares with their blocks, `C` the cover, `N` all nonsquares. -/
def netClauses (V : List (Fin n)) (S : List (Fin n × Nat)) (C N : List (Fin n)) :
    List (List (Lit n)) :=
  (V.flatMap fun u => S.map fun s => V.map fun x => (.walk u s.1 x, true)) ++
  (V.map fun u => S.map fun s => (.edge u s.1, true)) ++
  (N.map fun v => S.map fun s => (.edge s.1 v, true)) ++
  (N.flatMap fun v => V.map fun x => [(.edge v x, false), (.edge x v, false)]) ++
  (C.zipIdx.flatMap fun x => S.map fun s => [(.edge x.1 s.1, s.2 == x.2)]) ++
  (C.flatMap fun x => (C.filter (· < x)).flatMap fun y => V.map fun w =>
    [(.edge x w, false), (.edge y w, false)])

/-- Squares of the same block, and nonsquares outside the cover, are ordered. -/
def orderClauses (S : List (Fin n × Nat)) (C R : List (Fin n)) : List (List (Lit n)) :=
  ((neighbours S).flatMap fun p => if p.1.2 = p.2.2 then
    descend p.1.1 0 [] ((.edge p.1.1 p.1.1, .edge p.2.1 p.2.1) ::
      C.map fun x => (.edge p.1.1 x, .edge p.2.1 x)) else []) ++
  (neighbours R).flatMap fun p =>
    descend p.1 0 [] ((C ++ S.map Prod.fst).map fun x => (.edge x p.1, .edge x p.2))

def clauses (n : Nat) (ks : List Nat) (r : Nat) : List (List (Lit n)) :=
  let V := List.finRange n
  let S := (V.take ks.length).zip ks
  let N := V.drop ks.length
  walkClauses V ++ netClauses V S (N.take r) N ++ orderClauses S (N.take r) (N.drop r)

/-! ## Numbering and checking -/

def code : Atom n → Nat
  | .edge u w => u * n + w
  | .walk u w x => n * n + ((u * n + w) * n + x)
  | .same a i => n * n + n * n * n + (i * n + a)

def cnf (n : Nat) (ks : List Nat) (r : Nat) : Std.Sat.CNF Nat :=
  ⟨((clauses n ks r).map fun c =>
    Std.Sat.CNF.Clause.ofLiterals (c.map fun l => (code l.1, l.2))).toArray⟩

/-- Check a textual LRAT refutation of a case. -/
def refutes (n : Nat) (ks : List Nat) (r : Nat) (proof : ByteArray) : Bool :=
  match Std.Tactic.BVDecide.LRAT.Parser.Text.parseActions.run proof with
  | .ok p => Std.Tactic.BVDecide.LRAT.check p (cnf n ks r)
  | .error _ => false

/-! ## The cases -/

/-- Nonincreasing lists of positive numbers up to `cap` with sum plus length at most `budget`. -/
def shapes : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | budget + 1, cap => [] :: (List.range cap).flatMap fun b =>
      if b + 2 ≤ budget + 1 then (shapes (budget + 1 - (b + 2)) (b + 1)).map ((b + 1) :: ·) else []
  termination_by budget => budget

/-- `b₀` zeros, then `b₁` ones, and so on, counting from `i`. -/
def expand : Nat → List Nat → List Nat
  | _, [] => []
  | i, b :: bs => List.replicate b i ++ expand (i + 1) bs

/-- Block sizes for a cover made of nonsquares. -/
def coverCases (n : Nat) : List (List Nat) := (shapes n n).filter (· ≠ [])

/-- The case with block sizes `bs`. -/
def coverCnf (n : Nat) (bs : List Nat) : Std.Sat.CNF Nat := cnf n (expand 0 bs) bs.length

/-- The case with `m` squares and no cover. -/
def plainCnf (n m : Nat) : Std.Sat.CNF Nat := cnf n (List.replicate m 0) 0

/-! ## Correctness of numbering and checking -/

theorem unsat_of_refutes {ks : List Nat} {r : Nat} {proof : ByteArray}
    (h : refutes n ks r proof = true) : (cnf n ks r).Unsat := by
  unfold refutes at h
  split at h
  · exact Std.Tactic.BVDecide.LRAT.check_sound _ _ h
  · cases h

private theorem split_eq {a b c d : Nat} (hb : b < n) (hd : d < n) (h : a * n + b = c * n + d) :
    a = c ∧ b = d := by
  have hn : 0 < n := by omega
  have h1 : (a * n + b) / n = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (c * n + d) / n = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hd, Nat.add_zero]
  have e : a = c := by rw [← h1, ← h2, h]
  exact ⟨e, by subst e; omega⟩

private theorem pair_lt {a b k : Nat} (ha : a < k) (hb : b < n) : a * n + b < k * n :=
  calc a * n + b < a * n + n := by omega
    _ = (a + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ k * n := Nat.mul_le_mul_right _ ha

theorem code_injective {a b : Atom n} (h : code a = code b) : a = b := by
  have e2 (u w : Fin n) : u.val * n + w.val < n * n := pair_lt u.2 w.2
  have e3 (u w x : Fin n) : (u.val * n + w.val) * n + x.val < n * n * n := pair_lt (e2 u w) x.2
  cases a with
  | edge u w =>
    cases b with
    | edge u' w' =>
      obtain ⟨h1, h2⟩ := split_eq w.2 w'.2 h
      rw [Fin.ext h1, Fin.ext h2]
    | walk u' w' x' => have := e2 u w; simp only [code] at h; omega
    | same a i => have := e2 u w; simp only [code] at h; omega
  | walk u w x =>
    cases b with
    | edge u' w' => have := e2 u' w'; simp only [code] at h; omega
    | walk u' w' x' =>
      obtain ⟨h1, h2⟩ := split_eq x.2 x'.2 (Nat.add_left_cancel h)
      obtain ⟨h3, h4⟩ := split_eq w.2 w'.2 h1
      rw [Fin.ext h2, Fin.ext h3, Fin.ext h4]
    | same a i => have := e3 u w x; simp only [code] at h; omega
  | same a i =>
    cases b with
    | edge u' w' => have := e2 u' w'; simp only [code] at h; omega
    | walk u' w' x' => have := e3 u' w' x'; simp only [code] at h; omega
    | same a' i' =>
      obtain ⟨h1, h2⟩ := split_eq a.2 a'.2 (Nat.add_left_cancel h)
      rw [h1, Fin.ext h2]

/-- The numbered clauses are satisfiable if the clauses are. -/
theorem not_satisfiable {ks : List Nat} {r : Nat} (h : (cnf n ks r).Unsat) (v : Atom n → Bool) :
    ¬ ∀ c ∈ clauses n ks r, ∃ l ∈ c, v l.1 = l.2 := by
  intro hv
  have hval : ∃ val : Nat → Bool, ∀ a : Atom n, val (code a) = v a := by
    classical
    refine ⟨fun k => if h : ∃ a : Atom n, code a = k then v h.choose else false, fun a => ?_⟩
    have h : ∃ b : Atom n, code b = code a := ⟨a, rfl⟩
    show (if h : ∃ b : Atom n, code b = code a then v h.choose else false) = v a
    rw [dite_eq_left h, code_injective h.choose_spec]
  obtain ⟨val, hval⟩ := hval
  have h1 := h val
  refine absurd h1 ?_
  rw [Bool.not_eq_false]
  simp only [Std.Sat.CNF.eval, cnf, List.all_toArray, List.all_eq_true, List.mem_map]
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨l, hl, hh⟩ := hv c hc
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  refine ⟨(code l.1, l.2), ?_, ?_⟩
  · rw [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals]
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  · exact (hval l.1).trans hh

/-! ## Completeness of the list of cases -/

theorem mem_shapes : ∀ (bs : List Nat) {budget cap : Nat}, bs.Pairwise (· ≥ ·) →
    (∀ b ∈ bs, 1 ≤ b ∧ b ≤ cap) → bs.sum + bs.length ≤ budget → bs ∈ shapes budget cap
  | [], budget, cap, _, _, _ => by cases budget <;> simp [shapes]
  | b :: bs, 0, _, _, _, h => by simp at h
  | b :: bs, budget + 1, cap, hp, hb, h => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    simp only [List.sum_cons, List.length_cons] at h
    rw [shapes]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, List.mem_range.mpr h2, ?_⟩)
    rw [ite_eq_left (by omega)]
    refine List.mem_map.mpr ⟨bs, mem_shapes bs (List.pairwise_cons.mp hp).2 (fun c hc => ?_) (by omega), rfl⟩
    exact ⟨(hb c (List.mem_cons_of_mem _ hc)).1, (List.pairwise_cons.mp hp).1 c hc⟩

#print axioms unsat_of_refutes
#print axioms not_satisfiable
#print axioms mem_shapes

end Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486
