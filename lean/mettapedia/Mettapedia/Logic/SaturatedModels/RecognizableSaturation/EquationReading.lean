module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseReading
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.HornEquations

/-!
# The unit equations as a problem text

`equationEntries S k` lists the clocked problem of a system as unit equations, in the order of the
generated file, with the inequation `false ≠ true` at the end. `satisfies_equations_iff`: its models are
the models of `Equations S k` in which the two truth values differ.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

abbrev nIf : Name := ['i', 'f', 'e', 'q']
abbrev nTrue : Name := ['t', 'r', 'u', 'e']
abbrev nFalse : Name := ['f', 'a', 'l', 's', 'e']
abbrev vX : Name := ['X']
abbrev vA : Name := ['A']
abbrev vB : Name := ['B']

abbrev tTrue : Tm := .app nTrue []
abbrev tFalse : Tm := .app nFalse []
abbrev tSep (x : Tm) : Tm := .app nSep [x]
abbrev tIf (x y a b : Tm) : Tm := .app nIf [x, y, a, b]

/-- The function symbols of the translated problem inside a first-order structure. -/
def Interp.algebra (M : Interp) : Algebra where
  D := M.D
  l := M.fn nL []
  z := M.fn nZ []
  h0 := M.fn nH0 []
  h1 := M.fn nH1 []
  tt := M.fn nTrue []
  ff := M.fn nFalse []
  p a b := M.fn nP [a, b]
  run t x := M.fn nRun [t, x]
  s t := M.fn nS [t]
  step x := M.fn nStep [x]
  sep x := M.fn nSep [x]
  ifeq x y a b := M.fn nIf [x, y, a, b]

/-- The translated problem. The equations of the clocked problem are taken over. -/
def equationEntries (S : System) (k : Switches) : List Entry :=
  [⟨['s', 'a', 'm', 'e'], .axiom_, [eqL (tIf (.var vX) (.var vX) (.var vA) (.var vB)) (.var vA)]⟩] ++
  inputEntries S ⟨false, false, false⟩ ++
  (if k.dist then [⟨['d', 'i', 's', 't'], .axiom_, [eqL (tIf t0 t1 tFalse tTrue) tTrue]⟩] else []) ++
  (if k.c1 then [⟨['c', '1'], .axiom_,
    [eqL (tIf (tRun (.var vT) (.var vC)) t0 (tSep (.var vC)) tTrue) tTrue]⟩] else []) ++
  (if k.c2 then [⟨['c', '2'], .axiom_, [eqL (tIf (tRun (.var vT) (.var vC)) t1
    (tIf (tSep (.var vC)) tTrue tFalse tTrue) tTrue) tTrue]⟩] else []) ++
  [⟨['g', 'o', 'a', 'l'], .negatedConjecture, [neL tFalse tTrue]⟩]

/-- Without `sep` clauses only the functions matter. -/
theorem theory_functions {S : System} {I : Structure} (sep : I.D → Prop)
    (h : Theory S ⟨false, false, false⟩ I) : Theory S ⟨false, false, false⟩ { I with sep := sep } := by
  have pat : ∀ (ρ : ℕ → I.D) (a : BPat), pattern { I with sep := sep } ρ a = pattern I ρ a := by
    intro ρ a
    induction a with
    | leaf => rfl
    | var n => rfl
    | pair a b ha hb => exact congrArg₂ I.p ha hb
  have tm : ∀ t : BTree, term { I with sep := sep } t = term I t := by
    intro t
    induction t with
    | leaf => rfl
    | pair a b ha hb => exact congrArg₂ I.p ha hb
  exact
    { st0 := h.st0
      st1 := h.st1
      rule := fun r hr ρ => (congrArg I.step (pat ρ r.1)).trans ((h.rule r hr ρ).trans (pat ρ r.2).symm)
      halt0 := (congrArg I.step (tm _)).trans h.halt0
      halt1 := (congrArg I.step (tm _)).trans h.halt1
      run0 := h.run0
      runs := h.runs
      runh0 := h.runh0
      runh1 := h.runh1
      dist := fun hk => nomatch hk
      c1 := fun hk => nomatch hk
      c2 := fun hk => nomatch hk }

/-- **The text of the translated problem says what `Equations` says**, with different truth values. -/
theorem satisfies_equations_iff (M : Interp) (S : System) (k : Switches) :
    M.satisfies (equationEntries S k) ↔ Equations S k M.algebra ∧ M.algebra.ff ≠ M.algebra.tt := by
  have base : (∀ e ∈ inputEntries S ⟨false, false, false⟩, valid M e.body) ↔
      Theory S ⟨false, false, false⟩ M.algebra.horn :=
    (satisfies_input_iff M S _).trans ⟨theory_functions (I := M.clocked) _, theory_functions (I := M.algebra.horn) _⟩
  have same : (∀ ρ, holds M ρ (eqL (tIf (.var vX) (.var vX) (.var vA) (.var vB)) (.var vA))) ↔
      ∀ x a b, M.algebra.ifeq x x a b = a := by
    refine ⟨fun h x a b => ?_, fun h ρ => h _ _ _⟩
    have e := h fun v => if v = vX then x else if v = vA then a else b
    simp only [holds, eval, evals] at e
    exact e
  have dist : (∀ e ∈ (if k.dist = true then [(⟨['d', 'i', 's', 't'], .axiom_,
      [eqL (tIf t0 t1 tFalse tTrue) tTrue]⟩ : Entry)] else []), valid M e.body) ↔
      (k.dist = true → M.algebra.ifeq M.algebra.h0 M.algebra.h1 M.algebra.ff M.algebra.tt = M.algebra.tt) := by
    cases k.dist
    · simp
    · simp only [↓reduceIte, List.mem_singleton, forall_eq, valid_one, holds, eval, evals, forall_const]
      exact ⟨fun h => h fun _ => M.algebra.l, fun h _ => h⟩
  have c1 : (∀ e ∈ (if k.c1 = true then [(⟨['c', '1'], .axiom_,
      [eqL (tIf (tRun (.var vT) (.var vC)) t0 (tSep (.var vC)) tTrue) tTrue]⟩ : Entry)] else []),
      valid M e.body) ↔ (k.c1 = true → ∀ t x, M.algebra.ifeq (M.algebra.run t x) M.algebra.h0
        (M.algebra.sep x) M.algebra.tt = M.algebra.tt) := by
    cases k.c1
    · simp
    · simp only [↓reduceIte, List.mem_singleton, forall_eq, valid_one, holds, eval, evals, forall_const]
      exact forall_assign M (P := fun t x => M.algebra.ifeq (M.algebra.run t x) M.algebra.h0
        (M.algebra.sep x) M.algebra.tt = M.algebra.tt)
  have c2 : (∀ e ∈ (if k.c2 = true then [(⟨['c', '2'], .axiom_,
      [eqL (tIf (tRun (.var vT) (.var vC)) t1 (tIf (tSep (.var vC)) tTrue tFalse tTrue) tTrue) tTrue]⟩ :
        Entry)] else []), valid M e.body) ↔
      (k.c2 = true → ∀ t x, M.algebra.ifeq (M.algebra.run t x) M.algebra.h1
        (M.algebra.ifeq (M.algebra.sep x) M.algebra.tt M.algebra.ff M.algebra.tt) M.algebra.tt =
          M.algebra.tt) := by
    cases k.c2
    · simp
    · simp only [↓reduceIte, List.mem_singleton, forall_eq, valid_one, holds, eval, evals, forall_const]
      exact forall_assign M (P := fun t x => M.algebra.ifeq (M.algebra.run t x) M.algebra.h1
        (M.algebra.ifeq (M.algebra.sep x) M.algebra.tt M.algebra.ff M.algebra.tt) M.algebra.tt =
          M.algebra.tt)
  have goal : (∀ ρ, holds M ρ (neL tFalse tTrue)) ↔ M.algebra.ff ≠ M.algebra.tt :=
    ⟨fun h => h fun _ => M.algebra.l, fun h _ => h⟩
  unfold Interp.satisfies equationEntries
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, valid_one]
  rw [same, base, dist, c1, c2, goal]
  constructor
  · rintro ⟨⟨⟨⟨⟨s, b⟩, d⟩, h1⟩, h2⟩, g⟩
    exact ⟨{ b.toCore with
      run0 := b.run0
      runs := b.runs
      runh0 := b.runh0
      runh1 := b.runh1
      same := s
      dist := d
      c1 := h1
      c2 := h2 }, g⟩
  · rintro ⟨h, g⟩
    exact ⟨⟨⟨⟨⟨h.same, { h.toCore with
      run0 := h.run0
      runs := h.runs
      runh0 := h.runh0
      runh1 := h.runh1
      dist := fun hk => nomatch hk
      c1 := fun hk => nomatch hk
      c2 := fun hk => nomatch hk }⟩, h.dist⟩, h.c1⟩, h.c2⟩, g⟩

/-- A structure for all names with a given algebra. -/
def ofAlgebra (A : Algebra) : Interp where
  D := A.D
  fn f args := match args with
    | [] => if f = nZ then A.z else if f = nH0 then A.h0 else if f = nH1 then A.h1
        else if f = nTrue then A.tt else if f = nFalse then A.ff else A.l
    | [a] => if f = nS then A.s a else if f = nStep then A.step a else A.sep a
    | [a, b] => if f = nP then A.p a b else A.run a b
    | [x, y, a, b] => A.ifeq x y a b
    | _ => A.l
  rel _ _ := False

theorem algebra_ofAlgebra (A : Algebra) : (ofAlgebra A).algebra = A := by
  cases A
  simp [ofAlgebra, Interp.algebra]

/-- The decision about a text. -/
def equationCheck (S : System) (k : Switches) (text : List Char) : Bool :=
  decide (print (equationEntries S k) = text) && (problemToks (equationEntries S k)).all Tok.validB

theorem equations_read_of_check {S : System} {k : Switches} {text : List Char}
    (h : equationCheck S k text = true) : parse text = some (equationEntries S k) := by
  simp only [equationCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1]
  exact parse_print_of_check h.2

#print axioms satisfies_equations_iff
#print axioms equations_read_of_check

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
