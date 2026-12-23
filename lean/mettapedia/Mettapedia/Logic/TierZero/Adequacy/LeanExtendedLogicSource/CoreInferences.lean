module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Meaning

/-!
# What the eleven inferences of the core say

The inferences `Var`, `Symm`, `Trans`, `SortEq`, `App`, `Lam`, `Pi`, `Conv`, `Beta`, `Eta` and `ProofIrrel`
(`LeanHypothetical.leanRows`), for every kind of terms and whatever judgments a theory declares after `≡`, `∈` and `≈`:
a set of sequents obeys them exactly when it has the eleven closure properties of `SaysCore` (`obeys_core_iff`).

The statements are computed from the inferences (`read_inferences`): the values of the formals are put in for the names
(`every_term`, `every_level`, `every_body`), and each pattern is read at these values (`readTerm_app`, ...). A premise
under a binder asks for its judgment with one more variable, under its hypotheses (`holds_under`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean4Lean (VLevel)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open LeanHypothetical (E L EE leanDecls leanRows varRow symmRow transRow sortEqRow appRow lamRow piRow convRow betaRow
  etaRow proofIrrelRow fv ap bind eqC lookupC levelC sortP piP lamP binder)
open Terms

variable {T : Type}

/-! ## Values for the formals -/

section Every

variable {x : String} {ctx : List (String × TypeExpr)} {P : Assign (Val T) → Prop}

theorem every_nil : every [] P ↔ P fun _ => none := Iff.rfl

theorem every_term : every ((x, E) :: ctx) P ↔ ∀ t : T, every ctx fun a => P (extend x (0, .term t) a) := by
  rw [every, ite_eq_left rfl]

theorem every_level : every ((x, L) :: ctx) P ↔ ∀ l : VLevel, every ctx fun a => P (extend x (0, .level l) a) := by
  rw [every, ite_eq_right (by decide), ite_eq_left rfl]

theorem every_body : every ((x, EE) :: ctx) P ↔ ∀ b : T, every ctx fun a => P (extend x (1, .term b) a) := by
  rw [every, ite_eq_right (by decide), ite_eq_right (by decide)]

end Every

/-! ## Reading the patterns -/

section Read

variable (a : Assign (Val T))

theorem readLevel_fv (x : String) : readLevel a (fv x) = formalLevel a x := rfl

theorem readLevel_zero : readLevel a (ap "lean:zero" []) = some .zero := rfl

theorem readLevel_succ (l : Pattern) : readLevel a (ap "lean:succ" [l]) = (readLevel a l).map .succ := rfl

theorem readLevel_imax (l m : Pattern) : readLevel a (ap "lean:imax" [l, m]) =
    (readLevel a l).bind fun l' => (readLevel a m).map (.imax l') := rfl

variable [Terms T]

theorem readTerm_fv (x : String) : readTerm a [] (fv x) = formalTerm a x := by
  show (formalTerm a x).map (rename (· + 0)) = _
  rw [show rename (· + 0) = (id : T → T) from funext rename_zero, Option.map_id]
  rfl

theorem readTerm_x : readTerm a ["x"] (fv "x") = some (bvar 0) := rfl

theorem readTerm_fv_x {y : String} (h : y ≠ "x") :
    readTerm a ["x"] (fv y) = (formalTerm a y).map (rename (· + 1)) := by
  have absent : ["x"].idxOf? y = none := by simp [List.idxOf?_cons, Ne.symm h]
  simp only [fv, readTerm, absent, List.length_cons, List.length_nil]

theorem readTerm_inst_x (b : String) : readTerm a ["x"] (LeanHypothetical.inst b (fv "x")) = formalBody a b := by
  show (formalBody a b).bind (fun body => some (inst (rename (liftK 1 (· + 1)) body) (bvar 0))) = _
  cases formalBody a b <;> simp [inst_open]

theorem readTerm_inst (b : String) (t : Pattern) : readTerm a [] (LeanHypothetical.inst b t) =
    (formalBody a b).bind fun B => (readTerm a [] t).map (inst B) := by
  show (formalBody a b).bind (fun body => (readTerm a [] t).map (inst (rename (liftK 1 (· + 0)) body))) = _
  simp only [rename_under_zero]

theorem readTerm_sortP (sc : List String) (l : Pattern) :
    readTerm a sc (sortP l) = (readLevel a l).map sort := rfl

theorem readTerm_app (sc : List String) (f x : Pattern) : readTerm a sc (ap "lean:app" [f, x]) =
    (readTerm a sc f).bind fun f' => (readTerm a sc x).map (app f') := rfl

theorem readTerm_lam (A b : Pattern) : readTerm a [] (ap "lean:lam" [A, bind "x" b]) =
    (readTerm a [] A).bind fun A' => (readTerm a ["x"] b).map (lam A') := rfl

theorem readTerm_pi (A b : Pattern) : readTerm a [] (ap "lean:pi" [A, bind "x" b]) =
    (readTerm a [] A).bind fun A' => (readTerm a ["x"] b).map (pi A') := rfl

variable {more : List Declaration} (sc : List String)

theorem readCall_eqC (p q t : Pattern) :
    readCall (model T) (leanDecls ++ more) sc a (eqC p q t) =
      (readTerm a sc p).bind fun e => (readTerm a sc q).bind fun e' => (readTerm a sc t).map fun A => eqJ e e' A := by
  show (((readTerm a sc p).map Val.term).bind fun v => (((readTerm a sc q).map Val.term).bind fun v' =>
    (((readTerm a sc t).map Val.term).bind fun v'' => some [v'']).map (v' :: ·)).map (v :: ·)).map
      ((⟨0, by simp [leanDecls]⟩ : Fin (leanDecls ++ more).length), ·) = _
  cases readTerm a sc p <;> cases readTerm a sc q <;> cases readTerm a sc t <;> rfl

theorem readCall_lookupC (x t : Pattern) :
    readCall (model T) (leanDecls ++ more) sc a (lookupC x t) =
      (readTerm a sc x).bind fun x' => (readTerm a sc t).map fun A => lookupJ x' A := by
  show (((readTerm a sc x).map Val.term).bind fun v =>
    (((readTerm a sc t).map Val.term).bind fun v' => some [v']).map (v :: ·)).map
      ((⟨1, by simp [leanDecls]⟩ : Fin (leanDecls ++ more).length), ·) = _
  cases readTerm a sc x <;> cases readTerm a sc t <;> rfl

theorem readCall_levelC (l m : Pattern) :
    readCall (model T) (leanDecls ++ more) sc a (levelC l m) =
      (readLevel a l).bind fun l' => (readLevel a m).map fun m' => levelJ l' m' := by
  show (((readLevel a l).map Val.level).bind fun v =>
    (((readLevel a m).map Val.level).bind fun v' => some [v']).map (v :: ·)).map
      ((⟨2, by simp [leanDecls]⟩ : Fin (leanDecls ++ more).length), ·) = _
  cases readLevel a l <;> cases readLevel a m <;> rfl

end Read

/-! ## Premises -/

section Holds

variable [Terms T] {decls : List Declaration} {D : Sequents (model T) decls} {n : ℕ}
  {H : List (Judgment (model T) decls)} {a : Assign (Val T)} {c : Call}

/-- A premise that binds nothing. -/
theorem holds_here : Holds D n H a ⟨[], [], c⟩ ↔ ∃ j, readCall (model T) decls [] a c = some j ∧ D n H j := by
  constructor
  · rintro ⟨j, F, call, facts, h⟩
    obtain rfl := Option.some.inj facts
    exact ⟨j, call, by simpa using h⟩
  · rintro ⟨j, call, h⟩
    exact ⟨j, [], call, rfl, by simpa using h⟩

/-- A hypothesis written under all variables of its premise is not moved. -/
theorem readFacts_cons {scope : List (String × TypeExpr)} {fact : Call} {F : List (List (String × TypeExpr) × Call)} :
    readFacts (model T) decls scope.length a ((scope, fact) :: F) =
      (readCall (model T) decls (names scope) a fact).bind fun k =>
        (readFacts (model T) decls scope.length a F).map (k :: ·) := by
  show ((readCall (model T) decls (names scope) a fact).bind fun k => (readFacts (model T) decls scope.length a F).map
    (actJ (model T) decls (· + (scope.length - scope.length)) k :: ·)) = _
  simp only [Nat.sub_self]
  exact congrArg _ (funext fun k => congrArg (fun k' => (readFacts (model T) decls scope.length a F).map (k' :: ·))
    (actJ_id (model T) decls k))

/-- A premise under a binder, with one hypothesis on its variable. -/
theorem holds_under {fact : Call} : Holds D n H a ⟨[("x", E)], [([("x", E)], fact)], c⟩ ↔
    ∃ j k, readCall (model T) decls ["x"] a c = some j ∧ readCall (model T) decls ["x"] a fact = some k ∧
      D (n + 1) (k :: past 1 H) j := by
  have facts : readFacts (model T) decls 1 a [([("x", E)], fact)] =
      (readCall (model T) decls ["x"] a fact).map fun k => [k] := by
    refine (readFacts_cons (scope := [("x", E)])).trans ?_
    show ((readCall (model T) decls ["x"] a fact).bind fun k => some [k]) = _
    cases readCall (model T) decls ["x"] a fact <;> rfl
  constructor
  · rintro ⟨j, F, call, read, h⟩
    obtain ⟨k, fact, rfl⟩ := Option.map_eq_some_iff.mp (facts.symm.trans read)
    exact ⟨j, k, call, fact, h⟩
  · rintro ⟨j, k, call, fact, h⟩
    exact ⟨j, [k], call, facts.trans (by rw [fact]; rfl), h⟩

end Holds

/-! ## The eleven inferences -/

/-- Compute what inferences say: put the values of the formals in for the names, then read the patterns. The arguments
are the inferences and further lemmas on patterns. -/
macro "read_inferences" "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp only [Says, $lemmas,*, every_term, every_level, every_body, every_nil, slots, leavesList, leaves, binder,
    List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, holds_here, holds_under, lamP, piP, readCall_eqC, readCall_lookupC, readCall_levelC,
    readTerm_fv, readTerm_x, readTerm_fv_x, readTerm_inst_x, readTerm_inst, readTerm_sortP, readTerm_app, readTerm_lam,
    readTerm_pi, readLevel_fv, readLevel_zero, readLevel_succ, readLevel_imax, ne_eq, String.reduceEq,
    not_false_eq_true]
   simp only [formalTerm, formalLevel, formalBody, extend, String.reduceEq, ite_true, ite_false, Option.bind_some,
    Option.map_some, Option.some.injEq, exists_eq_left', forall_eq', exists_and_left, and_imp]))

variable [Terms T] {more : List Declaration}

/-- **What the eleven inferences of the core say** of a set of sequents. -/
structure SaysCore (D : Sequents (model T) (leanDecls ++ more)) : Prop where
  var {n H} {x A : T} : D n H (lookupJ x A) → D n H (eqJ x x A)
  symm {n H} {a b A : T} : D n H (eqJ a b A) → D n H (eqJ b a A)
  trans {n H} {a b c A : T} : D n H (eqJ a b A) → D n H (eqJ b c A) → D n H (eqJ a c A)
  sortEq {n H} {l m : VLevel} : D n H (levelJ l m) → D n H (eqJ (sort l) (sort m) (sort (.succ l)))
  app {n H} {f g a c A B : T} : D n H (eqJ f g (pi A B)) → D n H (eqJ a c A) →
    D n H (eqJ (app f a) (app g c) (inst B a))
  lam {n H} {A C : T} {u : VLevel} {b d B : T} : D n H (eqJ A C (sort u)) →
    D (n + 1) (lookupJ (bvar 0) (rename (· + 1) A) :: past 1 H) (eqJ b d B) →
      D n H (eqJ (lam A b) (lam C d) (pi A B))
  pi {n H} {A C : T} {u v : VLevel} {b d : T} : D n H (eqJ A C (sort u)) →
    D (n + 1) (lookupJ (bvar 0) (rename (· + 1) A) :: past 1 H) (eqJ b d (sort v)) →
      D n H (eqJ (pi A b) (pi C d) (sort (.imax u v)))
  conv {n H} {A B : T} {u : VLevel} {e f : T} : D n H (eqJ A B (sort u)) → D n H (eqJ e f A) → D n H (eqJ e f B)
  beta {n H} {A e B a : T} : D (n + 1) (lookupJ (bvar 0) (rename (· + 1) A) :: past 1 H) (eqJ e e B) →
    D n H (eqJ a a A) → D n H (eqJ (Terms.app (Terms.lam A e) a) (inst e a) (inst B a))
  eta {n H} {e A B : T} : D n H (eqJ e e (Terms.pi A B)) →
    D n H (eqJ (Terms.lam A (Terms.app (rename (· + 1) e) (bvar 0))) e (Terms.pi A B))
  proofIrrel {n H} {p h k : T} : D n H (eqJ p p (sort .zero)) → D n H (eqJ h h p) → D n H (eqJ k k p) →
    D n H (eqJ h k p)

theorem proper_core : ∀ r ∈ leanRows, proper (leanDecls ++ more) r = true := by
  simp only [leanRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The inferences of the core say what `SaysCore` states.** -/
theorem obeys_core_iff {D : Sequents (model T) (leanDecls ++ more)} : (∀ r ∈ leanRows, Obeys D r) ↔ SaysCore D := by
  rw [show (∀ r ∈ leanRows, Obeys D r) ↔ ∀ r ∈ leanRows, Says D r from
    forall₂_congr fun r member => obeys_iff_says (proper_core r member)]
  simp only [leanRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  read_inferences [varRow, symmRow, transRow, sortEqRow, appRow, lamRow, piRow, convRow, betaRow, etaRow, proofIrrelRow]
  constructor
  · rintro ⟨var, symm, trans, sortEq, app, lam, pi, conv, beta, eta, proofIrrel⟩
    exact
      { var := var _ _ _ _
        symm := symm _ _ _ _ _
        trans := trans _ _ _ _ _ _
        sortEq := sortEq _ _ _ _
        app := app _ _ _ _ _ _ _ _
        lam := lam _ _ _ _ _ _ _ _
        pi := pi _ _ _ _ _ _ _ _
        conv := conv _ _ _ _ _ _ _
        beta := beta _ _ _ _ _ _
        eta := eta _ _ _ _ _
        proofIrrel := proofIrrel _ _ _ _ _ }
  · exact fun h => ⟨fun _ _ _ _ => h.var, fun _ _ _ _ _ => h.symm, fun _ _ _ _ _ _ => h.trans,
      fun _ _ _ _ => h.sortEq, fun _ _ _ _ _ _ _ _ => h.app, fun _ _ _ _ _ _ _ _ => h.lam,
      fun _ _ _ _ _ _ _ _ => h.pi, fun _ _ _ _ _ _ _ => h.conv, fun _ _ _ _ _ _ => h.beta,
      fun _ _ _ _ _ => h.eta, fun _ _ _ _ _ => h.proofIrrel⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
