module

public import Mettapedia.Languages.MeTTa.PeTTa.CompletedInlining
public import Mettapedia.Languages.MeTTa.PeTTa.BetaInliningControls

/-!
# Controls for completed PeTTa equations

Reversing two pure alternatives preserves their bag, though an observer
of the expression returned by collapse can tell them apart. A write in
a branch returning no values remains visible to later alternatives.
Repeated evaluation of a nondeterministic argument changes multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst applySubst_nil matchAtom)
open SpaceSemantics (Program Equation)
open Eval
open DeclarativeSpec (Transition Runs)
open BetaInlining
open BetaInliningSuperpose

variable {p : Program} {c d : Control} {w u z : World} {xs ys : Answers}
  {cs ds : List Control} {env : Subst}
open Mettapedia.Languages.MeTTa.TypeSchemeActivation (rename)

def two (a b : Atom) : Atom := .expression [.symbol "superpose", .expression [a, b]]

theorem two_iff {a b : Atom} :
    Completes p (.evaluate env (two a b)) w xs z ↔
      ∃ u ys zs,
        Completes p (.evaluate env a) w ys u ∧
        Completes p (.evaluate env b) u zs z ∧ xs = ys ++ zs := by
  rw [two, superpose_iff, List.map_cons, List.map_cons, List.map_nil, batch_cons_iff]
  simp only [batch_singleton_iff]

theorem two_yield {a b : Atom} (first : Yields p (.evaluate env a) xs)
    (second : Yields p (.evaluate env b) ys) :
    Yields p (.evaluate env (two a b)) (xs ++ ys) :=
  fun w => two_iff.mpr ⟨w, _, _, first w, second w, rfl⟩

/-! ## Two matching occurrences unfold to two bodies -/

def identityRow : Equation := ⟨"echo", [.var "x"], .var "x"⟩

def twice : Program where
  equations := [identityRow, identityRow]
  declarations := []

theorem twice_row (value : Atom) :
    YieldsRow twice "echo" [value] identityRow {value} := by
  have matched : SpaceSemantics.matchValue.matchValues [] [.var "x"] [value] =
      some (calleeOf [value] ["x"]) :=
    matchValues_parameters_callee ["x"] [value] (by simp) rfl
  have bound : Subst.lookup (calleeOf [value] ["x"]) "x" = some value :=
    (matchValue_parameters ["x"] [value] (by simp) rfl).2 0 (by simp) (by simp)
  simp only [YieldsRow, identityRow, ↓reduceIte, matched]
  simpa using (Yields.bound (p := twice) bound).bag

theorem twice_call (value : Atom) :
    YieldsBag twice (call twice "echo" [value]) ({value} + {value}) := by
  have ordinary : OrdinaryCall twice "echo" [value] :=
    ⟨rfl, by decide, by decide, List.mem_cons_self⟩
  have result := YieldsBag.call_rows ordinary (fun _ => {value}) (by
    intro e he
    simp [twice] at he
    subst e
    exact twice_row value)
  simpa only [twice, ← Multiset.cons_coe, Multiset.cons_bind, Multiset.coe_nil,
    Multiset.zero_bind, add_zero] using result

theorem cannot_drop_a_duplicate (value : Atom) :
    ¬ YieldsBag twice (call twice "echo" [value]) {value} := by
  intro one
  have lengths := congrArg Multiset.card ((twice_call value).unique one)
  simp at lengths

/-- Two distinct activation frames bind the same value independently. -/
theorem inline_twice (value : Atom) :
    Yields twice (.evaluate [("a", value)] (.expression [.symbol "echo", .var "a"]))
      [value, value] := by
  have shape : ∀ e ∈ [(["x"], Atom.var "x"), (["x"], Atom.var "x")],
      e.1.Nodup ∧ Within e.1 e.2 ∧ e.1.length = ["a"].length ∧
      ∀ i (_h : i < e.1.length) (h' : i < ["a"].length), "a" = ["a"][i] := by
    intro e he
    simp at he
    subst e
    exact ⟨by simp, by intro x h; simpa [TypeSchemeActivation.freeVars] using h, rfl, by
      intro i _ h
      obtain rfl : i = 0 := by simp at h; omega
      rfl⟩
  have eq := beta_superpose twice "echo" [(["x"], .var "x"), (["x"], .var "x")]
    ["a"] (fun _ _ => "a") [("a", value)] rfl (by simp) shape
    (by decide) (by decide) (by decide) (by
      intro a h
      simp only [List.mem_singleton] at h
      subst a
      exact ⟨value, rfl⟩)
  have leaf := Yields.bound (p := twice) (env := [("a", value)]) (name := "a")
    (value := value) rfl
  apply (yields_iff_of_equivalent eq).mpr
  simpa [rename, two] using (two_yield leaf leaf)

/-! ## Calls, unknown data and a diverging branch -/

def noRules : Program where
  equations := []
  declarations := []

/-- An undeclared head with no equations is data. Failure of an ordinary
equation match at a declared arity has a different result. -/
theorem unknown_is_data :
    Yields noRules (call noRules "missing" []) [.expression [.symbol "missing"]] := by
  intro w
  unfold call supplyAll
  exact .next (.data_enter rfl rfl rfl)
    (.next (.evaluated_argument rfl rfl)
      (.next (.symbol rfl)
        (.next (.argument_return rfl rfl)
          (.next (.sequence_enter rfl)
            (.next (.construct rfl)
              (.next (.sequence_return rfl rfl)
                (.next (.sequence_done rfl) (.completed rfl rfl))))))))

def onePattern : Program where
  equations := [⟨"test", [.symbol "red"], .symbol "ok"⟩]
  declarations := []

theorem non_match_is_empty :
    Yields onePattern (call onePattern "test" [.symbol "blue"]) [] := by
  have ordinary : OrdinaryCall onePattern "test" [.symbol "blue"] :=
    ⟨rfl, by decide, by decide, List.mem_cons_self⟩
  intro w
  apply (supplied_call_iff ordinary).mpr
  simp [clauses, onePattern, SpaceSemantics.matchValue.matchValues, SpaceSemantics.matchValue,
    matchAtom]
  exact .nil _

def loop : Atom := .expression [.symbol "loop"]

def recursion : Program where
  equations := [⟨"loop", [], loop⟩]
  declarations := []

theorem loop_dispatch (w : World) (frames : List Frame) (n : Nat) :
    run recursion (n+2) (w.start (.evaluate [] loop) frames) =
      run recursion n (w.start (.sequence [.evaluate [] loop] []) frames) := by
  have dispatch : application recursion "loop" [] = .sequence [.evaluate [] loop] [] := by
    rw [application_saturated]
    · simp [clauses, recursion, SpaceSemantics.matchValue.matchValues]
    · exact List.mem_cons_self
  have entering :
      Transition recursion (w.start (.arguments [] (.function "loop") [] [] 0) frames)
        (w.start (.sequence [.evaluate [] loop] []) frames) := by
    rw [← dispatch]
    exact .equations rfl rfl rfl
  change run recursion (n+1) (w.start (.arguments [] (.function "loop") [] [] 0) frames) = _
  rw [run]
  simp only [transition_step entering]
  rfl

theorem loop_exhausts (w : World) (frames : List Frame) (fuel : Nat) :
    ∃ stuck, run recursion fuel (w.start (.evaluate [] loop) frames) = .exhausted stuck := by
  induction fuel using Nat.strong_induction_on generalizing frames with
  | ind fuel ih =>
    match fuel with
    | 0 | 1 => exact ⟨_, rfl⟩
    | 2 =>
      rw [loop_dispatch w frames 0]
      exact ⟨_, rfl⟩
    | n + 3 =>
      rw [loop_dispatch w frames (n+1)]
      exact ih n (by omega) (.sequence [] [] :: frames)

theorem loop_has_no_completion :
    ¬ Completes recursion (.evaluate [] loop) w xs z := by
  intro completed
  obtain ⟨fuel, h⟩ := completes_iff_run.mp completed
  obtain ⟨_, eq⟩ := loop_exhausts w [] fuel
  rw [eq] at h
  cases h

theorem unchosen_loop_does_not_run :
    Yields recursion (.evaluate []
      (.expression [.symbol "if", Effects.boolean true, .symbol "yes", loop])) [.symbol "yes"] := by
  intro w
  apply (if_iff _ _ _).mpr
  refine ⟨w, [Effects.boolean true], .next (.grounded rfl) (.completed rfl rfl),
    batch_singleton_iff.mpr ?_⟩
  exact Yields.symbol recursion [] "yes" w

/-- A producer's first answer does not imply it has a completed bag.
The literal superposition needs the tail, even under collapse. -/
theorem unfinished_is_not_empty :
    ¬ Completes recursion (.evaluate [] (two (.symbol "yes") loop)) w xs z := by
  intro h
  obtain ⟨_, _, _, _, second, _⟩ := two_iff.mp h
  exact loop_has_no_completion second

/-! ## Collection and order -/

theorem colours (a b : String) :
    Yields p (.evaluate env (two (.symbol a) (.symbol b))) [.symbol a, .symbol b] :=
  two_yield (Yields.symbol p env a) (Yields.symbol p env b)

/-- A list-shaped payload, even a singleton answer, can still observe order. -/
theorem order_visible_inside_collapse (p : Program) (env : Subst) :
    let a := two (.symbol "red") (.symbol "blue")
    let b := two (.symbol "blue") (.symbol "red")
    let bag : Multiset Atom := [Atom.symbol "red", .symbol "blue"]
    YieldsBag p (.evaluate env a) bag ∧
    YieldsBag p (.evaluate env b) bag ∧
    ¬ ∃ m, YieldsBag p (.evaluate env (.expression [.symbol "collapse", a])) m ∧
      YieldsBag p (.evaluate env (.expression [.symbol "collapse", b])) m := by
  have ab := colours (p := p) (env := env) "red" "blue"
  have ba := colours (p := p) (env := env) "blue" "red"
  refine ⟨ab.bag, ⟨_, ba, Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ [])⟩, ?_⟩
  rintro ⟨m, hm, hn⟩
  have same := (ab.collapse.bag.unique hm).trans (hn.unique ba.collapse.bag)
  simp at same

/-! ## A failed branch leaves its earlier write in place -/

def add (p : Program) (row : Atom) : Atom :=
  .expression (.symbol "add-atom" :: supplyAll p "add-atom" 0 [.symbol "&self", row])

def read (p : Program) : Atom :=
  .expression (.symbol "get-atoms" :: supplyAll p "get-atoms" 0 [.symbol "&self"])

def written (w : World) (row : Atom) : World :=
  { w with state := { w.state with core := w.state.core ++ [row] } }

theorem add_self (p : Program) (w : World) (row : Atom) (ok : row.isVariable = false) :
    Completes p (.evaluate [] (add p row)) w [Effects.boolean true] (written w row) := by
  have result : StdLib.apply w.state "add-atom" [.symbol "&self", row] =
      .ok ((written w row).state, [Effects.boolean true]) :=
    StdLib.add_atom_applies_of_inserted (handle := .self) ok rfl
  exact (primitive_iff (p := p) (w := w) (args := [.symbol "&self", row])
    (f := "add-atom") rfl rfl rfl result).mpr ⟨rfl, rfl⟩

theorem read_self (p : Program) (w : World) :
    Completes p (.evaluate [] (read p)) w w.state.core w := by
  have result : StdLib.apply w.state "get-atoms" [.symbol "&self"] =
      .ok (w.state, w.state.core) := rfl
  exact (primitive_iff (p := p) (w := w) (args := [.symbol "&self"])
    (f := "get-atoms") rfl rfl rfl result).mpr ⟨rfl, rfl⟩

def writeFail (p : Program) (row : Atom) : Atom :=
  .expression [.symbol "let", .var "unused", add p row, .expression [.symbol "empty"]]

theorem write_then_empty (p : Program) (w : World) (row : Atom) (ok : row.isVariable = false) :
    Completes p (.evaluate [] (writeFail p row)) w [] (written w row) := by
  apply (let_var_iff "unused" (add p row) _ (env := []) rfl).mpr
  exact ⟨_, _, add_self p w row ok, batch_singleton_iff.mpr (Yields.empty p _ _)⟩

/-- State cannot be reset when the first alternative has no value. Reversing
the same two alternatives changes even the cardinality of the answer bag. -/
theorem failed_branch_persists (p : Program) (w : World) (row : Atom) (ok : row.isVariable = false) :
    let put := writeFail p row
    let final := written w row
    Completes p (.evaluate [] (two put (read p))) w (w.state.core ++ [row]) final ∧
    Completes p (.evaluate [] (two (read p) put)) w w.state.core final ∧
    ¬ Completes p (.evaluate [] (two put (read p))) w w.state.core final := by
  have h : Completes p (.evaluate [] (two (writeFail p row) (read p)))
      w (w.state.core ++ [row]) (written w row) :=
    two_iff.mpr ⟨_, _, _, write_then_empty p w row ok, read_self p (written w row), rfl⟩
  refine ⟨h, two_iff.mpr ⟨_, _, _, read_self p w, write_then_empty p w row ok, ?_⟩, ?_⟩
  · simp
  · intro wrong
    have length := congrArg List.length (h.unique wrong).1
    simp at length

/-! ## Sharing a nondeterministic argument -/

def pairs : Atom :=
  .expression [.var "x", .var "x"]

def input : Atom :=
  two (BetaInliningControls.int 1) (BetaInliningControls.int 2)

def duplicate : Program := BetaInliningControls.duplicate

def shared : Atom :=
  .expression [.symbol "let", .var "v", input, .expression [.var "v", .var "v"]]

theorem shared_inlining :
    Equivalent duplicate (.evaluate [] (.expression [.symbol "dup", input]))
      (.evaluate [] shared) := by
  have closed : Within ["x"] pairs := by
    intro x h
    simpa [pairs, TypeSchemeActivation.freeVars] using h
  have eq := beta_let duplicate "dup" "x" "v" pairs input rfl closed
    (by decide) (by decide) (by decide) (by decide) [] rfl
  simpa [pairs, shared, rename] using eq

private theorem completion_of_answers {n : Nat} {program : Program} {code : Atom}
    (h : BetaInliningControls.answersOf (evaluate program n Effects.empty code) = some xs) :
    ∃ z, Completes program (.evaluate [] code) ⟨Effects.empty, [], []⟩ xs z := by
  cases result : evaluate program n Effects.empty code with
  | complete state answers input output =>
    rw [result] at h
    cases input <;> cases output <;> simp [BetaInliningControls.answersOf] at h
    subst answers
    exact ⟨⟨state, [], []⟩, completes_iff_run.mpr ⟨n, result⟩⟩
  | fault | exhausted => simp [result, BetaInliningControls.answersOf] at h

/-- The shared binding has two answers. Textual substitution has four
because it makes the two independent choices into a Cartesian product. -/
theorem duplicated_argument_changes_the_bag :
    let w : World := ⟨Effects.empty, [], []⟩
    ∃ u z as bs, Completes duplicate (.evaluate [] shared) w as u ∧
      Completes duplicate (.evaluate [] (.expression [input, input])) w bs z ∧
      as.length = 2 ∧ bs.length = 4 ∧ (as : Multiset Atom) ≠ bs := by
  obtain ⟨u, h⟩ := completion_of_answers BetaInliningControls.nondeterministic_argument_call
  obtain ⟨z, k⟩ := completion_of_answers BetaInliningControls.nondeterministic_argument_substituted
  refine ⟨u, z, _, _, (completes_iff_of_equivalent shared_inlining).mp h, k, rfl, rfl, ?_⟩
  intro same
  have lengths := congrArg Multiset.card same
  simp at lengths

end Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations.Controls
