module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Unrestricted
public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Mettapedia.GSLT.Control.DeclaredFramesControls

/-!
# Controls: strategies that are needed, on the addressed step

Two pairs of declarations over small languages, each compared with the unrestricted step of its
language: the framed step whose frames are every argument (`FrameSet.arguments`), which contracts any
redex at any position.

**Call by value and call by name.** Calls: `K(x, y) ~> x` and `Loop ~> Loop`, with the value `A`.
From `K(A, Loop)` the unrestricted step contracts the root to `A`, or contracts `Loop` to itself:
it reaches the normal form `A` and has a run that never ends.

* Call by value evaluates both arguments of `K` first. Its only move from `K(A, Loop)` is to
  `K(A, Loop)` itself, so it reaches no normal form (`byValue_needed`).
* Call by name contracts the root. It reaches `A`, as the unrestricted step does
  (`byName_results_kA`), and every run ends (`byName_needed_for_termination`).

**Lazy and strict branching.** Branches: `If(True, x, y) ~> x`, `If(False, x, y) ~> y` and
`Loop ~> Loop`. From `If(True, A, Loop)` the unrestricted step again reaches `A` and can loop.

* Strict branching evaluates the condition and both branches first. Its only move is the loop, so
  it reaches no normal form (`strictIf_needed`).
* Lazy branching evaluates the condition only, then contracts the root. It reaches `A`
  (`lazyIf_results_ifA`), and every run ends (`lazyIf_needed_for_termination`).

On the addressed step the same needs hold for each declaration's licensed contraction against the
unrestricted contraction of encoded terms (`byValue_needed_addressed`, `byName_needed_addressed`,
`strictIf_needed_addressed`, `lazyIf_needed_addressed`).

**Ports and elements have no address in the value encoding.** A binder and a collection are leaves
of it. The redex FullLambda contracts under `Lam` and the process Rho contracts inside a bag are
contracted by no addressed step of that encoding, under any frame set (`fullLambda_body_unaddressed`,
`rho_bag_unaddressed`). The scoped encoding addresses both (`ScopedFramesControls`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.UnrestrictedControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView FrameSet Framed framed_apply_cases framed_constant)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.StrategyNeed

set_option maxRecDepth 8192

/-! ## Machines and their listings -/

/-- **The unrestricted step of a language**: its root contraction inside every argument. -/
abbrev unrestricted (lang : LanguageDef.Source) (spec : Spec) : Pattern → Pattern → Prop :=
  Framed FrameSet.arguments (Root RelationEnv.empty lang spec)

/-- The machine of a declaration. -/
def machine (lang : LanguageDef.Source) (spec : Spec) (valid : lang.validate = [])
    (scopeOk : issues lang spec = []) (equationFree : lang.isEquationFree = true)
    (quiet : recursive? lang = none) : Machine :=
  ⟨lang, spec, ⟨valid, (issues_iff ..).mp scopeOk, equationFree, (quiet_iff lang).mp quiet⟩⟩

/-- The source steps of a machine are its listed successors. -/
theorem step_listed (m : Machine) (t : Pattern) {us : List Pattern}
    (listed : sourceNext RelationEnv.empty m.language m.spec t = us) (u : Pattern) :
    SourceStep RelationEnv.empty m.language m.spec t u ↔ u ∈ us := by
  rw [← machine_source_step m RelationEnv.empty t u, ← listed, ← listing_eq m RelationEnv.empty t]
  rfl

/-- The root contractions of a machine are its listed contracta. -/
theorem root_listed (m : Machine) (t : Pattern) {us : List Pattern}
    (listed : Declaration.contracta (V := TermView.ofPattern) (candidates m.language)
      (targets RelationEnv.empty m.language m.spec) t = us) (u : Pattern) :
    Root RelationEnv.empty m.language m.spec t u ↔ u ∈ us := by
  rw [← contract_iff RelationEnv.empty m t u, listed]

/-- A constant without root contraction is normal. -/
theorem constant_normal {F : FrameSet} {root : Pattern → Pattern → Prop} {c : String}
    (none : ∀ u, ¬ root (.apply c []) u) : IsNormal (Framed F root) (.apply c []) :=
  fun u moves => none u (framed_constant.mp moves)

def valueA : Pattern := .apply "A" []
def spinning : Pattern := .apply "Loop" []

/-- `Loop ~> Loop`. -/
def spin : RewriteRule where
  name := "spin"
  typeContext := []
  premises := []
  left := .apply "Loop" []
  right := .apply "Loop" []

/-! ## Call by value and call by name -/

/-- `K(x, y) ~> x`. -/
def first : RewriteRule where
  name := "first"
  typeContext := [("x", .base "Term"), ("y", .base "Term")]
  premises := []
  left := .apply "K" [.fvar "x", .fvar "y"]
  right := .fvar "x"

/-- Calls with a constant `A` and a looping `Loop`. -/
def calls : LanguageDef.Source where
  name := "Calls"
  types := ["Term"]
  terms := [{ label := "K", category := "Term",
              params := [.simple "x" (.base "Term"), .simple "y" (.base "Term")], syntaxPattern := [] },
            { label := "Loop", category := "Term", params := [], syntaxPattern := [] },
            { label := "A", category := "Term", params := [], syntaxPattern := [] }]
  equations := []
  rewrites := [first, spin]

/-- Call by name: `K` has no strict position. -/
def byName : Spec := ⟨["A"], []⟩

/-- Call by value: both arguments of `K` are strict, left to right. -/
def byValue : Spec := ⟨["A"], [⟨"K", [0, 1]⟩]⟩

def nameMachine : Machine :=
  machine calls byName (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def valueMachine : Machine :=
  machine calls byValue (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def kA : Pattern := .apply "K" [valueA, spinning]

/-- Both declarations have the same values, so the same root contraction. -/
theorem calls_root_same : Root RelationEnv.empty calls byName = Root RelationEnv.empty calls byValue :=
  rfl

theorem calls_valueA_normal : IsNormal (unrestricted calls byValue) valueA :=
  constant_normal fun u rooted =>
    List.not_mem_nil ((root_listed valueMachine valueA (us := []) (by decide +kernel) u).mp rooted)

theorem calls_spinning_next {u : Pattern} : unrestricted calls byValue spinning u ↔ u = spinning :=
  framed_constant.trans
    ((root_listed valueMachine spinning (us := [spinning]) (by decide +kernel) u).trans
      List.mem_singleton)

theorem calls_root_kA (u : Pattern) : Root RelationEnv.empty calls byValue kA u ↔ u = valueA :=
  (root_listed valueMachine kA (us := [valueA]) (by decide +kernel) u).trans List.mem_singleton

/-- From `K(A, Loop)` the unrestricted step contracts the root, or contracts `Loop` to itself. -/
theorem calls_kA_next {u : Pattern} : unrestricted calls byValue kA u ↔ u = valueA ∨ u = kA := by
  constructor
  · intro moves
    rcases framed_apply_cases moves with rooted | ⟨q, x, y, -, at', inner, rfl⟩ |
      ⟨q, _, _, _, _, _, _, -, at', binder, -⟩
    · exact .inl ((calls_root_kA u).mp rooted)
    · rcases q with _ | _ | q
      · simp at at'
        subst at'
        exact (calls_valueA_normal y inner).elim
      · simp at at'
        subst at'
        obtain rfl := calls_spinning_next.mp inner
        exact .inr rfl
      · simp at at'
    · rcases q with _ | _ | q <;> simp [valueA, spinning] at at' <;>
        (subst at'; simp [Mettapedia.GSLT.Control.binderOf] at binder)
  · rintro (rfl | rfl)
    · exact .root ((calls_root_kA valueA).mpr rfl)
    · exact .argument (i := 1) (x := spinning) rfl rfl (calls_spinning_next.mpr rfl)

/-- The unrestricted step reaches exactly the normal form `A` from `K(A, Loop)`. -/
theorem results_unrestricted_kA : results (unrestricted calls byValue) kA = {valueA} :=
  results_of_moves calls_kA_next calls_valueA_normal

/-- The unrestricted step can contract `Loop` forever. -/
theorem not_terminates_unrestricted_kA : ¬ Terminates (unrestricted calls byValue) kA :=
  not_terminates_of_moves calls_kA_next

theorem byValue_kA_next {u : Pattern} : SourceStep RelationEnv.empty calls byValue kA u ↔ u = kA :=
  (step_listed valueMachine kA (us := [kA]) (by decide +kernel) u).trans List.mem_singleton

/-- **Call by value is needed**: from `K(A, Loop)` the unrestricted step reaches the normal form `A`,
and call by value reaches none. -/
theorem byValue_needed :
    Needed results (SourceStep RelationEnv.empty calls byValue) (unrestricted calls byValue) :=
  needed_of_stuck byValue_kA_next calls_kA_next calls_valueA_normal

theorem byName_kA_next {u : Pattern} : SourceStep RelationEnv.empty calls byName kA u ↔ u = valueA :=
  (step_listed nameMachine kA (us := [valueA]) (by decide +kernel) u).trans List.mem_singleton

theorem byName_valueA_normal : IsNormal (SourceStep RelationEnv.empty calls byName) valueA :=
  fun u moves => List.not_mem_nil ((step_listed nameMachine valueA (us := []) (by decide +kernel) u).mp moves)

/-- Call by name reaches the normal form `A` from `K(A, Loop)`, as the unrestricted step does. -/
theorem byName_results_kA :
    results (SourceStep RelationEnv.empty calls byName) kA = results (unrestricted calls byName) kA :=
  results_agree_of_move byName_kA_next byName_valueA_normal calls_kA_next calls_valueA_normal

/-- **Call by name is needed for termination**: every call-by-name run from `K(A, Loop)` ends, and
the unrestricted step can contract `Loop` forever. -/
theorem byName_needed_for_termination :
    Needed Terminates (SourceStep RelationEnv.empty calls byName) (unrestricted calls byName) :=
  needed_for_termination_of_move byName_kA_next byName_valueA_normal calls_kA_next

/-! ## Lazy and strict branching -/

/-- `If(True, x, y) ~> x`. -/
def ifTrue : RewriteRule where
  name := "ifTrue"
  typeContext := [("x", .base "Term"), ("y", .base "Term")]
  premises := []
  left := .apply "If" [.apply "True" [], .fvar "x", .fvar "y"]
  right := .fvar "x"

/-- `If(False, x, y) ~> y`. -/
def ifFalse : RewriteRule where
  name := "ifFalse"
  typeContext := [("x", .base "Term"), ("y", .base "Term")]
  premises := []
  left := .apply "If" [.apply "False" [], .fvar "x", .fvar "y"]
  right := .fvar "y"

/-- Branching on Booleans, with a constant `A` and a looping `Loop`. -/
def branches : LanguageDef.Source where
  name := "Branches"
  types := ["Term"]
  terms := [{ label := "If", category := "Term",
              params := [.simple "c" (.base "Term"), .simple "x" (.base "Term"),
                .simple "y" (.base "Term")], syntaxPattern := [] },
            { label := "True", category := "Term", params := [], syntaxPattern := [] },
            { label := "False", category := "Term", params := [], syntaxPattern := [] },
            { label := "Loop", category := "Term", params := [], syntaxPattern := [] },
            { label := "A", category := "Term", params := [], syntaxPattern := [] }]
  equations := []
  rewrites := [ifTrue, ifFalse, spin]

/-- Lazy branching: only the condition of `If` is strict. -/
def lazyIf : Spec := ⟨["True", "False", "A"], [⟨"If", [0]⟩]⟩

/-- Strict branching: the condition and both branches are strict, left to right. -/
def strictIf : Spec := ⟨["True", "False", "A"], [⟨"If", [0, 1, 2]⟩]⟩

def lazyMachine : Machine :=
  machine branches lazyIf (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def strictMachine : Machine :=
  machine branches strictIf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def valueTrue : Pattern := .apply "True" []
def ifA : Pattern := .apply "If" [valueTrue, valueA, spinning]

/-- Both declarations have the same values, so the same root contraction. -/
theorem branches_root_same :
    Root RelationEnv.empty branches lazyIf = Root RelationEnv.empty branches strictIf :=
  rfl

theorem branches_valueTrue_normal : IsNormal (unrestricted branches strictIf) valueTrue :=
  constant_normal fun u rooted =>
    List.not_mem_nil ((root_listed strictMachine valueTrue (us := []) (by decide +kernel) u).mp rooted)

theorem branches_valueA_normal : IsNormal (unrestricted branches strictIf) valueA :=
  constant_normal fun u rooted =>
    List.not_mem_nil ((root_listed strictMachine valueA (us := []) (by decide +kernel) u).mp rooted)

theorem branches_spinning_next {u : Pattern} :
    unrestricted branches strictIf spinning u ↔ u = spinning :=
  framed_constant.trans
    ((root_listed strictMachine spinning (us := [spinning]) (by decide +kernel) u).trans
      List.mem_singleton)

theorem branches_root_ifA (u : Pattern) : Root RelationEnv.empty branches strictIf ifA u ↔ u = valueA :=
  (root_listed strictMachine ifA (us := [valueA]) (by decide +kernel) u).trans List.mem_singleton

/-- From `If(True, A, Loop)` the unrestricted step contracts the root, or contracts `Loop` to
itself. -/
theorem branches_ifA_next {u : Pattern} :
    unrestricted branches strictIf ifA u ↔ u = valueA ∨ u = ifA := by
  constructor
  · intro moves
    rcases framed_apply_cases moves with rooted | ⟨q, x, y, -, at', inner, rfl⟩ |
      ⟨q, _, _, _, _, _, _, -, at', binder, -⟩
    · exact .inl ((branches_root_ifA u).mp rooted)
    · rcases q with _ | _ | _ | q
      · simp at at'
        subst at'
        exact (branches_valueTrue_normal y inner).elim
      · simp at at'
        subst at'
        exact (branches_valueA_normal y inner).elim
      · simp at at'
        subst at'
        obtain rfl := branches_spinning_next.mp inner
        exact .inr rfl
      · simp at at'
    · rcases q with _ | _ | _ | q <;> simp [valueTrue, valueA, spinning] at at' <;>
        (subst at'; simp [Mettapedia.GSLT.Control.binderOf] at binder)
  · rintro (rfl | rfl)
    · exact .root ((branches_root_ifA valueA).mpr rfl)
    · exact .argument (i := 2) (x := spinning) rfl rfl (branches_spinning_next.mpr rfl)

/-- The unrestricted step reaches exactly the normal form `A` from `If(True, A, Loop)`. -/
theorem results_unrestricted_ifA : results (unrestricted branches strictIf) ifA = {valueA} :=
  results_of_moves branches_ifA_next branches_valueA_normal

/-- The unrestricted step can contract the untaken branch forever. -/
theorem not_terminates_unrestricted_ifA : ¬ Terminates (unrestricted branches strictIf) ifA :=
  not_terminates_of_moves branches_ifA_next

theorem strictIf_ifA_next {u : Pattern} :
    SourceStep RelationEnv.empty branches strictIf ifA u ↔ u = ifA :=
  (step_listed strictMachine ifA (us := [ifA]) (by decide +kernel) u).trans List.mem_singleton

/-- **Strict branching is needed**: from `If(True, A, Loop)` the unrestricted step reaches the normal
form `A`, and strict branching, which evaluates the untaken branch, reaches none. -/
theorem strictIf_needed :
    Needed results (SourceStep RelationEnv.empty branches strictIf) (unrestricted branches strictIf) :=
  needed_of_stuck strictIf_ifA_next branches_ifA_next branches_valueA_normal

theorem lazyIf_ifA_next {u : Pattern} :
    SourceStep RelationEnv.empty branches lazyIf ifA u ↔ u = valueA :=
  (step_listed lazyMachine ifA (us := [valueA]) (by decide +kernel) u).trans List.mem_singleton

theorem lazyIf_valueA_normal : IsNormal (SourceStep RelationEnv.empty branches lazyIf) valueA :=
  fun u moves =>
    List.not_mem_nil ((step_listed lazyMachine valueA (us := []) (by decide +kernel) u).mp moves)

/-- Lazy branching reaches the normal form `A` from `If(True, A, Loop)`, as the unrestricted step
does. -/
theorem lazyIf_results_ifA :
    results (SourceStep RelationEnv.empty branches lazyIf) ifA =
      results (unrestricted branches lazyIf) ifA :=
  results_agree_of_move lazyIf_ifA_next lazyIf_valueA_normal branches_ifA_next branches_valueA_normal

/-- **Lazy branching is needed for termination**: every lazy run from `If(True, A, Loop)` ends, and
the unrestricted step can contract the untaken branch forever. -/
theorem lazyIf_needed_for_termination :
    Needed Terminates (SourceStep RelationEnv.empty branches lazyIf) (unrestricted branches lazyIf) :=
  needed_for_termination_of_move lazyIf_ifA_next lazyIf_valueA_normal branches_ifA_next

/-! ## On the addressed step -/

/-- **Call by value is needed on the addressed step**: the licensed contraction of encoded terms
reaches no normal form from the encoding of `K(A, Loop)`, and the unrestricted contraction does. -/
theorem byValue_needed_addressed :
    Needed results (Licensed byValue.declaration (Root RelationEnv.empty calls byValue))
      (Unrestricted (Root RelationEnv.empty calls byValue)) :=
  needed_results_framed byValue.declaration byValue_needed

/-- **Call by name is needed for termination on the addressed step.** -/
theorem byName_needed_addressed :
    Needed Terminates (Licensed byName.declaration (Root RelationEnv.empty calls byName))
      (Unrestricted (Root RelationEnv.empty calls byName)) :=
  needed_terminates_framed byName.declaration byName_needed_for_termination

/-- **Strict branching is needed on the addressed step.** -/
theorem strictIf_needed_addressed :
    Needed results (Licensed strictIf.declaration (Root RelationEnv.empty branches strictIf))
      (Unrestricted (Root RelationEnv.empty branches strictIf)) :=
  needed_results_framed strictIf.declaration strictIf_needed

/-- **Lazy branching is needed for termination on the addressed step.** -/
theorem lazyIf_needed_addressed :
    Needed Terminates (Licensed lazyIf.declaration (Root RelationEnv.empty branches lazyIf))
      (Unrestricted (Root RelationEnv.empty branches lazyIf)) :=
  needed_terminates_framed lazyIf.declaration lazyIf_needed_for_termination

/-! ## Ports and elements have no address -/

section Unaddressed

open Mettapedia.GSLT.Control.DeclaredFramesControls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tree)

/-- **A port has no address.** FullLambda contracts the redex under `Lam` through its port
(`fullLambda_body_contracts`); no addressed step contracts the encoded term, under any frame set. -/
theorem fullLambda_body_unaddressed (F : FrameSet) (z : Tree) : ¬ FramedAddressed F beta (tree lamRedex) z := by
  intro addressed
  obtain ⟨v, framed, -⟩ := (context_framed_iff F beta lamRedex z).mp addressed
  rcases framed_apply_cases framed with ⟨_, _, same, -⟩ | ⟨i, x, y, -, at', inner, -⟩ |
    ⟨_, _, _, _, _, _, _, frame, -⟩
  · simp at same
  · rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      cases inner with
      | root contracts =>
          obtain ⟨_, _, same, -⟩ := contracts
          cases same
    · simp at at'
  · cases frame

/-- **An element has no address.** Rho contracts the process inside a bag through its element frame
(`rho_bag_contracts`); no addressed step contracts the encoded bag, under any frame set. -/
theorem rho_bag_unaddressed (F : FrameSet) (z : Tree) :
    ¬ FramedAddressed F comm (tree (.collection .hashBag [redex, .apply "PZero" []] none)) z := by
  intro addressed
  obtain ⟨v, framed, -⟩ := (context_framed_iff F comm _ z).mp addressed
  cases framed with
  | root contracts =>
      obtain ⟨_, _, _, same, -⟩ := contracts
      simp [redex] at same
  | element frame => cases frame
  | group frame => cases frame

end Unaddressed

/-! ## Axiom audit -/

#print axioms byValue_needed
#print axioms byName_results_kA
#print axioms byName_needed_for_termination
#print axioms strictIf_needed
#print axioms lazyIf_results_ifA
#print axioms lazyIf_needed_for_termination
#print axioms byValue_needed_addressed
#print axioms byName_needed_addressed
#print axioms strictIf_needed_addressed
#print axioms lazyIf_needed_addressed
#print axioms fullLambda_body_unaddressed
#print axioms rho_bag_unaddressed

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.UnrestrictedControls
