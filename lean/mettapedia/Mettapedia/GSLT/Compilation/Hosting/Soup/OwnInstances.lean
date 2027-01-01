module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Accepted
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Markings
public import Mettapedia.GSLT.Corpus.CollectionPetri
public import Mettapedia.GSLT.Corpus.Pi

/-!
# A Petri net, the ρ-calculus and prefix CCS are spaces

* **A Petri net** (`Petri.is_space`, `Petri.same_theory`): a marking is the space of its tokens, and a transition is a
  transform that takes some and puts in others.

* **The ρ-calculus of `Rho.module`** (`Rho.is_space`, `Rho.same_theory`): the classes of its processes are the classes
  of spaces, with the same steps and the same runs. Its one transform takes `a?.{p}` and `a!(q)` and makes `p` with `@q`
  for the bound name. Names are compared up to `@(*N) = N` and the laws of the composition.
* **Prefix CCS** (`Ccs.is_space`, `Ccs.same_theory`), with two transforms and no equation of its own.

Examples: a transition (`Petri.steps`) and a marking without one (`Petri.waits`); a communication, in the space and so
in the definition (`Rho.communicates`, `Rho.steps`), and an output that waits (`Rho.output_waits`). If processes also go
on inside an output, the parallel composition is no space (`Rho.inside_output`). So it is with the π-calculus, whose
processes go on below a restriction (`Pi.refused`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.GSLT
open Mettapedia.GSLT.GSLT (StructuralIsomorphism)
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (theoryAt)

/-- A term is closed if the computed typing says so. -/
theorem closed_of_check {language : LanguageDef.Source} {sort : String} {term : Pattern}
    (checked : checkOpenPatternWellSorted language FreeTypeContext.empty [] (.base sort) term = true) :
    Closed language sort term := checkOpenPatternWellSorted_sound checked

/-- A transform takes as many atoms as it has forms. -/
theorem takes_length {takes makes taken made : List Pattern} (fits : LanguageSteps.Takes takes makes taken made) :
    taken.length = takes.length := by
  obtain ⟨bindings, matched, rfl⟩ := fits
  clear makes
  induction takes generalizing taken bindings with
  | nil => cases matched; rfl
  | cons form takes earlier =>
    cases matched with
    | cons index bound _ later _ =>
      have fewer := earlier _ later
      rw [List.length_eraseIdx_of_lt bound] at fewer
      simp only [List.length_cons]
      omega

/-- **Where no transform finds enough atoms, no step is possible.** -/
theorem stuck_of_few {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort unit : String}
    {reactions : List ReactionShape} (own : OwnSpace language sort unit reactions) {first second : Pattern}
    (one : Closed language sort first) (two : Closed language sort second)
    (few : ∀ reaction ∈ reactions, (atoms unit first).length < reaction.take.length) :
    ¬ (theoryAt base language (.base sort)).Step first second := by
  intro step
  obtain ⟨_, _, starts, ⟨reaction, known, taken, _, others, fits, rfl, _⟩, _⟩ :=
    (step_iff_fires own one.typed one.object two.typed two.object).mp step
  have count := Multiset.card_eq_card_of_rel starts
  simp only [Multiset.coe_card, Multiset.card_add, takes_length fits] at count
  exact absurd (few reaction known) (by omega)

/-! ## A Petri net -/

namespace Petri

open Mettapedia.GSLT.Corpus (petri)

/-- `{A, B, ...rest} ~> {C, D, ...rest}`, as a transform: it takes a token from `A` and one from `B`, and puts one in
`C` and one in `D`. -/
def consume : ReactionShape :=
  ⟨"ConsumeAB", [.apply "A" [], .apply "B" []], [.apply "C" [], .apply "D" []], some "rest"⟩

/-- `{C, ...rest} ~> {A, ...rest}`, as a transform. -/
def recycle : ReactionShape := ⟨"RecycleC", [.apply "C" []], [.apply "A" []], some "rest"⟩

theorem shape : markingShape? petri = some ⟨"Marking", "Place", [consume, recycle]⟩ := by decide +kernel

/-- **The markings of the net are spaces**, with two transforms. -/
theorem is_space : OwnMarkings petri "Marking" "Place" [consume, recycle] := own_of_markingShape shape

/-- **The markings of the net and the spaces of its tokens are one theory.** -/
noncomputable def same_theory (base : BasePremiseEvaluator) :
    StructuralIsomorphism (quotientTheory (ownTheory base petri "Marking"))
      (quotientTheory (tokenTheory base petri "Place" [consume, recycle])) := markings is_space

/-- **Places are compared as they are written**: a marking goes to another in one step exactly when one of the two
transforms takes its tokens to those of the other. -/
theorem steps_plain (base : BasePremiseEvaluator) {first second : Pattern} (one : Closed petri "Marking" first)
    (two : Closed petri "Marking" second) :
    (theoryAt base petri (.base "Marking")).Step first second ↔
      Reacts [consume, recycle] ↑(tokens first) ↑(tokens second) :=
  marking_step_plain is_space (sorts := ["Place"]) (by decide +kernel) (by decide +kernel) (List.mem_singleton_self _)
    one two

/-- A place. -/
def token (place : String) : Pattern := .apply place []

/-- **A transition**: `{A, A, B}` goes to `{C, D, A}`. -/
theorem steps (base : BasePremiseEvaluator) : (theoryAt base petri (.base "Marking")).Step
    (bag [token "A", token "A", token "B"]) (bag [token "C", token "D", token "A"]) := by
  have one : Closed petri "Marking" (bag [token "A", token "A", token "B"]) :=
    closed_of_check (by decide +kernel)
  have two : Closed petri "Marking" (bag [token "C", token "D", token "A"]) :=
    closed_of_check (by decide +kernel)
  refine (steps_plain base one two).mpr
    ⟨consume, List.mem_cons_self, [token "A", token "B"], [token "C", token "D"], {token "A"}, ?_, ?_, rfl⟩
  · exact ⟨[], .cons 0 (by simp) (.apply .nil rfl) (.cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl) rfl, rfl⟩
  · exact Multiset.coe_eq_coe.mpr (.cons _ (.swap _ _ _))

/-- **Two tokens in `A` alone wait**, for a token in `B`. -/
theorem waits (base : BasePremiseEvaluator) (next : Pattern) (closed : Closed petri "Marking" next) :
    ¬ (theoryAt base petri (.base "Marking")).Step (bag [token "A", token "A"]) next := by
  intro step
  have one : Closed petri "Marking" (bag [token "A", token "A"]) :=
    closed_of_check (by decide +kernel)
  obtain ⟨reaction, known, taken, _, others, ⟨_, matched, _⟩, same, _⟩ := (steps_plain base one closed).mp step
  have present : ∀ place, .apply place [] ∈ reaction.take → token place ∈ [token "A", token "A"] := by
    intro place form
    obtain ⟨member, inside, _, found⟩ := LanguageDef.RestMatching.matches_some matched _ form
    cases found with
    | apply arguments _ =>
      cases arguments
      have inside : token place ∈ (↑taken + others : Multiset Pattern) := Multiset.mem_add.mpr (.inl inside)
      rw [← same] at inside
      exact inside
  rcases List.mem_cons.mp known with rfl | known
  · exact absurd (present "B" (by decide +kernel)) (by decide +kernel)
  · obtain rfl := List.mem_singleton.mp known
    exact absurd (present "C" (by decide +kernel)) (by decide +kernel)

end Petri

/-! ## The ρ-calculus -/

namespace Rho

open Mettapedia.GSLT.Corpus (rho)

/-- Communication, as a transform: it takes `n?.{p}` and `n!(q)`, and makes `p` with `@q` for the bound name. -/
def comm : ReactionShape :=
  ⟨"Comm", [.apply "PInput" [.fvar "n", .lambda none (.fvar "p")], .apply "POutput" [.fvar "n", .fvar "q"]],
    [.subst (.fvar "p") (.apply "NQuote" [.fvar "q"])], some "rest"⟩

/-- `{ps}` with the unit `0` is the parallel composition of the ρ-calculus. -/
theorem parallel : Parallel rho "Proc" "PZero" := (own_of_accepted rho_accepted).parallel

/-- Its one equation, `@(*N) = N`, is about names. -/
theorem between : ∀ equation ∈ rho.equations, betweenAtoms rho "Proc" "PZero" equation = true := by decide +kernel

/-- **The parallel composition of the ρ-calculus is a space**, with one transform. -/
theorem is_space : OwnSpace rho "Proc" "PZero" [comm] := own_of_accepted rho_accepted

/-- **The processes of the ρ-calculus and their spaces are one theory**, up to the equations: a process is its atoms,
with the same steps and so with the same runs. -/
noncomputable def same_theory (base : BasePremiseEvaluator) :
    StructuralIsomorphism (quotientTheory (ownTheory base rho "Proc"))
      (quotientTheory (spaceTheory base rho "Proc" "PZero" [comm])) := classes is_space

/-- It sends a process to its atoms. -/
theorem same_theory_mk (base : BasePremiseEvaluator) (process : (ownTheory base rho "Proc").Term) :
    (same_theory base).termEquiv (Quotient.mk _ process) = Quotient.mk _ (spaceOf is_space process) := rfl

/-- The name `@0`. -/
def name : Pattern := .apply "NQuote" [.apply "PZero" []]

/-- `@0?.{*x}`. -/
def input : Pattern := .apply "PInput" [name, .lambda none (.apply "PDrop" [.bvar 0])]

/-- `@0!(0)`. -/
def output : Pattern := .apply "POutput" [name, .apply "PZero" []]

/-- `*@0`, what the communication of the two makes. -/
def received : Pattern := .apply "PDrop" [name]

/-- The assignment under which the two match the forms of the transform. -/
theorem matching : LanguageSteps.Takes comm.take comm.make [input, output] [received] := by
  refine ⟨[("q", .apply "PZero" []), ("p", .apply "PDrop" [.bvar 0]), ("n", name)], ?_, by decide +kernel⟩
  exact .cons 0 (by simp) (.apply (.cons .fvar (.cons (.lambda .fvar) .nil rfl) rfl) rfl)
    (.cons 0 (by simp) (.apply (.cons .fvar (.cons .fvar .nil rfl) rfl) rfl) .nilNoRest rfl) (by decide +kernel)

/-- **An input and an output on one name communicate in the space.** -/
theorem communicates : Fires "PZero" [comm] ↑[input, output] ↑[received] :=
  ⟨comm, List.mem_singleton_self _, [input, output], [received], 0, matching, rfl, by
    rw [show [received].flatMap (atoms "PZero") = [received] by decide +kernel, add_zero]⟩

/-- **So the definition has this step**: `{@0?.{*x} | @0!(0)}` goes to `*@0`. -/
theorem steps (base : BasePremiseEvaluator) :
    (theoryAt base rho (.base "Proc")).Step (bag [input, output]) received := by
  have one : Closed rho "Proc" (bag [input, output]) := closed_of_check (by decide +kernel)
  have two : Closed rho "Proc" received := closed_of_check (by decide +kernel)
  have starts : atoms "PZero" (bag [input, output]) = [input, output] := by decide +kernel
  have ends : atoms "PZero" received = [received] := by decide +kernel
  exact (step_iff_fires is_space one.typed one.object two.typed two.object).mpr
    ⟨_, _, by rw [starts]; exact .refl _, communicates, by rw [ends]; exact .refl _⟩

/-- **An output alone waits.** -/
theorem output_waits (base : BasePremiseEvaluator) (next : Pattern) (closed : Closed rho "Proc" next) :
    ¬ (theoryAt base rho (.base "Proc")).Step output next :=
  stuck_of_few is_space (closed_of_check (by decide +kernel)) closed (by decide +kernel)

/-! ### Steps inside an output -/

/-- `if S ~> T then n!(S) ~> n!(T)`. -/
def insideOutput : RewriteRule where
  name := "InsideOutput"
  typeContext := [("n", .base "Name"), ("S", .base "Proc"), ("T", .base "Proc")]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .apply "POutput" [.fvar "n", .fvar "S"]
  right := .apply "POutput" [.fvar "n", .fvar "T"]

/-- The ρ-calculus with steps inside an output too. -/
def rhoInside : LanguageDef.Source := { rho with rewrites := rho.rewrites ++ [insideOutput] }

/-- **With steps inside an output the parallel composition is no space**: `@0!({@0?.{*x} | @0!(0)})` goes to
`@0!({*@0})`, but in the space it is one atom, and the transform takes two. The recognizer refuses this definition. -/
theorem inside_output (base : BasePremiseEvaluator) :
    (theoryAt base rhoInside (.base "Proc")).Step (.apply "POutput" [name, bag [input, output]])
      (.apply "POutput" [name, bag [received]]) ∧
    (¬ ∃ before after, Same base rhoInside "Proc" ↑[Pattern.apply "POutput" [name, bag [input, output]]] before ∧
      Fires "PZero" [comm] before after) ∧
    verdict rhoInside = .refused (.notReaction "InsideOutput") := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · obtain ⟨rewrite, listed, reads⟩ := is_space.listed comm (List.mem_singleton_self _)
    have inner : Step base rhoInside (bag [input, output]) (bag [received]) := by
      cases reads.form with
      | beside rest kept left right fresh =>
        obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base) (language := rhoInside)
          (List.mem_append_left _ listed) reads.free left right fresh (others := []) matching (.refl _)
        obtain rfl := order.eq_nil
        exact step
      | one alone _ _ | whole alone _ _ => cases alone
    obtain ⟨fuel, inner⟩ := inner
    refine ⟨_, _, .refl _, ⟨fuel + 1, .rule (rule := insideOutput)
      (initialBindings := [("S", bag [input, output]), ("n", name)])
      (finalBindings := [("T", bag [received]), ("S", bag [input, output]), ("n", name)])
      (List.mem_append_right _ (List.mem_singleton_self _)) ?_ ?_ ?_⟩, .refl _⟩
    · rw [matchPatternForRule_eq_syntactic]
      exact matchPattern_iff_matchRel.mpr (.apply (.cons .fvar (.cons .fvar .nil rfl) rfl) rfl)
    · refine .cons (.congruence (candidate := bag [received]) (premiseBindings := [("T", bag [received])]) ?_ ?_ rfl)
        (.nil _)
      · simpa [applyBindings] using inner
      · exact matchPattern_iff_matchRel.mpr .fvar
    · rw [applyBindingsForRule_eq_syntactic]
      simp [applyRuleBindings, insideOutput, applyBindings]
  · rintro ⟨_, _, starts, ⟨reaction, known, taken, _, others, fits, rfl, _⟩⟩
    obtain rfl := List.mem_singleton.mp known
    have count := Multiset.card_eq_card_of_rel starts
    simp only [Multiset.coe_card, Multiset.card_add, takes_length fits] at count
    simp only [comm, List.length_cons, List.length_nil] at count
    omega

end Rho

/-! ## Prefix CCS -/

namespace Ccs

/-- **The parallel composition of prefix CCS is a space**: synchronization takes `a.p` and `~a.q` and makes `p` and `q`,
the silent prefix takes `τ.p` and makes `p`. -/
theorem is_space : OwnSpace ccsPrefix "Proc" "CNil" ccsPrefixShape.reactions := own_of_accepted ccsPrefix_accepted

/-- **The processes of prefix CCS and their spaces are one theory.** -/
noncomputable def same_theory (base : BasePremiseEvaluator) :
    StructuralIsomorphism (quotientTheory (ownTheory base ccsPrefix "Proc"))
      (quotientTheory (spaceTheory base ccsPrefix "Proc" "CNil" ccsPrefixShape.reactions)) := classes is_space

end Ccs

/-! ## The π-calculus -/

/-- **The π-calculus is refused**: its processes go on below a restriction, `if S ~> T then ν x. S ~> ν x. T`. -/
theorem Pi.refused : verdict Mettapedia.GSLT.Corpus.pi = .refused (.notReaction "ResCong") := by decide +kernel

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
