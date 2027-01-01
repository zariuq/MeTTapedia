module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.CanonicalLaws
public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnInstances
public import Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck

/-!
# Canonical spaces of the ρ-calculus and of prefix CCS

* **The ρ-calculus** (`Rho.canonical_theory`): `canonicalLaws?` reads from its definition that `@` cancels `*` and that
  processes are composed with the unit `0`. A program that keeps every atom in this canonical form, and compares names
  as they are written, has exactly the steps of the calculus.
* **Prefix CCS** (`Ccs.canonical_theory`): only the laws of its composition, below the prefixes too.

What happens without the canonical form: an input and an output communicate in the calculus as soon as their names have
one canonical form (`Rho.communicate`), and if names are compared as they are written they wait (`Rho.wait`). So it is
with `@0` and `@(*(@0))` (`Rho.alias_communicates`), and with `@({p | q})` and `@({q | p})`
(`Rho.swapped_communicates`).

What happens if a form contains a constructor that has a law: a rewrite that takes `@(p)!(q)` finds in `@0!(0)` the
process `0` for `p`, and in the calculus also `*(@0)`, because `@0 = @(*(@0))`. In canonical spaces only the first is
found (`Rho.quote_in_a_form`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.GSLT.GSLT (StructuralIsomorphism)
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt theoryAt)
open Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck (typesRedexesAt_of_check)

/-- Each form of a transform matches an atom, under the one assignment of the whole. -/
theorem matches_within {takes : List Pattern} {kind : CollType} : ∀ {members : List Pattern} {bindings : Bindings},
    MatchBagRel takes none kind members bindings →
      ∀ form ∈ takes, ∃ member ∈ members, ∃ found, MatchRel form member found ∧ BindingsExtends found bindings := by
  induction takes with
  | nil => exact fun _ _ inside => absurd inside List.not_mem_nil
  | cons form takes earlier =>
    intro members _ matched other inside
    cases matched with
    | cons index bound here later merged =>
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨_, List.getElem_mem bound, _, here, fun _ _ found => mergeBindings_subsumed_left merged found⟩
      · obtain ⟨member, listed, found, fits, less⟩ := earlier later other inside
        exact ⟨member, List.mem_of_mem_eraseIdx listed, found, fits, fun name value known =>
          mergeBindings_subsumed_right merged (less name value known)⟩

/-- A form that begins with a constructor matches only terms that begin with it. -/
theorem label_of_match {first second : String} {arguments parts : List Pattern} {bindings : Bindings}
    (matched : MatchRel (.apply first arguments) (.apply second parts) bindings) : first = second := by
  cases matched
  rfl

/-! ## The ρ-calculus -/

namespace Rho

open Mettapedia.GSLT.Corpus (rho)

/-- `@` cancels `*`, and `0` is the unit of the composition. -/
def laws : Laws := ⟨"PZero", [("NQuote", "PDrop")]⟩

theorem laws_read : canonicalLaws? rho rhoShape = some laws := by decide +kernel

theorem types :
    TypesRedexesAt [] rho FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) (.base "Proc") :=
  typesRedexesAt_of_check (by decide_cbv)

theorem valid : rho.validate = [] := by decide_cbv

theorem choice : CollectionChoiceDeterministic rho := collectionChoiceDeterministic_of_check (by decide +kernel)

/-- What the communication makes of closed atoms is closed. -/
theorem keeps : ∀ reaction ∈ [comm], ∀ {taken made : List Pattern},
    LanguageSteps.Takes reaction.take reaction.make taken made → (∀ term ∈ taken, Closed rho "Proc" term) →
      ∀ term ∈ made, Closed rho "Proc" term :=
  keeps_of_types is_space rfl (fun rewrite listed free => ⟨rewrite, listed, free, rfl, rfl⟩) types valid choice
    nil_mem_collectionFreeContexts_empty

/-- **The processes of the ρ-calculus and their canonical spaces are one theory**, up to the equations of the calculus
on the one side and with plain equality on the other: names are compared as they are written. -/
noncomputable def canonical_theory (base : BasePremiseEvaluator) :
    StructuralIsomorphism (quotientTheory (ownTheory base rho "Proc"))
      (quotientTheory (canonicalTheory rho "Proc" "PZero" laws.canonical [comm])) :=
  canonicalSpaces base rho_accepted laws_read keeps

theorem hasLaws : HasLaws rho "Proc" laws := (hasLaws_of_read parallel laws_read).2.1

/-! ### Without the canonical form -/

/-- `name?.{body}`. -/
def listen (name body : Pattern) : Pattern := .apply "PInput" [name, .lambda none body]

/-- `name!(message)`. -/
def send (name message : Pattern) : Pattern := .apply "POutput" [name, message]

/-- **In the calculus an input and an output communicate if their names have one canonical form.** -/
theorem communicate (base : BasePremiseEvaluator) {first second body message : Pattern}
    (one : Closed rho "Proc" (listen first body)) (two : Closed rho "Proc" (send second message))
    (same : laws.canonical first = laws.canonical second) :
    ∃ next, Closed rho "Proc" next ∧
      (theoryAt base rho (.base "Proc")).Step (bag [listen first body, send second message]) next := by
  have input : laws.canonical (listen first body) = listen (laws.canonical second) (laws.canonical body) := by
    rw [listen, canonical_apply, cancel_free (by decide)]
    simp only [List.map_cons, List.map_nil, same, Laws.canonical, listen]
  have output : laws.canonical (send second message) = send (laws.canonical second) (laws.canonical message) := by
    rw [send, canonical_apply, cancel_free (by decide)]
    rfl
  have there := equal_canonical (base := base) hasLaws one
  have here := equal_canonical (base := base) hasLaws two
  rw [input] at there
  rw [output] at here
  generalize laws.canonical second = name at there here
  generalize laws.canonical body = body' at there
  generalize laws.canonical message = message' at here
  have fits : LanguageSteps.Takes comm.take comm.make [listen name body', send name message']
      [filled comm [("q", message'), ("p", body'), ("n", name)] (.subst (.fvar "p") (.apply "NQuote" [.fvar "q"]))] :=
    ⟨_, .cons 0 (by simp) (.apply (.cons .fvar (.cons (.lambda .fvar) .nil rfl) rfl) rfl)
      (.cons 0 (by simp) (.apply (.cons .fvar (.cons .fvar .nil rfl) rfl) rfl) .nilNoRest rfl)
      (by simp [mergeBindings]), rfl⟩
  have made := keeps comm (List.mem_singleton_self _) fits (by
    intro term inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact (closed_iff there).mp one
    · rw [List.mem_singleton.mp inside]; exact (closed_iff here).mp two) _ (List.mem_singleton_self _)
  have both : Closed rho "Proc" (bag [listen first body, send second message]) :=
    (bag_closed is_space.parallel.bagged).mpr (by
      intro term inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact one
      · rw [List.mem_singleton.mp inside]; exact two)
  refine ⟨_, made, (step_iff_fires is_space both.typed both.object made.typed made.object).mpr
    ⟨_, _, .cons there (.cons here .zero), ⟨comm, List.mem_singleton_self _, _, _, 0, fits, rfl, rfl⟩, ?_⟩⟩
  rw [List.flatMap_singleton, add_zero]
  exact .refl _

/-- **If names are compared as they are written, an input and an output with different names wait.** -/
theorem wait {first second body message : Pattern} (apart : first ≠ second) :
    ¬ ∃ after, FiresWith (atoms "PZero") [comm] ↑[listen first body, send second message] after := by
  rintro ⟨_, reaction, known, taken, _, others, ⟨bindings, matched, _⟩, before, _⟩
  obtain rfl := List.mem_singleton.mp known
  have among : ∀ atom ∈ taken, atom = listen first body ∨ atom = send second message := by
    intro atom inside
    have inside : atom ∈ (↑[listen first body, send second message] : Multiset Pattern) := by
      rw [before]; exact Multiset.mem_add.mpr (.inl inside)
    simpa using inside
  obtain ⟨atom, inside, found, fits, less⟩ :=
    matches_within matched (.apply "PInput" [.fvar "n", .lambda none (.fvar "p")]) List.mem_cons_self
  obtain ⟨atom', inside', found', fits', less'⟩ := matches_within matched (.apply "POutput" [.fvar "n", .fvar "q"])
    (List.mem_cons_of_mem _ List.mem_cons_self)
  -- The input gives the name one value, the output another.
  have one : bindings.find? (·.1 == "n") = some ("n", first) := by
    refine less "n" first ?_
    rcases among atom inside with rfl | rfl
    · cases fits with
      | apply arguments _ =>
        cases arguments with
        | cons here rest merged =>
          cases here
          exact mergeBindings_subsumed_left merged (by simp)
    · exact absurd (label_of_match (second := "POutput") fits) (by decide)
  have two : bindings.find? (·.1 == "n") = some ("n", second) := by
    refine less' "n" _ ?_
    rcases among atom' inside' with rfl | rfl
    · exact absurd (label_of_match (second := "PInput") fits') (by decide)
    · cases fits' with
      | apply arguments _ =>
        cases arguments with
        | cons here rest merged =>
          cases here
          exact mergeBindings_subsumed_left merged (by simp)
  rw [one] at two
  exact apart (Prod.mk.inj (Option.some.inj two)).2

/-- `@(*(@0))`, the name `@0` written in another way. -/
def aliased : Pattern := .apply "NQuote" [.apply "PDrop" [name]]

/-- **`@0?.{*x}` and `@(*(@0))!(0)` communicate**, because both names are one, and they wait if names are compared as
they are written. -/
theorem alias_communicates (base : BasePremiseEvaluator) :
    (∃ next, Closed rho "Proc" next ∧ (theoryAt base rho (.base "Proc")).Step
      (bag [input, send aliased (.apply "PZero" [])]) next) ∧
    ¬ ∃ after, FiresWith (atoms "PZero") [comm] ↑[input, send aliased (.apply "PZero" [])] after :=
  ⟨communicate base (first := name) (body := .apply "PDrop" [.bvar 0]) (closed_of_check (by decide +kernel))
    (closed_of_check (by decide +kernel)) (by decide +kernel),
    wait (first := name) (body := .apply "PDrop" [.bvar 0]) (by decide +kernel)⟩

/-- `@({*(@0) | @0!(0)})`. -/
def pair : Pattern := .apply "NQuote" [bag [received, output]]

/-- `@({@0!(0) | *(@0)})`, the same name with the members in the other order. -/
def swapped : Pattern := .apply "NQuote" [bag [output, received]]

/-- **The laws of the composition count below a constructor too**: the order in which a name is written makes no
difference in the calculus, and as it is written it does. -/
theorem swapped_communicates (base : BasePremiseEvaluator) :
    (∃ next, Closed rho "Proc" next ∧ (theoryAt base rho (.base "Proc")).Step
      (bag [listen pair (.apply "PZero" []), send swapped (.apply "PZero" [])]) next) ∧
    ¬ ∃ after, FiresWith (atoms "PZero") [comm]
      ↑[listen pair (.apply "PZero" []), send swapped (.apply "PZero" [])] after :=
  ⟨communicate base (closed_of_check (by decide +kernel)) (closed_of_check (by decide +kernel))
      ((Use.argument "NQuote" [] [] (.here (.order (.swap output received [])))).canonical_eq hasLaws.apart),
    wait (by decide +kernel)⟩

/-! ### A constructor with a law in a form -/

/-- `{@(p)!(q) | ...rest} ~> {p | ...rest}`. -/
def takeQuote : RewriteRule where
  name := "TakeQuote"
  typeContext := [("p", .base "Proc"), ("q", .base "Proc"), ("rest", .collection .hashBag (.base "Proc"))]
  premises := []
  left := .collection .hashBag [.apply "POutput" [.apply "NQuote" [.fvar "p"], .fvar "q"]] (some "rest")
  right := .collection .hashBag [.fvar "p"] (some "rest")

/-- The terms and the equation of the ρ-calculus with this rewrite. -/
def quoting : LanguageDef.Source := { rho with rewrites := [takeQuote] }

/-- The rewrite as a transform. -/
def unquote : ReactionShape :=
  ⟨"TakeQuote", [.apply "POutput" [.apply "NQuote" [.fvar "p"], .fvar "q"]], [.fvar "p"], some "rest"⟩

/-- **A form that contains `@` finds too little in a canonical space**: in the definition `@0!(0)` goes to `*(@0)` too,
because `@0` is also `@(*(@0))`. The recognizer refuses it. -/
theorem quote_in_a_form (base : BasePremiseEvaluator) :
    (theoryAt base quoting (.base "Proc")).Step output received ∧
    ¬ FiresWritten (atoms "PZero") laws.canonical [unquote] ↑[output] ↑[received] ∧
    verdict quoting = .refused (.notPrincipal "QuoteDrop@0" "TakeQuote") := by
  have parallel : Parallel quoting "Proc" "PZero" :=
    parallel_of_bag (L := quoting) (bag := "PPar") (by decide +kernel) (by decide +kernel)
  have hasLaws : HasLaws quoting "Proc" laws :=
    (hasLaws_of_read (L := quoting) (shape := { rhoShape with reactions := [] }) parallel (by decide +kernel)).2.1
  refine ⟨?_, ?_, by decide +kernel⟩
  · have closed : ∀ {term : Pattern}, checkOpenPatternWellSorted quoting FreeTypeContext.empty [] (.base "Proc") term =
        true → Closed quoting "Proc" term := closed_of_check
    have equal : EqualAt base quoting (.base "Proc") output (send aliased (.apply "PZero" [])) := by
      have := equal_canonical (base := base) hasLaws
        (closed (term := send aliased (.apply "PZero" [])) (by decide +kernel))
      rw [show laws.canonical (send aliased (.apply "PZero" [])) = output by decide +kernel] at this
      exact .symm _ _ this
    obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base) (language := quoting) (rule := takeQuote)
      List.mem_cons_self rfl rfl rfl (by decide +kernel) (taken := [send aliased (.apply "PZero" [])])
      (made := [received]) (others := [])
      ⟨[("q", .apply "PZero" []), ("p", received)], .cons 0 (by simp) (.apply (.cons (.apply (.cons .fvar .nil rfl) rfl)
        (.cons .fvar .nil rfl) rfl) rfl) .nilNoRest rfl, by decide +kernel⟩ (.refl _)
    obtain rfl := order.eq_nil
    exact ⟨_, _, .trans _ _ _ equal (parallel.alone (closed (by decide +kernel)).typed), step,
      .symm _ _ (parallel.alone (closed (by decide +kernel)).typed)⟩
  · rintro ⟨reaction, known, taken, made, others, ⟨bindings, matched, rfl⟩, before, after⟩
    obtain rfl := List.mem_singleton.mp known
    have count := congrArg Multiset.card before
    have length : taken.length = 1 :=
      takes_length (takes := unquote.take) (makes := unquote.make) ⟨bindings, matched, rfl⟩
    simp only [Multiset.coe_card, Multiset.card_add, length, List.length_cons, List.length_nil] at count
    have none : others = 0 := Multiset.card_eq_zero.mp (by omega)
    subst none
    rw [add_zero] at before after
    obtain ⟨atom, inside, found, fits, less⟩ := matches_within matched _ List.mem_cons_self
    have shape : atom = output := by
      have inside : atom ∈ (↑[output] : Multiset Pattern) := by rw [before]; exact inside
      simpa using inside
    subst shape
    have value : bindings.find? (·.1 == "p") = some ("p", .apply "PZero" []) := by
      refine less "p" _ ?_
      cases fits with
      | apply arguments _ =>
        cases arguments with
        | cons here rest merged =>
          cases here with
          | apply arguments _ =>
            cases arguments with
            | cons here rest merged' =>
              cases here
              cases rest
              obtain rfl := Option.some.inj ((LanguageDef.RestMatching.merge_nil _).symm.trans merged')
              exact mergeBindings_subsumed_left merged (by simp)
    have empty : ((unquote.make.map (applyBindingsScoped (.collection .hashBag unquote.take none) bindings 0)).flatMap
        (atoms "PZero")).map laws.canonical = [] := by
      simp only [unquote, List.map_singleton, applyBindingsScoped, value]
      decide +kernel
    rw [empty] at after
    exact absurd (congrArg Multiset.card after) (by simp)

end Rho

/-! ## Prefix CCS -/

namespace Ccs

/-- `0` is the unit of the composition; no constructor cancels another. -/
def laws : Laws := ⟨"CNil", []⟩

theorem laws_read : canonicalLaws? ccsPrefix ccsPrefixShape = some laws := by decide +kernel

/-- Its two reactions with the types of all their variables. -/
def reacting : LanguageDef.Source := { ccsPrefix with rewrites := [ccsReact, ccsTau].map fun rewrite =>
  { rewrite with typeContext := rewrite.typeContext ++ [("rest", .collection .hashBag (.base "Proc"))] } }

/-- **The processes of prefix CCS and their canonical spaces are one theory.** -/
noncomputable def canonical_theory (base : BasePremiseEvaluator) :
    StructuralIsomorphism (quotientTheory (ownTheory base ccsPrefix "Proc"))
      (quotientTheory (canonicalTheory ccsPrefix "Proc" "CNil" laws.canonical ccsPrefixShape.reactions)) :=
  canonicalSpaces base ccsPrefix_accepted laws_read
    (keeps_of_types is_space (typed := reacting) rfl (by
        intro rewrite listed free
        simp only [ccsPrefix, List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl⟩
        · cases free)
      (typesRedexesAt_of_check (signatures := []) (by decide_cbv)) (by decide_cbv)
      (collectionChoiceDeterministic_of_check (by decide +kernel)) nil_mem_collectionFreeContexts_empty)

end Ccs

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
