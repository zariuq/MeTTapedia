module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCSLanguage

/-!
# An unknown shared by two members, at a sort whose terms hold the bag

The recognizer refuses a reaction whose taken members share an unknown at a sort that is not the sort of an equation
and whose terms hold the bag (`Refusal.sharedUndecided`). This module shows what that refusal protects: the reading
of a language's own semantics as the soup semantics of the presentation its rules spell, with syntactic similarity.

* **The language** (`ccsShared`): prefix CCS with the one reaction `{a.p, ā.p, ...rest} ~> {p, ...rest}`. The two
  prefixes guard the same continuation. The recognizer refuses it (`ccsShared_refused`).
* **Its own semantics modulo its equations** takes a step from the class of `{a.{τ.0, a.0}, ā.{a.0, τ.0}}`
  (`Ccs.shared_language_steps`): the two continuations are equal modulo the laws of the bag, which apply under a
  prefix.
* **The soup semantics** of the presentation the rule spells (`Ccs.derivedShared`), with syntactic similarity, has no
  step from the state of that term (`Ccs.shared_soup_stuck`): the two continuations are different terms.
* So no functional bisimulation relates the class of that pattern to that state (`Ccs.shared_not_read_back`).
* The presentation is admissible (`Ccs.derivedShared_admissible`): the compiled program hosts its soup semantics. What
  fails is the reading of the language, not the compiler.
* Positive example: in prefix CCS the one shared unknown is a name, in which no bag law applies, and the reading is
  a functional bisimulation (`Ccs.readBack`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator Step)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep (bag)
open LanguageSteps

/-- `{a.p, ā.p, ...rest} ~> {p, ...rest}`: the two prefixes guard the same continuation. -/
def ccsSharedRule : RewriteRule where
  name := "Shared"
  typeContext := [("a", .base "Name"), ("p", .base "Proc")]
  premises := []
  left := .collection .hashBag [.apply "CAct" [.fvar "a", .fvar "p"], .apply "CCoAct" [.fvar "a", .fvar "p"]]
    (some "rest")
  right := .collection .hashBag [.fvar "p"] (some "rest")

/-- Prefix CCS with that rule as its one reaction. -/
def ccsShared : LanguageDef.Source :=
  { ccsPrefix with name := "CCSPrefixShared", rewrites := [ccsSharedRule, rhoParCongRewrite] }

/-- **The recognizer refuses it**: the continuation is shared by two members, at a sort whose terms hold the bag. -/
theorem ccsShared_refused : verdict ccsShared = .refused (.sharedUndecided "Shared" "p") := by decide +kernel

namespace Ccs

/-! ## The term -/

/-- The pattern of `τ.0 | a.0`. -/
abbrev leftBag : Pattern :=
  .collection .hashBag [.apply "CTau" [.apply "CNil" []], .apply "CAct" [.apply "NZero" [], .apply "CNil" []]] none

/-- The pattern of `a.0 | τ.0`. -/
abbrev rightBag : Pattern :=
  .collection .hashBag [.apply "CAct" [.apply "NZero" [], .apply "CNil" []], .apply "CTau" [.apply "CNil" []]] none

/-- `ā.(a.0 | τ.0)`. -/
def coarranged : ClosedTerm sig former.proc :=
  coactT zeroT (former.bagOf [actT zeroT former.unitT, tauT former.unitT])

/-- `a.(τ.0 | a.0) | ā.(a.0 | τ.0)`. -/
def sharedState : ClosedTerm sig former.proc := former.bagOf [arrangedLeft, coarranged]

theorem read_sharedState : read sharedState =
    bag [.apply "CAct" [.apply "NZero" [], leftBag], .apply "CCoAct" [.apply "NZero" [], rightBag]] := rfl

/-- **Control**: the two continuations are different patterns. -/
theorem leftBag_ne_rightBag : leftBag ≠ rightBag := by
  intro same
  injection same with _ elements _
  injection elements with first _
  injection first with labels _
  exact absurd labels (by decide)

/-! ## The language's own semantics takes a step -/

/-- The language's own semantics of the refused language, modulo its equations. -/
abbrev sharedSource (base : BasePremiseEvaluator) : GSLT := quotientTheory (gsltModuloEquations base ccsShared)

/-- **The class of `{a.{τ.0, a.0}, ā.{a.0, τ.0}}` takes a step**: the continuations are equal modulo the laws of the
bag. -/
theorem shared_language_steps (base : BasePremiseEvaluator) :
    ∃ b, (sharedSource base).Step (Quotient.mk (gsltModuloEquations base ccsShared).equations (read sharedState)) b := by
  have sorted : SortedAt ccsShared rightBag "Proc" :=
    ⟨FreeTypeContext.empty, [], HasType.of_terms_subset (source := ccsPrefix) (target := ccsShared)
      (fun _ found => found)
      (admissible_of_isProc (isProc_read (former.bagOf [actT zeroT former.unitT, tauT former.unitT]))).typed⟩
  have law : DerivedInstance ccsShared rightBag leftBag :=
    DerivedInstance.bagPerm_of_sorted sorted (List.Perm.swap _ _ _)
  have equivalent : EquationEquiv base ccsShared (read sharedState)
      (bag [.apply "CAct" [.apply "NZero" [], leftBag], .apply "CCoAct" [.apply "NZero" [], leftBag]]) :=
    Relation.EqvGen.rel _ _ (EquationContextStep.inContext
      (.collection .hashBag [.apply "CAct" [.apply "NZero" [], leftBag]]
        (.apply "CCoAct" [.apply "NZero" []] .hole []) [] none) (Or.inr law))
  obtain ⟨arranged, -, fires⟩ := step_of_bagRewrite (base := base) (language := ccsShared) (rule := ccsSharedRule)
    (takes := [.apply "CAct" [.fvar "a", .fvar "p"], .apply "CCoAct" [.fvar "a", .fvar "p"]])
    (makes := [.fvar "p"]) (rest := "rest") List.mem_cons_self rfl (by decide) rfl rfl (by decide) (by decide)
    (by simp [freeVars]) (by simp [freeVars]) [("a", .apply "NZero" []), ("p", leftBag)] (others := [])
    (List.Perm.refl _)
  have takes : ([.apply "CAct" [.fvar "a", .fvar "p"], .apply "CCoAct" [.fvar "a", .fvar "p"]] : List Pattern).map
      (applyBindings [("a", .apply "NZero" []), ("p", leftBag)]) ++ [] =
        [.apply "CAct" [.apply "NZero" [], leftBag], .apply "CCoAct" [.apply "NZero" [], leftBag]] := by
    simp [applyBindings]
  rw [takes] at fires
  exact ⟨_, read sharedState, _, rfl, rfl,
    ⟨_, _, equivalent, fires, (equationSetoid base ccsShared).iseqv.refl _⟩⟩

/-! ## The soup semantics takes none -/

/-- The unknowns of the reaction: the name and the one continuation. -/
def sharedSites : List (String × MetaArity sig) := [("a", ([], .name)), ("p", ([], .proc))]

/-- Their arities, by position. -/
def sharedArity : Fin 2 → MetaArity sig := fun i => (sharedSites.get i).2

/-- **The reaction the rule spells**: take `a.p` and `ā.p`, make `p`. -/
abbrev shared : Reaction sig former.proc where
  frame := ⟨Fin 2, sharedArity⟩
  take := [actT (generator sharedArity 0) (generator sharedArity 1),
    coactT (generator sharedArity 0) (generator sharedArity 1)]
  make := [generator sharedArity 1]
  spelling i := (sharedSites.get i).1

/-- **The presentation the rule spells**, with syntactic similarity. -/
abbrev derivedShared : Presentation sig where
  former := former
  reactions := [shared]
  similarity := syntactic sig

theorem shared_headed : ∀ x ∈ derivedShared.reactions, ∀ t ∈ x.take, derivedShared.former.Headed t := by
  intro x member t inside
  obtain rfl := List.mem_singleton.mp member
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨Op.act, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩
  · obtain rfl := List.mem_singleton.mp inside
    exact ⟨Op.coact, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩

theorem shared_bound : ∀ x ∈ derivedShared.reactions, ∀ u ∈ x.make, ∀ i ∈ mentioned u,
    ∃ t ∈ x.take, i ∈ rigidUnknowns t := by
  intro x member
  obtain rfl := List.mem_singleton.mp member
  decide

/-- **The presentation is admissible**: the compiled program hosts its soup semantics. -/
theorem derivedShared_admissible : derivedShared.Admissible :=
  derivedShared.admissible_of_syntactic syntactic_syntactic inhabited shared_headed shared_bound

/-- The instances of the reaction: `a.p` and `ā.p`. -/
theorem shared_instances (h : Grounding sig shared.frame) :
    ∃ (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc),
      shared.take.map (instantiate h) = [actT a p, coactT a p] := by
  have takeAct : instantiate h (actT (generator sharedArity 0) (generator sharedArity 1)) = actT (h 0) (h 1) :=
    congrArg₂ actT (instantiate_generator h 0) (instantiate_generator h 1)
  have takeCoact : instantiate h (coactT (generator sharedArity 0) (generator sharedArity 1)) = coactT (h 0) (h 1) :=
    congrArg₂ coactT (instantiate_generator h 0) (instantiate_generator h 1)
  exact ⟨h 0, h 1, congrArg₂ (fun first second => [first, second]) takeAct takeCoact⟩

/-- **The state of `a.(τ.0 | a.0) | ā.(a.0 | τ.0)` has no step** in the soup semantics: no two of its members are
`a.p` and `ā.p` for one term `p`. -/
theorem shared_soup_stuck (b : (soupSource derivedShared).Term) :
    ¬ (soupSource derivedShared).Step (derivedShared.stateOf sharedState) b := by
  intro step
  obtain ⟨w, rfl⟩ : ∃ w, derivedShared.stateOf w = b := Quotient.exists_rep b
  obtain ⟨r, member, h, rest, soupU, -⟩ := (derivedShared.step_iff_rewrites
    (fun x member h t inside => (shared_headed x member t inside).isMember h)).mp step
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨a, p, takeEq⟩ := shared_instances h
  rw [takeEq] at soupU
  have patterns := derivedShared.map_members_eq_of_soup_eq read
    (fun _ _ similar => congrArg read (derivedShared.similar_eq syntactic_syntactic similar)) soupU
  have left : former.IsMember arrangedLeft := actT_isMember _ _
  have right : former.IsMember coarranged := coactT_isMember _ _
  have whole : former.members sharedState = arrangedLeft ::ₘ coarranged ::ₘ 0 :=
    former.members_bagOf_of_members (vs := [arrangedLeft, coarranged]) (by
      intro v found
      rcases List.mem_cons.mp found with rfl | found
      · exact left
      · obtain rfl := List.mem_singleton.mp found
        exact right)
  have taken : former.members (former.bagOf ([actT a p, coactT a p] ++ rest)) =
      actT a p ::ₘ coactT a p ::ₘ former.members (former.bagOf rest) := by
    rw [show [actT a p, coactT a p] ++ rest = actT a p :: coactT a p :: rest from rfl, former.members_bagOf_cons,
      former.members_bagOf_cons, (actT_isMember a p).members_eq, (coactT_isMember a p).members_eq,
      Multiset.singleton_add, Multiset.singleton_add]
  rw [whole, taken, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_zero] at patterns
  have first : read (actT a p) ∈ read arrangedLeft ::ₘ read coarranged ::ₘ (0 : Multiset Pattern) := by
    rw [patterns]
    exact Multiset.mem_cons_self _ _
  have second : read (coactT a p) ∈ read arrangedLeft ::ₘ read coarranged ::ₘ (0 : Multiset Pattern) := by
    rw [patterns]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have onLeft : read p = leftBag := by
    rcases Multiset.mem_cons.mp first with same | later
    · have unfolded : Pattern.apply "CAct" [read a, read p] =
          .apply "CAct" [.apply "NZero" [], leftBag] := same
      injection unfolded with _ arguments
      injection arguments with _ tail
      injection tail with body _
    · rcases Multiset.mem_cons.mp later with same | none
      · have unfolded : Pattern.apply "CAct" [read a, read p] =
            .apply "CCoAct" [.apply "NZero" [], rightBag] := same
        injection unfolded with labels _
        exact absurd labels (by decide)
      · exact absurd none (Multiset.notMem_zero _)
  have onRight : read p = rightBag := by
    rcases Multiset.mem_cons.mp second with same | later
    · have unfolded : Pattern.apply "CCoAct" [read a, read p] =
          .apply "CAct" [.apply "NZero" [], leftBag] := same
      injection unfolded with labels _
      exact absurd labels (by decide)
    · rcases Multiset.mem_cons.mp later with same | none
      · have unfolded : Pattern.apply "CCoAct" [read a, read p] =
            .apply "CCoAct" [.apply "NZero" [], rightBag] := same
        injection unfolded with _ arguments
        injection arguments with _ tail
        injection tail with body _
      · exact absurd none (Multiset.notMem_zero _)
  exact leftBag_ne_rightBag (onLeft.symm.trans onRight)

/-- **No functional bisimulation reads that state as the class of its pattern.** -/
theorem shared_not_read_back (base : BasePremiseEvaluator)
    (B : SourceBisimulation (sharedSource base) (soupSource derivedShared)) :
    ¬ B.rel (Quotient.mk (gsltModuloEquations base ccsShared).equations (read sharedState))
      (derivedShared.stateOf sharedState) := by
  intro related
  obtain ⟨b, moved⟩ := shared_language_steps base
  obtain ⟨y, step, -⟩ := B.back related moved
  exact shared_soup_stuck y step

#print axioms shared_language_steps
#print axioms derivedShared_admissible
#print axioms shared_soup_stuck
#print axioms shared_not_read_back

end Ccs

#print axioms ccsShared_refused

end Mettapedia.GSLT.Compilation.Hosting.Soup
