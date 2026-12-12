module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages
public import Mettapedia.GSLT.LanguageDef.FormationFibred.ScopedFormation
public import Mettapedia.GSLT.Corpus.CCS

/-!
# CCS as an authored language

CCS as authored (`Corpus.ccs`) is an instance of the authored-language signature. Its bags get
element frames and cuts at their declared element sort.

* A process bag (`CPar`, bare, at `Proc`) has element frames at `Proc`. The guard bag of a sum
  (`CSum`, wrapped, a bag of `Guard`) has element frames at `Guard` (`ccs_element_frames`).
* No element frame crosses carriers (`ccs_no_crossing`, `ccs_carriers_by_declaration`). A guard
  sort has no element frames, and a sum's guard bag is not entered from the sum. A guard is formed
  in no process bag, and a process in no guard bag.
* `[τ.0]` steps to `0` by `Tau` (`ccs_tau_step`). So `{[τ.0] | 0}` and `{0 | 0}` are converted at
  `Proc` through the process element's frame (`ccs_element_conversion`).
* The process bag flattens, with `CNil` for its unit, so it has cuts at `Proc`; the guard bag of a
  sum has none (`ccs_cuts`).
* `{[a.0] | [~a.0]}` steps to `{0 | 0}` by `React` (`ccs_react_step`). So `{[a.0] | [~a.0] | 0}`
  and `{0 | 0 | 0}` are converted at `Proc` through a cut whose part is the synchronizing pair
  (`ccs_cut_conversion`). A single consumed member is no cut, and only a set retains
  (`cut_codes`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open Mettapedia.GSLT.Control (SortedFrameSet FrameSet binderOf withBody binderOf_eq_some
  binderOf_lambda exists_fresh_names packPart)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice Laws)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel matchRel_complete matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings mergeBindings)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRuleUsing
  applyBindingsForRuleUsing_empty_eq_applyBindings)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames openContext contextSorts
  openContext_typed_iff openNames_shape closeNames)
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.Logic.Relation.Guarded (GuardedConversion)

open Mettapedia.GSLT.Corpus (ccs)
open Mettapedia.GSLT.Control (FramedAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)

theorem ccs_deterministic : Deterministic ccs := .of_check (by decide +kernel) (by decide +kernel)

/-- **CCS's element frames are read from its declarations.** A process bag (`CPar`, bare, at `Proc`)
has element frames at `Proc`. The guard bag of a sum (`CSum`, wrapped, a bag of `Guard`) has element
frames at `Guard`. -/
theorem ccs_element_frames (free : FreeTypeContext) (elems : List Pattern) (rest : Option String)
    (i : Nat) :
    (frames ccs).element (free, .base "Proc") .hashBag elems rest i = some (free, .base "Proc") ∧
      (frames ccs).element (free, .collection .hashBag (.base "Guard")) .hashBag elems rest i =
        some (free, .base "Guard") :=
  ⟨rfl, rfl⟩

/-- **No element frame crosses carriers.** No category but `Proc` has a bare bag, so neither a guard
nor a name has element frames at its own sort. A sum's guard bag is not entered from the sum: CCS
steps no guard of a choice. -/
theorem ccs_no_crossing (free : FreeTypeContext) (elems : List Pattern) (rest : Option String)
    (i : Nat) (gs : Pattern) :
    (frames ccs).element (free, .base "Guard") .hashBag elems rest i = none ∧
      (frames ccs).element (free, .base "Name") .hashBag elems rest i = none ∧
      (frames ccs).argument (free, .base "Proc") "CSum" [gs] 0 = none :=
  ⟨rfl, rfl, rfl⟩

/-- `0`, a process. -/
def cnil : Pattern := .apply "CNil" []

/-- `τ.0`, a guard. -/
def tauNil : Pattern := .apply "CTau" [cnil]

/-- **A process bag holds processes, and a guard bag guards.** Each is formed in its own bag, and
the sum of a guard bag is a process. A guard is formed in no process bag, and a process in no guard
bag. -/
theorem ccs_carriers_by_declaration :
    Formed ccs (FreeTypeContext.empty, .base "Proc") (.collection .hashBag [cnil, cnil] none) ∧
      Formed ccs (FreeTypeContext.empty, .collection .hashBag (.base "Guard"))
        (.collection .hashBag [tauNil] none) ∧
      Formed ccs (FreeTypeContext.empty, .base "Proc")
        (.apply "CSum" [.collection .hashBag [tauNil] none]) ∧
      ¬ Formed ccs (FreeTypeContext.empty, .base "Proc") (.collection .hashBag [tauNil] none) ∧
      ¬ Formed ccs (FreeTypeContext.empty, .collection .hashBag (.base "Guard"))
        (.collection .hashBag [cnil] none) :=
  ⟨checkOpenPatternWellSorted_sound (by decide +kernel),
    checkOpenPatternWellSorted_sound (by decide +kernel),
    checkOpenPatternWellSorted_sound (by decide +kernel),
    fun formed => absurd (checkOpenPatternWellSorted_complete formed) (by decide +kernel),
    fun formed => absurd (checkOpenPatternWellSorted_complete formed) (by decide +kernel)⟩

/-- CCS's `Tau`: `CSum({CTau(p), ...m}) ~> p`. -/
def tauRule : RewriteRule := ccs.rewrites[1]'(by decide +kernel)

theorem tauRule_premises : tauRule.premises = [] :=
  List.eq_nil_of_length_eq_zero (by decide +kernel)

/-- `[τ.0]`, the sum of one silent guard. -/
def tauSum : Pattern := .apply "CSum" [.collection .hashBag [tauNil] none]

/-- **`[τ.0]` steps to `0` by `Tau`**, as a sorted step at `Proc`. -/
theorem ccs_tau_step (base : BasePremiseEvaluator) :
    SortedStep base ccs FreeTypeContext.empty [] (.base "Proc") tauSum cnil := by
  refine ⟨1, .rule (rule := tauRule) (scope := BinderScope.empty)
    (initialBindings := [("m", .collection .hashBag [] none), ("p", cnil)])
    (finalBindings := [("m", .collection .hashBag [] none), ("p", cnil)])
    (List.getElem_mem _) (by decide +kernel) ?_ (ruleTyping_of_check (by decide +kernel))
    (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
    (by decide +kernel)⟩
  rw [tauRule_premises]
  exact .nil _

/-- CCS's signature. -/
abbrev ccsSignature : Signature Index := signature ccs ccs_deterministic

/-- CCS's fibred conversion, with its sorted steps as laws. -/
abbrev ccsConversion (base : BasePremiseEvaluator) :=
  Conversion (ccsSignature.declaration (ccsSignature.induced (laws base ccs)))

/-- CCS's sort of processes, in the empty context. -/
def proc : Index := (FreeTypeContext.empty, .base "Proc")

theorem tauSum_formed : Formed ccs proc tauSum := checkOpenPatternWellSorted_sound (by decide +kernel)

theorem cnil_formed : Formed ccs proc cnil := checkOpenPatternWellSorted_sound (by decide +kernel)

theorem bag_formed {p : Pattern} (formed : Formed ccs proc p) :
    Formed ccs proc (.collection .hashBag [p, cnil] none) :=
  element_refill (s' := proc) (elems := [cnil, cnil]) (i := 0) ccs_deterministic
    (checkOpenPatternWellSorted_sound (by decide +kernel)) rfl formed

/-- **`[τ.0]` and `0` are converted at `Proc`.** -/
theorem ccs_tau_conversion (base : BasePremiseEvaluator) :
    ccsConversion base proc ⟨tauSum, tauSum_formed⟩ ⟨cnil, cnil_formed⟩ :=
  contains (D := ccsSignature.declaration (ccsSignature.induced (laws base ccs)))
    (.inl ⟨rfl, tauSum_formed, ccs_tau_step base⟩)

/-- **Through an element frame**: `{[τ.0] | 0}` and `{0 | 0}` are converted at `Proc`, by the `Tau`
law at the process element. -/
theorem ccs_element_conversion (base : BasePremiseEvaluator) :
    ccsConversion base proc ⟨.collection .hashBag [tauSum, cnil] none, bag_formed tauSum_formed⟩
      ⟨.collection .hashBag [cnil, cnil] none, bag_formed cnil_formed⟩ :=
  Mettapedia.Logic.Relation.Fibred.frame
    (D := ccsSignature.declaration (ccsSignature.induced (laws base ccs)))
    (.inr (⟨.hashBag, [tauSum, cnil], none, 0, bag_formed tauSum_formed, rfl⟩ :
      ccsSignature.ElementFrame proc proc))
    (ccs_tau_conversion base)

/-- **CCS's process bag has cuts, at `Proc`**: it flattens, with `CNil` for its unit. The guard bag
of a sum has none, since a part of it would be no guard. No cut crosses carriers. -/
theorem ccs_cuts (free : FreeTypeContext) (elems : List Pattern) (rest : Option String) :
    (frames ccs).group (free, .base "Proc") .hashBag elems rest =
        some (some "CNil", (free, .base "Proc")) ∧
      (frames ccs).group (free, .collection .hashBag (.base "Guard")) .hashBag elems rest = none ∧
      (frames ccs).group (free, .base "Guard") .hashBag elems rest = none :=
  ⟨rfl, rfl, rfl⟩

/-- CCS's `React`: an action and its co-action, each in a sum, synchronize in a bag. -/
def reactRule : RewriteRule := ccs.rewrites[0]'(by decide +kernel)

theorem reactRule_premises : reactRule.premises = [] :=
  List.eq_nil_of_length_eq_zero (by decide +kernel)

/-- A context with one channel, `a`. -/
def chan : FreeTypeContext := fun name => if name = "a" then some (.base "Name") else none

/-- CCS's sort of processes, in the context of the channel. -/
def procA : Index := (chan, .base "Proc")

/-- `[a.0]`, a sum of one action on `a`. -/
def sumAct : Pattern := .apply "CSum" [.collection .hashBag [.apply "CAct" [.fvar "a", cnil]] none]

/-- `[~a.0]`, a sum of one co-action on `a`. -/
def sumCoAct : Pattern :=
  .apply "CSum" [.collection .hashBag [.apply "CCoAct" [.fvar "a", cnil]] none]

/-- The bindings of `React` at `{[a.0] | [~a.0]}`. -/
def reactBindings : List (String × Pattern) :=
  [("q", cnil), ("n", .collection .hashBag [] none), ("rest", .collection .hashBag [] none),
    ("m", .collection .hashBag [] none), ("p", cnil), ("a", .fvar "a")]

/-- **`{[a.0] | [~a.0]}` steps to `{0 | 0}` by `React`**, as a sorted step at `Proc`. -/
theorem ccs_react_step (base : BasePremiseEvaluator) :
    SortedStep base ccs chan [] (.base "Proc") (.collection .hashBag [sumAct, sumCoAct] none)
      (.collection .hashBag [cnil, cnil] none) := by
  refine ⟨1, .rule (rule := reactRule) (scope := BinderScope.empty)
    (initialBindings := reactBindings) (finalBindings := reactBindings)
    (List.getElem_mem _) (by decide +kernel) ?_ (ruleTyping_of_check (by decide +kernel))
    (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
    (by decide +kernel)⟩
  rw [reactRule_premises]
  exact .nil _

theorem bag_formed' : Formed ccs procA (.collection .hashBag [sumAct, sumCoAct, cnil] none) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem bag_formed'' : Formed ccs procA (.collection .hashBag [cnil, cnil, cnil] none) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem part_formed : Formed ccs procA (.collection .hashBag [sumAct, sumCoAct] none) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem pair_formed : Formed ccs procA (.collection .hashBag [cnil, cnil] none) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **`{[a.0] | [~a.0]}` and `{0 | 0}` are converted at `Proc`.** -/
theorem ccs_react_conversion (base : BasePremiseEvaluator) :
    ccsConversion base procA ⟨_, part_formed⟩ ⟨_, pair_formed⟩ :=
  contains (D := ccsSignature.declaration (ccsSignature.induced (laws base ccs)))
    (.inl ⟨rfl, part_formed, ccs_react_step base⟩)

/-- **Through a cut**: in `{[a.0] | [~a.0] | 0}`, the part `{[a.0] | [~a.0]}` steps by `React` at
`Proc` and its contractum merges back, so `{[a.0] | [~a.0] | 0}` and `{0 | 0 | 0}` are converted at
`Proc`. -/
theorem ccs_cut_conversion (base : BasePremiseEvaluator) :
    ccsConversion base procA ⟨_, bag_formed'⟩ ⟨_, bag_formed''⟩ :=
  contains (D := ccsSignature.declaration (ccsSignature.induced (laws base ccs)))
    (.inr (.inr (.inr (.group (codes := [.consume, .consume, .stay]) (unit := some "CNil")
      ⟨_, bag_formed'⟩ ⟨_, bag_formed''⟩ ⟨_, part_formed⟩ ⟨_, pair_formed⟩ rfl (by decide)
      ⟨rfl, by decide, by decide, by decide⟩ rfl rfl rfl (ccs_react_conversion base)))))

/-- **Cuts follow the declared codes.** A set may retain a member in its part, a bag may not, and a
single consumed member is no cut: it is an occurrence, entered by its element frame. -/
theorem cut_codes :
    Cut true [.retain, .consume, .stay] 3 ∧ ¬ Cut false [.retain, .consume, .stay] 3 ∧
      ¬ Cut false [.consume, .stay] 2 :=
  ⟨⟨rfl, by decide, by decide, by decide⟩,
    fun cut => absurd (cut.retain .retain (by decide) rfl) (by decide),
    fun cut => cut.notOccurrence ⟨by decide, by decide⟩⟩

/-! ## Addressed firings keep formation -/

theorem ccs_declaredSorted : declaredSortedCheck ccs = true := by decide +kernel

theorem ccs_noSets (s : Index) (elems : List Pattern) (rest : Option String) (i : Nat) :
    (frames ccs).element s .hashSet elems rest i = none := rfl

/-- **Every addressed firing of CCS keeps formation**: from a term formed at a base sort, a firing
at any address, rooted in the authored steps, lands at a term formed there, converted to the start. -/
theorem ccs_addressed_formed (base : BasePremiseEvaluator) {s : Index} (baseSort : BaseSort s)
    {a b : Pattern} {p : Address} (ha : Formed ccs s a)
    (step : FramedAt (FrameSet.declared ccs) (sortedRoot base ccs) a p b) :
    ∃ hb : Formed ccs s b, ccsConversion base s ⟨a, ha⟩ ⟨b, hb⟩ :=
  framedAt_formed ccs_deterministic ccs_declaredSorted base ccs_noSets baseSort ha step

/-- **The cut erasure is exact for CCS**: its one flattening carrier of a kind has the kind's unit. -/
theorem ccs_erasureExact : ErasureExact ccs := by decide +kernel

/-- **Every scoped step of CCS keeps formation**: on the scoped encoding of a term formed at a base
sort, a step at any address the declared frames allow, rooted in the authored steps, lands on the
encoding of a term formed there, converted to the start. -/
theorem ccs_scoped_formed (base : BasePremiseEvaluator) {s : Index} (baseSort : BaseSort s)
    {a : Pattern} {p : Address} {z : Mettapedia.Algorithms.Compression.FramedTree.Tree}
    (ha : Formed ccs s a)
    (step : Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramed
      (FrameSet.declared ccs) (sortedRoot base ccs)
      (Mettapedia.GSLT.Compilation.EvaluationScopedValues.scope a) p z) :
    ∃ b, z = Mettapedia.GSLT.Compilation.EvaluationScopedValues.scope b ∧
      ∃ hb : Formed ccs s b, ccsConversion base s ⟨a, ha⟩ ⟨b, hb⟩ :=
  scopedFramed_formed ccs_deterministic ccs_declaredSorted base ccs_noSets baseSort ha step

/-- **Negative control: the unsorted declaration crosses carriers.** It grants a cut of every bag, a
sum's guard bag included, and the empty part of a guard bag packs as `CNil`: a process, formed at no
guard-bag sort. The sorted reading grants no cut there (`ccs_cuts`), so the lift starts at base
sorts. -/
theorem ccs_unsorted_cut_crosses (elems : List Pattern) (rest : Option String) :
    (FrameSet.declared ccs).group () .hashBag elems rest = some (some "CNil", ()) ∧
      ¬ Formed ccs (FreeTypeContext.empty, .collection .hashBag (.base "Guard"))
        (packPart .hashBag (some "CNil") []) :=
  ⟨rfl, fun formed => absurd (checkOpenPatternWellSorted_complete formed) (by decide +kernel)⟩

/-! ## Axiom audit -/

#print axioms ccs_element_frames
#print axioms ccs_no_crossing
#print axioms ccs_carriers_by_declaration
#print axioms ccs_cuts
#print axioms ccs_react_step
#print axioms ccs_cut_conversion
#print axioms cut_codes
#print axioms ccs_tau_step
#print axioms ccs_element_conversion
#print axioms ccs_declaredSorted
#print axioms ccs_addressed_formed
#print axioms ccs_scoped_formed
#print axioms ccs_erasureExact
#print axioms ccs_unsorted_cut_crosses

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
