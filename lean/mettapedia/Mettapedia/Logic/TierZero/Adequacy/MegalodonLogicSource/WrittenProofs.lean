module

public import Mettapedia.Logic.TierZero.Adequacy.SystemPrograms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.CheckerByNormalForms

/-!
# Proofs that the program reads

The theory `Logic()` of Megalodon's page has five inferences, and `x == y` holds up to computation and the definitions
of the connectives. The checker that is computed from it has an operation for each of the inferences. What a proof shows
is computed too, and here written out: `introduce p h` for an implication, `detach h k` for its use, `generalize h` and
`specialize a h` for the quantifier, and `convert q h` for a proof of `q` from one of a formula that is equal to `q`.

* `identity` proves `forall p, p -> p`, with a variable for a proposition and one for a proof. The program finds this
  statement, and no equation is left (`identity_approved`). It proves nothing else, for example not `forall p, p`
  (`identity_not_falsum`). From the hypotheses `p -> q` and `p` there is a proof of `q` (`detached_approved`). A proof
  of `p` that is applied to itself has no statement (`selfApplied_refused`).
* `explosion` proves `forall q, False -> q`. It uses that `False` is defined as `forall p, p`, and this equation is what
  the program leaves, below the variable `q` and under the hypothesis `False` (`explosion_left`). The program that
  compares the normal forms of both sides approves the proof (`explosion_approved`).
* `convert False identity` would prove `False`. The first program does not refuse it: it leaves the equation
  `forall p, p -> p == False` (`collapse_left`). This one does not hold (`collapse_fails`), and the program that
  compares normal forms refuses the proof (`collapse_refused`).
* `explosionShown` is `explosion` with a proof of its equation, for the checker whose proofs show their equations. The
  program approves it (`explosion_shown`). So the model of Megalodon's kernel accepts `forall q, False -> q`
  (`explosive_accepted`).
-/

@[expose] public section

set_option autoImplicit false
-- one of the theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.WrittenProofs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Megalodon MathdataKernel
open ParametricSource (ParameterTerms)
open FamilyFormation (Site Position)
open JudgmentsWithProofs

/-! ## The language of the proofs -/

/-- The sorts of the checker: those of the page, and `Proof`. -/
abbrev S := Ty (withSort H "Proof") (Params 0)

/-- The sort of the proofs. -/
abbrev proof : S := (Page.proofSort H "Proof").at _

/-- The formulas. -/
abbrev formula : S := (prop : Srt 0).weaken (extends_withSort no_proofs)

/-- The vocabulary of the page and its proofs. -/
abbrev Vocabulary :=
  CollectionSplices.extend ((pageOf Logic.signature).vocabulary no_proofs (shownOf Logic.signature)
    (spelling Logic.signature))

/-- The terms of the checker. -/
abbrev E (Γ : List S) (s : S) :=
  Term (ParameterTerms Vocabulary (checkerFrame Logic.signature no_proofs (Logic.frame 0))) Γ s

/-- The number of an inference on the page. The five inferences for theorems have the numbers from 2 to 6, and the
definition of `False` has the number 8. -/
abbrev place (i : Nat) (inside : i < Logic.signature.rules.length := by decide +kernel) : Position Logic.signature :=
  ⟨i, inside⟩

/-- The inference at a position. -/
def site (i : Position Logic.signature) : Site Logic.signature :=
  (siteAt Logic.signature i).toOption.get (by revert i; decide +kernel)

/-- The arguments of an operation of the checker. -/
abbrev Parts (shown : List (List S × S)) (Γ : List S) :=
  Args (ParameterTerms Vocabulary (checkerFrame Logic.signature no_proofs (Logic.frame 0))) shown Γ

/-- The proof that ends with the inference at a position. All of them have at most one sort parameter. -/
def step {Γ : List S} (i : Position Logic.signature)
    (proved : ((pageOf Logic.signature).conclusion (site i)).head.index.isLeft = true) (a : S)
    (shown : List (List S × S))
    (contents : (((pageOf Logic.signature).useAt no_proofs (shownOf Logic.signature) (spelling Logic.signature) (site i)
      proved).subst fun _ => a).arity Constructor.fields = shown) (parts : Parts shown Γ) : E Γ proof :=
  (pageOf Logic.signature).proofBy no_proofs (shownOf Logic.signature) (spelling Logic.signature) (site i) proved
    (fun _ => a) contents parts

variable {Γ : List S}

/-- From a proof of `q` under the hypothesis `p`, one of `p -> q`. -/
def introduce (p : E Γ formula) (h : E (proof :: Γ) proof) : E Γ proof :=
  step (place 2) (by kernel_rfl) formula [([], formula), ([proof], proof)] (by kernel_rfl)
    (show Parts [([], formula), ([proof], proof)] Γ from .cons p (.cons h .nil))

/-- From proofs of `p -> q` and `p`, one of `q`. -/
def detach (h k : E Γ proof) : E Γ proof :=
  step (place 3) (by kernel_rfl) formula [([], proof), ([], proof)] (by kernel_rfl)
    (show Parts [([], proof), ([], proof)] Γ from .cons h (.cons k .nil))

/-- From a proof of `p[x]` for a new variable `x : a`, one of `forall x, p[x]`. -/
def generalize {a : S} (h : E (a :: Γ) proof) : E Γ proof :=
  step (place 4) (by kernel_rfl) a [([a], proof)] (by kernel_rfl) (show Parts [([a], proof)] Γ from .cons h .nil)

/-- From a proof of `forall x, p[x]`, one of `p[x]`. -/
def specialize {a : S} (x : E Γ a) (h : E Γ proof) : E Γ proof :=
  step (place 5) (by kernel_rfl) a [([], a), ([], proof)] (by kernel_rfl)
    (show Parts [([], a), ([], proof)] Γ from .cons x (.cons h .nil))

/-- From a proof of `p`, one of `q`, if `p == q`. -/
def convert (q : E Γ formula) (h : E Γ proof) : E Γ proof :=
  step (place 6) (by kernel_rfl) formula [([], formula), ([], proof)] (by kernel_rfl)
    (show Parts [([], formula), ([], proof)] Γ from .cons q (.cons h .nil))

/-! ## A proof without equations -/

/-- `forall p, p -> p`. -/
def reflexive : Logic.T (d := 0) [] prop := All (a := prop) (Imp (.var .zero) (.var .zero))

/-- For a proposition `p` and a proof `h` of it, the proof `h`. -/
def identity : E Γ proof := generalize (a := formula) (introduce (.var .zero) (.var .zero))

/-- **The program finds that `identity` proves `forall p, p -> p`**, and asks for no equation. -/
theorem identity_approved : approves (d := Logic.signature) (B := Logic.frame 0) no_proofs
    ⟨[], [], «theorem» reflexive⟩ identity = true := by kernel_rfl

/-- **It is no proof of `forall p, p`.** -/
theorem identity_not_falsum : approves (d := Logic.signature) (B := Logic.frame 0) no_proofs
    ⟨[], [], «theorem» falsum⟩ identity = false := by kernel_rfl

/-- **A proof from hypotheses**: for two propositions `p` and `q`, from `p -> q` and `p` the proof of `q`. The variables
for the proofs of the hypotheses stand in front of the others. -/
theorem detached_approved : approves (d := Logic.signature) (B := Logic.frame 0) no_proofs
    ⟨[prop, prop], [«theorem» (Imp (.var .zero) (.var (.succ .zero))), «theorem» (.var .zero)],
      «theorem» (.var (.succ .zero))⟩ (detach (.var .zero) (.var (.succ .zero))) = true := by kernel_rfl

/-- For a proposition `p` and a proof `h` of it, `h` applied to itself. -/
def selfApplied : E Γ proof := generalize (a := formula) (introduce (.var .zero) (detach (.var .zero) (.var .zero)))

/-- **This has no statement**: there is no formula for which a list of equations is left. -/
theorem selfApplied_refused (p : Logic.T (d := 0) [] prop) :
    equationsOf (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» p⟩ selfApplied = none := by
  kernel_rfl

/-! ## Proofs that leave an equation -/

/-- A closed term of the page, in the vocabulary of the checker and in any context. -/
def closed {s : Srt 0} (t : Logic.T (d := 0) [] s) : E Γ (s.weaken (extends_withSort no_proofs)) :=
  mapTerm ((((pageOf Logic.signature).included no_proofs (shownOf Logic.signature) (spelling Logic.signature)).morphism
    (Params 0)).withFamily (Logic.frame 0).arity) (fun _ x => by cases x) t

/-- The judgments of the checker without a proof: those of the page, or the claims `l == r`. -/
abbrev Said (rs : Schemes H Relation) (Γ : List S) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Vocabulary (weakened (extends_withSort no_proofs) rs)
    (Params 0)) (checkerFrame Logic.signature no_proofs (Logic.frame 0)) Γ

/-- `theorem(p)`. -/
def holds (p : E Γ formula) : Said (declared Logic.signature.judgments) Γ :=
  ⟨⟨(0 : Fin 1), fun _ => formula⟩, .cons (bs := []) p .nil⟩

/-- `p == q`. -/
def equation (p q : E Γ formula) : Said (claims H) Γ :=
  ⟨⟨Judgments.Claim.holds .equation, fun _ => formula⟩, .cons (bs := []) p (.cons (bs := []) q .nil)⟩

/-- `forall q, False -> q`. -/
def explosive : Logic.T (d := 0) [] prop := All (a := prop) (Imp falsity (.var .zero))

/-- For a proposition `q` and a proof `h` of `False`, the use of `h` for `q`, with `h` as a proof of `forall p, p`. -/
def explosion : E Γ proof :=
  generalize (a := formula) (introduce (closed falsity)
    (specialize (a := formula) (.var (.succ .zero)) (convert (closed falsum) (.var .zero))))

/-- **The program finds that `explosion` proves `forall q, False -> q`** and leaves one equation:
`False == forall p, p`, where there are a variable `q` and a hypothesis `False`. -/
theorem explosion_left :
    equationsOf (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» explosive⟩ explosion =
      some [⟨[proof, formula], [asked (.var .zero) (holds (closed falsity))],
        equation (closed falsity) (closed falsum)⟩] := by decide +kernel

/-- **The program does not decide the equation that it leaves.** A proof of `forall p, p -> p` becomes one of `False` if
`forall p, p -> p == False`. -/
theorem collapse_left :
    equationsOf (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» falsity⟩
      (convert (closed falsity) identity) = some [⟨[], [], equation (closed reflexive) (closed falsity)⟩] := by
  decide +kernel

/-- **This equation does not hold**, because the checker accepts no proof of `False`. -/
theorem collapse_fails (C : GuardedPremises.Interpretation (checkerFrame Logic.signature no_proofs (Logic.frame 0))) :
    ¬ JudgmentsWithProofs.Accepts Logic.signature no_proofs C
      ⟨[], [], tested (equation (closed reflexive) (closed falsity))⟩ := fun derived =>
  Logic.falsity_not_checked C ((checked_iff_equations no_proofs C _ rfl).mpr
    ⟨_, _, collapse_left, fun _ mem => List.mem_singleton.mp mem ▸ derived⟩)

/-! ## The program that compares normal forms -/

/-- Whether two closed propositions of the page have the same normal form. -/
abbrev sameNormalForms (l r : Logic.T (d := 0) [] prop) : Bool :=
  comparesNormalForms Logic.transcription.ends (CommonABT.lower l) (CommonABT.lower r) ⟨_, _, l, rfl⟩ ⟨_, _, r, rfl⟩

theorem sameNormalForms_iff (l r : Logic.T (d := 0) [] prop) :
    sameNormalForms l r = true ↔ SameNormal connectives (Logic.code l) (Logic.code r) :=
  (comparesNormalForms_iff Logic.transcription.ends _ _ _ _).trans sameNormalForm_lower

/-- **The program that compares normal forms approves `explosion`**, although the proof does not say why `False` is
`forall p, p`. -/
theorem explosion_approved : Logic.transcription.approvesByNormalForms (d := 0)
    (q := ⟨[], [], «theorem» explosive⟩) explosion = true := by
  have approved : approvesByComparison (d := Logic.signature) (B := Logic.frame 0) no_proofs prop
      (comparesNormalForms Logic.transcription.ends) ⟨[], [], «theorem» explosive⟩ explosion = true := by
    refine (approvesByComparison_iff no_proofs prop _).mpr ⟨_, explosion_left, fun _ mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact kernel! (sameNormalForms_iff falsity falsum).mpr Examples.falsity_falsum
  exact kernel! approved

/-- **It refuses the proof of `False`**: the two sides of the equation that is left have different normal forms. -/
theorem collapse_refused : Logic.transcription.approvesByNormalForms (d := 0)
    (q := ⟨[], [], «theorem» falsity⟩) (convert (closed falsity) identity) = false := by
  refine Bool.eq_false_iff.mpr fun approved => ?_
  have approved : approvesByComparison (d := Logic.signature) (B := Logic.frame 0) no_proofs prop
      (comparesNormalForms Logic.transcription.ends) ⟨[], [], «theorem» falsity⟩ (convert (closed falsity) identity) =
        true := kernel! approved
  have found := (approvesByComparison_iff no_proofs prop _).mp approved
  obtain ⟨_, left, all⟩ := found
  obtain rfl := Option.some.inj (collapse_left.symm.trans left)
  have same : sameNormalForms reflexive falsity = true := kernel! all _ (List.mem_singleton_self _)
  obtain ⟨_, one, two⟩ := (sameNormalForms_iff reflexive falsity).mp same
  exact Examples.falsity_trivial ⟨_, two, one⟩

/-! ## A proof that shows its equation -/

/-- The vocabulary of the checker whose proofs show their equations. -/
abbrev StepVocabulary :=
  CollectionSplices.extend ((pageOf Logic.signature).withEqualities.vocabulary no_proofs (shownInSteps Logic.signature)
    (spellingInSteps Logic.signature))

/-- The terms of this checker. -/
abbrev F (Γ : List S) (s : S) :=
  Term (ParameterTerms StepVocabulary (stepFrame Logic.signature no_proofs (Logic.frame 0))) Γ s

/-- The arguments of its operations. -/
abbrev FParts (shown : List (List S × S)) (Γ : List S) :=
  Args (ParameterTerms StepVocabulary (stepFrame Logic.signature no_proofs (Logic.frame 0))) shown Γ

/-- The proof in this checker that ends with the inference at a position. -/
def stepIn {Γ : List S} (i : Position Logic.signature) (a : S) (shown : List (List S × S))
    (contents : (((pageOf Logic.signature).withEqualities.useAt no_proofs (shownInSteps Logic.signature)
      (spellingInSteps Logic.signature) (.inl (site i)) rfl).subst fun _ => a).arity Constructor.fields = shown)
    (parts : FParts shown Γ) : F Γ proof :=
  (pageOf Logic.signature).withEqualities.proofBy no_proofs (shownInSteps Logic.signature)
    (spellingInSteps Logic.signature) (.inl (site i)) rfl (fun _ => a) contents parts

/-- The constant `False` in the vocabulary of this checker. -/
def false' : F Γ formula :=
  mapTerm ((((pageOf Logic.signature).withEqualities.included no_proofs (shownInSteps Logic.signature)
    (spellingInSteps Logic.signature)).morphism (Params 0)).withFamily (Logic.frame 0).arity)
      (fun _ x => by cases x) (falsity : Logic.T (d := 0) [] prop)

/-- A proof of `False == forall p, p`: the definition of `False` is an inference of the page without premises. -/
def unfolded : F Γ proof := stepIn (place 8) formula [] (by kernel_rfl) .nil

/-- `explosion`, with a proof of the equation where it is used. -/
def explosionShown : F Γ proof :=
  let used : F (proof :: formula :: Γ) proof :=
    stepIn (place 6) formula [([], proof), ([], proof)] (by kernel_rfl)
      (show FParts [([], proof), ([], proof)] _ from .cons (.var .zero) (.cons unfolded .nil))
  let instantiated : F (proof :: formula :: Γ) proof :=
    stepIn (place 5) formula [([], formula), ([], proof)] (by kernel_rfl)
      (show FParts [([], formula), ([], proof)] _ from .cons (.var (.succ .zero)) (.cons used .nil))
  let introduced : F (formula :: Γ) proof :=
    stepIn (place 2) formula [([], formula), ([proof], proof)] (by kernel_rfl)
      (show FParts [([], formula), ([proof], proof)] _ from .cons false' (.cons instantiated .nil))
  stepIn (place 4) formula [([formula], proof)] (by kernel_rfl)
    (show FParts [([formula], proof)] _ from .cons introduced .nil)

/-- **The program approves this proof**, and nothing is left. -/
theorem explosion_shown : approvesInSteps (d := Logic.signature) (B := Logic.frame 0) no_proofs
    ⟨[], [], «theorem» explosive⟩ explosionShown = true := by kernel_rfl

/-- **So the model of Megalodon's kernel accepts `forall q, False -> q`.** -/
theorem explosive_accepted : Accepts connectives ⟨0, [], []⟩ (Logic.code explosive) := by
  have plain : Plain explosive := ⟨[prop], by kernel_rfl, fun a mem => List.mem_singleton.mp mem ▸ ⟨.prop, rfl⟩⟩
  exact (Logic.accepts_iff_approved (Γ := []) [] explosive fun q mem => List.mem_singleton.mp mem ▸ plain).mpr
    ⟨explosionShown, explosion_shown⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.WrittenProofs
