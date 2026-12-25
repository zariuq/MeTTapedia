module

public import Mettapedia.Logic.TierZero.Adequacy.SystemPrograms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.CheckerByNormalForms
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
import all Init.Data.Repr

/-!
# Proofs that the program reads

The theory `Logic()` of Megalodon's page has five inferences, and `x == y` holds up to computation and the definitions
of the connectives. The checker that is computed from it has an operation for each of the inferences. Here are proofs
for it, written with the names of the page: `ProofLam p [h] …` proves an implication and `ProofApp` uses one, `TermLam`
and `TermApp` do the same for the quantifier, and `Conversion q …` proves `q` from a proof of a formula that is equal
to `q`.

* `identity` proves `forall p, p -> p`, with a variable for a proposition and one for a proof. The program finds this
  statement, and no equation is left (`identity_approved`). It proves nothing else, for example not `forall p, p`
  (`identity_not_falsum`). From the hypotheses `p -> q` and `p` there is a proof of `q` (`detached_approved`). A proof
  of `p` that is applied to itself has no statement (`selfApplied_refused`).
* `explosion` proves `forall q, False -> q`. It uses that `False` is defined as `forall p, p`, and this equation is what
  the program leaves, below the variable `q` and under the hypothesis `False` (`explosion_left`). The program that
  compares the normal forms of both sides approves the proof (`explosion_approved`).
* `collapse` would prove `False` from `identity`. The first program does not refuse it: it leaves the equation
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
open JudgmentsWithProofs
open scoped WrittenNotation

/-- The sorts of the checker: those of the page, and `Proof`. -/
abbrev S := Ty (withSort H "Proof") (Params 0)

/-- The sort of the proofs. -/
abbrev proof : S := (Page.proofSort H "Proof").at _

/-- The formulas. -/
abbrev formula : S := (prop : Srt 0).weaken (extends_withSort no_proofs)

/-! ## A proof without equations -/

/-- `forall p, p -> p`. -/
def reflexive : Logic.T (d := 0) [] prop := All (a := prop) (Imp (.var .zero) (.var .zero))

/-- For a proposition `p` and a proof `h` of it, the proof `h`. -/
def identity : WrittenTerm S := written% (TermLam {A := formula} [p] (ProofLam p [h] h))

/-- **The program finds that `identity` proves `forall p, p -> p`**, and asks for no equation. -/
theorem identity_approved :
    (identity.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» reflexive⟩ []).map
      (approves no_proofs _) = some true := by kernel_rfl

/-- **It is no proof of `forall p, p`.** -/
theorem identity_not_falsum :
    (identity.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» falsum⟩ []).map
      (approves no_proofs _) = some false := by kernel_rfl

/-- For a proof `h` of `p -> q` and one `k` of `p`, a proof of `q`. -/
def detached : WrittenTerm S := written% (ProofApp h k)

/-- **A proof from hypotheses**: for two propositions `p` and `q`, from `p -> q` and `p` the proof of `q`. -/
theorem detached_approved :
    (detached.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs
      ⟨[prop, prop], [«theorem» (Imp (.var .zero) (.var (.succ .zero))), «theorem» (.var .zero)],
        «theorem» (.var (.succ .zero))⟩ ["h", "k", "p", "q"]).map (approves no_proofs _) = some true := by kernel_rfl

/-- For a proposition `p` and a proof `h` of it, `h` applied to itself. -/
def selfApplied : WrittenTerm S := written% (TermLam {A := formula} [p] (ProofLam p [h] (ProofApp h h)))

/-- **This has no statement**: there is no formula for which a list of equations is left. -/
theorem selfApplied_refused (p : Logic.T (d := 0) [] prop) :
    (selfApplied.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» p⟩ []).map
      (equationsOf no_proofs _) = some none := by
  kernel_rfl

/-! ## Proofs that leave an equation -/

/-- The vocabulary of the page and its proofs. -/
abbrev Vocabulary :=
  CollectionSplices.extend ((pageOf Logic.signature).vocabulary no_proofs (shownOf Logic.signature)
    (spelling Logic.signature))

/-- The terms of the checker. -/
abbrev E (Γ : List S) (s : S) :=
  Term (ParameterTerms Vocabulary (checkerFrame Logic.signature no_proofs (Logic.frame 0))) Γ s

variable {Γ : List S}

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
def explosion : WrittenTerm S := written%
  (TermLam {A := formula} [q] (ProofLam False [h]
    (TermApp {A := formula} q (Conversion (All {A := formula} [p] p) h))))

/-- **The program finds that `explosion` proves `forall q, False -> q`** and leaves one equation:
`False == forall p, p`, where there are a variable `q` and a hypothesis `False`. -/
theorem explosion_left :
    (explosion.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» explosive⟩ []).bind
      (equationsOf no_proofs _) = some [⟨[proof, formula], [asked (.var .zero) (holds (closed falsity))],
        equation (closed falsity) (closed falsum)⟩] := by decide +kernel

/-- `identity`, taken as a proof of `False`. -/
def collapse : WrittenTerm S := written% (Conversion False !identity)

/-- **The program does not decide the equation that it leaves.** A proof of `forall p, p -> p` becomes one of `False` if
`forall p, p -> p == False`. -/
theorem collapse_left :
    (collapse.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» falsity⟩ []).bind
      (equationsOf no_proofs _) = some [⟨[], [], equation (closed reflexive) (closed falsity)⟩] := by
  decide +kernel

/-- **This equation does not hold**, because the checker accepts no proof of `False`. -/
theorem collapse_fails (C : GuardedPremises.Interpretation (checkerFrame Logic.signature no_proofs (Logic.frame 0))) :
    ¬ JudgmentsWithProofs.Accepts Logic.signature no_proofs C
      ⟨[], [], tested (equation (closed reflexive) (closed falsity))⟩ := fun derived =>
  have ⟨_, _, left⟩ := Option.bind_eq_some_iff.mp collapse_left
  Logic.falsity_not_checked C ((checked_iff_equations no_proofs C _ rfl).mpr
    ⟨_, _, left, fun _ mem => List.mem_singleton.mp mem ▸ derived⟩)

/-! ## The program that compares normal forms -/

/-- Whether two closed propositions of the page have the same normal form. -/
abbrev sameNormalForms (l r : Logic.T (d := 0) [] prop) : Bool :=
  comparesNormalForms Logic.transcription.ends (CommonABT.lower l) (CommonABT.lower r) ⟨_, _, l, rfl⟩ ⟨_, _, r, rfl⟩

theorem sameNormalForms_iff (l r : Logic.T (d := 0) [] prop) :
    sameNormalForms l r = true ↔ SameNormal connectives (Logic.code l) (Logic.code r) :=
  (comparesNormalForms_iff Logic.transcription.ends _ _ _ _).trans sameNormalForm_lower

/-- **The program that compares normal forms approves `explosion`**, although the proof does not say why `False` is
`forall p, p`. -/
theorem explosion_approved :
    (explosion.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» explosive⟩ []).map
      Logic.transcription.approvesByNormalForms = some true := by
  obtain ⟨p, read, left⟩ := Option.bind_eq_some_iff.mp explosion_left
  have approved : approvesByComparison (d := Logic.signature) (B := Logic.frame 0) no_proofs prop
      (comparesNormalForms Logic.transcription.ends) ⟨[], [], «theorem» explosive⟩ p = true := by
    refine (approvesByComparison_iff no_proofs prop _).mpr ⟨_, left, fun _ mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact kernel! (sameNormalForms_iff falsity falsum).mpr Examples.falsity_falsum
  exact Option.map_eq_some_iff.mpr ⟨p, read, kernel! approved⟩

/-- **It refuses the proof of `False`**: the two sides of the equation that is left have different normal forms. -/
theorem collapse_refused :
    (collapse.proof (d := Logic.signature) (B := Logic.frame 0) no_proofs ⟨[], [], «theorem» falsity⟩ []).map
      Logic.transcription.approvesByNormalForms = some false := by
  obtain ⟨p, read, left⟩ := Option.bind_eq_some_iff.mp collapse_left
  refine Option.map_eq_some_iff.mpr ⟨p, read, Bool.eq_false_iff.mpr fun approved => ?_⟩
  have approved : approvesByComparison (d := Logic.signature) (B := Logic.frame 0) no_proofs prop
      (comparesNormalForms Logic.transcription.ends) ⟨[], [], «theorem» falsity⟩ p = true := kernel! approved
  obtain ⟨_, found, all⟩ := (approvesByComparison_iff no_proofs prop _).mp approved
  obtain rfl := Option.some.inj (left.symm.trans found)
  have same : sameNormalForms reflexive falsity = true := kernel! all _ (List.mem_singleton_self _)
  obtain ⟨_, one, two⟩ := (sameNormalForms_iff reflexive falsity).mp same
  exact Examples.falsity_trivial ⟨_, two, one⟩

/-! ## A proof that shows its equation -/

/-- `explosion`, with a proof of the equation where it is used: the definition of `False` is an inference of the page
without premises. -/
def explosionShown : WrittenTerm S := written%
  (TermLam {A := formula} [q] (ProofLam False [h] (TermApp {A := formula} q (Conversion h false_def))))

/-- **The program approves this proof**, and nothing is left. -/
theorem explosion_shown :
    (explosionShown.proofInSteps (d := Logic.signature) (B := Logic.frame 0) no_proofs
      ⟨[], [], «theorem» explosive⟩ []).map (approvesInSteps no_proofs _) = some true := by kernel_rfl

/-- **So the model of Megalodon's kernel accepts `forall q, False -> q`.** -/
theorem explosive_accepted : Accepts connectives ⟨0, [], []⟩ (Logic.code explosive) := by
  have plain : Plain explosive := ⟨[prop], by kernel_rfl, fun a mem => List.mem_singleton.mp mem ▸ ⟨.prop, rfl⟩⟩
  obtain ⟨p, _, approved⟩ := Option.map_eq_some_iff.mp explosion_shown
  exact (Logic.accepts_iff_approved (Γ := []) [] explosive fun q mem => List.mem_singleton.mp mem ▸ plain).mpr
    ⟨p, approved⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.WrittenProofs
