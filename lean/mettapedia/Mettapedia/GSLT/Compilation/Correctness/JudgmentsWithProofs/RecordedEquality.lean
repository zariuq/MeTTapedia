module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualitySchemes
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers

/-!
# Proofs that show their equalities

A claim `l == r` on a page is tested: whoever checks a proof has to find a derivation of it. Here a claim is proved like
every other judgment. The page gets the inferences of equality (`equalitySchemes`): three general ones, and one for each
operation, from equal arguments to equal results. The equations of the page are inferences already. In the checker that
is computed from this page, all of them have their operations for proofs, and nothing is tested any more
(`Page.withEqualities`).

`Page.accepted_withEqualities_iff`: this checker accepts a sequent exactly when the first page derives it, where that
page has all of equality for its claims. So it accepts the same as the checker that tests claims
(`checkedInSteps_iff_checked`). A proof has only one statement (`provesInSteps_unique`).

The names of the frame must not take arguments: a page has no congruence for functions that are given from outside.

This checker has infinitely many inferences, because an abstraction or a collection can have any number of places. A
program needs those for the operations that occur on the page.

Neither of the two checkers replaces the other. A proof that shows its equalities is checked by its own steps, but it
contains every step of a computation. A proof that leaves them out is short, and whoever checks it has to compute.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.Compilation.Hosting.Premises (CallReturn.Evaluation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open RecordedProofs (Known)
open FamilyFormation

variable {H : Sorts} {name : String}

/-! ## The operations for proofs of equality -/

namespace EqualityForm
variable {cs : Schemes H Constructor}

/-- The name of an inference. A congruence is named after its operation. -/
def label : EqualityForm cs → String
  | .refl => "equal:refl"
  | .symm => "equal:symm"
  | .trans => "equal:trans"
  | .congr (.declared i) => "equal:in:" ++ ((CollectionSplices.extend cs).entry i).body.label
  | .congr .lambda => "equal:lambda"
  | .congr (.multiLambda n) => "equal:lambda:" ++ toString n
  | .congr .substitute => "equal:substitute"
  | .congr (.collection .vec n) => "equal:list:" ++ toString n
  | .congr (.collection .hashBag n) => "equal:bag:" ++ toString n
  | .congr (.collection .hashSet n) => "equal:set:" ++ toString n

theorem distinct : ∀ e : EqualityForm cs, e.names.Nodup
  | .refl => by simp [names]
  | .symm => by simp [names]
  | .trans => by simp [names]
  | .congr x => x.distinct

instance decidableNames : ∀ e : EqualityForm cs, DecidableEq e.frame.Names
  | .refl => inferInstanceAs (DecidableEq (Fin _))
  | .symm => inferInstanceAs (DecidableEq (Fin _))
  | .trans => inferInstanceAs (DecidableEq (Fin _))
  | .congr _ => inferInstanceAs (DecidableEq (Fin _ ⊕ Fin _))

/-- Every sort parameter and every unknown of an inference. -/
def shown : (e : EqualityForm cs) → Known (Parameter e.names) e.frame.Names
  | .refl => ⟨List.attach _, List.finRange 1⟩
  | .symm => ⟨List.attach _, List.finRange 2⟩
  | .trans => ⟨List.attach _, List.finRange 3⟩
  | .congr _ => ⟨List.attach _, (List.finRange _).map .inl ++ (List.finRange _).map .inr⟩
end EqualityForm

/-! ## For every page -/

namespace Page
variable {cs : Schemes H Constructor} {decl : Schemes H Relation} (L : Page cs decl (JudgmentsWithProofs.claims H))

/-- **The page on which the claims `l == r` are proved.** -/
abbrev withEqualities : Page cs (table decl (JudgmentsWithProofs.claims H)) (nothing H) :=
  L.recording (equalitySchemes cs)

instance [∀ s, DecidableEq (L.Parameters s)] : ∀ s, DecidableEq (L.withEqualities.Parameters s)
  | .inl s => inferInstanceAs (DecidableEq (L.Parameters s))
  | .inr e => inferInstanceAs (DecidableEq (Parameter (EqualityForm.names e)))

instance [∀ s, DecidableEq (L.frame s).Names] : ∀ s, DecidableEq (L.withEqualities.frame s).Names
  | .inl s => inferInstanceAs (DecidableEq (L.frame s).Names)
  | .inr e => EqualityForm.decidableNames e

/-- What the proofs may show: for the inferences of the page as before, for those of equality everything. -/
def shownWithEqualities (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) :
    ∀ s, Known (L.withEqualities.Parameters s) (L.withEqualities.frame s).Names
  | .inl s => rest s
  | .inr e => e.shown

/-- How the inferences are written. -/
def spellingWithEqualities (N : L.Spelling) : L.withEqualities.Spelling where
  label
    | .inl s => N.label s
    | .inr e => e.label
  names
    | .inl s => N.names s
    | .inr e => e.names
  distinct
    | .inl s => N.distinct s
    | .inr e => e.distinct
  read
    | .inl s => N.read s
    | .inr _ => fun u => u
  write
    | .inl s => N.write s
    | .inr _ => fun u => u
  read_write
    | .inl s => N.read_write s
    | .inr _ => fun _ => rfl

/-- **The checker of proofs that show their equalities**: it accepts a sequent exactly when the page derives it, where
claims have the laws of equality for the operations. It has no further inferences for tests, because it has no tests. -/
theorem accepted_operations_iff (fresh : H name = none) [∀ s, DecidableEq (L.withEqualities.Parameters s)]
    [∀ s, DecidableEq (L.withEqualities.frame s).Names]
    (rest : ∀ s, Known (L.withEqualities.Parameters s) (L.withEqualities.frame s).Names)
    (N : L.withEqualities.Spelling) {V : Type} [DecidableEq V]
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    {C : GuardedPremises.Interpretation B}
    (C' : GuardedPremises.Interpretation (movedFrame (L.withEqualities.included fresh rest N) B)) (a : Ty H V)
    (q : Query (table decl (JudgmentsWithProofs.claims H)) B) :
    L.withEqualities.Accepted fresh rest N C' (noLaws _) (allProved q) ↔
      DerivesWith L.logic B C (operationEquality.instances decl) q := by
  refine (L.withEqualities.accepted_iff_of_laws fresh rest N (C := C) C' a Along.noLaws_along
    Along.noLaws_along noLaws_stable noLaws_stable (allProved q)).trans ?_
  rw [noLaws_instances]
  refine (derivesWith_none _ C _).trans ((L.derivesOf_recording (equalitySchemes cs) C q).trans ?_)
  rw [equalitySchemes_laws]

/-- **It checks the logic** if the names of the frame take no arguments: then these are all laws of equality. -/
theorem accepted_withEqualities_iff (fresh : H name = none) [∀ s, DecidableEq (L.withEqualities.Parameters s)]
    [∀ s, DecidableEq (L.withEqualities.frame s).Names]
    (rest : ∀ s, Known (L.withEqualities.Parameters s) (L.withEqualities.frame s).Names)
    (N : L.withEqualities.Spelling) {V : Type} [DecidableEq V]
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (flat : ∀ n, (B.arity n).1 = [])
    {C : GuardedPremises.Interpretation B}
    (C' : GuardedPremises.Interpretation (movedFrame (L.withEqualities.included fresh rest N) B)) (a : Ty H V)
    (q : Query (table decl (JudgmentsWithProofs.claims H)) B) :
    L.withEqualities.Accepted fresh rest N C' (noLaws _) (allProved q) ↔
      DerivesWith L.logic B C (equality.instances decl) q :=
  operationEquality_eq flat ▸ L.accepted_operations_iff fresh rest N C' a q
end Page

/-! ## For a definition -/

section Checker
variable (d : Declarations H) (fresh : H name = none)

/-- What a proof may show in the checker that takes proofs of equality. -/
abbrev shownInSteps := (pageOf d).shownWithEqualities (shownOf d)

/-- How its operations are written. -/
abbrev spellingInSteps := (pageOf d).spellingWithEqualities (spelling d)

/-- **The checker of a definition whose proofs show their equalities.** -/
abbrev stepCheckerOf := (pageOf d).withEqualities.computed fresh (shownInSteps d) (spellingInSteps d)

section Judgments
-- the judgments of a definition are the table of the declared ones and the claims, by unfolding
set_option smartUnfolding false

variable {V : Type} (B : Frame (objects d V))

/-- The names of a frame, with sorts of this checker. -/
abbrev stepFrame := movedFrame ((pageOf d).withEqualities.included fresh (shownInSteps d) (spellingInSteps d)) B

variable {B} [DecidableEq V]

/-- **This checker accepts the sequent `q`**: by its inferences alone it derives `q` with some proof of the conclusion,
from a variable for the proof of each hypothesis. Claims `l == r` have proofs, too. -/
def CheckedInSteps (C : GuardedPremises.Interpretation (stepFrame d fresh B))
    (q : Query (ParametricSource.relations d) B) : Prop :=
  (pageOf d).withEqualities.Accepted fresh (shownInSteps d) (spellingInSteps d) C (noLaws _)
    (allProved (rs := table (declared d.judgments) (claims H)) q)

/-- The judgments of this checker. All of them have proofs, also the claims `l == r`. -/
abbrev stepJudgments : Schemes (withSort H name) Relation :=
  table (withProofs (Page.proofSort H name)
    (weakened (extends_withSort fresh) (table (declared d.judgments) (claims H))))
    (weakened (extends_withSort fresh) (nothing H))

/-- The hypotheses, in the vocabulary of this checker. -/
abbrev restatedInSteps {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) :=
  (hs.map (plain (decl := table (declared d.judgments) (claims H)) (tests := nothing H))).map
    ((pageOf d).withEqualities.restated fresh (shownInSteps d) (spellingInSteps d))

/-- The context `Γ`, with a variable for the proof of each hypothesis in front. -/
abbrev stepContext {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) :
    List (Ty (withSort H name) V) :=
  Page.proofVariables H name V (restatedInSteps d fresh hs).length ++ Γ.map (Ty.weaken (extends_withSort fresh))

/-- The sequent `p : j` for this checker. Here `j` is a declared judgment of the definition or a claim `l == r`. -/
abbrev provesInSteps {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ)
    (p : Term (ParameterTerms (CollectionSplices.extend
        ((pageOf d).withEqualities.vocabulary fresh (shownInSteps d) (spellingInSteps d))) (stepFrame d fresh B))
      (stepContext d fresh hs) ((Page.proofSort H name).at V))
    (j : JudgmentAt (SortInstantiation.arities (CollectionSplices.extend (.ofList d.constructors))
      (table (declared d.judgments) (claims H)) V) B Γ) : Query (stepJudgments d fresh) (stepFrame d fresh B) :=
  ⟨stepContext d fresh hs, assumed (Page.proofSort H name) (restatedInSteps d fresh hs),
    asked p (((pageOf d).withEqualities.declaredThere fresh (shownInSteps d) (spellingInSteps d) j).weaken
      (Page.proofVariables H name V _))⟩

/-- **By its inferences alone**, for every judgment `j`: it accepts some proof of `j`. -/
theorem checkedInSteps_iff_exists (C : GuardedPremises.Interpretation (stepFrame d fresh B)) {Γ : List (Ty H V)}
    (hs : Facts (ParametricSource.relations d) B Γ) (j) :
    CheckedInSteps d fresh C ⟨Γ, hs, j⟩ ↔
      ∃ p, DerivesOf (stepCheckerOf d fresh) (stepFrame d fresh B) C (provesInSteps d fresh hs p j) := by
  refine ((pageOf d).withEqualities.accepted_plain_iff fresh (shownInSteps d) (spellingInSteps d) C
    (E' := noLaws _) (hs.map plain) j).trans (exists_congr fun p => ?_)
  rw [noLaws_instances]
  exact derivesWith_none _ C _
end Judgments
end Checker

section Theorems
set_option smartUnfolding false

variable {d : Declarations H} (fit : fits d = true) (fresh : H name = none) {V : Type} [DecidableEq V] (a : Ty H V)
  {B : Frame (objects d V)} (flat : ∀ n, (B.arity n).1 = []) (C : GuardedPremises.Interpretation B)
  (C' : GuardedPremises.Interpretation (stepFrame d fresh B)) (q : Query (ParametricSource.relations d) B)
include fit flat a

/-- **The checker of proofs that show their equalities checks the logic of a definition.** -/
theorem checkedInSteps_iff :
    CheckedInSteps d fresh C' q ↔ DerivesWith (reconstructed d) B C EqualityLaw q := by
  refine ((pageOf d).accepted_withEqualities_iff fresh (shownInSteps d) (spellingInSteps d) flat (C := C) C' a
    q).trans ?_
  rw [equality_instances]
  exact derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _

include C in
/-- **It accepts what the checker accepts that finds the equalities itself.** -/
theorem checkedInSteps_iff_checked (D : GuardedPremises.Interpretation (checkerFrame d fresh B)) :
    CheckedInSteps d fresh C' q ↔ Checked d fresh D q :=
  (checkedInSteps_iff fit fresh a flat C C' q).trans (checked_iff fit fresh a C D q).symm

/-- **The program of this checker** has no part that searches for equalities. It evaluates `p : j` for some proof `p`
exactly when the definition derives `j`. -/
theorem runsInSteps_iff {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) (j) :
    (∃ p tr, CallReturn.Evaluation (programOf (stepCheckerOf d fresh) (stepFrame d fresh B) C')
      (.call (provesInSteps d fresh hs p j)) () tr) ↔ DerivesWith (reconstructed d) B C EqualityLaw ⟨Γ, hs, j⟩ :=
  (exists_congr fun _ => executionOf_iff _ _ _ _).trans
    ((checkedInSteps_iff_exists d fresh C' hs j).symm.trans (checkedInSteps_iff fit fresh a flat C C' _))

/-- **A library is a list of hypotheses** for this checker, too. A definition is a line `c == t` of the library. A proof
cites it by its variable, and shows where it is used. -/
theorem checkedInSteps_lines_iff (A : ClosedJudgment (ParametricSource.relations d) B → Prop) {Γ : List (Ty H V)}
    {hs : Facts (ParametricSource.relations d) B Γ} {j} :
    (∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ a ∈ used, A a) ∧
      CheckedInSteps d fresh C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩) ↔
        DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, j⟩ :=
  (exists_congr fun _ => and_congr_right fun _ => checkedInSteps_iff fit fresh a flat C C' _).trans
    (derivesWith_lines_iff fit C A).symm
end Theorems

/-- **A proof has one statement**, here also a proof of a claim `l == r`. This needs no condition on the definition. -/
theorem provesInSteps_unique {d : Declarations H} (fresh : H name = none) {V : Type} [DecidableEq V]
    {B : Frame (objects d V)} {C : GuardedPremises.Interpretation (stepFrame d fresh B)} {Γ : List (Ty H V)}
    {hs : Facts (ParametricSource.relations d) B Γ} {p j j'}
    (first : DerivesOf (stepCheckerOf d fresh) (stepFrame d fresh B) C
      ⟨stepContext d fresh hs, assumed (Page.proofSort H name) (restatedInSteps d fresh hs), asked p j⟩)
    (second : DerivesOf (stepCheckerOf d fresh) (stepFrame d fresh B) C
      ⟨stepContext d fresh hs, assumed (Page.proofSort H name) (restatedInSteps d fresh hs), asked p j'⟩) : j = j' :=
  (pageOf d).withEqualities.computed_unique fresh (shownInSteps d) (spellingInSteps d) (E := noLaws _)
    (assumed_named _ _) (DerivesWith.of_derives _ _ _ _ first) (DerivesWith.of_derives _ _ _ _ second)

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
