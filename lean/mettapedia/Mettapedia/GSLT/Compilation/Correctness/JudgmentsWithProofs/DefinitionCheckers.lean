module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedCheckers
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.CheckedPages
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Developments

/-!
# The checker of a definition

`checkerOf d` is the checker that is computed from a definition `d`. It has one more sort, the sort of proofs, and one
more operation for each inference that concludes a declared judgment. Such an operation takes what the inference has to
record and a proof for each premise that is a declared judgment. Every declared judgment has its proof as a first
argument. Nothing about proofs is written by hand.

`Checked d fresh C q` says that the checker accepts the sequent `q`: it derives `q` with some proof of the conclusion,
from a variable for the proof of each hypothesis. A claim `l == r` stands without a proof. Let `d` pass the check
`fits`, and let there be some sort.

* `checked_iff`: the checker accepts a sequent exactly when the definition derives it.
* `checkedByInferences_iff`: the same for a definition without equations.
* `checked_stated_iff`: for a declared judgment `j` as the conclusion, this means that it accepts some proof of `j`.
* `derivesWith_lines_iff`, `checked_lines_iff`: a development adds nothing, neither to the definition nor to the
  checker. What it declares can be taken as hypotheses.
* `checked_cut`: a hypothesis with an accepted proof can be left out. So a theorem is checked once, and then it is used
  like an assumption.
* `runs_iff`: the program of the checker gives the same answers.
* `accepts_unique`: a proof has only one statement.

In the theorems about `Checked` both sides have the inferences of equality for the equations `l == r` that the
definition asks for. That an equation holds is not written in a proof. `Checked` says that there is a derivation, and
finding it can be a search without end, for example for an equation of combinatory logic. A definition that asks for no
equation, and the checker of `RecordedEquality`, leave nothing to be searched. Other laws for claims can be given to the
general theorem, `Page.accepted_iff_of_laws`.

A definition is read together with a meaning of its names and of equality, for premises that are tests. There is always
one (`exists_interpretation`), and a definition that passes `fits` has no such premises. So the theorems hold for every
choice, on both sides.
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

/-- Every frame has a meaning for its names and for equality. -/
theorem exists_interpretation {V : Type} {cs : Schemes H Constructor} (B : Frame (Constructor.signature cs V)) :
    Nonempty (GuardedPremises.Interpretation B) :=
  ⟨⟨fun Γ a => letI := Classical.decEq (PremiseValues.Item B Γ a)
      PremiseValues.Classes.equality, fun _ => none⟩⟩

section Checker
variable (d : Declarations H)

instance : ∀ s, DecidableEq ((pageOf d).Parameters s) := fun s => inferInstanceAs (DecidableEq (Variables d s.position))
instance : ∀ s, DecidableEq ((pageOf d).frame s).Names := fun _ => inferInstanceAs (DecidableEq (Fin _))

/-- The operation for the proofs of an inference has the name of the inference, and its sort parameters. -/
def spelling : (pageOf d).Spelling where
  label s := "proof:" ++ (d.rules.get s.position).body.label
  names s := (d.rules.get s.position).names
  distinct s := (d.rules.get s.position).distinct
  read _ x := x
  write _ u := u
  read_write _ _ := rfl

/-- A proof shows every sort parameter and every unknown of its last inference: it records what is not determined by the
rest. -/
abbrev shownOf : ∀ s, Known ((pageOf d).Parameters s) ((pageOf d).frame s).Names :=
  fun s => ⟨(d.rules.get s.position).names.attach, List.finRange _⟩

section Names
set_option smartUnfolding false
variable {d}

/-- **What a proof records at an inference**, by the names on the page: sort parameters, and unknowns. It is computed
from the inference as it is read. -/
def recordedNames (r : Reading d) : List String × List String :=
  let asks := r.body.1.filterMap (askOf (cs := ParametricSource.constructors d) (decl := declared d.judgments)
    (tests := claims H))
  let known := RecordedProofs.record (rs := table (declared d.judgments) (claims H)) (U := Parameter r.names)
    (A := ParametricSource.frame r.scope) (asks.map fun a => ⟨a.binders, a.hypotheses, plain a.judgment⟩) r.body.2
    ⟨r.names.attach, List.finRange _⟩
  (known.sorts.map Subtype.val, known.terms.map fun i => (r.scope.context.get i).1)

/-- They name what the proofs of the checker record. -/
theorem recordedNames_reading (s : (pageOf d).Site) : recordedNames s.reading =
    (((pageOf d).recorded (shownOf d) s).sorts.map Subtype.val,
      ((pageOf d).recorded (shownOf d) s).terms.map fun i => ((Scope d s.position s.arguments).context.get i).1) := rfl
end Names

variable (fresh : H name = none)

/-- **The checker of a definition.** The new sort of proofs is called `name`. -/
abbrev checkerOf := (pageOf d).computed fresh (shownOf d) (spelling d)

section Judgments
-- the judgments of a definition are the table of the declared ones and the claims, by unfolding
set_option smartUnfolding false

variable {V : Type} (B : Frame (objects d V))

/-- The names of a frame, with sorts of the checker. -/
abbrev checkerFrame := movedFrame ((pageOf d).included fresh (shownOf d) (spelling d)) B

variable {B} [DecidableEq V]

/-- The judgments of the checker: the declared ones with their proofs, and the claims. -/
abbrev checkerJudgments : Schemes (withSort H name) Relation :=
  table (withProofs (Page.proofSort H name) (weakened (extends_withSort fresh) (declared d.judgments)))
    (weakened (extends_withSort fresh) (claims H))

/-- What the checker derives, with the inferences of equality for its claims. -/
abbrev Accepts (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
    (q : Query (checkerJudgments d fresh) (checkerFrame d fresh B)) : Prop :=
  DerivesWith (checkerOf d fresh) (checkerFrame d fresh B) C
    (Laws.instances (tests := weakened (extends_withSort fresh) (claims H)) equality _) q

/-- **The checker accepts the sequent `q`**: it derives `q` with some proof of the conclusion, from a variable for the
proof of each hypothesis. -/
def Checked (C : GuardedPremises.Interpretation (checkerFrame d fresh B)) (q : Query (ParametricSource.relations d) B) :
    Prop :=
  (pageOf d).Accepted fresh (shownOf d) (spelling d) C equality q

/-- The same by the inferences of the checker alone, for a definition without equations. -/
def CheckedByInferences (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
    (q : Query (ParametricSource.relations d) B) : Prop :=
  (pageOf d).Accepted fresh (shownOf d) (spelling d) C (noLaws _) q

/-- The context `Γ`, with a variable for the proof of each hypothesis in front. -/
abbrev contextOf {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) : List (Ty (withSort H name) V) :=
  Page.proofVariables H name V (hs.map ((pageOf d).restated fresh (shownOf d) (spelling d))).length ++
    Γ.map (Ty.weaken (extends_withSort fresh))

/-- The hypotheses `hs`, each with its variable. -/
abbrev suppositions {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) :
    Facts (checkerJudgments d fresh) (checkerFrame d fresh B) (contextOf d fresh hs) :=
  assumed (Page.proofSort H name) (hs.map ((pageOf d).restated fresh (shownOf d) (spelling d)))

/-- The sequent `p : j` under the hypotheses `hs`, for a term `p` that may use the variables for their proofs, and a
declared judgment `j` of the definition. -/
abbrev proves {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ)
    (p : Term (ParameterTerms (CollectionSplices.extend ((pageOf d).vocabulary fresh (shownOf d) (spelling d)))
      (checkerFrame d fresh B)) (contextOf d fresh hs) ((Page.proofSort H name).at V)) (j : DeclaredAt d B Γ) :
    Query (checkerJudgments d fresh) (checkerFrame d fresh B) :=
  ⟨contextOf d fresh hs, suppositions d fresh hs,
    asked p (((pageOf d).declaredThere fresh (shownOf d) (spelling d) j).weaken (Page.proofVariables H name V _))⟩

/-- **For a declared judgment**: the checker accepts some proof of it. -/
theorem checked_stated_iff (C : GuardedPremises.Interpretation (checkerFrame d fresh B)) {Γ : List (Ty H V)}
    (hs : Facts (ParametricSource.relations d) B Γ) (j : DeclaredAt d B Γ) :
    Checked d fresh C ⟨Γ, hs, stated j⟩ ↔ ∃ p, Accepts d fresh C (proves d fresh hs p j) :=
  (pageOf d).accepted_plain_iff fresh (shownOf d) (spelling d) C hs j

/-- The same by the inferences of the checker by themselves. -/
theorem checkedByInferences_stated_iff (C : GuardedPremises.Interpretation (checkerFrame d fresh B)) {Γ : List (Ty H V)}
    (hs : Facts (ParametricSource.relations d) B Γ) (j : DeclaredAt d B Γ) :
    CheckedByInferences d fresh C ⟨Γ, hs, stated j⟩ ↔ ∃ p, DerivesWith (checkerOf d fresh) (checkerFrame d fresh B) C
      (Laws.instances (noLaws _) _) (proves d fresh hs p j) :=
  (pageOf d).accepted_plain_iff fresh (shownOf d) (spelling d) C hs j

end Judgments
end Checker

section Lines
set_option smartUnfolding false

variable {d : Declarations H} (fit : fits d = true) {V : Type} [DecidableEq V] {B : Frame (objects d V)}
  (C : GuardedPremises.Interpretation B) (A : ClosedJudgment (ParametricSource.relations d) B → Prop)
include fit

/-- **A library is a list of hypotheses**: with the lines `A` a definition derives a sequent exactly when it derives it
from finitely many of these lines. -/
theorem derivesWith_lines_iff {Γ : List (Ty H V)} {hs : Facts (ParametricSource.relations d) B Γ} {j} :
    DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ a ∈ used, A a) ∧
        DerivesWith (reconstructed d) B C EqualityLaw ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ := by
  rw [equality_instances]
  refine (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _).symm.trans
    (((pageOf d).derivesWith_lines_iff C equality A).trans ?_)
  exact exists_congr fun used => and_congr_right fun _ =>
    derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _

/-- **The same for the inferences of a definition by themselves.** -/
theorem derivesOf_lines_iff {Γ : List (Ty H V)} {hs : Facts (ParametricSource.relations d) B Γ} {j} :
    DerivesWith (reconstructed d) B C (Lines A) ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ a ∈ used, A a) ∧
        DerivesOf (reconstructed d) B C ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ := by
  have none : (noLaws (claims H)).instances (declared d.judgments) ⊔ Lines A = Lines A :=
    (congrArg (· ⊔ Lines A) noLaws_instances).trans (bot_sup_eq _)
  refine (Iff.of_eq (congrArg (fun I => DerivesWith (reconstructed d) B C I ⟨Γ, hs, j⟩) none)).symm.trans ?_
  refine (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _).symm.trans
    (((pageOf d).derivesWith_lines_iff C (noLaws _) A).trans ?_)
  refine exists_congr fun used => and_congr_right fun _ => ?_
  rw [noLaws_instances]
  exact (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _).trans (derivesWith_none (inferences d) C _)
end Lines

section Theorems
set_option smartUnfolding false

variable {d : Declarations H} (fit : fits d = true) (fresh : H name = none) {V : Type} [DecidableEq V] (a : Ty H V)
  {B : Frame (objects d V)} (C : GuardedPremises.Interpretation B)
  (C' : GuardedPremises.Interpretation (checkerFrame d fresh B)) (q : Query (ParametricSource.relations d) B)
include fit a

/-- **The computed checker checks the logic of a definition**: it accepts a sequent exactly when the definition derives
it. -/
theorem checked_iff : Checked d fresh C' q ↔ DerivesWith (reconstructed d) B C EqualityLaw q := by
  refine ((pageOf d).accepted_iff fresh (shownOf d) (spelling d) (C := C) C' a q).trans ?_
  rw [equality_instances]
  exact derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _

/-- **The same for the inferences of the definition by themselves.** This is the meaning of a definition that has no
equations and asks for none. -/
theorem checkedByInferences_iff : CheckedByInferences d fresh C' q ↔ DerivesOf (reconstructed d) B C q := by
  refine ((pageOf d).accepted_iff_of_laws fresh (shownOf d) (spelling d) (C := C) C' a
    Along.noLaws_along Along.noLaws_along noLaws_stable noLaws_stable q).trans ?_
  rw [noLaws_instances]
  exact (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _).trans (derivesWith_none (inferences d) C _)

/-- **The program of the checker evaluates `p : j` for some proof `p` exactly when the definition derives `j`.** -/
theorem runs_iff {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) (j : DeclaredAt d B Γ) :
    (∃ p tr, CallReturn.Evaluation
      (programWith (checkerOf d fresh) (checkerFrame d fresh B) C'
        (Laws.instances (tests := weakened (extends_withSort fresh) (claims H)) equality _))
      (.call (proves d fresh hs p j)) () tr) ↔
      DerivesWith (reconstructed d) B C EqualityLaw ⟨Γ, hs, stated j⟩ :=
  (exists_congr fun _ => executionWith_iff _ _ _ _ _).trans
    ((checked_stated_iff d fresh C' hs j).symm.trans (checked_iff fit fresh a C C' _))

/-! ### Theorems and developments -/

omit fit C in
/-- **A hypothesis with an accepted proof can be left out.** -/
theorem checked_cut {Γ : List (Ty H V)} {hs hs' : Facts (ParametricSource.relations d) B Γ} {j}
    (known : ∀ h ∈ hs', Checked d fresh C' ⟨Γ, hs, h⟩) (used : Checked d fresh C' ⟨Γ, hs', j⟩) :
    Checked d fresh C' ⟨Γ, hs, j⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  exact (pageOf d).accepted_cut C equality equality_stable
    (fun q => (pageOf d).accepted_iff fresh (shownOf d) (spelling d) (C := C) C' a q) known used

omit fit C in
/-- **The same for the inferences of the checker by themselves.** -/
theorem checkedByInferences_cut {Γ : List (Ty H V)} {hs hs' : Facts (ParametricSource.relations d) B Γ} {j}
    (known : ∀ h ∈ hs', CheckedByInferences d fresh C' ⟨Γ, hs, h⟩) (used : CheckedByInferences d fresh C' ⟨Γ, hs', j⟩) :
    CheckedByInferences d fresh C' ⟨Γ, hs, j⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  exact (pageOf d).accepted_cut C (noLaws _) noLaws_stable
    (fun q => (pageOf d).accepted_iff_of_laws fresh (shownOf d) (spelling d) (C := C) C' a Along.noLaws_along
      Along.noLaws_along noLaws_stable noLaws_stable q) known used

variable (A : ClosedJudgment (ParametricSource.relations d) B → Prop)

/-- **The checker does not change when a library grows.** Let a development add the lines `A` to a definition. Then a
sequent is derivable exactly when the checker of the definition accepts it from finitely many of these lines, with a
variable for the proof of each. -/
theorem checked_lines_iff {Γ : List (Ty H V)} {hs : Facts (ParametricSource.relations d) B Γ} {j} :
    (∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ a ∈ used, A a) ∧
      Checked d fresh C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩) ↔
        DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, j⟩ :=
  (exists_congr fun _ => and_congr_right fun _ => checked_iff fit fresh a C C' _).trans
    (derivesWith_lines_iff fit C A).symm

/-- **The same for the inferences of the definition by themselves.** -/
theorem checkedByInferences_lines_iff {Γ : List (Ty H V)} {hs : Facts (ParametricSource.relations d) B Γ} {j} :
    (∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ a ∈ used, A a) ∧
      CheckedByInferences d fresh C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩) ↔
        DerivesWith (reconstructed d) B C (Lines A) ⟨Γ, hs, j⟩ :=
  (exists_congr fun _ => and_congr_right fun _ => checkedByInferences_iff fit fresh a C C' _).trans
    (derivesOf_lines_iff fit C A).symm
end Theorems

/-- **A proof has one statement**, with variables for the proofs of the hypotheses. This needs no condition on the
definition. -/
theorem accepts_unique {d : Declarations H} (fresh : H name = none) {V : Type} [DecidableEq V]
    {B : Frame (objects d V)} {C : GuardedPremises.Interpretation (checkerFrame d fresh B)} {Γ : List (Ty H V)}
    {hs : Facts (ParametricSource.relations d) B Γ} {p j j'}
    (first : Accepts d fresh C ⟨_, suppositions d fresh hs, asked p j⟩)
    (second : Accepts d fresh C ⟨_, suppositions d fresh hs, asked p j'⟩) : j = j' :=
  (pageOf d).computed_unique fresh (shownOf d) (spelling d) (assumed_named _ _) first second

set_option smartUnfolding false in
/-- The same for proofs that are accepted by the inferences of the checker by themselves. -/
theorem acceptsByInferences_unique {d : Declarations H} (fresh : H name = none) {V : Type} [DecidableEq V]
    {B : Frame (objects d V)} {C : GuardedPremises.Interpretation (checkerFrame d fresh B)} {Γ : List (Ty H V)}
    {hs : Facts (ParametricSource.relations d) B Γ} {p j j'}
    (first : DerivesWith (checkerOf d fresh) (checkerFrame d fresh B) C (Laws.instances (noLaws _) _)
      ⟨_, suppositions d fresh hs, asked p j⟩)
    (second : DerivesWith (checkerOf d fresh) (checkerFrame d fresh B) C (Laws.instances (noLaws _) _)
      ⟨_, suppositions d fresh hs, asked p j'⟩) : j = j' :=
  (pageOf d).computed_unique fresh (shownOf d) (spelling d) (assumed_named _ _) first second

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
