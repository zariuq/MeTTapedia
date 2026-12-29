module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UnseenValues
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationPermission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorLookup

/-!
# Checking a library with a choice of programs

Each question can use a different selection of inferences and a different
subset of the declarations already checked. The library may discard the
proof of a theorem between questions. The conclusion is about the original
article with its terms, in the logic read from the authored source.

Evaluation here is the mathematical call-return semantics of the translated
page. It makes no claim about a parser, a machine implementation, or the
time it takes to find an answer.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Execution

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open ParametricSource (objects)
open CodedDerivations
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (Policy publishing admitted checked)
open Files (Names Issued onPage inputs)
open UnseenValues (Alike AcceptsShort)

section Answer

variable {B : Frame (objects logicText Empty)}
  (C : GuardedPremises.Interpretation (movedFrame logic.withSplices B))

/-- The selected program contains no proof of its own correctness and
no definition from the subsequent interpretation of its judgments.
Every syntactic test may succeed. A positive conclusion must still
follow in the object logic. -/
def Returns (places : List Nat) (known : Files.Closed B → Prop) (j : Files.Closed B) : Prop :=
  Selection.Runs text C places (EqualityLaw ⊔ Told (inputs known)) ⟨[], [], onPage j⟩

/-- Only the requested inferences and the lines actually used need
to be available. Each inclusion is checked in the direction of reuse. -/
theorem answer {places : List Nat} (inside : ∀ i ∈ places, i < firstFact)
    {known library : Files.Closed B → Prop} (subset : ∀ j, known j → library j)
    {j : Files.Closed B} (ran : Returns C places known j) :
    Answers text C (inputs library) ⟨[], [], onPage j⟩ := by
  refine Selection.with_reports (k := text) (given := Files.told known) (observations := Report text)
    (library := Files.told library) text_coded.1 (fun i m => (inside i m).trans_le Files.firstFact_inside)
    ?_ (fun _ test => test) ran
  rintro _ ⟨v, ⟨u, mem, rfl⟩, rfl⟩
  exact ⟨_, ⟨u, subset u mem, rfl⟩, rfl⟩

/-- The logic derives every closed object judgment returned by a
selection. The input library must issue a single scheme per name. -/
theorem derives (M : Places B.Names) (C₀ : GuardedPremises.Interpretation B)
    {library known : Files.Closed B → Prop}
    (ordered : DeclaresOnce M (recordedLines logic library))
    (subset : ∀ j, known j → library j)
    {places : List Nat} (inside : ∀ i ∈ places, i < firstFact)
    {j : Files.Closed B} (object : aboutArticles (Files.numberOf j) = false)
    (judgment : aboutClaims (Files.numberOf j) = false)
    (ran : Returns C places known j) :
    DerivesWith (reconstructed logicText) B C₀ (EqualityLaw ⊔ Lines library) ⟨[], [], j⟩ :=
  Files.derived_of_answered M ordered object judgment C₀ (answer C inside subset ran)

end Answer

variable {N : Type} [DecidableEq N]
  (C : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))

/-- A positive answer records the portion of the theory that sufficed.
It is independent of the order in which the other names were added. -/
def Uses (p : Policy) (before : List (N × Files.Says N)) (S : Files.Says N) : Prop :=
  ∃ (places : List Nat) (used : List (N × Files.Says N)),
    (∀ i ∈ places, i < firstFact) ∧ (∀ e ∈ used, e ∈ before) ∧
    Returns C places (Issued used) (admitted p.term S)

omit [DecidableEq N] in
theorem Uses.reuse {p : Policy} {before after : List (N × Files.Says N)} {S : Files.Says N}
    (done : Uses C p before S) (keep : ∀ e ∈ before, e ∈ after) : Uses C p after S := by
  obtain ⟨places, used, within, available, ran⟩ := done
  exact ⟨places, used, within, fun e mem => keep e (available e mem), ran⟩

omit [DecidableEq N] in
theorem Uses.admits {p : Policy} {before : List (N × Files.Says N)} {S : Files.Says N}
    (done : Uses C p before S) : Files.Admits C p before S := by
  obtain ⟨places, used, within, available, ran⟩ := done
  refine answer C within ?_ ran
  rintro j ⟨e, mem, rfl⟩
  exact ⟨e, available e mem, rfl⟩

/-- A sequence of checked extensions. The declaration itself is always
checked before its short form becomes available. A requirement issues
nothing, and cannot be used as evidence in a later declaration. -/
inductive Checks (p : Policy) : List (N × Files.Says N) → List (publishing N p).Step → Prop
  | empty {before} : Checks p before []
  | publish {before : List (N × Files.Says N)} {c : N} {S keep : Files.Says N} {rest} :
      c ∉ before.map (·.1) → (publishing N p).Over (before.map (·.1)) (s := (publishing N p).entry) S →
      Uses C p before S → Alike S keep → Checks p ((c, keep) :: before) rest →
      Checks p before (.publish c S :: rest)
  | require {before : List (N × Files.Says N)} {S : Files.Says N} {rest} :
      (publishing N p).Over (before.map (·.1)) (s := (publishing N p).entry) S → Uses C p before S →
      Checks p before rest → Checks p before (.require S :: rest)

theorem Checks.short {p : Policy} {before : List (N × Files.Says N)} {steps : List (publishing N p).Step}
    (done : Checks C p before steps) : AcceptsShort C p before steps := by
  induction done with
  | empty => trivial
  | publish fresh ready ran alike _ ih => exact ⟨⟨fresh, ready⟩, ran.admits C, _, alike, ih⟩
  | require ready ran _ ih => exact ⟨ready, ran.admits C, ih⟩

theorem article (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N)) {p : Policy}
    {steps : List (publishing N p).Step} (done : Checks C p [] steps) :
    (∀ c, New c ((publishing N p).articleOf steps)) ∧ DerivesWith (reconstructed logicText) (Names N) C₀ EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf steps)⟩ :=
  UnseenValues.checked_of_short M C₀ (done.short C)

/-- Rechecking an earlier declaration does not license a second
publication of the same name. -/
theorem name_conflict {p : Policy} {before : List (N × Files.Says N)} {steps : List (publishing N p).Step}
    {c : N} (used : c ∈ before.map (·.1)) (S : Files.Says N) :
    ¬ Checks C p before (.publish c S :: steps) := by
  intro result
  cases result with
  | publish fresh => exact fresh used


/-! ## Exact observations through the selected program -/

open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open FamilyFormation.WrittenOut (T)

section Observations

variable {before : List (N × Files.Says N)} {known : Files.Closed (Names N) → Prop}
  (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N))
  (distinct : (before.map (·.1)).Nodup) (subset : ∀ j, known j → Issued before j)
  {places : List Nat} (inside : ∀ i ∈ places, i < firstFact)

omit [DecidableEq N] in
theorem issued_separate {j : Files.Closed (Names N)} (line : Issued before j) :
    LevelAgreement.separate j ∧ QuotientAgreement.separate j := by
  obtain ⟨entry, _, rfl⟩ := line
  exact ⟨show (5 : Nat) ≠ equalAt by decide +kernel,
    show (5 : Nat) ≠ QuotientAgreement.place by decide +kernel⟩

include C₀ distinct subset inside in
omit [DecidableEq N] in
/-- A successful comparison from any program selection in a declaration
environment is a semantic equality for the closed universe expressions. -/
theorem equal_levels {l m : VLevel} (left : l.WF 0) (right : m.WF 0)
    (ran : Returns C places known (LevelAgreement.goal (B := Names N) noParameters M [] 0 l m)) :
    l ≈ m := by
  have proof := derives C M C₀ (Files.declaresOnce M distinct) subset inside
    (j := LevelAgreement.goal (B := Names N) noParameters M [] 0 l m)
    (show aboutArticles equalAt = false by decide +kernel) (show aboutClaims equalAt = false by decide +kernel) ran
  exact (LevelAgreement.derives_iff noParameters M C₀ (A := Issued before)
    (fun _ line => (issued_separate line).1) [] (hs := []) (fun _ no => nomatch no) left right).mp proof

include M C₀ distinct subset inside in
omit [DecidableEq N] in
/-- In particular, even an incomplete strategy cannot return the level
of a quotient from the wrong revision. The answer is the required syntax. -/
theorem quotient_level (v : Revision) (f : Nat → T (Names N) [] LevelAgreement.lvl)
    (l : VLevel) (out : T (Names N) [] LevelAgreement.lvl)
    (ran : Returns C places known (QuotientAgreement.asks v (LevelAgreement.encode f l) out)) :
    out = LevelAgreement.encode f (v.quotSort l) := by
  have proof := derives C M C₀ (Files.declaresOnce M distinct) subset inside
    (j := QuotientAgreement.asks v (LevelAgreement.encode f l) out)
    (show aboutArticles QuotientAgreement.place = false by decide +kernel)
    (show aboutClaims QuotientAgreement.place = false by decide +kernel) ran
  exact (QuotientAgreement.specification noParameters M C₀ (A := Issued before)
    (fun _ line => (issued_separate line).2) (hs := []) (fun _ no => nomatch no) v f l out).mp proof

include M C₀ distinct subset inside in
omit [DecidableEq N] in
/-- A side test cannot re-enable a recursor. The family at the major
premise must have the capability recorded by the chosen revision. -/
theorem equation_enabled (t : Revision.Theory) (df : Mettapedia.Languages.Lean.Spec.Equation) (n : Lean.Name) (a : Features)
    (present : t.revision = .v438 → t.index n = some a)
    (compatible : a.impredicative = true → a.large = false)
    (ran : Returns C places known (EquationPermission.ask (EquationPermission.policy t.revision a))) :
    t.enabled df (EquationPermission.origin t.revision n) := by
  have proof := derives C M C₀ (Files.declaresOnce M distinct) subset inside
    (j := EquationPermission.ask (EquationPermission.policy t.revision a))
    (show aboutArticles EquationPermission.place = false by decide +kernel)
    (show aboutClaims EquationPermission.place = false by decide +kernel) ran
  refine (EquationPermission.enabled_iff noParameters M C₀ (A := Issued before) ?_
    (hs := []) (by simp) t df n a present compatible).mp proof
  rintro _ ⟨e, _, rfl⟩
  exact show (5 : Nat) ≠ EquationPermission.place by decide +kernel

include M C₀ distinct subset inside in
omit [DecidableEq N] in
/-- A negative control. Even a program offered every test result
cannot justify computation using K alone. -/
theorem no_small_k :
    ¬ Returns C places known (EquationPermission.ask
      (EquationPermission.policy .v438 ⟨false, false, false, true, false⟩)) := by
  intro ran
  have proof := derives C M C₀ (Files.declaresOnce M distinct) subset inside
    (j := EquationPermission.ask (EquationPermission.policy .v438 ⟨false, false, false, true, false⟩))
    (show aboutArticles EquationPermission.place = false by decide +kernel)
    (show aboutClaims EquationPermission.place = false by decide +kernel) ran
  refine (EquationPermission.controls noParameters M C₀ (A := Issued before) ?_
    (hs := []) (by simp)).2.2.2 proof
  rintro _ ⟨e, _, rfl⟩
  exact show (5 : Nat) ≠ EquationPermission.place by decide +kernel

include M C₀ distinct subset inside in
omit [DecidableEq N] in
open ConstructorLookup in
/-- The selected program may use distinct subsets for the two questions.
If both answers are returned, the position names an original family of
the specification and the reported type is the one at that position. -/
theorem constructor_at (d : InductDecl) (marks : Nat → Option Bool)
    (write : Mettapedia.Languages.Lean.Spec.Expr → ExprT (Names N) [])
    (k i : Nat) (rest : SeqT (Names N) []) (a : ExprT (Names N) [])
    {second : List Nat} (valid : ∀ j ∈ second, j < firstFact)
    (skipped : Returns C places known (after (index k) (tableOfRows (rows d marks write)) rest))
    (picked : Returns C second known (nth (index i) rest a)) :
    k < d.norig ∧ ∃ t c, d.types[k]? = some t ∧ t.ctors[i]? = some c ∧ write (d.ctorType k c) = a := by
  have suffix := derives C M C₀ (Files.declaresOnce M distinct) subset inside
    (j := after (index k) (tableOfRows (rows d marks write)) rest)
    (show aboutArticles afterId = false by decide +kernel)
    (show aboutClaims afterId = false by decide +kernel) skipped
  have field := derives C M C₀ (Files.declaresOnce M distinct) subset valid
    (j := nth (index i) rest a)
    (show aboutArticles nthId = false by decide +kernel)
    (show aboutClaims nthId = false by decide +kernel) picked
  refine (specification noParameters M C₀ (A := Issued before) ?_ (hs := []) (by simp)
    d marks write k i a).mp ⟨rest, suffix, field⟩
  rintro _ ⟨e, _, rfl⟩
  exact show chosen (5 : Nat) = false by decide +kernel

end Observations

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Execution
