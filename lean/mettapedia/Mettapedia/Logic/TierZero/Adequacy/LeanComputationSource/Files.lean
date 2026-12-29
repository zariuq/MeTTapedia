module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WaysBack
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ObservedPrograms
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Articles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Kernel
import all Init.Data.Repr

/-!
# What the witnessed kernel accepts, Lean's logic derives

`LeanComputation.module` extends the definition of the logic by judgments that compute. The following results
apply to `text`, the page carrying arithmetic witnesses at `BoundPower` and `BoundShift`. At these two sites
one must exhibit a result of the operation and an additive difference from the bound. Applying the results
to `sourceText` therefore requires justifying those witnesses.

* `derived_of_answered`: let the kernel be told what some names are declared to be, one declaration for each name, and
  let it answer a closed judgment of the logic. Then the logic derives this judgment from these declarations.
* `admitted_of_admits`: so if the kernel answers `admitted(p, S)` when it is told `issued(c, S')` for the declarations
  before, then the logic derives that the declaration `S` may be made after them.
* `checked_of_accepts`: if the kernel accepts all declarations of a file, one after the other, then the logic derives
  that the file is right, from nothing.

The kernel is the whole text of `Text.lean`: every inference of the page, and behind them the ones that say what the
judgments of the page mean. A program that has only the inferences of the page answers no more (`answers_of_page`). An
answer is any derivation from these inferences. So nothing depends on the order in which a program tries them, or on
where it stops, and nothing is said about whether it stops. Nothing is said about a file that is not accepted.

Two things are asked of a file: each name is declared once, and a declaration mentions only names that were declared
before. A reader of files has to make sure of both.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open ParametricSource (objects)
open CodedDerivations
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (name scheme policy Policy publishing issued admitted checked name_arity policy_arity)

namespace Files

/-! ## The way back -/

/-- All sort formers that the logic does not have go to the sort of the policies. -/
abbrev wayBack (V : Type) : Retraction extends_logic V := .onto extends_logic policy

theorem new_results : (text.constructors.drop 94).all (fun s => s.body.result.expr.isNew H) = true := by
  kernel_reflexivity

/-- Every operation that the logic does not have gives a term of a sort that the logic does not have. -/
theorem new_goes {V : Type} {o : Constructor.Operator (FamilyFormation.WrittenOut.Terms text.constructors) V}
    (new : (wayBack V).operator logic.withSplices o = none) : (wayBack V).back o.result = policy := by
  obtain ⟨i, τ, rfl, none⟩ := (wayBack V).operator_none new
  match i with
  | .inr s => exact (none (.inr s) rfl).elim
  | .inl ⟨k, bound⟩ =>
      by_cases old : k < 94
      · exact (none (.inl ⟨k, old⟩) rfl).elim
      · refine Retraction.onto_isNew extends_logic policy (List.all_eq_true.mp new_results (text.constructors[k]) ?_) τ
        refine List.mem_of_getElem? (i := k - 94) ?_
        rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt old)]
        exact List.getElem?_eq_getElem bound

/-! ## Answers about closed judgments -/

section Questions
variable {B : Frame (objects logicText Empty)}

/-- Every new operation goes to the policy `open`. -/
def newToOpen : Replacements logic.withSplices (wayBack Empty) B := fun _ new =>
  CommonABT.castSort (new_goes new).symm (Policy.term .open)

/-- The closed judgments and claims of the logic. -/
abbrev Closed (B : Frame (objects logicText Empty)) :=
  ClosedJudgment (JudgmentsWithProofs.table (declared logicText.judgments) (claims H)) B

/-- A closed judgment of the logic on the page of the kernel. -/
abbrev onPage (j : Closed B) :
    ClosedJudgment (JudgmentsWithProofs.table (declared text.judgments) (claims K)) (movedFrame logic.withSplices B) :=
  onKernel logic j

/-- **What the kernel is told**: some closed judgments of the logic. -/
abbrev told (A : Closed B → Prop) :
    Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) (movedFrame logic.withSplices B) → Prop :=
  closedSequents fun i => ∃ j, A j ∧ onPage j = i

/-- All side tests may report success. This gives no permission to
supply an object-level judgment, even under a local hypothesis. -/
abbrev inputs (A : Closed B → Prop) :
    Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) (movedFrame logic.withSplices B) → Prop :=
  told A ⊔ Report text

/-- The number of a judgment of the logic, or of a claim. -/
abbrev numberOf (j : Closed B) : Nat := CodedDerivations.numberOf formers (onPage j)

/-- The judgments of the logic hold as they are derived. -/
theorem logic_judgments : (List.range LogicRange.judgmentCount).all (fun i => levelSemantics.old i && Nat.beq (rankAt i) 0) = true := by
  kernel_reflexivity

/-- The claims have the numbers behind those of the judgments. No claim is asked below a motive. -/
theorem claims_apart (c : Judgments.Claim) : belowMotives (inNumbers.judgment (.inr c)) = false ∧
    aboutClaims (inNumbers.judgment (.inr c)) = true := by
  have large : aboutClaims (inNumbers.judgment (.inr c)) = true :=
    Nat.ble_eq.mpr (firstClaim_eq ▸ Nat.le_add_right text.judgments.length (claimNumber c))
  refine ⟨Bool.eq_false_iff.mpr fun is => ?_, large⟩
  rw [(belowMotives_plain is).2.1] at large
  exact Bool.false_ne_true large

set_option smartUnfolding false in
/-- The judgments of the logic are the first ones of the kernel, and the claims are the last ones. -/
theorem number_cases (j : Closed B) : numberOf j < LogicRange.judgmentCount ∨ aboutClaims (numberOf j) = true := by
  obtain ⟨⟨i | c, σ⟩, xs⟩ := j
  · have same : (onPage ⟨⟨.inl i, σ⟩, xs⟩).head.index = .inl (logic.heads.map i) :=
      congrArg Sum.inl (TableMap.judgmentAt_index _ _ _)
    exact .inl ((congrArg inNumbers.judgment same).trans_lt i.isLt)
  · exact .inr (claims_apart c).2

theorem firstFact_inside : firstFact ≤ text.rules.length := by
  exact Nat.ble_eq.mp (by kernel_reflexivity : Nat.ble firstFact text.rules.length = true)

set_option smartUnfolding false in
/-- **What Lean's kernel answers, Lean's logic derives.** The kernel is told the closed judgments `A`. Each of them is
`issued(c, S)`, which says that the name `c` is declared by the scheme `S`, and there is at most one for each name. If
the kernel answers the closed judgment `j` of the logic, then the logic derives `j` from `A`. Here `j` is any judgment
but `checked(p, t)`, and no claim such as `t == u`. The names in `B` are the constants of the judgments. There are
finitely many of them, and they stand in a list `M`.

The kernel may use even contradictory answers to side tests. The hints of a file,
such as the height of a definition, claim nothing. Here they are inferences without premises, so the kernel may use
every hint, true or not. -/
theorem derived_of_answered (M : Places B.Names) {A : Closed B → Prop} (lines : DeclaresOnce M (recordedLines logic A))
    {j : Closed B} (article : aboutArticles (numberOf j) = false) (claim : aboutClaims (numberOf j) = false)
    {C : GuardedPremises.Interpretation (movedFrame logic.withSplices B)} (C₀ : GuardedPremises.Interpretation B)
    (answered : Answers text C (inputs A) ⟨[], [], onPage j⟩) :
    DerivesWith (reconstructed logicText) B C₀ (EqualityLaw ⊔ Lines A) ⟨[], [], j⟩ := by
  have small := (number_cases j).resolve_right (by rw [claim]; exact Bool.false_ne_true)
  have known := List.all_eq_true.mp logic_judgments _ (List.mem_range.mpr small)
  rw [Bool.and_eq_true_iff] at known
  refine (answering lines).with_reports (E := logic) (F := formers) (rules := text.rules) (fun c => ?_) fits_logic
    (wayBack Empty) newToOpen C₀ known.1 (fun holds => ?_) answered
  · obtain ⟨other, large⟩ := claims_apart c
    exact ⟨other, fun w t states => .inr (.inl (by rw [states]; exact large))⟩
  · have states := statedBy_code inNumbers noParameters M (plain (tests := nothing K) (onKernel logic j))
    exact (Layers.holds_already states (Nat.eq_of_beq_eq_true known.2)).mp
      ((excepting_iff (T := Meaning lines) states claim _).mp
        ((excepting_iff (T := Excepting aboutClaims (Meaning lines)) states article _).mp holds))

/-- The inferences of the logic and of the kernel, without those behind them, which only say what the judgments of the
kernel mean. -/
abbrev pageRules : List (Scheme K ParametricDecode.Rule) := part text.rules (List.range firstFact)

/-- **The page of the kernel answers no more than the whole text**, and the same is true of any other part of the text.
So what follows is true of a program that has only some of the inferences. -/
theorem answers_of_page {C : GuardedPremises.Interpretation (movedFrame logic.withSplices B)} {A : Closed B → Prop}
    {q : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) (movedFrame logic.withSplices B)}
    (answered : Answers (withRules text pageRules) C (inputs A) q) : Answers text C (inputs A) q :=
  answers_of_part text_coded.1 (fun _ inside => (List.mem_range.mp inside).trans_le firstFact_inside) answered
end Questions

/-! ## Files -/

section
variable {N : Type}

/-- The names of what a file declares, as constants. -/
abbrev Names (N : Type) : Frame (objects logicText Empty) :=
  constants (CollectionSplices.extend (.ofList logicText.constructors)) (fun _ : N => ⟨"Name", name_arity⟩) Empty

/-- What a declaration says: a closed scheme, in which the names of declarations before it can stand. -/
abbrev Says (N : Type) := FamilyFormation.WrittenOut.T (Names N) [] scheme

set_option smartUnfolding false in
/-- **What is known of the declarations so far**: `issued(c, S)` for each name `c` with its scheme `S`. -/
def Issued (before : List (N × Says N)) : Closed (Names N) → Prop :=
  fun j => ∃ e ∈ before, issued (constant e.1) e.2 = j

set_option smartUnfolding false in
/-- The name that `issued(c, S)` declares, in numbers. -/
theorem declared_name (M : Places N) (e : N × Says N) :
    partAt [0] (codeJudgment (A := movedFrame logic.withSplices (Names N)) inNumbers noParameters M
      (plain (tests := nothing K) (onKernel logic (issued (constant e.1) e.2)))) =
        .node (HeadCode.unknown (M.number e.1)) .nil := by
  kernel_rfl

set_option smartUnfolding false in
/-- **If the names of a list are different, it declares each name once.** -/
theorem declaresOnce (M : Places N) {before : List (N × Says N)} (distinct : (before.map (·.1)).Nodup) :
    DeclaresOnce (B := movedFrame logic.withSplices (Names N)) M (recordedLines logic (Issued before)) where
  issues := by
    rintro _ ⟨_, ⟨e, _, rfl⟩, rfl⟩
    exact show (5 : Nat) = issuedNumber by decide +kernel
  once := by
    rintro _ _ ⟨_, ⟨e, mem, rfl⟩, rfl⟩ ⟨_, ⟨e', mem', rfl⟩, rfl⟩ same
    have name : e.1 = e'.1 := M.injective (by
      have both := (declared_name M e).symm.trans (same.trans (declared_name M e'))
      injection both with heads _
      injection heads)
    rw [List.inj_on_of_nodup_map distinct mem mem' name]

variable (C : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))

set_option smartUnfolding false in
/-- **The kernel answers that `S` may be declared** under the policy `p`, when it is told what was declared before. -/
def Admits (p : Policy) (before : List (N × Says N)) (S : Says N) : Prop :=
  Answers text C (inputs (Issued before)) ⟨[], [], onPage (admitted p.term S)⟩

variable {C}

set_option smartUnfolding false in
/-- **What the kernel admits, the logic admits**, if no name was declared twice before. -/
theorem admitted_of_admits (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N)) {p : Policy}
    {before : List (N × Says N)} (distinct : (before.map (·.1)).Nodup) {S : Says N} (admits : Admits C p before S) :
    DerivesWith (reconstructed logicText) (Names N) C₀ (EqualityLaw ⊔ Lines (Issued before))
      ⟨[], [], admitted p.term S⟩ :=
  derived_of_answered (B := Names N) M (declaresOnce M distinct) (j := admitted p.term S)
    (show aboutArticles 4 = false by decide +kernel) (show aboutClaims 4 = false by decide +kernel) C₀ admits

variable (C) [DecidableEq N]

/-- Accept the declarations of a file one after the other, using `check` for one declaration.
`before` are those that have a name so far.

* `publish c S` declares `S` under the name `c`. The name is new, and `S` mentions only names given before.
* `require S` asks that `S` may be declared, and does not declare it.

A file has no other steps for the kernel. -/
def AcceptsBy (p : Policy) (check : List (N × Says N) → Says N → Prop) :
    List (N × Says N) → List (publishing N p).Step → Prop
  | _, [] => True
  | before, .publish c S :: rest => (c ∉ before.map (·.1) ∧ (publishing N p).Over (before.map (·.1)) S) ∧
      check before S ∧ AcceptsBy p check ((c, S) :: before) rest
  | before, .require S :: rest => (publishing N p).Over (before.map (·.1)) S ∧
      check before S ∧ AcceptsBy p check before rest
  | _, .lemma _ :: _ => False

/-- Refining the test for one declaration suffices for arbitrary publication histories.
In particular, the test sees only the names issued before its step. -/
theorem AcceptsBy.mono {p : Policy} {a b : List (N × Says N) → Says N → Prop}
    (move : ∀ before S, a before S → b before S) :
    ∀ {steps : List (publishing N p).Step} {before : List (N × Says N)},
      AcceptsBy p a before steps → AcceptsBy p b before steps
  | [], _, _ => trivial
  | .publish _ _ :: _, _, ⟨named, first, others⟩ =>
    ⟨named, move _ _ first, AcceptsBy.mono move others⟩
  | .require _ :: _, _, ⟨named, first, others⟩ =>
    ⟨named, move _ _ first, AcceptsBy.mono move others⟩
  | .lemma _ :: _, _, no => no.elim

/-- Publication with the witnessed kernel as its admission test. -/
abbrev Accepts (p : Policy) := AcceptsBy p (Admits C p)

variable {C}

set_option smartUnfolding false in
/-- A session for the file accepts what the kernel accepts. -/
theorem session_accepts (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N)) {p : Policy} :
    ∀ {steps : List (publishing N p).Step} {before : List (N × Says N)}, (before.map (·.1)).Nodup →
      Accepts C p before steps →
        (publishing N p).Accepts (.equality _ _) (before.map (·.1)) (((publishing N p).facts before).map .closed) steps
  | [], _, _, _ => trivial
  | .publish c S :: _, before, distinct, ⟨named, first, others⟩ => ⟨named, cited distinct first,
      session_accepts M C₀ (before := (c, S) :: before) (List.nodup_cons.mpr ⟨named.1, distinct⟩) others⟩
  | .require _ :: _, _, distinct, ⟨named, first, others⟩ =>
      ⟨named, cited distinct first, session_accepts M C₀ distinct others⟩
  | .lemma _ :: _, _, _, no => no.elim
where
  cited {before : List (N × Says N)} (distinct : (before.map (·.1)).Nodup) {S : Says N} (admits : Admits C p before S) :
      (pageOf logicText).Cites (V := Empty) (.equality _ _) (((publishing N p).facts before).map .closed)
        ⟨[], [], (publishing N p).admitted S⟩ := by
    refine ((pageOf logicText).cites_closed _ _ _).mpr (((pageOf logicText).derivesBy_iff C₀ _).mpr
      ((derived_iff fits_logic C₀ _).mpr ?_))
    have same : Issued before = (· ∈ (publishing N p).facts before) := funext fun _ => propext List.mem_map.symm
    exact same ▸ admitted_of_admits M C₀ distinct admits

set_option smartUnfolding false in
/-- **If Lean's kernel accepts a file, then Lean's logic derives that the file is right**, from nothing: it derives
`checked(p, t)` for the policy `p`, for example for `Open`, where `t` is the article of the file. The article has bound
names in the place of the constants, and it mentions none of them. The kernel is the one of `derived_of_answered`. -/
theorem checked_of_accepts (M : Places N) (C₀ : GuardedPremises.Interpretation (Names N)) {p : Policy}
    {steps : List (publishing N p).Step} (accepts : Accepts C p [] steps) :
    (∀ c, New c ((publishing N p).articleOf steps)) ∧ DerivesWith (reconstructed logicText) (Names N) C₀ EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf steps)⟩ := by
  obtain ⟨closed, right⟩ := (publishing N p).run_derivable C₀
    (session_accepts M C₀ (before := []) List.nodup_nil accepts)
  exact ⟨closed, cast (congrArg (fun I => DerivesWith (inferences logicText) (Names N) C₀ I _) equality_instances.symm)
    ((derivesWith_split (inferences logicText) C₀ _ (ofClaims_of_fits fits_logic) _).mp right)⟩
end
end Files

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
