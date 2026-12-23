module

public import Mettapedia.GSLT.Dedukti.LeanMinus
public import Mettapedia.Logic.TierZero.Adequacy.SystemCheckers

/-!
# Dedukti with every signature

A user of Dedukti declares constants, defines some of them, and adds rewrite rules. None of this has to be written on a
page, and the checker that is computed from the page needs nothing more for it. Each declaration is a closed judgment
(`Line`), and a proof uses finitely many of them:

* a constant `c` of the type `A` is the line `c ∈ A`;
* a constant `c` that is defined by `t` has also the line `c == t`;
* a rewrite rule `l ⟶ r` with `n` pattern variables is the line `λx₁. … λxₙ. l == λx₁. … λxₙ. r`.

The pattern variables of a rule are unknowns, for which any terms can be put. They become bound variables here because
the logic has `λ` and β: applied to `n` terms, the two abstractions give the instance of the rule
(`equal_of_abstracted`), and equality below `λ` gives them back from the instances (`abstracted_equal`). The
abstractions are written over `Type`. Any other term would do in its place, because `==` compares terms whether they are
typed or not.

* `typed_iff_checked`: for every signature, a term has a type modulo the signature exactly when the checker computed
  from the page of Dedukti accepts a proof of `t ∈ A` from finitely many lines of the signature.
  `convertible_iff_checked` says the same for `l == r`, and `derives_iff_checked` for every sequent of the page. Without
  rewrite rules this is LF with definitions.
* `SimpleTypes.typed_library_iff_checked`, `SimpleTypes.convertible_library_iff_checked`: the same for the page
  `SimpleTypeTheory` and every signature that extends simple type theory, for example with declarations behind its own
  (`extends_append`). The page has the nine constants and the four rewrite rules already, so the lines are only what the
  signature adds.

The theorems about typing have a second form for the checker whose proofs show their conversions (`…InSteps`).

The types and the definitions of a signature are closed terms. Nothing else is asked: what is given as the type of a
constant may be no type, a definition need not have the type of its constant, and the rewrite rules need not be
confluent or terminating. Whether Dedukti accepts a signature is not a question here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx Sig)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (equation Instances Equality EqualityLaw DerivesWith)
open JudgmentsWithProofs (ClosedJudgment Lines everywhere checkerFrame Checked checked_lines_iff
  stepFrame CheckedInSteps checkedInSteps_lines_iff)

variable {V : Type}

/-! ## Closed terms on the page -/

/-- A closed term as an expression of the page. -/
abbrev closedTerm (t : LF.Term) : T (names (V := V)) [] expr := encode (variableAt []) t

theorem rename_encode {Γ Δ : List (Ty H V)} (r : ∀ s : Ty H V, Var Γ s → Var Δ s) (κ : Choice Γ) (t : LF.Term) :
    rename (S := ParametricSource.ParameterTerms Terms names) r (encode κ t) =
      encode (fun i => rename (S := ParametricSource.ParameterTerms Terms names) r (κ i)) t :=
  (bind_var_eq_rename r _).symm.trans ((bind_encode t _ κ).trans
    (congrArg (encode · t)
      (funext fun i => bind_var_eq_rename (S := ParametricSource.ParameterTerms Terms names) r (κ i))))

/-- It is written in the same way in every context. -/
theorem rename_closedTerm {Γ : List (Ty H V)} {t : LF.Term} (closed : LF.WellScoped 0 t)
    (r : ∀ s : Ty H V, Var [] s → Var Γ s) (κ : Choice Γ) :
    rename (S := ParametricSource.ParameterTerms Terms names) r (closedTerm t) = encode κ t :=
  (rename_encode r _ t).trans (encode_congr closed fun _ impossible => absurd impossible (Nat.not_lt_zero _))

theorem everywhere_typed {Γ : List (Ty H V)} (c : String) {A : LF.Term} (closed : LF.WellScoped 0 A) (κ : Choice Γ) :
    everywhere Γ (typed (constant c) (closedTerm A)) = typed (constant c) (encode κ A) :=
  congrArg (typed (constant c)) (rename_closedTerm closed _ κ)

theorem everywhere_definition {Γ : List (Ty H V)} (c : String) {t : LF.Term} (closed : LF.WellScoped 0 t)
    (κ : Choice Γ) : everywhere Γ (equation (js := judgments) (constant c) (closedTerm t)) =
      equation (js := judgments) (constant c) (encode κ t) :=
  congrArg (equation (js := judgments) (constant c)) (rename_closedTerm closed _ κ)

theorem everywhere_equation {Γ : List (Ty H V)} {l r : LF.Term} (left : LF.WellScoped 0 l) (right : LF.WellScoped 0 r)
    (κ : Choice Γ) : everywhere Γ (equation (js := judgments) (closedTerm l) (closedTerm r)) =
      equation (js := judgments) (encode κ l) (encode κ r) :=
  congrArg₂ (equation (js := judgments)) (rename_closedTerm left _ κ) (rename_closedTerm right _ κ)

/-! ## A rewrite rule is a closed equation -/

/-- `λx:Type. … λx:Type. t`, with `n` abstractions. -/
def abstracted : Nat → LF.Term → LF.Term
  | 0, t => t
  | n + 1, t => abstracted n (.lam (.srt .type) t)

theorem abstracted_closed : ∀ {n : Nat} {t : LF.Term}, LF.WellScoped n t → LF.WellScoped 0 (abstracted n t)
  | 0, _, h => h
  | n + 1, t, h => abstracted_closed (n := n) (t := .lam (.srt .type) t) (.lam .srt h)

/-- Every term is in scope behind enough variables. -/
theorem exists_scope : ∀ t : LF.Term, ∃ n, LF.WellScoped n t
  | .var i => ⟨i + 1, .var (Nat.lt_succ_self i)⟩
  | .con _ => ⟨0, .con⟩
  | .srt _ => ⟨0, .srt⟩
  | .pi A P => by
    obtain ⟨n, h⟩ := exists_scope A
    obtain ⟨m, k⟩ := exists_scope P
    exact ⟨max n m, .pi (h.mono (Nat.le_max_left n m)) (k.mono (Nat.le_succ_of_le (Nat.le_max_right n m)))⟩
  | .lam A t => by
    obtain ⟨n, h⟩ := exists_scope A
    obtain ⟨m, k⟩ := exists_scope t
    exact ⟨max n m, .lam (h.mono (Nat.le_max_left n m)) (k.mono (Nat.le_succ_of_le (Nat.le_max_right n m)))⟩
  | .app f a => by
    obtain ⟨n, h⟩ := exists_scope f
    obtain ⟨m, k⟩ := exists_scope a
    exact ⟨max n m, .app (h.mono (Nat.le_max_left n m)) (k.mono (Nat.le_max_right n m))⟩

/-- The body of an abstraction, at the expression `κ 0`. -/
theorem inst_bound {Γ : List (Ty H V)} (κ : Choice Γ) (t : LF.Term) :
    inst (S := ParametricSource.ParameterTerms Terms names) (encode (Choice.bound fun i => κ (i + 1)) t) (κ 0) =
      encode κ t := by
  refine (bind_encode t _ _).trans (congrArg (encode · t) (funext fun i => ?_))
  cases i with
  | zero => rfl
  | succ i => exact inst_weaken (κ (i + 1)) (κ 0)

section
variable {D : Query Judged (names (V := V)) → Prop} (closed : Closed D) (equality : Equality (js := judgments) D)
include equality

/-- **If the two sides of a rule are equal at all expressions, then the abstractions are equal.** -/
theorem abstracted_equal : ∀ (n : Nat) {l r : LF.Term}, (∀ {Γ : List (Ty H V)} (hs : Facts Judged names Γ)
      (κ : Choice Γ), D ⟨Γ, hs, equation (js := judgments) (encode κ l) (encode κ r)⟩) →
    ∀ {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (κ : Choice Γ),
      D ⟨Γ, hs, equation (js := judgments) (encode κ (abstracted n l)) (encode κ (abstracted n r))⟩
  | 0, _, _, all => all
  | n + 1, _, _, all => abstracted_equal n fun _ κ => Lam_equal equality (equality.refl _ _) (all _ κ.bound)

include closed

/-- **If the abstractions are equal, then the two sides of the rule are equal at all expressions.** The first `n`
indices are the pattern variables, and `κ` chooses an expression for each. -/
theorem equal_of_abstracted : ∀ (n : Nat) {l r : LF.Term} {Γ : List (Ty H V)} {hs : Facts Judged names Γ}
    (κ : Choice Γ), D ⟨Γ, hs, equation (js := judgments) (encode (fun i => κ (i + n)) (abstracted n l))
      (encode (fun i => κ (i + n)) (abstracted n r))⟩ →
        D ⟨Γ, hs, equation (js := judgments) (encode κ l) (encode κ r)⟩
  | 0, _, _, _, _, _, h => h
  | n + 1, l, r, Γ, hs, κ, h => by
    have functions := equal_of_abstracted n (l := .lam (.srt .type) l) (r := .lam (.srt .type) r)
      (fun i => κ (i + 1)) h
    have applied := App_equal equality functions (equality.refl hs (κ 0))
    have left := closed.beta hs (sort type) (encode (Choice.bound fun i => κ (i + 1)) l) (κ 0)
    have right := closed.beta hs (sort type) (encode (Choice.bound fun i => κ (i + 1)) r) (κ 0)
    rw [inst_bound] at left right
    exact equality.trans (equality.symm left) (equality.trans applied right)
end

/-! ## The lines of a signature -/

/-- **What a signature says, in closed judgments**: the type of each constant, the equation between a defined constant
and its definition, and for each rewrite rule the equation between the abstractions of its two sides. A rule without
pattern variables is the equation between the sides themselves. -/
inductive Line (Θ : Theory) : ClosedJudgment Judged (names (V := V)) → Prop
  | constant {c : String} {A : LF.Term} : Θ.constType c = some A → Line Θ (typed (constant c) (closedTerm A))
  | definition {c : String} {t : LF.Term} : Θ.body c = some t →
      Line Θ (equation (js := judgments) (constant c) (closedTerm t))
  | rule {r : RewriteRule} {n : Nat} : Θ.rule r → LF.WellScoped n r.lhs → LF.WellScoped n r.rhs →
      Line Θ (equation (js := judgments) (closedTerm (abstracted n r.lhs)) (closedTerm (abstracted n r.rhs)))

section
variable {Θ : Theory} (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
include bodies types

/-- **A signature is the set of its lines**, for sequents that are closed under the page and equality. -/
theorem declared_iff_lines {D : Query Judged (names (V := V)) → Prop} (closed : Closed D)
    (equality : Equality (js := judgments) D) :
    Instances.Holds (Declared Θ) D ↔ Instances.Holds (Lines (Line Θ)) D := by
  constructor
  · rintro declared _ _ ⟨hs, line⟩ -
    cases line with
    | constant found =>
      rw [everywhere_typed _ (types _ _ found) fun _ => sort type]
      exact declared _ _ (.constant hs _ found) (by simp)
    | definition found =>
      rw [everywhere_definition _ (bodies _ _ found) fun _ => sort type]
      exact declared _ _ (.definition hs _ found) (by simp)
    | rule member left right =>
      rw [everywhere_equation (abstracted_closed left) (abstracted_closed right) fun _ => sort type]
      exact abstracted_equal equality _ (fun hs κ => declared _ _ (.rule hs κ member) (by simp)) hs _
  · rintro lines _ _ (⟨hs, κ, found⟩ | ⟨hs, κ, found⟩ | @⟨_, hs, κ, r, member⟩) -
    · exact everywhere_typed _ (types _ _ found) κ ▸ lines _ _ (.line hs (.constant found)) (by simp)
    · exact everywhere_definition _ (bodies _ _ found) κ ▸ lines _ _ (.line hs (.definition found)) (by simp)
    · obtain ⟨n, left⟩ := exists_scope r.lhs
      obtain ⟨m, right⟩ := exists_scope r.rhs
      have left := left.mono (Nat.le_max_left n m)
      have right := right.mono (Nat.le_max_right n m)
      refine equal_of_abstracted closed equality (max n m) κ ?_
      exact everywhere_equation (abstracted_closed left) (abstracted_closed right) (fun i => κ (i + max n m)) ▸
        lines _ _ (.line hs (.rule member left right)) (by simp)

/-! ## The checker of Dedukti's page -/

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))

/-- The page derives the same with a signature and with its lines. -/
theorem derives_iff_lines (q : Query Judged (names (V := V))) : Derives Θ C q ↔
    DerivesWith (FamilyFormation.reconstructed signature) names C (EqualityLaw ⊔ Lines (Line Θ)) q := by
  refine (derives_iff _ q).trans (Iff.trans ?_ (derives_iff _ q).symm)
  refine forall_congr' fun D => forall_congr' fun closed => ?_
  refine imp_congr_left ((Instances.holds_sup _ _ _).trans (Iff.trans ?_ (Instances.holds_sup _ _ _).symm))
  exact and_congr_right fun equality =>
    declared_iff_lines bodies types closed ((FamilyFormation.equality_iff _).mp equality)

section
variable (C' : GuardedPremises.Interpretation (checkerFrame signature SimpleTypes.no_proofs (names (V := V))))
include C

/-- **The checker of Dedukti's page serves every signature.** What the page derives with a signature is what the checker
accepts from finitely many lines of the signature. -/
theorem derives_iff_checked {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (j : J names Γ) :
    Derives Θ C ⟨Γ, hs, j⟩ ↔ ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line Θ a) ∧
      Checked signature SimpleTypes.no_proofs C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ :=
  (derives_iff_lines bodies types C _).trans
    (checked_lines_iff core_fits SimpleTypes.no_proofs expr C C' (Line Θ)).symm

variable {Δ : Ctx} (context : InScope Δ)
include context

/-- **The λΠ-calculus modulo rewriting, for every signature.** A term has a type modulo the signature exactly when the
checker computed from the page accepts a proof of `t ∈ A` from finitely many lines of the signature. -/
theorem typed_iff_checked {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo Θ Δ t A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line Θ a) ∧
        Checked signature SimpleTypes.no_proofs C' ⟨scopeOf Δ, hypotheses Δ ++ used.map (everywhere (scopeOf Δ)),
          typed (encode (variableAt Δ) t) (encode (variableAt Δ) A)⟩ :=
  (agreement C bodies types context term type).symm.trans (derives_iff_checked bodies types C C' _ _)

/-- **The same for convertible terms.** -/
theorem convertible_iff_checked {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r) :
    Conv Θ l r ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line Θ a) ∧
        Checked signature SimpleTypes.no_proofs C' ⟨scopeOf Δ, hypotheses Δ ++ used.map (everywhere (scopeOf Δ)),
          equation (encode (variableAt Δ) l) (encode (variableAt Δ) r)⟩ :=
  (agreement_equal C bodies types context left right).symm.trans (derives_iff_checked bodies types C C' _ _)
end

section
variable (C' : GuardedPremises.Interpretation (stepFrame signature SimpleTypes.no_proofs (names (V := V))))
include C

/-- **The same for the checker whose proofs show their conversions**: each use of β, of a definition or of a rewrite
rule. -/
theorem derives_iff_checkedInSteps {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (j : J names Γ) :
    Derives Θ C ⟨Γ, hs, j⟩ ↔ ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line Θ a) ∧
      CheckedInSteps signature SimpleTypes.no_proofs C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ :=
  (derives_iff_lines bodies types C _).trans
    (checkedInSteps_lines_iff core_fits SimpleTypes.no_proofs expr (fun _ => rfl) C C' (Line Θ)).symm

theorem typed_iff_checkedInSteps {Δ : Ctx} (context : InScope Δ) {t A : LF.Term} (term : LF.WellScoped Δ.length t)
    (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo Θ Δ t A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line Θ a) ∧
        CheckedInSteps signature SimpleTypes.no_proofs C'
          ⟨scopeOf Δ, hypotheses Δ ++ used.map (everywhere (scopeOf Δ)),
            typed (encode (variableAt Δ) t) (encode (variableAt Δ) A)⟩ :=
  (agreement C bodies types context term type).symm.trans (derives_iff_checkedInSteps bodies types C C' _ _)
end
end
end

/-- More declarations behind those of a signature extend it, and so do more rewrite rules. -/
theorem extends_append (signature more : Sig) {rules further : List RewriteRule} (kept : rules ⊆ further) :
    (Theory.ofSig signature rules).Extends (Theory.ofSig (signature ++ more) further) where
  constType c _ found := (Mettapedia.GSLT.Dedukti.LeanMinus.lookupType_append signature more c).trans
    ((congrArg (Option.or · _) found).trans rfl)
  body c _ found := (Mettapedia.GSLT.Dedukti.LeanMinus.lookupBody_append signature more c).trans
    ((congrArg (Option.or · _) found).trans rfl)
  rule _ member := kept member

/-- A smaller signature says less. -/
theorem declared_mono {small large : Theory} (contained : small.Extends large)
    {D : Query Judged (names (V := V)) → Prop} (declared : Instances.Holds (Declared large) D) :
    Instances.Holds (Declared small) D := by
  rintro _ _ (⟨hs, κ, found⟩ | ⟨hs, κ, found⟩ | @⟨_, hs, κ, r, member⟩) -
  · exact declared _ _ (.constant hs κ (contained.constType _ _ found)) (by simp)
  · exact declared _ _ (.definition hs κ (contained.body _ _ found)) (by simp)
  · exact declared _ _ (.rule hs κ (contained.rule _ member)) (by simp)

/-! ## Simple type theory with every signature -/

namespace SimpleTypes

/-- A closed term as an expression of the page `SimpleTypeTheory`. -/
abbrev closedTerm (t : LF.Term) : T (names (V := V) String) [] expr := encode some (variableAt []) t

/-- **What a signature says beyond simple type theory, in closed judgments.** Simple type theory itself has no
definitions. -/
inductive Line (Θ : Theory) : ClosedJudgment Judged (names (V := V) String) → Prop
  | constant {c : String} {A : LF.Term} : Θ.constType c = some A → simpleTypes.constType c = none →
      Line Θ (typed (constant some c) (closedTerm A))
  | definition {c : String} {t : LF.Term} : Θ.body c = some t →
      Line Θ (equation (js := judgments) (constant some c) (closedTerm t))
  | rule {r : RewriteRule} {n : Nat} : Θ.rule r → ¬ simpleTypes.rule r → LF.WellScoped n r.lhs →
      LF.WellScoped n r.rhs →
        Line Θ (equation (js := judgments) (closedTerm (abstracted n r.lhs)) (closedTerm (abstracted n r.rhs)))

/-- With other symbols, too, a closed judgment is the same in every context. -/
theorem Symbols.judgment_everywhere {K : Parametric.Sorts} {cs cs' : Schemes K Constructor} {rs : Schemes K Relation}
    {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature cs' V)} (f : Symbols B B')
    (Γ : List (Ty K V)) (j : ClosedJudgment rs B) :
    f.judgment (everywhere Γ j) = everywhere Γ (f.judgment j) :=
  congrArg (HypotheticalJudgments.JudgmentAt.mk j.head) ((f.args_rename _ j.arguments).trans
    (congrArg (fun r => renameArgs (S := ParametricSource.ParameterTerms cs' B') r (f.args j.arguments))
      (funext fun _ => funext fun v => nomatch v)))

variable {Θ : Theory}

/-- A line, written with the symbols of the core, is a line of the core. -/
theorem line_toCore {j : ClosedJudgment Judged (names (V := V) String)} (line : Line Θ j) :
    DeduktiLogicSource.Line Θ ((toCore id).judgment j) := by
  have constant (c : String) : (toCore id).term (SimpleTypes.constant (V := V) (Γ := []) some c) =
      DeduktiLogicSource.constant c := toCore_constant (.inr rfl)
  have term (t : LF.Term) : (toCore id).term (closedTerm (V := V) t) = DeduktiLogicSource.closedTerm t :=
    toCore_written (over_written t)
  cases line with
  | constant found _ =>
    exact (congrArg (DeduktiLogicSource.Line Θ) (congrArg₂ DeduktiLogicSource.typed (constant _) (term _))).mpr
      (.constant found)
  | definition found =>
    exact (congrArg (DeduktiLogicSource.Line Θ) (congrArg₂ (equation (js := DeduktiLogicSource.judgments))
      (constant _) (term _))).mpr (.definition found)
  | rule member _ left right =>
    exact (congrArg (DeduktiLogicSource.Line Θ) (congrArg₂ (equation (js := DeduktiLogicSource.judgments))
      (term _) (term _))).mpr (.rule member left right)

/-- A line of the core belongs to simple type theory, or it is a line here. -/
theorem line_fromCore (extended : simpleTypes.Extends Θ)
    {j : ClosedJudgment DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))}
    (line : DeduktiLogicSource.Line Θ j) :
    DeduktiLogicSource.Line simpleTypes j ∨ Line Θ ((fromCore some).judgment j) := by
  have constant (c : String) : (fromCore some).term (DeduktiLogicSource.constant (V := V) (Γ := []) c) =
      SimpleTypes.constant some c := fromCore_constant c
  have term (t : LF.Term) : (fromCore some).term (DeduktiLogicSource.closedTerm (V := V) t) =
      closedTerm t := fromCore_written [] t
  cases line with
  | @constant c A found =>
    cases known : simpleTypes.constType c with
    | some A' =>
      obtain rfl : A' = A := Option.some.inj ((extended.constType _ _ known).symm.trans found)
      exact .inl (.constant known)
    | none => exact .inr ((congrArg (Line Θ) (congrArg₂ typed (constant c) (term A))).mpr (.constant found known))
  | @definition c t found =>
    exact .inr ((congrArg (Line Θ) (congrArg₂ (equation (js := judgments)) (constant c) (term t))).mpr
      (.definition found))
  | @rule r n member left right =>
    by_cases known : simpleTypes.rule r
    · exact .inl (.rule known left right)
    · exact .inr ((congrArg (Line Θ) (congrArg₂ (equation (js := judgments)) (term _) (term _))).mpr
        (.rule member known left right))

/-- What the page derives together with the lines of a signature. -/
abbrev DerivesWithLines (Θ : Theory) [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String)) :=
  DerivesWith (FamilyFormation.reconstructed signature) (names String) C (EqualityLaw ⊔ Lines (Line Θ))

section
variable [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V) String)}
  {C' : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))}
  (extended : simpleTypes.Extends Θ) (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
include extended bodies types

/-- A derivation with the lines is one of the core with the signature. -/
theorem lines_toCore {q : Query Judged (names (V := V) String)} (h : DerivesWithLines Θ C q) :
    DeduktiLogicSource.Derives Θ C' ((toCore id).sequent q) := by
  obtain ⟨closed, equality, declared⟩ := DeduktiLogicSource.derives_all C' Θ
  have lines := (declared_iff_lines bodies types closed equality).mp declared
  refine (derives_iff _ q).mp h _ (closed_toCore id closed (declared_mono extended declared))
    ((Instances.holds_sup _ _ _).mpr ⟨(FamilyFormation.equality_iff _).mpr ((toCore id).equality equality), ?_⟩)
  rintro _ _ ⟨hs, line⟩ -
  exact (congrArg (fun j => DeduktiLogicSource.Derives Θ C' ⟨_, (toCore id).facts hs, j⟩)
    (Symbols.judgment_everywhere (toCore id) _ _)).mpr (lines _ _ (.line _ (line_toCore line)) (by simp))

/-- A derivation of the core with the signature is one with the lines. -/
theorem lines_fromCore {q : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))}
    (h : DeduktiLogicSource.Derives Θ C' q) : DerivesWithLines Θ C ((fromCore some).sequent q) := by
  obtain ⟨closed, further⟩ := derives_closed (C := C) (EqualityLaw ⊔ Lines (Line Θ))
  obtain ⟨equality, lines⟩ := (Instances.holds_sup _ _ _).mp further
  have closedThere := closed_fromCore some closed
  have equalityThere := (fromCore some).equality ((FamilyFormation.equality_iff _).mp equality)
  have simple := (declared_iff_lines closedBodies closedTypes closedThere equalityThere).mp
    (declared_fromCore some closed)
  refine (DeduktiLogicSource.derives_iff _ q).mp h _ closedThere ((Instances.holds_sup _ _ _).mpr
    ⟨(FamilyFormation.equality_iff _).mpr equalityThere,
      (declared_iff_lines bodies types closedThere equalityThere).mpr ?_⟩)
  rintro _ _ ⟨hs, line⟩ -
  rcases line_fromCore extended line with line | line
  · exact simple _ _ (.line hs line) (by simp)
  · exact (congrArg (fun j => DerivesWithLines Θ C ⟨_, (fromCore some).facts hs, j⟩)
      (Symbols.judgment_everywhere (fromCore some) _ _)).mpr (lines _ _ (.line _ line) (by simp))
end

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String))
  (extended : simpleTypes.Extends Θ) (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {Δ : Ctx} (context : InScope Δ)
include extended bodies types context

/-- The page with the lines is the λΠ-calculus modulo the signature. -/
theorem typed_iff_lines {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo Θ Δ t A ↔ DerivesWithLines Θ C
      ⟨scopeOf Δ, hypotheses some Δ, typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ := by
  have agree := DeduktiLogicSource.agreement (V := V) anyInterpretation bodies types context term type
  constructor
  · intro h
    refine (congrArg (DerivesWithLines Θ C) ?_).mp (lines_fromCore extended bodies types (agree.mpr h))
    exact FamilyFormation.query (fromCore_hypotheses Δ) (congrArg₂ typed (fromCore_written Δ t) (fromCore_written Δ A))
  · intro h
    refine agree.mp ((congrArg (DeduktiLogicSource.Derives Θ _) ?_).mp (lines_toCore extended bodies types h))
    exact FamilyFormation.query (toCore_hypotheses fun A _ => over_written A)
      (congrArg₂ DeduktiLogicSource.typed (toCore_written (over_written t)) (toCore_written (over_written A)))

theorem convertible_iff_lines {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r) :
    Conv Θ l r ↔ DerivesWithLines Θ C
      ⟨scopeOf Δ, hypotheses some Δ, equation (encode some (variableAt Δ) l) (encode some (variableAt Δ) r)⟩ := by
  have agree := DeduktiLogicSource.agreement_equal (V := V) anyInterpretation bodies types context left right
  constructor
  · intro h
    refine (congrArg (DerivesWithLines Θ C) ?_).mp (lines_fromCore extended bodies types (agree.mpr h))
    exact FamilyFormation.query (fromCore_hypotheses Δ)
      (congrArg₂ (equation (js := judgments)) (fromCore_written Δ l) (fromCore_written Δ r))
  · intro h
    refine agree.mp ((congrArg (DeduktiLogicSource.Derives Θ _) ?_).mp (lines_toCore extended bodies types h))
    exact FamilyFormation.query (toCore_hypotheses fun A _ => over_written A)
      (congrArg₂ (equation (js := DeduktiLogicSource.judgments)) (toCore_written (over_written l))
        (toCore_written (over_written r)))

include C

/-- **Simple type theory with every signature.** Let `Θ` add any constants, definitions and rewrite rules to simple type
theory. A term has a type modulo `Θ` exactly when the checker computed from the page `SimpleTypeTheory` accepts a proof
of `t ∈ A` from finitely many of the added lines. -/
theorem typed_library_iff_checked
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) String))) {t A : LF.Term}
    (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo Θ Δ t A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V) String)), (∀ a ∈ used, Line Θ a) ∧
        Checked signature no_proofs C' ⟨scopeOf Δ, hypotheses some Δ ++ used.map (everywhere (scopeOf Δ)),
          typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ :=
  (typed_iff_lines C extended bodies types context term type).trans
    (checked_lines_iff fits no_proofs expr C C' (Line Θ)).symm

/-- **The same for convertible terms.** -/
theorem convertible_library_iff_checked
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) String))) {l r : LF.Term}
    (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r) :
    Conv Θ l r ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V) String)), (∀ a ∈ used, Line Θ a) ∧
        Checked signature no_proofs C' ⟨scopeOf Δ, hypotheses some Δ ++ used.map (everywhere (scopeOf Δ)),
          equation (encode some (variableAt Δ) l) (encode some (variableAt Δ) r)⟩ :=
  (convertible_iff_lines C extended bodies types context left right).trans
    (checked_lines_iff fits no_proofs expr C C' (Line Θ)).symm

/-- **The same for the checker whose proofs show their conversions.** -/
theorem typed_library_iff_checkedInSteps
    (C' : GuardedPremises.Interpretation (stepFrame signature no_proofs (names (V := V) String))) {t A : LF.Term}
    (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo Θ Δ t A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V) String)), (∀ a ∈ used, Line Θ a) ∧
        CheckedInSteps signature no_proofs C' ⟨scopeOf Δ, hypotheses some Δ ++ used.map (everywhere (scopeOf Δ)),
          typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ :=
  (typed_iff_lines C extended bodies types context term type).trans
    (checkedInSteps_lines_iff fits no_proofs expr (fun _ => rfl) C C' (Line Θ)).symm
end

end SimpleTypes

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
