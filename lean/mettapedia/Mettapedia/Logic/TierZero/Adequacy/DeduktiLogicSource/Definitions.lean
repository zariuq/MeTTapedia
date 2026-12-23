module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LibraryDefinitions
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Developments
public import Mettapedia.GSLT.Dedukti.Interpretation
public import Mettapedia.GSLT.Dedukti.Separation

/-!
# Dedukti's check for definitions

Dedukti accepts a definition `c : A := t` if `c` is not declared yet, `A` is a type, and `t` has the type `A`. It checks
this in the signature as it was before the definition. This file proves that the check is enough.

* `typed_declare_iff`: a typing `Γ ⊢ s : B` that does not mention `c` holds with the definition exactly when it holds
  without it.
* `convertible_declare_iff`: the same for two terms that are convertible.
* `derives_declare_iff`, `checked_declare_iff`: the page derives the same, and its checker accepts the same from the
  lines of the two signatures.

The reason is the hypothesis of the general theorem on libraries (`derivesWith_library_iff`). When `c` is read as `t`,
every line of the signature with the definition becomes derivable without it (`line_unfolded`). The line `c ∈ A`
becomes `t ∈ A`, and **this is what the type of the body is needed for**. The line `c == t` becomes `t == t`, and the
other lines do not mention `c`.

The signature may have rewrite rules, and the body may have its type only because of them. The theorems also cover the
declaration `c : A` without the body, if some term has the type `A`. So a theorem whose proof is forgotten adds nothing.

What the types of a term are that mentions `c` is not described here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo HasType RewriteRule Interpretation Avoids)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment instantiate instantiate_rename)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Query Facts)
open FamilyFormation (equation Instances EqualityLaw DerivesWith below)
open JudgmentsWithProofs (ClosedJudgment Lines checkerFrame Checked FromLines checked_lines_iff derivesWith_line
  derivesWith_library_iff)

variable {V : Type}

/-! ## Constants that are read as terms -/

/-- **The constants of the page, read as closed terms.** -/
def reading (I : Interpretation) : Assignment (names (V := V)).arity (names (V := V)).arity :=
  fun c => closedTerm (I.meaning c)

theorem instantiate_bound {Γ : List (Ty H V)} (I : Interpretation) (κ : Choice Γ) :
    (fun i => instantiate (reading I) (κ.bound i)) = Choice.bound fun i => instantiate (reading I) (κ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact instantiate_rename (reading I) _ (κ i)

/-- The reading of an expression is the expression of the term with its constants replaced. -/
theorem instantiate_encode (I : Interpretation) : (t : LF.Term) → {Γ : List (Ty H V)} → (κ : Choice Γ) →
    instantiate (reading I) (encode κ t) = encode (fun i => instantiate (reading I) (κ i)) (I.apply t)
  | .var _, _, _ => rfl
  | .con c, _, _ => (bind_encode (I.meaning c) _ _).trans
      (encode_congr (I.closed c) fun _ impossible => absurd impossible (Nat.not_lt_zero _))
  | .srt s, _, _ => by cases s <;> kernel_rfl
  | .pi A P, _, κ => congrArg₂ Pi (instantiate_encode I A κ)
      ((instantiate_encode I P κ.bound).trans (congrArg (encode · (I.apply P)) (instantiate_bound I κ)))
  | .lam A t, _, κ => congrArg₂ Lam (instantiate_encode I A κ)
      ((instantiate_encode I t κ.bound).trans (congrArg (encode · (I.apply t)) (instantiate_bound I κ)))
  | .app f a, _, κ => congrArg₂ App (instantiate_encode I f κ) (instantiate_encode I a κ)

/-- The variables of a context are read as themselves. -/
theorem instantiate_variableAt (I : Interpretation) : ∀ Δ : Ctx,
    (fun i => instantiate (reading I) (variableAt (V := V) Δ i)) = variableAt Δ
  | [] => funext fun _ => by kernel_rfl
  | _ :: Δ => (instantiate_bound I (variableAt Δ)).trans (congrArg Choice.bound (instantiate_variableAt I Δ))

theorem instantiate_scoped (I : Interpretation) (Δ : Ctx) (t : LF.Term) :
    instantiate (reading I) (encode (variableAt (V := V) Δ) t) = encode (variableAt Δ) (I.apply t) :=
  (instantiate_encode I t _).trans (congrArg (encode · (I.apply t)) (instantiate_variableAt I Δ))

/-! ## A constant that is read as its definition -/

/-- `c` is read as `t`, and every other constant as itself. -/
def unfold (c : String) {t : LF.Term} (closed : LF.WellScoped 0 t) : Interpretation where
  meaning n := if n = c then t else .con n
  closed n := by
    split
    exacts [closed, .con]

section
variable {c : String} {t : LF.Term} (closed : LF.WellScoped 0 t)

/-- A term that does not mention `c` stays as it is. -/
theorem unfold_avoiding : {s : LF.Term} → Avoids c s → (unfold c closed).apply s = s
  | .var _, _ => rfl
  | .srt _, _ => rfl
  | .con _, other => ite_eq_right other
  | .pi _ _, both => congrArg₂ LF.Term.pi (unfold_avoiding both.1) (unfold_avoiding both.2)
  | .lam _ _, both => congrArg₂ LF.Term.lam (unfold_avoiding both.1) (unfold_avoiding both.2)
  | .app _ _, both => congrArg₂ LF.Term.app (unfold_avoiding both.1) (unfold_avoiding both.2)

theorem read_avoiding (Δ : Ctx) {s : LF.Term} (avoids : Avoids c s) :
    instantiate (reading (unfold c closed)) (encode (variableAt (V := V) Δ) s) = encode (variableAt Δ) s :=
  (instantiate_scoped _ Δ s).trans (congrArg (encode (variableAt Δ)) (unfold_avoiding closed avoids))

theorem below_instantiate {Γ : List (Ty H V)} (a : Assignment (names (V := V)).arity (names (V := V)).arity) :
    ∀ hs : Facts Judged (names (V := V)) Γ,
      (below expr hs).map (·.instantiate a) = below expr (hs.map (·.instantiate a))
  | [] => rfl
  | h :: hs => congrArg₂ List.cons (JudgmentAt.instantiate_weaken a [expr] h) (below_instantiate a hs)

/-- So does a context, -/
theorem hypotheses_avoiding : ∀ {Δ : Ctx}, (∀ X ∈ Δ, Avoids c X) →
    (hypotheses (V := V) Δ).map (·.instantiate (reading (unfold c closed))) = hypotheses Δ
  | [], _ => rfl
  | X :: Δ, avoids => by
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp avoids
    refine congrArg₂ List.cons (congrArg (typed (.var .zero)) ?_) ?_
    · exact (instantiate_rename (reading (unfold c closed)) _ _).trans
        (congrArg (weaken (S := ParametricSource.ParameterTerms Terms names)) (read_avoiding closed Δ here))
    · exact (below_instantiate _ _).trans (congrArg (below expr) (hypotheses_avoiding others))

/-- and a sequent. -/
theorem typed_avoiding {Δ : Ctx} {s B : LF.Term} (avoids : ∀ X ∈ s :: B :: Δ, Avoids c X) :
    (⟨scopeOf Δ, hypotheses Δ, typed (encode (variableAt Δ) s) (encode (variableAt Δ) B)⟩ :
      Query Judged (names (V := V))).instantiate (reading (unfold c closed)) =
        ⟨scopeOf Δ, hypotheses Δ, typed (encode (variableAt Δ) s) (encode (variableAt Δ) B)⟩ := by
  obtain ⟨term, rest⟩ := List.forall_mem_cons.mp avoids
  obtain ⟨type, context⟩ := List.forall_mem_cons.mp rest
  exact congrArg₂ (HypotheticalJudgments.Sequent.mk (scopeOf Δ)) (hypotheses_avoiding closed context)
    (congrArg₂ typed (read_avoiding closed Δ term) (read_avoiding closed Δ type))

theorem equation_avoiding {Δ : Ctx} {l r : LF.Term} (avoids : ∀ X ∈ l :: r :: Δ, Avoids c X) :
    (⟨scopeOf Δ, hypotheses Δ, equation (encode (variableAt Δ) l) (encode (variableAt Δ) r)⟩ :
      Query Judged (names (V := V))).instantiate (reading (unfold c closed)) =
        ⟨scopeOf Δ, hypotheses Δ, equation (encode (variableAt Δ) l) (encode (variableAt Δ) r)⟩ := by
  obtain ⟨left, rest⟩ := List.forall_mem_cons.mp avoids
  obtain ⟨right, context⟩ := List.forall_mem_cons.mp rest
  exact congrArg₂ (HypotheticalJudgments.Sequent.mk (scopeOf Δ)) (hypotheses_avoiding closed context)
    (congrArg₂ (equation (js := judgments)) (read_avoiding closed Δ left) (read_avoiding closed Δ right))
end

/-! ## A signature with one more declaration -/

/-- A typed term is in scope, and it mentions only constants that have a type. -/
theorem scoped_of_typed {Θ : Theory} {Δ : Ctx} {s B : LF.Term} (typing : LambdaPiModulo Θ Δ s B) :
    LF.WellScoped Δ.length s ∧ ∀ c, Θ.constType c = none → Avoids c s := by
  induction typing with
  | sort => exact ⟨.srt, fun _ _ => trivial⟩
  | @var Δ i _ found =>
    refine ⟨.var ?_, fun _ _ => trivial⟩
    rw [Mettapedia.GSLT.Dedukti.ctxLookup_eq_getElem?] at found
    obtain ⟨_, there, _⟩ := Option.map_eq_some_iff.mp found
    exact (List.getElem?_eq_some_iff.mp there).1
  | con declared => exact ⟨.con, fun c unknown same => by simp [← same, declared] at unknown⟩
  | pi _ _ _ domain body => exact ⟨.pi domain.1 body.1, fun c new => ⟨domain.2 c new, body.2 c new⟩⟩
  | lam _ _ _ _ domain _ body => exact ⟨.lam domain.1 body.1, fun c new => ⟨domain.2 c new, body.2 c new⟩⟩
  | app _ _ function argument =>
    exact ⟨.app function.1 argument.1, fun c new => ⟨function.2 c new, argument.2 c new⟩⟩
  | conv _ _ _ term _ => exact term

/-- The signature `Θ` with one more declaration: `c : A := t` if `b` is `some t`, and `c : A` if `b` is `none`. -/
def declare (Θ : Theory) (c : String) (A : LF.Term) (b : Option LF.Term) : Theory where
  constType n := if n = c then some A else Θ.constType n
  body n := if n = c then b else Θ.body n
  rule := Θ.rule

/-- **The constant `c` is new**: the signature neither declares it nor mentions it. -/
structure New (Θ : Theory) (c : String) : Prop where
  constType : ∀ n A, Θ.constType n = some A → n ≠ c ∧ Avoids c A
  body : ∀ n t, Θ.body n = some t → n ≠ c ∧ Avoids c t
  rule : ∀ r, Θ.rule r → Avoids c r.lhs ∧ Avoids c r.rhs

theorem New.undeclared {Θ : Theory} {c : String} (new : New Θ c) : Θ.constType c = none := by
  cases found : Θ.constType c with
  | none => rfl
  | some A => exact absurd rfl (new.constType c A found).1

section
variable {Θ : Theory} {c : String} {A : LF.Term} {b : Option LF.Term} (new : New Θ c)
include new

/-- The declarations of `Θ` are kept. -/
theorem declare_extends : Θ.Extends (declare Θ c A b) where
  constType n _ found := (ite_eq_right (new.constType n _ found).1).trans found
  body n _ found := (ite_eq_right (new.body n _ found).1).trans found
  rule _ member := member

theorem line_declare {j : ClosedJudgment Judged (names (V := V))} (line : Line Θ j) : Line (declare Θ c A b) j := by
  cases line with
  | constant found => exact .constant ((declare_extends new).constType _ _ found)
  | definition found => exact .definition ((declare_extends new).body _ _ found)
  | rule member left right => exact .rule (Θ := declare Θ c A b) member left right
end

theorem abstracted_avoiding {c : String} : ∀ {n : Nat} {s : LF.Term}, Avoids c s → Avoids c (abstracted n s)
  | 0, _, avoids => avoids
  | n + 1, s, avoids => abstracted_avoiding (n := n) (s := .lam (.srt .type) s) ⟨trivial, avoids⟩

/-! ### A constant with a term of its type adds nothing -/

section Definition
variable {Θ : Theory} (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {c : String} {A t : LF.Term} {u : LF.Srt}
  (formed : LambdaPiModulo Θ [] A (.srt u)) (typing : LambdaPiModulo Θ [] t A) {b : Option LF.Term}
  (given : b = some t ∨ b = none)
include bodies types formed typing given

theorem declare_closed : (declare Θ c A b).ClosedBodies ∧ (declare Θ c A b).ClosedTypes := by
  refine ⟨fun n s found => ?_, fun n B found => ?_⟩ <;> dsimp only [declare] at found <;> split at found
  · rcases given with rfl | rfl
    · exact Option.some.inj found ▸ (scoped_of_typed typing).1
    · cases found
  · exact bodies n s found
  · exact Option.some.inj found ▸ (scoped_of_typed formed).1
  · exact types n B found

variable (new : New Θ c) [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))
include new

/-- **What Dedukti asks of a definition is the hypothesis of the general theorem.** With `c` read as `t`, every line of
the larger signature is derivable from the lines of `Θ`: the line `c ∈ A` is read as `t ∈ A`, and `c == t` as `t == t`.
The others do not mention `c`. -/
theorem line_unfolded {j : ClosedJudgment Judged (names (V := V))} (line : Line (declare Θ c A b) j) :
    DerivesWith (FamilyFormation.reconstructed signature) names C (EqualityLaw ⊔ Lines (Line Θ))
      ⟨[], [], j.instantiate (reading (unfold c (scoped_of_typed typing).1))⟩ := by
  have closed := (scoped_of_typed typing).1
  have term (s : LF.Term) : instantiate (reading (unfold c closed)) (closedTerm (V := V) s) =
      closedTerm ((unfold c closed).apply s) := instantiate_scoped _ [] s
  have old {s : LF.Term} (avoids : Avoids c s) :
      instantiate (reading (unfold c closed)) (closedTerm (V := V) s) = closedTerm s :=
    (term s).trans (congrArg closedTerm (unfold_avoiding closed avoids))
  have itself : instantiate (reading (unfold c closed)) (constant (V := V) (Γ := []) c) = closedTerm t :=
    (term (.con c)).trans (congrArg closedTerm (ite_eq_left rfl))
  have others {n : String} (other : n ≠ c) :
      instantiate (reading (unfold c closed)) (constant (V := V) (Γ := []) n) = constant n := old (s := .con n) other
  have known {k : ClosedJudgment Judged (names (V := V))} (line : Line Θ k) :=
    derivesWith_line (FamilyFormation.reconstructed signature) C (I := EqualityLaw) line
  have avoidsA := (scoped_of_typed formed).2 c new.undeclared
  cases line with
  | @constant n B found =>
    dsimp only [declare] at found
    split at found
    · next same =>
      subst same
      obtain rfl := Option.some.inj found
      refine cast (congrArg (fun j => DerivesWith (FamilyFormation.reconstructed signature) names C _ ⟨[], [], j⟩)
        (congrArg₂ typed itself (old avoidsA)).symm) ?_
      exact (derives_iff_lines bodies types C _).mp
        ((agreement C bodies types (Δ := []) trivial closed (scoped_of_typed formed).1).mpr typing)
    · next other =>
      exact cast (congrArg (fun j => DerivesWith (FamilyFormation.reconstructed signature) names C _ ⟨[], [], j⟩)
        (congrArg₂ typed (others other) (old (new.constType n B found).2)).symm) (known (.constant found))
  | @definition n s found =>
    dsimp only [declare] at found
    split at found
    · next same =>
      subst same
      obtain rfl : t = s := by
        rcases given with rfl | rfl
        · exact Option.some.inj found
        · cases found
      have avoids := (scoped_of_typed typing).2 n new.undeclared
      refine cast (congrArg (fun j => DerivesWith (FamilyFormation.reconstructed signature) names C _ ⟨[], [], j⟩)
        (congrArg₂ (equation (js := judgments)) itself (old avoids)).symm) ?_
      exact (derives_iff_lines bodies types C _).mp
        ((agreement_equal C bodies types (Δ := []) trivial closed closed).mpr (.refl _))
    · next other =>
      exact cast (congrArg (fun j => DerivesWith (FamilyFormation.reconstructed signature) names C _ ⟨[], [], j⟩)
        (congrArg₂ (equation (js := judgments)) (others other) (old (new.body n s found).2)).symm)
        (known (.definition found))
  | @rule r n member left right =>
    have avoids := new.rule r member
    exact cast (congrArg (fun j => DerivesWith (FamilyFormation.reconstructed signature) names C _ ⟨[], [], j⟩)
      (congrArg₂ (equation (js := judgments)) (old (abstracted_avoiding avoids.1))
        (old (abstracted_avoiding avoids.2))).symm) (known (.rule member left right))

/-- **A definition adds nothing to what the page derives**: a sequent that does not mention `c` is derivable with the
declaration of `c` exactly when it is derivable without it. -/
theorem derives_declare_iff {q : Query Judged (names (V := V))}
    (same : q.instantiate (reading (unfold c (scoped_of_typed typing).1)) = q) :
    Derives (declare Θ c A b) C q ↔ Derives Θ C q := by
  obtain ⟨bodies', types'⟩ := declare_closed bodies types formed typing given (c := c)
  exact (derives_iff_lines bodies' types' C q).trans ((derivesWith_library_iff core_fits C _
    (fun _ => line_declare new) (fun _ => line_unfolded bodies types formed typing given new C) same).trans
      (derives_iff_lines bodies types C q).symm)

/-- **It adds nothing to what the checker accepts** from the lines of the signature. -/
theorem checked_declare_iff
    (C' : GuardedPremises.Interpretation (checkerFrame signature SimpleTypes.no_proofs (names (V := V))))
    {q : Query Judged (names (V := V))} (same : q.instantiate (reading (unfold c (scoped_of_typed typing).1)) = q) :
    FromLines (Line (declare Θ c A b)) (Checked signature SimpleTypes.no_proofs C') q ↔
      FromLines (Line Θ) (Checked signature SimpleTypes.no_proofs C') q := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (names (V := V))
  obtain ⟨bodies', types'⟩ := declare_closed bodies types formed typing given (c := c)
  exact (derives_iff_checked bodies' types' C C' q.hypotheses q.conclusion).symm.trans
    ((derives_declare_iff bodies types formed typing given new C same).trans
      (derives_iff_checked bodies types C C' q.hypotheses q.conclusion))

variable {Δ : Ctx} (context : InScope Δ) {s B : LF.Term}
omit [DecidableEq V]
include context

/-- **A definition adds nothing to Dedukti.** Let `Θ` neither declare nor mention `c`, let `A` be a type in `Θ`, and let
`t` have the type `A` in `Θ`. A typing that does not mention `c` holds with the declaration `c : A := t` exactly when it
holds in `Θ`. The same is true of the declaration `c : A` alone. -/
theorem typed_declare_iff (type : LF.WellScoped Δ.length B) (avoids : ∀ X ∈ s :: B :: Δ, Avoids c X) :
    LambdaPiModulo (declare Θ c A b) Δ s B ↔ LambdaPiModulo Θ Δ s B := by
  refine ⟨fun h => ?_, fun h => h.mono (LFProfile.Subsumed.refl _) (declare_extends new)⟩
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (names (V := Empty))
  obtain ⟨bodies', types'⟩ := declare_closed bodies types formed typing given (c := c)
  have term := (scoped_of_typed h).1
  exact (agreement C bodies types context term type).mp ((derives_declare_iff bodies types formed typing given new C
    (typed_avoiding _ avoids)).mp ((agreement C bodies' types' context term type).mpr h))

/-- **The same for convertible terms.** -/
theorem convertible_declare_iff (left : LF.WellScoped Δ.length s) (right : LF.WellScoped Δ.length B)
    (avoids : ∀ X ∈ s :: B :: Δ, Avoids c X) : Conv (declare Θ c A b) s B ↔ Conv Θ s B := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (names (V := Empty))
  obtain ⟨bodies', types'⟩ := declare_closed bodies types formed typing given (c := c)
  exact (agreement_equal C bodies' types' context left right).symm.trans ((derives_declare_iff bodies types formed
    typing given new C (equation_avoiding _ avoids)).trans (agreement_equal C bodies types context left right))
end Definition

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
