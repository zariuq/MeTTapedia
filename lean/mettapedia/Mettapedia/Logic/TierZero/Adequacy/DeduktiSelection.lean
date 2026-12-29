module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RulesOfFiles
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms

/-!
# Checking complete Dedukti documents by selected programs

Every question can use a separate program and a smaller library. The
signature at the question is reconstructed from the strictly earlier
entries. The signatures used to erase definitions and replace theorem
names with proofs are outputs of the soundness argument.

A rewrite declaration requires its own program answer. The theorem
about types after computation keeps confluence and strengthening as
explicit obligations. An accepted rewrite alone cannot supply either.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Programs

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory LambdaPiModulo RewriteRule RuleForm Interpretation Reduces WellFormedCtx)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query)
open CodedDerivations (AnswersWith)
open FamilyFormation (Instances EqualityLaw)
open DeduktiLogicSource (New declare unfold)

variable {V : Type} [DecidableEq V]
  (C : GuardedPremises.Interpretation (names (V := V))) (static : String → Prop)

/-- Each program can choose different occurrences, in any order.
Only instances from the current signature can be used. -/
def UsesPart (library : Instances Judged (names (V := V))) (q : Query Judged (names (V := V))) : Prop :=
  ∃ (places : List Nat) (used : Instances Judged (names (V := V))),
    (∀ i ∈ places, i < kernel.rules.length) ∧ used ≤ library ∧
    CodedDerivations.Selection.Runs kernel C places (EqualityLaw ⊔ used) q

theorem run_iff (library : Instances Judged (names (V := V))) (q : Query Judged (names (V := V))) :
    UsesPart C library q ↔ AnswersWith kernel C library q := by
  constructor
  · rintro ⟨_, _, inBounds, allowed, run⟩
    exact CodedDerivations.Selection.sound inferences_read.1 inBounds (sup_le_sup_left allowed _) run
  · intro h
    let ps := List.range kernel.rules.length
    have inBounds : ∀ i ∈ ps, i < kernel.rules.length := fun _ hi => List.mem_range.mp hi
    exact ⟨ps, library, inBounds, le_rfl, (CodedDerivations.Selection.agreement inferences_read.1 inBounds
      (fun _ hi => List.mem_range.mpr hi)).mpr h⟩

def Formation (Θ : Theory) (w : Written) (A : LF.Term) : Prop :=
  w.WellScoped 0 ∧ LF.WellScoped 0 A ∧ ∃ s, UsesPart C (Tells Θ)
    ⟨[], [], sorted (w.expression []) (expression [] A) (universeOf s)⟩

def Body (Θ : Theory) (A : LF.Term) (w : Written) (t : LF.Term) : Prop :=
  w.WellScoped 0 ∧ LF.WellScoped 0 t ∧
    (UsesPart C (Tells Θ) ⟨[], [], checks (w.expression []) (expression [] A) (expression [] t)⟩ ∨
     UsesPart C (Tells Θ) ⟨[], [], typeOf (w.expression []) (expression [] t) (expression [] A)⟩)

def Rewrite (Θ : Theory) (w : WrittenRule) (Q : RuleForm) : Prop :=
  w.WellScoped 0 ∧ Q.WellScoped 0 ∧ UsesPart C (TellsForRules Θ static) ⟨[], [],
    keeps (w.instanceAt fun i => expression [] (.var i)) Nothing Nothing
      (ruleAt (fun i => expression [] (.var i)) Q)⟩

theorem formation_iff (Θ : Theory) (w : Written) (A : LF.Term) :
    Formation C Θ w A ↔ AcceptedType C Θ w A := by
  simp only [Formation, run_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun h => ⟨h.inScope, h.closed, h.sorted⟩⟩

theorem body_iff (Θ : Theory) (A : LF.Term) (w : Written) (t : LF.Term) :
    Body C Θ A w t ↔ AcceptedTerm C Θ A w t := by
  simp only [Body, run_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun h => ⟨h.inScope, h.closed, h.checked⟩⟩

theorem rewrite_iff (Θ : Theory) (w : WrittenRule) (Q : RuleForm) :
    Rewrite C static Θ w Q ↔ AcceptedRule C Θ static w Q := by
  simp only [Rewrite, run_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun h => ⟨h.inScope, h.closed, h.kept⟩⟩

/-- An annotation omitted from a rule may be supplied. The chosen rule
must still complete what was actually written. -/
theorem rewrite_completes {Θ : Theory} {w : WrittenRule} {Q : RuleForm}
    (h : Rewrite C static Θ w Q) : w.Completes Q :=
  ((rewrite_iff C static Θ w Q).mp h).completes

/-- Declarations are stored last first. This judgement has no
environment parameter that could predeclare the line to be checked. -/
inductive Document : List WrittenEntry → List Entry → Prop
  | start : Document [] []
  | constant {ws es c w A}
      (earlier : Document ws es) (fresh : New (signatureOf es) c)
      (formed : Formation C (signatureOf es) w A) :
      Document (.constant c w :: ws) (.constant c A :: es)
  | definition {ws es c} {w : Option Written} {v A t}
      (earlier : Document ws es) (fresh : New (signatureOf es) c)
      (formed : Formation C (signatureOf es) (w.getD (.full A)) A)
      (value : Body C (signatureOf es) A v t) :
      Document (.definition c w v :: ws) (.definition c A t :: es)
  | statement {ws es c w v A t}
      (earlier : Document ws es) (fresh : New (signatureOf es) c)
      (formed : Formation C (signatureOf es) w A)
      (proof : Body C (signatureOf es) A v t) :
      Document (.statement c w v :: ws) (.statement c A t :: es)
  | rules {ws es} (rs : List RewriteRule)
      (earlier : Document ws es)
      (checked : ∀ r ∈ rs, ∃ w Q, Rewrite C static (signatureOf es) w Q ∧ Q.toRule = r) :
      Document (.rules rs :: ws) (.rules rs :: es)

variable {C static} {ws : List WrittenEntry} {es : List Entry}

/-- Replay computes the smaller signature and the interpretation,
including the bodies of opaque theorems used to eliminate their names. -/
theorem Document.realizes (h : Document C static ws es) :
    (∃ Ξ I, Accepts C ws es (signatureOf es) Ξ I) ∧ AcceptsRules C static es := by
  induction h with
  | start => exact ⟨⟨_, _, .start⟩, acceptsRules_nil⟩
  | constant _ fresh t ih =>
    obtain ⟨⟨Ξ, I, before⟩, rules⟩ := ih
    exact ⟨⟨_, _, .constant before fresh ((formation_iff _ _ _ _).mp t)⟩, rules.cons (by simp)⟩
  | definition _ fresh t v ih =>
    obtain ⟨⟨Ξ, I, before⟩, rules⟩ := ih
    exact ⟨⟨_, _, .definition before fresh ((formation_iff _ _ _ _).mp t)
        ((body_iff _ _ _ _ _).mp v)⟩, rules.cons (by simp)⟩
  | statement _ fresh t v ih =>
    obtain ⟨⟨Ξ, I, before⟩, rules⟩ := ih
    exact ⟨⟨_, _, .statement before fresh ((formation_iff _ _ _ _).mp t)
        ((body_iff _ _ _ _ _).mp v)⟩, rules.cons (by simp)⟩
  | rules rs _ ok ih =>
    obtain ⟨⟨Ξ, I, before⟩, earlier⟩ := ih
    refine ⟨⟨_, _, .rules rs before⟩, earlier.cons ?_⟩
    rintro zs h r hr
    cases h
    obtain ⟨w, Q, run, eq⟩ := ok r hr
    exact ⟨w, Q, (rewrite_iff _ _ _ _ _).mp run, eq⟩

theorem earlier_rules {e : Entry} (h : AcceptsRules C static (e :: es)) : AcceptsRules C static es :=
  fun rs before sub => h rs before (sub.trans (List.suffix_cons _ _))

/-- The converse uses the whole program at each entry. Earlier
declarations are the only inputs needed to form its questions. -/
theorem of_accepts {Θ Ξ : Theory} {I : Interpretation} (h : Accepts C ws es Θ Ξ I)
    (rules : AcceptsRules C static es) : Document C static ws es := by
  induction h with
  | start => exact .start
  | constant pre fresh t ih =>
    obtain rfl := pre.signature
    exact .constant (ih (earlier_rules rules)) fresh ((formation_iff _ _ _ _).mpr t)
  | definition pre fresh t v ih =>
    obtain rfl := pre.signature
    exact .definition (ih (earlier_rules rules)) fresh ((formation_iff _ _ _ _).mpr t)
      ((body_iff _ _ _ _ _).mpr v)
  | statement pre fresh t v ih =>
    obtain rfl := pre.signature
    exact .statement (ih (earlier_rules rules)) fresh ((formation_iff _ _ _ _).mpr t)
      ((body_iff _ _ _ _ _).mpr v)
  | rules rs pre ih =>
    refine .rules rs (ih (earlier_rules rules)) ?_
    intro r hr
    obtain ⟨w, Q, kept, eq⟩ := rules rs _ (List.suffix_refl _) r hr
    exact ⟨w, Q, (rewrite_iff _ _ _ _ _).mpr kept, eq⟩

theorem document_iff : Document C static ws es ↔
    (∃ Ξ I, Accepts C ws es (signatureOf es) Ξ I) ∧ AcceptsRules C static es :=
  ⟨Document.realizes, fun ⟨⟨_, _, h⟩, r⟩ => of_accepts h r⟩

theorem Document.checked (h : Document C static ws es) :
    ∃ Ξ I, Checked ws es (signatureOf es) Ξ I := by
  obtain ⟨Ξ, I, hs⟩ := h.realizes.1
  exact ⟨Ξ, I, checked_of_accepts hs⟩

/-- Selection does not discharge strengthening or confluence. Under
the stated structural hypotheses on the signatures, strengthening
is exactly the remaining condition for type preservation of the rules. -/
theorem Document.preserves_iff (h : Document C static ws es) (valid : Computes static es) :
    (signatureOf es).RulesPreserveTypes LFProfile.standardLF ↔
      (signatureOf es).Strengthens LFProfile.standardLF := by
  obtain ⟨⟨_, _, full⟩, rules⟩ := h.realizes
  exact full.rulesPreserveTypes_iff valid rules

theorem Document.computed (h : Document C static ws es) (valid : Computes static es)
    (strengthens : (signatureOf es).Strengthens LFProfile.standardLF)
    {Δ : Ctx} {t u A : LF.Term} (formed : WellFormedCtx LFProfile.standardLF (signatureOf es) Δ)
    (typed : LambdaPiModulo (signatureOf es) Δ t A) (red : Reduces (signatureOf es) t u) :
    LambdaPiModulo (signatureOf es) Δ u A := by
  obtain ⟨⟨_, _, full⟩, rules⟩ := h.realizes
  exact full.computed valid rules strengthens formed typed red

/-- Even selecting a different library for every goal cannot be used to
supply the theorem currently being checked, including in an argument. -/
theorem Document.before_publication {c : String} {w v : Written} {A t : LF.Term}
    (h : Document C static (.statement c w v :: ws) (.statement c A t :: es)) :
    (signatureOf es).constType c = none ∧ Dedukti.Avoids c t ∧ Dedukti.Avoids c A := by
  cases h with
  | statement pre fresh type body =>
    obtain ⟨_, _, before⟩ := pre.realizes.1
    have formed := (formation_iff _ _ _ _).mp type
    have rests := before.rests
    have proof := ((body_iff _ _ _ _ _).mp body).typed rests.bodies rests.types formed
    obtain ⟨_, sorted⟩ := formed.typed rests.bodies rests.types
    exact ⟨fresh.undeclared, (DeduktiLogicSource.scoped_of_typed proof).2 c fresh.undeclared,
           (DeduktiLogicSource.scoped_of_typed sorted).2 c fresh.undeclared⟩

theorem no_self_proof {c : String} {w v : Written} {A : LF.Term} :
    ¬ Document C static (.statement c w v :: ws) (.statement c A (.con c) :: es) :=
  fun h => h.before_publication.2.1 rfl

/-- All theorems use a single interpretation and a signature with no
defined bodies. The terms may contain annotations supplied by inference. -/
theorem Document.proofs (h : Document C static ws es) :
    ∃ (Ξ : Theory) (I : Interpretation), (∀ n, Ξ.body n = none) ∧
      ∀ c w v, .statement c w v ∈ ws →
        ∃ A t, Completes w A ∧ Completes v t ∧ LambdaPiModulo Ξ [] (I.apply t) (I.apply A) := by
  obtain ⟨Ξ, I, full⟩ := h.realizes.1
  exact ⟨Ξ, I, full.rests.unfolded, fun _ _ _ mem => (checked_of_accepts full).theorem_proved mem⟩

/-- Recover the typing before adding even the statement of the
theorem. The type can be inferred or checked against the file. -/
theorem Document.prior_type {c : String} {w v : Written} {A t : LF.Term}
    (h : Document C static (.statement c w v :: ws) (.statement c A t :: es)) :
    (signatureOf es).ClosedBodies ∧ LambdaPiModulo (signatureOf es) [] t A := by
  cases h with
  | statement pre _ type body =>
    obtain ⟨_, _, before⟩ := pre.realizes.1
    have rests := before.rests
    exact ⟨rests.bodies, ((body_iff _ _ _ _ _).mp body).typed rests.bodies rests.types
      ((formation_iff _ _ _ _).mp type)⟩

/-- Two implementations can search independently. For a common checked
prefix and a common completed proof term, even different annotations
and inference orders yield the same normal statement. -/
theorem normal_agreement {W : Type} [DecidableEq W]
    {D : GuardedPremises.Interpretation (names (V := W))} {static' : String → Prop}
    {ws' : List WrittenEntry} {c c' : String} {w v w' v' : Written} {A B t : LF.Term}
    (left : Document C static (.statement c w v :: ws) (.statement c A t :: es))
    (right : Document D static' (.statement c' w' v' :: ws') (.statement c' B t :: es))
    (confluent : Mettapedia.Logic.Relation.Confluent (Dedukti.Step (signatureOf es)))
    (headed : (signatureOf es).Headed)
    (first : Mettapedia.Logic.Relation.IsNormal (Dedukti.Step (signatureOf es)) A)
    (second : Mettapedia.Logic.Relation.IsNormal (Dedukti.Step (signatureOf es)) B) : A = B := by
  have conv := Dedukti.HasType.unique Dedukti.Example.standardLF_functional confluent headed left.prior_type.1 t
    left.prior_type.2 right.prior_type.2
  exact Classical.byContradiction fun h => Dedukti.not_conv_of_normal confluent first second h conv

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Programs
