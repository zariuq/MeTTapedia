module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiSelection
public import Mettapedia.GSLT.Dedukti.LeanMinusExplicit
public import Mettapedia.GSLT.Dedukti.RuleTyping

/-!
# Certifying computation in a Dedukti document

A type-preserving interpretation of an accepted rule can depend on
confluence in a later signature. Check the combined set of rules, the
names of definitions and the proposed set of injective constants once.
This finite sufficient condition covers every earlier signature of an
accepted document, including the signatures used to admit other rules.

Failure of this test leaves confluence open. Other arguments can justify
overlapping or higher-order patterns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Programs

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory LambdaPiModulo RewriteRule Interpretation Reduces WellFormedCtx
  orthogonalCheck orthogonal_of_check_closed constantsOf headConst confluent_of_orthogonal
  eq_of_inst_eq PatternType TypedUnder)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open DeduktiLogicSource (declare)

namespace Review

/-- All rewrite batches, preserving occurrences. Entries are stored
with the latest first. -/
def rules : List Entry → List RewriteRule
  | [] => []
  | .rules rs :: past => rs ++ rules past
  | _ :: past => rules past

def definitions : List Entry → List String
  | [] => []
  | .definition c _ _ :: past => c :: definitions past
  | _ :: past => definitions past

variable {es before : List Entry}

theorem contains {rs : List RewriteRule} {r : RewriteRule}
    (appears : .rules rs :: before <:+ es) (inside : r ∈ rs) : r ∈ rules es := by
  induction es with
  | nil => simp at appears
  | cons e past ih =>
    rcases List.suffix_cons_iff.mp appears with eq | shorter
    · cases eq
      exact List.mem_append_left _ inside
    · have h := ih shorter
      cases e <;> simp [rules,h]

theorem covers (earlier : before <:+ es) (r : RewriteRule) (member : (signatureOf before).rule r) :
    r ∈ rules es := by
  obtain ⟨_,_,part,inBatch⟩ := entry_of_rule member
  exact contains (part.trans earlier) inBatch

theorem absent {c : String} (away : c ∉ definitions es) : (signatureOf es).body c = none := by
  induction es with
  | nil => rfl
  | cons e past ih =>
    cases e with
    | constant d A | statement d A _ =>
      change c ∉ definitions past at away
      simp [signatureOf, declare, ih away]
    | definition d A t =>
      simp only [definitions,List.mem_cons,not_or] at away
      simp [signatureOf, declare, away.1, ih away.2]
    | rules => exact ih away

/-- The Boolean lookup is the same injectivity policy used to check
the rules. A name with a body or a rewrite must never be treated as
a free constructor by this criterion. -/
def check (fixed : String → Bool) (es : List Entry) : Bool :=
  let names := definitions es
  orthogonalCheck (rules es) &&
  names.all (fun c => !fixed c) &&
  (rules es).all fun r =>
    (constantsOf r.lhs).all (fun n => !names.contains n) &&
    match headConst r.lhs with
    | some c => !fixed c
    | none => false

variable {fixed : String → Bool}

theorem checked (h : check fixed es = true) :
    orthogonalCheck (rules es) = true ∧
    (∀ c ∈ definitions es, fixed c = false) ∧
    ∀ r ∈ rules es, (∀ n ∈ constantsOf r.lhs, n ∉ definitions es) ∧
      ∀ c, headConst r.lhs = some c → fixed c = false := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1,h.1.2,fun r hr => ?_⟩
  have part := h.2 r hr
  refine ⟨?_, fun c head => ?_⟩
  · simpa using part.1
  · simpa [head] using part.2

theorem undefined (h : check fixed es = true) (c : String) (key : fixed c = true) :
    ¬ (signatureOf es).Defines c := by
  obtain ⟨_,notFixed,onLeft⟩ := checked h
  rintro (body | ⟨r,rule,head⟩)
  · exact body (absent (fun mem => Bool.false_ne_true ((notFixed c mem).symm.trans key)))
  · exact Bool.false_ne_true (((onLeft r (covers (List.suffix_refl _) r rule)).2 c head).symm.trans key)

/-- Evidence for each actual rule occurrence, in the final signature. -/
def Typed (entries : List Entry) : Prop :=
  ∀ rule ∈ rules entries, ∃ type assumed,
    PatternType LFProfile.standardLF (signatureOf entries) rule.lhs type assumed ∧
      TypedUnder LFProfile.standardLF (signatureOf entries) assumed [] rule.rhs type

end Review

variable {V : Type} [DecidableEq V]
    {C : GuardedPremises.Interpretation (names (V := V))}
    {fixed : String → Bool} {ws : List WrittenEntry} {es : List Entry}

/-- A successful finite check proves orthogonality also in each
earlier signature, using closedness from declaration admission. -/
theorem Document.orthogonal (doc : Document C (fun c => fixed c = true) ws es)
    (test : Review.check fixed es = true) {before : List Entry} (earlier : before <:+ es) :
    (signatureOf before).Orthogonal := by
  obtain ⟨_,_,accepted⟩ := doc.realizes.1
  obtain ⟨passed, _, protectedHeads⟩ := Review.checked test
  have extension := accepted.contains earlier
  refine orthogonal_of_check_closed (Review.rules es) (Review.covers earlier) ?_ ?_ passed
  · exact fun c t found => accepted.rests.bodies c t (extension.body c t found)
  · intro r hr n hn
    have nowhere := Review.absent (es := es) ((protectedHeads r hr).1 n hn)
    cases body : (signatureOf before).body n with
    | none => rfl
    | some t =>
      have found := extension.body n t body
      rw [nowhere] at found
      contradiction

theorem Document.computes (doc : Document C (fun c => fixed c = true) ws es)
    (test : Review.check fixed es = true) :
    Computes (fun c => fixed c = true) es := by
  have safe := doc.orthogonal test (List.suffix_refl _)
  exact {
    headed := safe.leftAlgebraic.headed
    determined := fun r mem x y same => safe.rightDetermined r mem x y
      (eq_of_inst_eq (safe.leftAlgebraic r mem) same)
    undefined := Review.undefined test
    confluent := fun _ before => confluent_of_orthogonal (doc.orthogonal test before) }

/-- Preservation of typing up to conversion follows from the actual
answers of the selected programs and the finite check. -/
theorem Document.up_to (doc : Document C (fun c => fixed c = true) ws es)
    (test : Review.check fixed es = true)
    {r : RewriteRule} (member : (signatureOf es).rule r)
    {Δ : Ctx} {σ : Nat → LF.Term} {T : LF.Term}
    (typed : Dedukti.HasTypeUpTo (signatureOf es) Δ (Dedukti.inst σ r.lhs) T) :
    Dedukti.HasTypeUpTo (signatureOf es) Δ (Dedukti.inst σ r.rhs) T := by
  obtain ⟨⟨_,_,accepted⟩,rules⟩ := doc.realizes
  have facts := doc.computes test
  exact accepted.rules_keep_up_to rules (facts.confluent _ (List.suffix_refl _)) facts.headed
    facts.undefined member typed

/-- A pattern typing and a right side under its extracted assumptions
suffice for full preservation. No confluence oracle or strengthening
hypothesis is needed with this additional evidence. -/
theorem Document.typed_steps (doc : Document C (fun c => fixed c = true) ws es)
    (test : Review.check fixed es = true)
    (each : Review.Typed es) :
    (signatureOf es).RulesPreserveTypes LFProfile.standardLF := by
  obtain ⟨_,_,accepted⟩ := doc.realizes.1
  have facts := doc.computes test
  have valid := accepted.rests
  exact Theory.rulesPreserveTypes_of_typed (facts.confluent _ (List.suffix_refl _)) facts.headed
    valid.bodies valid.types valid.formed (fun r mem => each r (Review.covers (List.suffix_refl _) r mem))

/-- The extra typing obligations are about the finite list the file
actually supplies. The resulting strengthening law is available even
to later arguments with fresh local variables. -/
theorem Document.strengthens (doc : Document C (fun c => fixed c = true) ws es)
    (test : Review.check fixed es = true)
    (each : Review.Typed es) :
    (signatureOf es).Strengthens LFProfile.standardLF :=
  (doc.preserves_iff (doc.computes test)).mp (doc.typed_steps test each)

theorem Document.reduces (doc : Document C (fun c => fixed c = true) ws es)
    (test : Review.check fixed es = true)
    (each : Review.Typed es)
    {Δ : Ctx} {t u A : LF.Term} (formed : WellFormedCtx LFProfile.standardLF (signatureOf es) Δ)
    (typed : LambdaPiModulo (signatureOf es) Δ t A) (red : Reduces (signatureOf es) t u) :
    LambdaPiModulo (signatureOf es) Δ u A := by
  exact doc.computed (doc.computes test) (doc.strengthens test each) formed typed red

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Programs
