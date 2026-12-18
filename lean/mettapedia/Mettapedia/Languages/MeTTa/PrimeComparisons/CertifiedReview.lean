module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPresheaf
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeWireRelatorReflection
public import Mettapedia.TypeTheory.PresheafNativePropositionReadout
public import Mettapedia.GSLT.Topos.PresheafPredicateExtension

/-!
# Review after certified conversion

Each future substitution is tested by a finite certificate against a
literal reply. The resulting predicate is the least stable extension
of the literal tests to the native quotient. It is not a new account
of how the raw service runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.CertifiedReview

open _root_.CategoryTheory Opposite
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.Languages.MeTTa.PrimeCandidates
open DeclarationBased SharedJudgmentFragment
open Presentation FormationSensitiveContextual ScopedComputation
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ReviewImplementation ReviewPresheaf
open NativeWireRelatorReflection

abbrev C := quotientContext common.rules
abbrev Q := quotientProjection common.rules
abbrev atReply := Q.obj source
abbrev Replies := yoneda.obj atReply

def constant (Γ : Context common.rules) (x : Wire) : Γ ⟶ source :=
  toEmpty Γ ≫ fill x

theorem constant_zero (Γ : Context common.rules) (x : Wire) :
    (constant Γ x).substitution 0 = NativeWireData.encode x := by
  change subst Fin.elim0 ((fill x).substitution 0) = _
  exact NativeWireData.subst_encode _ x

def put (Γ : C) (x : Wire) : Γ ⟶ atReply := Q.map (constant Γ.as x)

theorem put_natural {Δ Γ : C} (f : Δ ⟶ Γ) (x : Wire) : f ≫ put Γ x = put Δ x := by
  obtain ⟨g, rfl⟩ := quotientProjection_map_surjective Δ.as Γ.as f
  change Q.map g ≫ Q.map _ = Q.map _
  rw [← Q.map_comp, constant, ← Category.assoc,
    toEmpty_unique _ (g ≫ toEmpty Γ.as), constant]

/-- A semantic equality of substitutions holds precisely when an
executable finite replay can produce that particular reply. -/
theorem put_iff {Γ : Context common.rules} (f : Γ ⟶ source) (x : Wire) :
    Q.map f = put (Q.obj Γ) x ↔ ∃ a, read (f.substitution 0) a = some x := by
  rw [read_iff, NativeRelatorConversionCompletion.AuthoredConv, ← OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity]
  have atZero := constant_zero Γ x
  have eq := quotientProjection_map_eq_iff f (constant Γ x)
  refine eq.trans ?_
  constructor
  · intro h
    exact atZero ▸ h 0
  · intro h i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rw [atZero]
    exact h

theorem put_injective (Γ : C) : Function.Injective (put Γ) := by
  intro x y h
  obtain ⟨a, checked⟩ := (put_iff (constant Γ.as x) y).mp h
  rw [constant_zero] at checked
  exact same_wire (.refl _) (literal x) checked

def accepted (P : Wire → Prop) : Subfunctor Replies where
  obj Γ := {f | ∃ x, P x ∧ f = put Γ.unop x}
  map {Γ Δ} k := by
    rintro f ⟨x, hx, rfl⟩
    exact ⟨x, hx, put_natural k.unop x⟩

theorem mem_put (P : Wire → Prop) (Γ : C) (x : Wire) :
    put Γ x ∈ (accepted P).obj (op Γ) ↔ P x := by
  constructor
  · rintro ⟨y, hy, e⟩
    exact (put_injective Γ e).symm ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

theorem put_closed (x : Wire) : put (Q.obj closed) x = Q.map (fill x) := by
  change Q.map (toEmpty closed ≫ fill x) = _
  rw [← toEmpty_unique closed (𝟙 closed), Category.id_comp]

theorem least (P : Wire → Prop) (A : Subfunctor Replies) :
    accepted P ≤ A ↔ ∀ x, P x → Q.map (fill x) ∈ A.obj (op (Q.obj closed)) := by
  constructor
  · intro h x hx
    rw [← put_closed]
    exact h _ ((mem_put ..).mpr hx)
  · rintro h Γ f ⟨x, hx, rfl⟩
    have member := h x hx
    rw [← put_closed] at member
    have ok := A.map (Q.map (toEmpty Γ.unop.as)).op member
    change Q.map _ ≫ put _ x ∈ A.obj Γ at ok
    rwa [put_natural] at ok

open Mettapedia.TypeTheory.PresheafNativePropositionReadout

theorem mem_iff (P : Wire → Prop) {Γ : Context common.rules} (f : Γ ⟶ source) :
    Q.map f ∈ (accepted P).obj (op (Q.obj Γ)) ↔
      ∃ x, P x ∧ ∃ a, read (f.substitution 0) a = some x := by
  change (∃ x, P x ∧ Q.map f = put (Q.obj Γ) x) ↔ _
  simp only [put_iff]

/-- At the generic reply we get the sieve of all ways of settling
the question positively. It includes successful future fillings even
when the current input is a bare variable. -/
noncomputable def truth (P : Wire → Prop) : Sieve atReply :=
  (characteristic (accepted P)).app (op atReply) (𝟙 atReply)

theorem at_arrow (P : Wire → Prop) {Γ : C} (f : Γ ⟶ atReply) :
    (truth P).arrows f ↔ f ∈ (accepted P).obj (op Γ) := by
  change f ≫ 𝟙 _ ∈ (accepted P).obj (op Γ) ↔ _
  rw [Category.comp_id]

theorem pullback (P : Wire → Prop) {Γ : C} (f : Γ ⟶ atReply) :
    Sieve.pullback f (truth P) = (characteristic (accepted P)).app (op Γ) f := by
  apply Sieve.ext
  intro Δ g
  exact at_arrow P (g ≫ f)

theorem at_put (P : Wire → Prop) (Γ : C) (x : Wire) :
    (truth P).arrows (put Γ x) ↔ P x := (at_arrow ..).trans (mem_put ..)

theorem truth_le_iff (P R : Wire → Prop) :
    truth P ≤ truth R ↔ ∀ x, P x → R x := by
  constructor
  · intro h x hx
    exact (at_put R atReply x).mp (h _ ((at_put P atReply x).mpr hx))
  · intro h Γ f hf
    obtain ⟨x, hx, e⟩ := (at_arrow P f).mp hf
    exact (at_arrow R f).mpr ⟨x, h x hx, e⟩

theorem unsettled (P : Wire → Prop) : ¬ (truth P).arrows (𝟙 atReply) := by
  intro h
  have t := (at_arrow P _).mp h
  rw [← Q.map_id source] at t
  obtain ⟨x, _, a, checked⟩ := (mem_iff P _).mp t
  change read (.var 0) a = some x at checked
  rw [no_open_claim] at checked
  contradiction

theorem at_certificate (P : Wire → Prop) {Γ : Context common.rules}
    (f : Γ ⟶ source) {x : Wire} {a : Claim Γ.arity}
    (ok : read (f.substitution 0) a = some x) :
    (truth P).arrows (Q.map f) ↔ P x := by
  rw [(put_iff f x).mpr ⟨a,ok⟩]
  exact at_put ..

theorem at_decoded (P : Wire → Prop) {Γ : Context common.rules}
    (f : Γ ⟶ source) {x : Wire}
    (ok : NativeWireData.decode (f.substitution 0) = some x) :
    (truth P).arrows (Q.map f) ↔ P x :=
  at_certificate P f (conservative ok).1

def approvesReply (q : Request) (w : World) (x : Wire) :=
  ProviderDeclaration.checkService (m := 0) w.1 w.2 .qualify
    (admissionArgument q (NativeWireData.encode x)) = ProviderReview.decision true

abbrev allows := approvesReply acceptedCandidate.request

theorem at_literal (w : World) (x : Wire) :
    (truth (allows w)).arrows (Q.map (fill x)) ↔ allows w x := by
  rw [← put_closed]
  exact at_put ..

theorem at_computed (w : World) (x : Wire) :
    (truth (allows w)).arrows (Q.map (byProjection x)) ↔ allows w x := by
  rw [← show Q.map (fill x) = Q.map (byProjection x) from quotient_identifies x]
  exact at_literal w x

theorem at_issued (q : Request) (issuer reviewer : World) (c : Candidate) :
    approvesReply q reviewer (checkedReply issuer.1 issuer.2 c) ↔
      ProviderReview.verdict q issuer.1 reviewer.1 issuer.2 reviewer.2 c = true := by
  have act := ProviderReview.service_decision q issuer.1 reviewer.1
    issuer.2 reviewer.2 c
  rw [ProviderReview.first_issued] at act
  unfold approvesReply
  rw [act]
  exact ⟨fun h => Option.some.inj (admissionVerdict_injective
    (NativeWireData.encode_injective h)), fun h => by rw [h]⟩

theorem approvesReply_iff (q : Request) (w : World) (x : Wire) :
    approvesReply q w x ↔ ∃ r, RawInferenceService.decodeReply x = some r ∧
      RawInferenceService.validate w.1 w.2 q r = true := by
  unfold approvesReply ProviderReview.decision
  simp only [ProviderDeclaration.checkService, primitive, admissionArgument_encode,
    NativeWireData.decode_encode, Option.bind_some, RawInferenceService.validateWire,
    RawInferenceService.decode_encode_request]
  cases h : RawInferenceService.decodeReply x with
  | none =>
    constructor
    · intro e
      cases admissionVerdict_injective (NativeWireData.encode_injective e)
    · rintro ⟨_, e, _⟩
      cases e
  | some r =>
    constructor
    · intro e
      exact ⟨r,rfl,Option.some.inj (admissionVerdict_injective
        (NativeWireData.encode_injective e))⟩
    · rintro ⟨_, e, h⟩
      cases e
      exact congrArg (fun b => NativeWireData.encode (n := 0) (admissionVerdict (some b))) h

theorem scope_required {w : World} {x : Wire} (ok : allows w x) : scope = w.2 := by
  obtain ⟨r, _, accepted⟩ := (approvesReply_iff _ w x).mp ok
  obtain ⟨same, _, check⟩ := (RawInferenceService.validate_iff ..).mp accepted
  have required := ((RawInferenceService.check_accepted_iff ..).mp check).1
  rw [same] at required
  exact required

theorem wrong_scope {w : World} (wrong : scope ≠ w.2) : truth (allows w) = ⊥ := by
  apply Sieve.ext
  intro Γ f
  rw [at_arrow]
  constructor
  · rintro ⟨x, h, _⟩
    exact (wrong (scope_required h)).elim
  · intro h
    exact h.elim

theorem good : allows authority acceptedReply := accepted_value

theorem bad : ¬ allows authority rejectedReply := by
  intro ok
  obtain ⟨r, hr, h⟩ := (approvesReply_iff ..).mp ok
  rw [rejectedReply, RawInferenceService.decode_encode_reply, Option.some.injEq] at hr
  subst r
  have wrong := ((RawInferenceService.validate_iff ..).mp h).2.1
  cases wrong

theorem open_question : truth (allows authority) ≠ ⊥ ∧ truth (allows authority) ≠ ⊤ := by
  constructor
  · intro empty
    have h := (at_computed authority acceptedReply).mpr good
    rw [empty] at h
    exact h
  · intro full
    exact unsettled _ (Sieve.id_mem_iff_eq_top.mpr full)

theorem nonmonotone {w : World} (wrong : scope ≠ w.2) :
    ¬ truth (allows authority) ≤ truth (allows w) := by
  intro h
  exact wrong (scope_required ((truth_le_iff ..).mp h _ good))

open Mettapedia.GSLT.Topos

abbrev Literals : Cᵒᵖ ⥤ Type := (Functor.const _).obj Wire

def embed : Literals ⟶ Replies where
  app Γ := TypeCat.ofHom (put Γ.unop)
  naturality _ _ k := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (put_natural k.unop x).symm

def test (P : Wire → Prop) : Subfunctor Literals where
  obj _ := {x | P x}
  map _ := fun _ h => h

theorem image_eq (P : Wire → Prop) : (test P).image embed = accepted P := by
  ext Γ f
  change (∃ x, P x ∧ put Γ.unop x = f) ↔ (∃ x, P x ∧ f = put Γ.unop x)
  simp only [eq_comm]

theorem exact_on_literals (P : Wire → Prop) : (accepted P).preimage embed = test P := by
  ext Γ x
  exact mem_put P Γ.unop x

theorem exact_iff (P : Wire → Prop) (A : Subfunctor Replies) :
    A.preimage embed = test P ↔ accepted P ≤ A ∧ A ≤ forallAlong embed (test P) := by
  rw [PredicateExtension.interval, image_eq]

/-- Every extension with the original literal tests agrees on the
part supported by actual data. -/
theorem backed (P : Wire → Prop) (A : Subfunctor Replies) (h : A.preimage embed = test P) :
    A ⊓ Subfunctor.range embed = accepted P :=
  (PredicateExtension.restrict_to_range embed _ h).trans (image_eq P)

/-- A list terminator is well typed as Data but is not a reply. -/
def terminator : closed ⟶ source :=
  ⟨load (.const NativeWireData.nilName), by
    intro i
    exact Fin.cases (HOLNativeRelatorCompatibility.wire_typing (NativeWireData.nil_typing .nil))
      (fun j => Fin.elim0 j) i⟩

theorem no_completion {Γ : C} (k : Γ ⟶ Q.obj closed) (x : Wire) :
    put Γ x ≠ k ≫ Q.map terminator := by
  obtain ⟨f, rfl⟩ := quotientProjection_map_surjective Γ.as closed k
  intro eq
  obtain ⟨a, checked⟩ := (put_iff (f ≫ terminator) x).mp ((Q.map_comp f terminator).trans eq.symm)
  change read (.const NativeWireData.nilName) a = some x at checked
  rw [no_nil_claim] at checked
  contradiction

/-- Universal agreement can be vacuous even for a closed typed
input. Both extensions nevertheless agree on every literal. -/
theorem vacuity (P : Wire → Prop) :
    Q.map terminator ∈ (forallAlong embed (test P)).obj (op (Q.obj closed)) ∧
    Q.map terminator ∉ (accepted P).obj (op (Q.obj closed)) := by
  constructor
  · intro Γ k x h
    exact (no_completion k.unop x h).elim
  · rintro ⟨x, _, h⟩
    exact no_completion (𝟙 _) x (h.symm.trans (Category.id_comp _).symm)

theorem ambiguous (P : Wire → Prop) :
    (forallAlong embed (test P)).preimage embed = test P ∧
      accepted P < forallAlong embed (test P) := by
  have le := ((exact_iff _ _).mp (exact_on_literals P)).2
  exact ⟨(exact_iff ..).mpr ⟨le, le_rfl⟩,
    lt_of_le_not_ge le (fun h => (vacuity P).2 (h _ (vacuity P).1))⟩

theorem unique_with_reply (P : Wire → Prop) :
    ∃! A : Subfunctor Replies, A.preimage embed = test P ∧ A ≤ Subfunctor.range embed := by
  refine ⟨accepted P, ⟨exact_on_literals P, ?_⟩, ?_⟩
  · rintro Γ f ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro A ⟨h, r⟩
    exact (inf_eq_left.mpr r).symm.trans (backed P A h)

/-- The open question classified by the quotient gives exactly the
observable approval of a completed branch, even for a nonliteral
submission whose conversion is supplied independently. -/
theorem branch_iff (q : Request) (issuer reviewer : World) (c : Candidate)
    {Γ : Context common.rules} {f : Γ ⟶ source} {a : Claim Γ.arity}
    (receipt : read (f.substitution 0) a = some (checkedReply issuer.1 issuer.2 c))
    (b : Tower.Tm 1) (t : ProviderStrategies.Service) {m : ProviderStrategies.State}
    (member : m ∈ ProviderReview.runReview q b t issuer.1 reviewer.1 issuer.2 reviewer.2 c) :
    (truth (approvesReply q reviewer)).arrows (Q.map f) ↔
      ProviderReview.accepted (nativeResult m) :=
  (at_certificate _ f receipt).trans ((at_issued q issuer reviewer c).trans
    (ProviderReview.any_accepted_iff _ _ _ _ _ _ _ _ member).symm)

theorem projecting_certificate (x : Wire) :
    ∃ a, read ((byProjection x).substitution 0) a = some x :=
  ⟨_, projected HOLNativeRelatorCompatibility.holSequenceSingleton x⟩

theorem run_iff (q : Request) (issuer reviewer : World) (c : Candidate)
    {Γ : Context common.rules} {f : Γ ⟶ source} {a : Claim Γ.arity}
    (receipt : read (f.substitution 0) a = some (checkedReply issuer.1 issuer.2 c))
    (b : Tower.Tm 1) (t : ProviderStrategies.Service) :
    (truth (approvesReply q reviewer)).arrows (Q.map f) ↔
      ∃ m ∈ ProviderReview.runReview q b t issuer.1 reviewer.1 issuer.2 reviewer.2 c,
        ProviderReview.accepted (nativeResult m) := by
  constructor
  · intro settled
    obtain ⟨m, member⟩ :=
      ProviderReview.inhabited q b t issuer.1 reviewer.1 issuer.2 reviewer.2 c
    exact ⟨m, member, (branch_iff q issuer reviewer c receipt b t member).mp settled⟩
  · rintro ⟨m, member, ok⟩
    exact (branch_iff q issuer reviewer c receipt b t member).mpr ok

open Mettapedia.GSLT.LanguageDef
open InferenceChecker InferenceVocabularyExtension
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- On an issued article, the classification of an arbitrary
certified substitution is computable by the scope and the vocabulary
test alone. No replay of the second, open call is needed. -/
theorem retention_iff (d : ValidatedCalculusLanguageDef)
    (e : ValidatedCalculusLanguageExtension d) (old now : Scope)
    (goal : Pattern) (p : RawProof) (initial : (runtime d).checkRaw goal p = true)
    {Γ : Context common.rules} {f : Γ ⟶ source} {a : Claim Γ.arity}
    (receipt : read (f.substitution 0) a = some (checkedReply d old
      (RawInferenceService.canonicalCandidate old goal p))) :
    (truth (approvesReply (RawInferenceService.canonicalCandidate old goal p).request
      (e.target,now))).arrows (Q.map f) ↔
      old = now ∧ recheck e (refs p) = true := by
  let c := RawInferenceService.canonicalCandidate old goal p
  let svc := ProviderDeclaration.checkService (m := 0) d old
  exact (run_iff c.request (d,old) (e.target,now) c receipt (.var 0) svc).trans
    (ReviewTransport.keep_iff _ _ old now d e goal p initial)

theorem settled_iff {Γ : C} (P R : Wire → Prop) (x y : Wire) :
    Sieve.pullback (put Γ x) (truth P) = Sieve.pullback (put Γ y) (truth R) ↔
      (P x ↔ R y) := by
  have test {Δ : C} (k : Δ ⟶ Γ) (T : Wire → Prop) (z : Wire) :
      (Sieve.pullback (put Γ z) (truth T)).arrows k ↔ T z := by
    rw [Sieve.pullback_apply, put_natural]
    exact at_put ..
  constructor
  · intro eq
    rw [← test (𝟙 Γ) P, ← test (𝟙 Γ) R, eq]
  · intro eq
    apply Sieve.ext
    intro Δ k
    exact (test k P x).trans (eq.trans (test k R y).symm)

open InferenceVocabularyExtension.Controls

noncomputable def after (s : Scope) (e : ValidatedCalculusLanguageExtension corpus)
    (goal : Pattern) (p : RawProof) : Sieve (Q.obj closed) :=
  let c := RawInferenceService.canonicalCandidate s goal p
  Sieve.pullback (Q.map (byProjection (checkedReply corpus s c)))
    (truth (approvesReply c.request (e.target, s)))

theorem after_iff (s : Scope) (e : ValidatedCalculusLanguageExtension corpus)
    (x : Pattern) (p : RawProof) (ok : (runtime corpus).checkRaw x p = true)
    {Γ : C} (k : Γ ⟶ Q.obj closed) :
    (after s e x p).arrows k ↔ (runtime e.target).checkRaw x p = true := by
  let c := RawInferenceService.canonicalCandidate s x p
  let reply := checkedReply corpus s c
  obtain ⟨a, cert⟩ := projecting_certificate reply
  have eq := (put_iff (byProjection reply) reply).mpr ⟨a,cert⟩
  have kept := retention_iff corpus e s s x p ok cert
  rw [eq, at_put, eq_self, true_and, recheck_exact e ok] at kept
  change (Sieve.pullback (Q.map (byProjection reply))
    (truth (approvesReply c.request (e.target, s)))).arrows k ↔ _
  rw [eq, Sieve.pullback_apply, put_natural, at_put]
  exact kept

/-- Equality of the future truth values, even after pulling them
back along a computed presentation of each receipt. This does not
give equality of articles, program traces or the original goals. -/
theorem future_truth_iff (s : Scope) {x y : Pattern} {a b : RawProof}
    (first : (runtime corpus).checkRaw x a = true)
    (second : (runtime corpus).checkRaw y b = true) :
    (∀ e, after s e x a = after s e y b) ↔ exposed corpus a = exposed corpus b := by
  rw [← future_iff first second]
  constructor
  · intro same e
    rw [Bool.eq_iff_iff, ← after_iff s e _ _ first (𝟙 _), ← after_iff s e _ _ second (𝟙 _), same]
  · intro test e
    apply Sieve.ext
    intro Γ k
    rw [after_iff s e _ _ first k, after_iff s e _ _ second k, test e]

theorem two_edits (s : Scope) :
    after s (unary "U" (by decide)) ReviewTransport.goalA factProof = ⊤ ∧
    after s (unary "A" (by decide)) ReviewTransport.goalA factProof = ⊥ := by
  constructor
  · apply Sieve.id_mem_iff_eq_top.mp
    apply (after_iff s _ _ _ fact_initial _).mpr
    have saved := ReviewTransport.unrelated_edit (.var 0)
      (ProviderDeclaration.checkService corpus s) s
    exact ((ReviewTransport.run_iff ..).mp saved).2.2
  · apply Sieve.ext
    intro Γ k
    rw [after_iff s _ _ _ fact_initial k, old_fact_now_structural.2]
    exact iff_of_false Bool.false_ne_true (fun h => h)

end Mettapedia.Languages.MeTTa.PrimeComparisons.CertifiedReview
