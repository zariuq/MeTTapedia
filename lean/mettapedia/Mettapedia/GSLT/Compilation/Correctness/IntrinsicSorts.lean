module

public import Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments
public import Mettapedia.Logic.TierZero.Certification.IntrinsicExtrinsic

/-!
# Intrinsic sorts: a GSLT with dependent sorts compiles through its typing judgments

A presentation whose judgments are sorts over terms, such as `Tm(A)` for a type `A`, is **intrinsic**
(Church style): its derivation trees are its terms, so only well-sorted terms exist. Its judgments, its
rule instances and their premise positions form a judgment signature (`judgments`), whose provability is
what the presentation derives (`holds_iff_provable`). So the transform step of the compiled presentation
answers a sort exactly when an intrinsic term inhabits it (`transform_iff_inhabited`).

**Raw readings and the typing presentation.** A raw reading (`RawReading`) gives each head a raw sort and
each rule occurrence the raw term of its conclusion, built from the rule's unknowns and one unknown per
premise: the premise's raw term, of its raw sort in the premise's context, so a premise under binders has a
second-order unknown. Raw terms carry no typing. The **typing presentation** (`RawReading.extrinsic`, Curry
style) has one typing rule at each rule occurrence. Its judgments are the judgments with the raw term as one
more argument (`typingJudgment`); the typing rule's premises type the premise terms and its conclusion types
the rule's raw term. The reading's raw syntax (`RawReading.raw`) builds, for each rule instance, its raw term
from raw arguments of the right sorts and contexts.

**The theorems**, with nothing assumed of the presentation or of the reading:
* `RawReading.extrinsic_holds_iff`: the typing presentation derives `t : J` exactly when the typing
  judgments of the judgment signature, over the reading's raw syntax, prove it.
* `RawReading.extrinsic_holds_iff_erase`: hence exactly when `t` is the erasure of an intrinsic term at `J`;
  and the transform step of the compiled typing presentation answers `t : J` exactly then
  (`RawReading.transform_iff_erase`).
* `RawReading.intrinsicTermsEquiv`, `RawReading.answersEquiv`: when erasure at `J` is injective, the
  intrinsic terms at `J` are in bijection with the raw terms the typing presentation derives at `J`, and with
  the raw terms the transform step answers at `J`.

**Controls** (`Controls`): typed combinators, with types as terms: `K : A → B → A`, `S`, and application,
whose conclusion forgets the type of its argument. The Curry-style reading has the constants `k`, `s` and
application. Positive: `S K K` has type `o → o` (`skk_typed`), and the transform step answers it
(`skk_answered`); the intrinsic sort `Tm(o → o)` is answered (`arrow_inhabited`). Negative: `k` does not have
the base type `o` (`k_not_base`, `k_not_answered`). Erasure loses terms: `S K K` at `o → o` is the erasure of
two different intrinsic terms, which differ in the type that application forgets (`skk_two_terms`). So
erasure at `o → o` is not injective, and the raw terms answered there are not the intrinsic terms
(`skk_erasure_loses`).

Not covered: sorts that depend on terms of the same syntax, typed by it, as in Martin-Löf type theory, where
the sort of a conclusion depends on the terms of its premises; there the bridge is Streicher's initiality
theorem. Premises with hypotheses (the intrinsic `λ`, whose body assumes a term of its domain) are not read
here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IntrinsicSorts

open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator instantiateArgs
  instantiate_generator instantiateArgs_comp Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual (extend
  weakenNames copair)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open HypotheticalJudgments (appendArgs splitArgs splitArgs_appendArgs instantiateArgs_appendArgs copair_own)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.JudgmentDerivation.Signature (RawSyntax typing erase erase_node erase_onto
  erase_typable wellTypedEquiv toWellTyped wellTyped_bijective_iff)

/-- Instantiation of the unknowns of a term (the term-level operation). -/
local notation "inst" => Mettapedia.OSLF.Binding.ContextualFamily.instantiate

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}

/-! ## A presentation's derivation trees as a judgment signature -/

/-- **A rule instance concluding a judgment**: a rule occurrence and an assignment of its unknowns at
which its conclusion is the judgment. -/
structure Concluding (G : Presentation arity) {B : Frame S} (J : Judgment arity B) where
  site : G.Site
  assignment : Assignment (G.rule site).frame.arity B.arity
  concludes : (G.rule site).conclusion.instantiate assignment = J

/-- **The judgment signature of a presentation** at the object frame `B`: its judgments are the judgments
at `B`, a rule at a judgment is a rule instance concluding it, and its premise positions are those of the
rule's premise list. Its derivations are the presentation's derivation trees, the intrinsic terms. -/
def judgments (G : Presentation arity) (B : Frame S) : TypeTheory.JudgmentDerivation.Signature where
  Judgment := Judgment arity B
  Rule J := Concluding G J
  Premise r := Fin (G.rule r.site).premises.length
  hypothesis r p := ((G.rule r.site).premises.get p).instantiate r.assignment

section Judgments

variable (G : Presentation arity) {B : Frame S}

/-- **A presentation derives exactly the provable judgments of its judgment signature.** -/
theorem holds_iff_provable (J : Judgment arity B) : G.Holds J ↔ (judgments G B).Provable J := by
  constructor
  · intro holds
    induction holds with
    | rule site assignment _ ih =>
        exact TypeTheory.JudgmentDerivation.Signature.Provable.rule (judgments G B)
          (j := (G.rule site).conclusion.instantiate assignment) ⟨site, assignment, rfl⟩
          fun p => ih _ (List.get_mem _ p)
  · intro provable
    refine TypeTheory.JudgmentDerivation.Signature.Provable.induction (judgments G B)
      (motive := fun J => G.Holds J) ?_ provable
    rintro J ⟨site, assignment, rfl⟩ premises
    refine Presentation.Holds.rule (G := G) site assignment fun premise member => ?_
    obtain ⟨p, rfl⟩ := List.mem_iff_get.mp member
    exact premises p

/-- **The transform step of the compiled presentation answers a judgment exactly when an intrinsic term
inhabits it**, when every judgment is a label. -/
theorem transform_iff_inhabited {Request Value : Type} [DecidableEq Value]
    (label : Request → Value → Judgment arity B) (surjective : ∀ J : Judgment arity B, ∃ q v, label q v = J)
    (q : Request) (v : Value) :
    (G.firings label).calls.leastModel q v ↔ Nonempty (Derivation (judgments G B) (label q v)) :=
  (Presentation.transform_iff_holds G label surjective q v).trans (holds_iff_provable G (label q v))

end Judgments

/-! ## Typing judgments -/

section TypingJudgments

/-- The heads of the typing judgments: each head with its raw term as one more argument. -/
abbrev typedArity (arity : Head → List (MetaArity S)) (sort : Head → S.Srt) (head : Head) :
    List (MetaArity S) :=
  arity head ++ [([], sort head)]

/-- One argument. -/
abbrev oneArg {T : Signature} {Γ : Ctx T} {s : T.Srt} (t : Term T Γ s) : Args T [([], s)] Γ :=
  .cons t .nil

/-- The term of a one-argument list. -/
def theArg {T : Signature} {Γ : Ctx T} {s : T.Srt} : Args T [([], s)] Γ → Term T Γ s
  | .cons t .nil => t

variable (sort : Head → S.Srt)

/-- **The typing judgment** `t : J`: the judgment `J` with the raw term `t` as its last argument. -/
def typingJudgment {F : Frame S} (J : Judgment arity F)
    (t : Term (signature S F.arity) J.context (sort J.head)) : Judgment (typedArity arity sort) F :=
  ⟨J.head, J.context, appendArgs (T := signature S F.arity) J.arguments (oneArg t)⟩

/-- The judgment of a typing judgment. -/
def judgmentOf {F : Frame S} (K : Judgment (typedArity arity sort) F) : Judgment arity F :=
  ⟨K.head, K.context, (splitArgs (T := signature S F.arity) (arity K.head) K.arguments).1⟩

/-- The raw term of a typing judgment. -/
def rawOf {F : Frame S} (K : Judgment (typedArity arity sort) F) :
    Term (signature S F.arity) K.context (sort K.head) :=
  theArg (splitArgs (T := signature S F.arity) (arity K.head) K.arguments).2

theorem judgmentOf_typingJudgment {F : Frame S} (J : Judgment arity F)
    (t : Term (signature S F.arity) J.context (sort J.head)) : judgmentOf sort (typingJudgment sort J t) = J :=
  congrArg (fun parts : Args (signature S F.arity) (arity J.head) J.context ×
      Args (signature S F.arity) [([], sort J.head)] J.context => (⟨J.head, J.context, parts.1⟩ : Judgment arity F))
    (splitArgs_appendArgs (T := signature S F.arity) J.arguments (oneArg t))

theorem rawOf_typingJudgment {F : Frame S} (J : Judgment arity F)
    (t : Term (signature S F.arity) J.context (sort J.head)) : rawOf sort (typingJudgment sort J t) = t :=
  congrArg (fun parts : Args (signature S F.arity) (arity J.head) J.context ×
      Args (signature S F.arity) [([], sort J.head)] J.context => theArg parts.2)
    (splitArgs_appendArgs (T := signature S F.arity) J.arguments (oneArg t))

/-- Instantiation acts on the judgment and on the raw term. -/
theorem typingJudgment_instantiate {F F' : Frame S} (σ : Assignment F.arity F'.arity) (J : Judgment arity F)
    (t : Term (signature S F.arity) J.context (sort J.head)) :
    (typingJudgment sort J t).instantiate σ = typingJudgment sort (J.instantiate σ) (inst σ t) :=
  congrArg (Judgment.mk J.head J.context) (instantiateArgs_appendArgs σ J.arguments (oneArg t))

/-- Typing judgments with equal arguments and equal raw terms are equal. -/
theorem typingJudgment_congr {F : Frame S} (head : Head) (context : Ctx S)
    {a a' : Args (signature S F.arity) (arity head) context} (arguments : a = a')
    {t t' : Term (signature S F.arity) context (sort head)} (term : t = t') :
    typingJudgment sort ⟨head, context, a⟩ t = typingJudgment sort ⟨head, context, a'⟩ t' := by
  subst arguments term
  rfl

variable {sort}

/-- **A typing judgment determines its judgment and its raw term.** -/
theorem typingJudgment_inj {F : Frame S} {J J' : Judgment arity F}
    {t : Term (signature S F.arity) J.context (sort J.head)}
    {t' : Term (signature S F.arity) J'.context (sort J'.head)}
    (same : typingJudgment sort J t = typingJudgment sort J' t') : J = J' ∧ HEq t t' := by
  have judged : J = J' := by
    have decoded := congrArg (judgmentOf sort) same
    rwa [judgmentOf_typingJudgment, judgmentOf_typingJudgment] at decoded
  subst judged
  refine ⟨rfl, ?_⟩
  have decoded := congr_arg_heq (rawOf sort) same
  rwa [rawOf_typingJudgment, rawOf_typingJudgment] at decoded

end TypingJudgments

/-! ## Raw readings -/

/-- The premise terms of a rule: one unknown per premise, of the premise's raw sort in its context. -/
abbrev premiseFrame (sort : Head → S.Srt) (rule : ContextualInference arity) : Frame S :=
  ⟨Fin rule.premises.length, fun p => ((rule.premises.get p).context, sort (rule.premises.get p).head)⟩

/-- A rule's unknowns together with its premise terms. -/
abbrev rawFrame (sort : Head → S.Srt) (rule : ContextualInference arity) : Frame S :=
  extend S rule.frame (premiseFrame sort rule)

/-- **A raw reading** of a presentation: a raw sort for each head and, at each rule occurrence, the raw
term of its conclusion, built from the rule's unknowns and its premise terms. It carries no typing. -/
structure RawReading (G : Presentation arity) where
  sort : Head → S.Srt
  term : (site : G.Site) → Term (signature S (rawFrame sort (G.rule site)).arity)
    (G.rule site).conclusion.context (sort (G.rule site).conclusion.head)

/-- Raw terms at the object frame `B`, each with its context and sort. -/
abbrev RawTerm (B : Frame S) : Type := Σ Γ : Ctx S, Σ s : S.Srt, Term (signature S B.arity) Γ s

theorem rawTerm_inj {B : Frame S} {Γ : Ctx S} {s : S.Srt} {t t' : Term (signature S B.arity) Γ s}
    (same : (some ⟨Γ, s, t⟩ : Option (RawTerm B)) = some ⟨Γ, s, t'⟩) : t = t' := by
  cases same
  rfl

namespace RawReading

variable {G : Presentation arity} (R : RawReading G)

/-! ### The raw syntax of a reading -/

/-- **Premise terms that fit** a rule occurrence: at every premise, a raw term of its raw sort in its
context. -/
def Fits (site : G.Site) {B : Frame S} (ts : Fin (G.rule site).premises.length → Option (RawTerm B)) :
    Prop :=
  ∀ p, ∃ t : Term (signature S B.arity) ((G.rule site).premises.get p).context
      (R.sort ((G.rule site).premises.get p).head), ts p = some ⟨_, _, t⟩

/-- The raw term of a rule instance, at the rule's unknowns `σ` and premise terms `τ`. -/
def built (site : G.Site) {B : Frame S} (σ : Assignment (G.rule site).frame.arity B.arity)
    (τ : Assignment (premiseFrame R.sort (G.rule site)).arity B.arity) : RawTerm B :=
  ⟨(G.rule site).conclusion.context, R.sort (G.rule site).conclusion.head, inst (copair S σ τ) (R.term site)⟩

open Classical in
/-- **The raw syntax of a reading**: a rule instance applied to premise terms that fit builds the rule's
raw term; other arguments build nothing. -/
noncomputable def raw (B : Frame S) : RawSyntax (judgments G B) (Option (RawTerm B)) where
  build := fun {J} (r : Concluding G J) (ts : Fin (G.rule r.site).premises.length → Option (RawTerm B)) =>
    if fits : R.Fits r.site ts then some (R.built r.site r.assignment fun p => (fits p).choose) else none

open Classical in
theorem raw_build {B : Frame S} {J : Judgment arity B} (r : Concluding G J)
    (ts : Fin (G.rule r.site).premises.length → Option (RawTerm B)) :
    (R.raw B).build r ts =
      if fits : R.Fits r.site ts then some (R.built r.site r.assignment fun p => (fits p).choose) else none :=
  rfl

/-- A rule instance applied to premise terms of the right sorts and contexts builds the rule's raw term. -/
theorem build_fits {B : Frame S} {J : Judgment arity B} (r : Concluding G J)
    (τ : Assignment (premiseFrame R.sort (G.rule r.site)).arity B.arity) :
    (R.raw B).build r (fun (p : Fin (G.rule r.site).premises.length) => some ⟨_, _, τ p⟩) =
      some (R.built r.site r.assignment τ) := by
  have fits : R.Fits r.site (fun (p : Fin (G.rule r.site).premises.length) => some ⟨_, _, τ p⟩) :=
    fun p => ⟨τ p, rfl⟩
  have chosen : (fun p => (fits p).choose) = τ :=
    funext fun p => (rawTerm_inj (fits p).choose_spec).symm
  exact (R.raw_build r _).trans
    ((dite_eq_left fits).trans (congrArg (fun τ' => some (R.built r.site r.assignment τ')) chosen))

/-- The erasure of an intrinsic term whose children erase to premise terms. -/
theorem erase_node_of {B : Frame S} {J : Judgment arity B} (r : Concluding G J)
    (children : (p : (judgments G B).Premise r) → Derivation (judgments G B) ((judgments G B).hypothesis r p))
    (τ : Assignment (premiseFrame R.sort (G.rule r.site)).arity B.arity)
    (erased : ∀ p, erase (R.raw B) (children p) = some ⟨_, _, τ p⟩) :
    erase (R.raw B) (.node r children) = some (R.built r.site r.assignment τ) :=
  (erase_node (R.raw B) r children).trans
    ((congrArg ((R.raw B).build r) (funext erased)).trans (R.build_fits r τ))

/-! ### The typing presentation -/

/-- The typed premise at position `p` of the typing rule at a rule occurrence: the premise, read in the
rule's frame, with its premise term. -/
def typedPremise (site : G.Site) (p : Fin (G.rule site).premises.length) :
    Judgment (typedArity arity R.sort) (rawFrame R.sort (G.rule site)) :=
  typingJudgment R.sort
    (((G.rule site).premises.get p).instantiate
      (weakenNames S (G.rule site).frame (premiseFrame R.sort (G.rule site))))
    (generator (rawFrame R.sort (G.rule site)).arity (Sum.inr p))

/-- **The typing rule** at a rule occurrence: its unknowns are the rule's own and its premise terms, its
premises type the premise terms, and its conclusion types the rule's raw term. -/
def typingRule (site : G.Site) : ContextualInference (typedArity arity R.sort) where
  frame := rawFrame R.sort (G.rule site)
  premises := List.ofFn (R.typedPremise site)
  conclusion := typingJudgment R.sort
    ((G.rule site).conclusion.instantiate (weakenNames S (G.rule site).frame (premiseFrame R.sort (G.rule site))))
    (R.term site)

/-- **The typing presentation** of a raw reading: one typing rule at each rule occurrence. -/
def extrinsic : Presentation (typedArity arity R.sort) := ⟨G.Site, R.typingRule⟩

theorem mem_premises (site : G.Site)
    {premise : Judgment (typedArity arity R.sort) (rawFrame R.sort (G.rule site))} :
    premise ∈ (R.extrinsic.rule site).premises ↔ ∃ p, R.typedPremise site p = premise :=
  List.mem_ofFn (f := R.typedPremise site)

/-- An assignment of a typing rule's unknowns is the rule's own unknowns and its premise terms. -/
theorem assignment_split (site : G.Site) {B : Frame S}
    (ρ : Assignment (R.extrinsic.rule site).frame.arity B.arity) :
    ∃ (σ : Assignment (G.rule site).frame.arity B.arity)
      (τ : Assignment (premiseFrame R.sort (G.rule site)).arity B.arity), ρ = copair S σ τ :=
  ⟨fun name => ρ (Sum.inl name), fun p => ρ (Sum.inr p), funext fun name => by cases name <;> rfl⟩

theorem typedPremise_instantiate (site : G.Site) {B : Frame S} (σ : Assignment (G.rule site).frame.arity B.arity)
    (τ : Assignment (premiseFrame R.sort (G.rule site)).arity B.arity) (p : Fin (G.rule site).premises.length) :
    (R.typedPremise site p).instantiate (copair S σ τ) =
      typingJudgment R.sort (((G.rule site).premises.get p).instantiate σ) (τ p) := by
  refine (typingJudgment_instantiate R.sort (copair S σ τ)
    (((G.rule site).premises.get p).instantiate (weakenNames S (G.rule site).frame (premiseFrame R.sort (G.rule site))))
    (generator (rawFrame R.sort (G.rule site)).arity (Sum.inr p))).trans ?_
  exact typingJudgment_congr R.sort ((G.rule site).premises.get p).head ((G.rule site).premises.get p).context
    (show instantiateArgs (copair S σ τ) (instantiateArgs
        (weakenNames S (G.rule site).frame (premiseFrame R.sort (G.rule site)))
        ((G.rule site).premises.get p).arguments) = instantiateArgs σ ((G.rule site).premises.get p).arguments by
      rw [instantiateArgs_comp, copair_own])
    (instantiate_generator (copair S σ τ) (Sum.inr p))

theorem conclusion_instantiate (site : G.Site) {B : Frame S} (σ : Assignment (G.rule site).frame.arity B.arity)
    (τ : Assignment (premiseFrame R.sort (G.rule site)).arity B.arity) :
    (R.extrinsic.rule site).conclusion.instantiate (copair S σ τ) =
      typingJudgment R.sort ((G.rule site).conclusion.instantiate σ) (inst (copair S σ τ) (R.term site)) := by
  change (typingJudgment R.sort ((G.rule site).conclusion.instantiate
      (weakenNames S (G.rule site).frame (premiseFrame R.sort (G.rule site)))) (R.term site)).instantiate
      (copair S σ τ) = _
  refine (typingJudgment_instantiate R.sort (copair S σ τ) _ _).trans ?_
  exact typingJudgment_congr R.sort (G.rule site).conclusion.head (G.rule site).conclusion.context
    (show instantiateArgs (copair S σ τ) (instantiateArgs
        (weakenNames S (G.rule site).frame (premiseFrame R.sort (G.rule site)))
        (G.rule site).conclusion.arguments) = instantiateArgs σ (G.rule site).conclusion.arguments by
      rw [instantiateArgs_comp, copair_own])
    rfl

/-- **A typing rule fires** at the rule's unknowns and at premise terms whose typing judgments hold. -/
theorem extrinsic_fires (site : G.Site) {B : Frame S} (σ : Assignment (G.rule site).frame.arity B.arity)
    (τ : Assignment (premiseFrame R.sort (G.rule site)).arity B.arity)
    (premises : ∀ p,
      R.extrinsic.Holds (typingJudgment R.sort (((G.rule site).premises.get p).instantiate σ) (τ p))) :
    R.extrinsic.Holds
      (typingJudgment R.sort ((G.rule site).conclusion.instantiate σ) (inst (copair S σ τ) (R.term site))) := by
  rw [← R.conclusion_instantiate site σ τ]
  refine Presentation.Holds.rule (G := R.extrinsic) site (copair S σ τ) fun premise member => ?_
  obtain ⟨p, rfl⟩ := (R.mem_premises site).mp member
  have holds := premises p
  rw [← R.typedPremise_instantiate site σ τ p] at holds
  exact holds

/-- Transport of a derived typing judgment along equal judgments and raw terms. -/
theorem holds_congr {B : Frame S} {J J' : Judgment arity B}
    {t : Term (signature S B.arity) J.context (R.sort J.head)}
    {t' : Term (signature S B.arity) J'.context (R.sort J'.head)}
    (same : J = J') (term : HEq t t') (holds : R.extrinsic.Holds (typingJudgment R.sort J t)) :
    R.extrinsic.Holds (typingJudgment R.sort J' t') := by
  subst same
  obtain rfl := eq_of_heq term
  exact holds

/-- A typing rule fires, with its conclusion named. -/
theorem fires (site : G.Site) {B : Frame S} (σ : Assignment (G.rule site).frame.arity B.arity)
    (τ : Assignment (premiseFrame R.sort (G.rule site)).arity B.arity)
    (premises : ∀ p,
      R.extrinsic.Holds (typingJudgment R.sort (((G.rule site).premises.get p).instantiate σ) (τ p)))
    {J : Judgment arity B} {t : Term (signature S B.arity) J.context (R.sort J.head)}
    (concludes : (G.rule site).conclusion.instantiate σ = J) (term : HEq (inst (copair S σ τ) (R.term site)) t) :
    R.extrinsic.Holds (typingJudgment R.sort J t) :=
  R.holds_congr concludes term (R.extrinsic_fires site σ τ premises)

/-! ### The typing presentation derives exactly the typing judgments -/

/-- What the typing presentation derives is proved by the typing judgments over the raw syntax. -/
theorem provable_of_holds {B : Frame S} {K : Judgment (typedArity arity R.sort) B}
    (holds : R.extrinsic.Holds K) :
    ∀ (J : Judgment arity B) (t : Term (signature S B.arity) J.context (R.sort J.head)),
      K = typingJudgment R.sort J t → (typing (R.raw B)).Provable (some ⟨J.context, R.sort J.head, t⟩, J) := by
  induction holds with
  | rule site ρ _ ih =>
      intro J t same
      obtain ⟨σ, τ, rfl⟩ := R.assignment_split site ρ
      have same := (R.conclusion_instantiate site σ τ).symm.trans same
      obtain ⟨rfl, same⟩ := typingJudgment_inj same
      obtain rfl := eq_of_heq same
      exact TypeTheory.JudgmentDerivation.Signature.Provable.rule (typing (R.raw B))
        (j := (some (R.built site σ τ), (G.rule site).conclusion.instantiate σ))
        ⟨⟨⟨site, σ, rfl⟩, fun p => some ⟨_, _, τ p⟩⟩, R.build_fits ⟨site, σ, rfl⟩ τ⟩
        fun p => ih _ ((R.mem_premises site).mpr ⟨p, rfl⟩) _ _ (R.typedPremise_instantiate site σ τ p)

/-- Every typing derivation types a raw term of its judgment's sort and context, which the typing
presentation derives. -/
theorem typed_of_typing {B : Frame S} {x : Option (RawTerm B) × Judgment arity B}
    (provable : (typing (R.raw B)).Provable x) :
    ∃ t : Term (signature S B.arity) x.2.context (R.sort x.2.head),
      x.1 = some ⟨x.2.context, R.sort x.2.head, t⟩ ∧ R.extrinsic.Holds (typingJudgment R.sort x.2 t) := by
  refine TypeTheory.JudgmentDerivation.Signature.Provable.induction (typing (R.raw B))
    (motive := fun x : Option (RawTerm B) × Judgment arity B =>
      ∃ t : Term (signature S B.arity) x.2.context (R.sort x.2.head),
        x.1 = some ⟨x.2.context, R.sort x.2.head, t⟩ ∧ R.extrinsic.Holds (typingJudgment R.sort x.2 t))
    ?_ provable
  rintro ⟨erased, J⟩ ⟨⟨⟨site, σ, concludes⟩, ts⟩, built⟩ premises
  change Judgment.instantiate σ (G.rule site).conclusion = J at concludes
  subst concludes
  have fitted : ∀ p : Fin (G.rule site).premises.length,
      ∃ t : Term (signature S B.arity) ((G.rule site).premises.get p).context
          (R.sort ((G.rule site).premises.get p).head),
        ts p = some ⟨_, _, t⟩ ∧
          R.extrinsic.Holds (typingJudgment R.sort (((G.rule site).premises.get p).instantiate σ) t) :=
    premises
  choose τ found holds using fitted
  obtain rfl : ts = fun p => some ⟨_, _, τ p⟩ := funext found
  obtain rfl : erased = some (R.built site σ τ) := built.symm.trans (R.build_fits ⟨site, σ, rfl⟩ τ)
  exact ⟨_, rfl, R.extrinsic_fires site σ τ holds⟩

/-- A raw term the typing judgments type at `J` is a term of `J`'s raw sort in its context, which the typing
presentation derives. -/
theorem typed_of_provable {B : Frame S} {J : Judgment arity B} {x : Option (RawTerm B)}
    (provable : (typing (R.raw B)).Provable (x, J)) :
    ∃ t : Term (signature S B.arity) J.context (R.sort J.head),
      x = some ⟨J.context, R.sort J.head, t⟩ ∧ R.extrinsic.Holds (typingJudgment R.sort J t) :=
  R.typed_of_typing provable

/-- **The typing presentation derives `t : J` exactly when the typing judgments of the judgment signature,
over the reading's raw syntax, prove it.** -/
theorem extrinsic_holds_iff {B : Frame S} (J : Judgment arity B)
    (t : Term (signature S B.arity) J.context (R.sort J.head)) :
    R.extrinsic.Holds (typingJudgment R.sort J t) ↔
      (typing (R.raw B)).Provable (some ⟨J.context, R.sort J.head, t⟩, J) := by
  constructor
  · intro holds
    exact R.provable_of_holds holds J t rfl
  · intro provable
    obtain ⟨t', same, holds⟩ := R.typed_of_provable provable
    obtain rfl := rawTerm_inj same
    exact holds

/-- **The typing presentation derives `t : J` exactly when `t` is the erasure of an intrinsic term at
`J`.** -/
theorem extrinsic_holds_iff_erase {B : Frame S} (J : Judgment arity B)
    (t : Term (signature S B.arity) J.context (R.sort J.head)) :
    R.extrinsic.Holds (typingJudgment R.sort J t) ↔
      ∃ d : Derivation (judgments G B) J, erase (R.raw B) d = some ⟨J.context, R.sort J.head, t⟩ :=
  (R.extrinsic_holds_iff J t).trans
    ⟨erase_onto (R.raw B), fun ⟨d, erased⟩ => erased ▸ erase_typable (R.raw B) d⟩

/-- **The transform step of the compiled typing presentation answers `t : J` exactly when `t` is the
erasure of an intrinsic term at `J`**, when every typing judgment is a label. -/
theorem transform_iff_erase {B : Frame S} {Request Value : Type} [DecidableEq Value]
    (label : Request → Value → Judgment (typedArity arity R.sort) B)
    (surjective : ∀ K : Judgment (typedArity arity R.sort) B, ∃ q v, label q v = K)
    {q : Request} {v : Value} {J : Judgment arity B} {t : Term (signature S B.arity) J.context (R.sort J.head)}
    (labelled : label q v = typingJudgment R.sort J t) :
    (R.extrinsic.firings label).calls.leastModel q v ↔
      ∃ d : Derivation (judgments G B) J, erase (R.raw B) d = some ⟨J.context, R.sort J.head, t⟩ := by
  rw [Presentation.transform_iff_holds R.extrinsic label surjective q v, labelled]
  exact R.extrinsic_holds_iff_erase J t

/-- The raw terms the typing presentation derives at `J` are the raw terms the typing judgments type at
`J`. -/
noncomputable def typedEquiv {B : Frame S} (J : Judgment arity B) :
    {t : Term (signature S B.arity) J.context (R.sort J.head) //
        R.extrinsic.Holds (typingJudgment R.sort J t)} ≃
      {x : Option (RawTerm B) // (typing (R.raw B)).Provable (x, J)} :=
  Equiv.ofBijective
    (fun t => ⟨some ⟨J.context, R.sort J.head, t.1⟩, (R.extrinsic_holds_iff J t.1).mp t.2⟩)
    ⟨fun t t' same => Subtype.ext (rawTerm_inj (congrArg Subtype.val same)),
      fun x => by
        obtain ⟨t, same, holds⟩ := R.typed_of_provable x.2
        exact ⟨⟨t, holds⟩, Subtype.ext same.symm⟩⟩

/-- **With injective erasure, the intrinsic terms at `J` are the raw terms the typing presentation derives
at `J`.** -/
noncomputable def intrinsicTermsEquiv {B : Frame S} (J : Judgment arity B)
    (injective : Function.Injective (erase (R.raw B) (A := J))) :
    Derivation (judgments G B) J ≃
      {t : Term (signature S B.arity) J.context (R.sort J.head) //
        R.extrinsic.Holds (typingJudgment R.sort J t)} :=
  (wellTypedEquiv (R.raw B) injective).trans (R.typedEquiv J).symm

/-- **With injective erasure, the intrinsic terms at `J` are the raw terms the transform step answers at
`J`**, each typing judgment asked as itself. -/
noncomputable def answersEquiv {B : Frame S} (J : Judgment arity B)
    (injective : Function.Injective (erase (R.raw B) (A := J))) :
    Derivation (judgments G B) J ≃
      {t : Term (signature S B.arity) J.context (R.sort J.head) //
        (R.extrinsic.firings (fun K (_ : Unit) => K)).calls.leastModel (typingJudgment R.sort J t) ()} :=
  (R.intrinsicTermsEquiv J injective).trans (Equiv.subtypeEquivRight fun t =>
    (Presentation.transform_iff_holds R.extrinsic (fun K (_ : Unit) => K) (fun K => ⟨K, (), rfl⟩)
      (typingJudgment R.sort J t) ()).symm)

end RawReading

/-! ## Controls -/

namespace Controls

/-- Types and raw terms. -/
inductive Syn where
  | ty
  | tm

/-- A base type and arrows; two constants and application. -/
inductive Op : Syn → Type where
  | base : Op .ty
  | arr : Op .ty
  | k : Op .tm
  | s : Op .tm
  | ap : Op .tm

/-- Arrows and applications have two arguments. -/
def opArity : {c : Syn} → Op c → List (List Syn × Syn)
  | _, .base => []
  | _, .arr => [([], .ty), ([], .ty)]
  | _, .k => []
  | _, .s => []
  | _, .ap => [([], .tm), ([], .tm)]

/-- The binding signature of types and raw terms. -/
abbrev sig : Signature := ⟨Syn, Op, opArity⟩

/-- One head, the sort `Tm(A)` of the terms of type `A`. -/
abbrev tmArity (_ : Unit) : List (MetaArity sig) := [([], .ty)]

/-- The raw sort of `Tm(A)`. -/
abbrev rawSort (_ : Unit) : sig.Srt := .tm

/-- Closed judgments. -/
abbrev closed : Frame sig := ⟨Empty, Empty.elim⟩

/-- Closed types. -/
abbrev Ty : Type := Term (signature sig closed.arity) [] .ty

/-- Closed raw terms. -/
abbrev Tm : Type := Term (signature sig closed.arity) [] .tm

/-- The base type `o`. -/
def oT : Ty := .op (.inl Op.base) .nil

section Syntax

variable {F : Frame sig} {Γ : Ctx sig}

/-- The arrow `a → b`. -/
def arrT (a b : Term (signature sig F.arity) Γ .ty) : Term (signature sig F.arity) Γ .ty :=
  .op (.inl Op.arr) (.cons a (.cons b .nil))

/-- The constant `k`. -/
def kR : Term (signature sig F.arity) Γ .tm := .op (.inl Op.k) .nil

/-- The constant `s`. -/
def sR : Term (signature sig F.arity) Γ .tm := .op (.inl Op.s) .nil

/-- The application `t u`. -/
def apR (t u : Term (signature sig F.arity) Γ .tm) : Term (signature sig F.arity) Γ .tm :=
  .op (.inl Op.ap) (.cons t (.cons u .nil))

/-- The sort `Tm(a)`. -/
def tmJ (a : Term (signature sig F.arity) [] .ty) : Judgment tmArity F := ⟨(), [], .cons a .nil⟩

end Syntax

/-- Two type unknowns: `A` is `false`, `B` is `true`. -/
abbrev pairFrame : Frame sig := ⟨Bool, fun _ => ([], .ty)⟩

/-- The names of three type unknowns. -/
inductive Three where
  | a
  | b
  | c

/-- Three type unknowns. -/
abbrev tripleFrame : Frame sig := ⟨Three, fun _ => ([], .ty)⟩

/-- `K : A → B → A`. -/
def kRule : ContextualInference tmArity where
  frame := pairFrame
  premises := []
  conclusion := tmJ (arrT (generator pairFrame.arity false)
    (arrT (generator pairFrame.arity true) (generator pairFrame.arity false)))

/-- `S : (A → B → C) → (A → B) → A → C`. -/
def sRule : ContextualInference tmArity where
  frame := tripleFrame
  premises := []
  conclusion := tmJ
    (arrT (arrT (generator tripleFrame.arity .a)
        (arrT (generator tripleFrame.arity .b) (generator tripleFrame.arity .c)))
      (arrT (arrT (generator tripleFrame.arity .a) (generator tripleFrame.arity .b))
        (arrT (generator tripleFrame.arity .a) (generator tripleFrame.arity .c))))

/-- Application: from `Tm(A → B)` and `Tm(A)`, `Tm(B)`. -/
def apRule : ContextualInference tmArity where
  frame := pairFrame
  premises := [tmJ (arrT (generator pairFrame.arity false) (generator pairFrame.arity true)),
    tmJ (generator pairFrame.arity false)]
  conclusion := tmJ (generator pairFrame.arity true)

/-- The rule occurrences. -/
inductive Combinator where
  | k
  | s
  | ap

/-- **Typed combinators**, intrinsically: a derivation tree of `Tm(A)` is a typed term. -/
def combinators : Presentation tmArity where
  Site := Combinator
  rule
    | Combinator.k => kRule
    | Combinator.s => sRule
    | Combinator.ap => apRule

/-- The function of an application, as its premise term. -/
abbrev apFunction : Term (signature sig (rawFrame rawSort apRule).arity) [] .tm :=
  generator (rawFrame rawSort apRule).arity (Sum.inr ⟨0, by decide⟩)

/-- The argument of an application, as its premise term. -/
abbrev apArgument : Term (signature sig (rawFrame rawSort apRule).arity) [] .tm :=
  generator (rawFrame rawSort apRule).arity (Sum.inr ⟨1, by decide⟩)

/-- **The Curry-style reading**: the constants and application, with no types. -/
def curry : RawReading combinators where
  sort := rawSort
  term
    | Combinator.k => kR
    | Combinator.s => sR
    | Combinator.ap => apR apFunction apArgument

/-- The types `A`, `B` of a pair frame. -/
def pairAt (a b : Ty) : Assignment pairFrame.arity closed.arity
  | false => a
  | true => b

/-- The types `A`, `B`, `C` of a triple frame. -/
def tripleAt (a b c : Ty) : Assignment tripleFrame.arity closed.arity
  | .a => a
  | .b => b
  | .c => c

/-- The premise terms of an application: its function and its argument. -/
def apArgs (t u : Tm) : Assignment (premiseFrame rawSort apRule).arity closed.arity
  | ⟨0, _⟩ => t
  | ⟨1, _⟩ => u
  | ⟨n + 2, h⟩ => absurd h (show ¬ n + 2 < 2 by omega)

theorem k_conclusion (σ : Assignment pairFrame.arity closed.arity) :
    kRule.conclusion.instantiate σ = tmJ (arrT (σ false) (arrT (σ true) (σ false))) := by
  show tmJ (arrT (inst σ (generator pairFrame.arity false))
    (arrT (inst σ (generator pairFrame.arity true)) (inst σ (generator pairFrame.arity false)))) = _
  rw [instantiate_generator, instantiate_generator]

theorem s_conclusion (σ : Assignment tripleFrame.arity closed.arity) :
    sRule.conclusion.instantiate σ =
      tmJ (arrT (arrT (σ .a) (arrT (σ .b) (σ .c))) (arrT (arrT (σ .a) (σ .b)) (arrT (σ .a) (σ .c)))) := by
  show tmJ (arrT (arrT (inst σ (generator tripleFrame.arity .a))
      (arrT (inst σ (generator tripleFrame.arity .b)) (inst σ (generator tripleFrame.arity .c))))
    (arrT (arrT (inst σ (generator tripleFrame.arity .a)) (inst σ (generator tripleFrame.arity .b)))
      (arrT (inst σ (generator tripleFrame.arity .a)) (inst σ (generator tripleFrame.arity .c))))) = _
  rw [instantiate_generator, instantiate_generator, instantiate_generator]

theorem ap_conclusion (σ : Assignment pairFrame.arity closed.arity) :
    apRule.conclusion.instantiate σ = tmJ (σ true) := by
  show tmJ (inst σ (generator pairFrame.arity true)) = _
  rw [instantiate_generator]

theorem ap_function (σ : Assignment pairFrame.arity closed.arity) (h : 0 < apRule.premises.length) :
    (apRule.premises.get ⟨0, h⟩).instantiate σ = tmJ (arrT (σ false) (σ true)) := by
  show tmJ (arrT (inst σ (generator pairFrame.arity false)) (inst σ (generator pairFrame.arity true))) = _
  rw [instantiate_generator, instantiate_generator]

theorem ap_argument (σ : Assignment pairFrame.arity closed.arity) (h : 1 < apRule.premises.length) :
    (apRule.premises.get ⟨1, h⟩).instantiate σ = tmJ (σ false) := by
  show tmJ (inst σ (generator pairFrame.arity false)) = _
  rw [instantiate_generator]

/-! ### Typing -/

/-- `k` has type `a → b → a`. -/
theorem k_typed (a b : Ty) : curry.extrinsic.Holds (typingJudgment rawSort (tmJ (arrT a (arrT b a))) kR) :=
  curry.fires Combinator.k (pairAt a b) (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _))
    (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _)) (k_conclusion (pairAt a b)) HEq.rfl

/-- `s` has type `(a → b → c) → (a → b) → a → c`. -/
theorem s_typed (a b c : Ty) :
    curry.extrinsic.Holds
      (typingJudgment rawSort (tmJ (arrT (arrT a (arrT b c)) (arrT (arrT a b) (arrT a c)))) sR) :=
  curry.fires Combinator.s (tripleAt a b c) (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _))
    (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _)) (s_conclusion (tripleAt a b c)) HEq.rfl

/-- `t u` has type `b` when `t` has type `a → b` and `u` has type `a`. -/
theorem ap_typed {a b : Ty} {t u : Tm}
    (function : curry.extrinsic.Holds (typingJudgment rawSort (tmJ (arrT a b)) t))
    (argument : curry.extrinsic.Holds (typingJudgment rawSort (tmJ a) u)) :
    curry.extrinsic.Holds (typingJudgment rawSort (tmJ b) (apR t u)) := by
  refine curry.fires Combinator.ap (pairAt a b) (apArgs t u) (fun p => ?_) (ap_conclusion (pairAt a b)) ?_
  · match p with
    | ⟨0, h⟩ => exact curry.holds_congr (ap_function (pairAt a b) h).symm HEq.rfl function
    | ⟨1, h⟩ => exact curry.holds_congr (ap_argument (pairAt a b) h).symm HEq.rfl argument
    | ⟨n + 2, h⟩ => exact absurd h (show ¬ n + 2 < 2 by omega)
  · exact heq_of_eq (congrArg₂ apR
      (instantiate_generator (copair sig (pairAt a b) (apArgs t u)) (Sum.inr ⟨0, by decide⟩))
      (instantiate_generator (copair sig (pairAt a b) (apArgs t u)) (Sum.inr ⟨1, by decide⟩)))

/-- **`S K K` has type `o → o`**, with `S` at `o`, `o → o`, `o`. -/
theorem skk_typed :
    curry.extrinsic.Holds (typingJudgment rawSort (tmJ (arrT oT oT)) (apR (apR sR kR) kR)) :=
  ap_typed (ap_typed (s_typed oT (arrT oT oT) oT) (k_typed oT (arrT oT oT))) (k_typed oT oT)

/-- **`k` does not have the base type**: the typing rules of `k` and `s` conclude arrows, and application
builds an application. -/
theorem k_not_base : ¬ curry.extrinsic.Holds (typingJudgment rawSort (tmJ oT) kR) := by
  intro holds
  generalize asked : typingJudgment rawSort (tmJ oT) kR = K at holds
  cases holds with
  | rule site ρ _ =>
      obtain ⟨σ, τ, rfl⟩ := curry.assignment_split site ρ
      have asked := asked.trans (curry.conclusion_instantiate site σ τ)
      obtain ⟨judged, termed⟩ := typingJudgment_inj asked
      cases site with
      | k =>
          have clash := judged.trans (k_conclusion σ)
          cases clash
      | s =>
          have clash := judged.trans (s_conclusion σ)
          cases clash
      | ap =>
          have clash := eq_of_heq termed
          cases clash

/-- Every judgment is asked as itself. -/
def ask {J : Type} (K : J) (_ : Unit) : J := K

/-- **The transform step answers `S K K : o → o`.** -/
theorem skk_answered :
    (curry.extrinsic.firings ask).calls.leastModel
      (typingJudgment rawSort (tmJ (arrT oT oT)) (apR (apR sR kR) kR)) () :=
  (Presentation.transform_iff_holds curry.extrinsic ask (fun K => ⟨K, (), rfl⟩)
    (typingJudgment rawSort (tmJ (arrT oT oT)) (apR (apR sR kR) kR)) ()).mpr skk_typed

/-- **The transform step does not answer `k : o`.** -/
theorem k_not_answered :
    ¬ (curry.extrinsic.firings ask).calls.leastModel (typingJudgment rawSort (tmJ oT) kR) () :=
  fun answered => k_not_base ((Presentation.transform_iff_holds curry.extrinsic ask (fun K => ⟨K, (), rfl⟩)
    (typingJudgment rawSort (tmJ oT) kR) ()).mp answered)

/-! ### Intrinsic terms -/

/-- The intrinsic terms of a sort. -/
abbrev Intrinsic (J : Judgment tmArity closed) : Type := Derivation (judgments combinators closed) J

/-- The intrinsic `K` at the types `σ`. -/
def kNode (σ : Assignment pairFrame.arity closed.arity) : Intrinsic (kRule.conclusion.instantiate σ) :=
  .node (⟨Combinator.k, σ, rfl⟩ : Concluding combinators _) fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _)

/-- The intrinsic `S` at the types `σ`. -/
def sNode (σ : Assignment tripleFrame.arity closed.arity) : Intrinsic (sRule.conclusion.instantiate σ) :=
  .node (⟨Combinator.s, σ, rfl⟩ : Concluding combinators _) fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _)

/-- The intrinsic application at the types `σ`. -/
def apNode (σ : Assignment pairFrame.arity closed.arity)
    (function : Intrinsic ((apRule.premises.get ⟨0, by decide⟩).instantiate σ))
    (argument : Intrinsic ((apRule.premises.get ⟨1, by decide⟩).instantiate σ)) :
    Intrinsic (apRule.conclusion.instantiate σ) :=
  .node (⟨Combinator.ap, σ, rfl⟩ : Concluding combinators _) fun
    | ⟨0, _⟩ => function
    | ⟨1, _⟩ => argument
    | ⟨n + 2, h⟩ => absurd h (show ¬ n + 2 < 2 by omega)

/-- **The intrinsic `S K K` at `o → o`**, with `S` at `o`, `b → o`, `o`: application forgets the type
`b`. -/
def skk (b : Ty) : Intrinsic (tmJ (arrT oT oT)) :=
  apNode (pairAt (arrT oT (arrT b oT)) (arrT oT oT))
    (apNode (pairAt (arrT oT (arrT (arrT b oT) oT)) (arrT (arrT oT (arrT b oT)) (arrT oT oT)))
      (sNode (tripleAt oT (arrT b oT) oT))
      (kNode (pairAt oT (arrT b oT))))
    (kNode (pairAt oT b))

/-- **The intrinsic sort `Tm(o → o)` is answered** by the compiled intrinsic presentation. -/
theorem arrow_inhabited :
    (combinators.firings ask).calls.leastModel (tmJ (F := closed) (arrT oT oT)) () :=
  (transform_iff_inhabited combinators ask (fun J => ⟨J, (), rfl⟩) (tmJ (F := closed) (arrT oT oT)) ()).mpr
    ⟨skk oT⟩

theorem erase_k {σ : Assignment pairFrame.arity closed.arity} :
    erase (curry.raw closed) (kNode σ) = some ⟨[], .tm, kR⟩ :=
  curry.erase_node_of (⟨Combinator.k, σ, rfl⟩ : Concluding combinators _) _
    (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _)) (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _))

theorem erase_s {σ : Assignment tripleFrame.arity closed.arity} :
    erase (curry.raw closed) (sNode σ) = some ⟨[], .tm, sR⟩ :=
  curry.erase_node_of (⟨Combinator.s, σ, rfl⟩ : Concluding combinators _) _
    (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _)) (fun p => absurd (Fin.isLt p) (Nat.not_lt_zero _))

theorem erase_ap {σ : Assignment pairFrame.arity closed.arity}
    {function : Intrinsic ((apRule.premises.get ⟨0, by decide⟩).instantiate σ)}
    {argument : Intrinsic ((apRule.premises.get ⟨1, by decide⟩).instantiate σ)} {t u : Tm}
    (erasedFunction : erase (curry.raw closed) function = some ⟨[], .tm, t⟩)
    (erasedArgument : erase (curry.raw closed) argument = some ⟨[], .tm, u⟩) :
    erase (curry.raw closed) (apNode σ function argument) = some ⟨[], .tm, apR t u⟩ := by
  refine (curry.erase_node_of (⟨Combinator.ap, σ, rfl⟩ : Concluding combinators _) _ (apArgs t u)
    fun p => ?_).trans ?_
  · match p with
    | ⟨0, _⟩ => exact erasedFunction
    | ⟨1, _⟩ => exact erasedArgument
    | ⟨n + 2, h⟩ => exact absurd h (show ¬ n + 2 < 2 by omega)
  · exact congrArg (fun body => (some ⟨[], Syn.tm, body⟩ : Option (RawTerm closed))) (congrArg₂ apR
      (instantiate_generator (copair sig σ (apArgs t u)) (Sum.inr ⟨0, by decide⟩))
      (instantiate_generator (copair sig σ (apArgs t u)) (Sum.inr ⟨1, by decide⟩)))

theorem erase_skk (b : Ty) : erase (curry.raw closed) (skk b) = some ⟨[], .tm, apR (apR sR kR) kR⟩ :=
  erase_ap (erase_ap erase_s erase_k) erase_k

/-- The two intrinsic terms differ in the type that application forgets. -/
theorem skk_ne : skk oT ≠ skk (arrT oT oT) := by
  intro same
  have rules := (TypeTheory.JudgmentDerivation.Derivation.node.inj same).1
  have assignments := eq_of_heq (Concluding.mk.inj rules).2
  have clash := congrFun assignments false
  cases clash

/-- **`S K K` at `o → o` is the erasure of two different intrinsic terms.** -/
theorem skk_two_terms : skk oT ≠ skk (arrT oT oT) ∧
    erase (curry.raw closed) (skk oT) = erase (curry.raw closed) (skk (arrT oT oT)) :=
  ⟨skk_ne, (erase_skk oT).trans (erase_skk _).symm⟩

/-- **Erasure loses terms**: at `o → o` erasure is not injective, so the raw terms derived and answered at
`o → o` are not the intrinsic terms there. -/
theorem skk_erasure_loses : ¬ Function.Injective (erase (curry.raw closed) (A := tmJ (arrT oT oT))) ∧
    ¬ Function.Bijective (toWellTyped (curry.raw closed) (tmJ (arrT oT oT))) := by
  have notInjective : ¬ Function.Injective (erase (curry.raw closed) (A := tmJ (arrT oT oT))) :=
    fun injective => skk_ne (injective skk_two_terms.2)
  exact ⟨notInjective, fun bijective => notInjective ((wellTyped_bijective_iff _ _).mp bijective)⟩

end Controls

/-! ## Axiom audit -/

#print axioms holds_iff_provable
#print axioms transform_iff_inhabited
#print axioms typingJudgment_inj
#print axioms RawReading.extrinsic_holds_iff
#print axioms RawReading.extrinsic_holds_iff_erase
#print axioms RawReading.transform_iff_erase
#print axioms RawReading.intrinsicTermsEquiv
#print axioms RawReading.answersEquiv
#print axioms Controls.skk_typed
#print axioms Controls.k_not_base
#print axioms Controls.skk_answered
#print axioms Controls.k_not_answered
#print axioms Controls.arrow_inhabited
#print axioms Controls.skk_two_terms
#print axioms Controls.skk_erasure_loses

end Mettapedia.GSLT.Compilation.Correctness.IntrinsicSorts
