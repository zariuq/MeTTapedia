module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.StandardCompleteness
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Nonempty
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Consistency
public import Mettapedia.Languages.HOLLight.PrimitiveTransport
public import Mettapedia.Languages.OpenTheory.EtaNotDerivable
public import Mettapedia.Logic.TierZero.Certification.Systems.HOLProofs

/-!
# HOL Light's page is HOL Light

`HOLLogic.module` writes the logic of HOL Light as a language definition. Its first theory, `HOL`, has propositions and
functions, the constant `(=)`, application, abstraction, and ten inferences for `⊢ p` and `s ≡ t`. The later ones add
the connectives and quantifiers with their definitions, the choice operator, the individuals, and the three axioms.
This file compares the page with HOL Light: with the inference operations of its kernel (`Languages.HOLLight.Rule`), and
with the theorems that it starts from (`Standard`), which are those that its definitions return and its axioms. For
sequents written with the page's operations, what the page derives and what HOL Light proves are the same.

* `language_eq` and `inferences_read`: the theorems are about what the loader reads from the file.
* `agreement`: a sequent written with the page's operations, over any constants, is derived exactly when HOL Light
  proves it. `agreement_equal` says the same for `s ≡ t`.
* `agreement_obtained`: the page derives what one obtains by asking the checking file `HOLProofs.module` about proofs.
* `execution_agreement`: so does the program that the general translation of definitions gives for the page.
* `exists_question`: every sequent of HOL Light is one of these, up to equations that HOL Light proves. For example
  the constant `(/\)` by itself is written `λp q. p ∧ q`.
* `falsity_not_derived`: the page does not derive `F`.
* `Primitive.agreement` and the theorems next to it say the same of the theory `HOL` alone and the ten inferences
  without definitions and axioms. There `Primitive.exists_question` needs no equations.
* `Primitive.nonempty_needed`: without the inference NONEMPTY this theory would not derive all that HOL Light proves.

The page differs from the kernel in three ways that a reader may notice. Provable equality is a judgment of
its own, tied to `(=)` by MK_EQ and DEST_EQ. INST and INST_TYPE are not inferences, since a sequent of the
page holds for all sorts and terms put for its unknowns. NONEMPTY is an inference, since the page keeps the
variables of a sequent in its context, where HOL Light leaves them implicit.

HOL Light also lets its user define further constants and types. A constant that the page does not know is one of the
constants of `S` in these theorems, and nothing is assumed of it. Definitions of types are not treated here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter SortExpr)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.Logic.TierZero.Certification.ProofLanguage (Obtained)
open Mettapedia.Logic.TierZero.Certification.Systems

/-! ## What HOL Light proves -/

/-- HOL Light proves a sequent from the theorems `policy`, by the inference operations of its kernel. -/
def Proves (policy : AxiomPolicy) (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) : Prop :=
  ∃ out : Theorem, Mettapedia.Logic.Derives (Mettapedia.Languages.HOLLight.Rule policy) out ∧ out.sequent = ⟨hyp, concl⟩

theorem proves_iff {policy : AxiomPolicy} (free : ∀ s, policy s → s.hyp = ∅) {hyp : Finset CanonicalTerm}
    (concl : CanonicalTerm) : Proves policy hyp concl ↔ KernelProvable policy hyp concl.term := by
  rw [kernelProvable_iff_derives_sequent]
  exact exists_congr fun out => and_congr_left fun _ =>
    Mettapedia.Languages.HOLLight.PrimitiveTransport.derives_iff_shared _ free out

/-- HOL Light proves a sequent from its definitions and its three axioms. -/
theorem proves_standard_iff {hyp : Finset CanonicalTerm} (concl : CanonicalTerm) :
    Proves Standard hyp concl ↔ KernelProvable Standard hyp concl.term :=
  proves_iff (fun _ start => start.cases.1) concl

/-- HOL Light proves a sequent by its ten inferences alone. -/
theorem proves_primitive_iff {hyp : Finset CanonicalTerm} (concl : CanonicalTerm) :
    Proves (fun _ => False) hyp concl ↔ KernelProvable (fun _ => False) hyp concl.term :=
  proves_iff (fun _ impossible => impossible.elim) concl

/-- HOL Light proves a sequent exactly when one obtains it by asking the checking file about proofs. -/
theorem proves_iff_obtained (policy : AxiomPolicy) (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) :
    Proves policy hyp concl ↔ ∃ out : Theorem, Obtained HOLProofs.host HOLProofs.definition HOLProofs.Value.states
      (HOLProofs.Axiom policy) out ∧ out.sequent = ⟨hyp, concl⟩ :=
  exists_congr fun out => and_congr_left fun _ => (HOLProofs.obtained_iff policy out).symm

variable [DecidableEq AtomicTy]

/-! ## The whole page -/

section
variable (S : Constants standard) (C : GuardedPremises.Interpretation S.frame) {Γ : List (Srt standard)} (names : Naming Γ)

/-- **HOL Light's page is HOL Light.** For every choice of constants, a sequent written with the page's operations is
derived by the page exactly when HOL Light proves it, from its definitions and its three axioms. -/
theorem agreement (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature standard) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      Proves Standard (hs.map (names.term S)).toFinset (names.term S p) :=
  (standard_matches.agreement S C names hs p plain).trans (proves_standard_iff _).symm

/-- The page's equality judgment is provable equality. -/
theorem agreement_equal (hs : List (T S.frame Γ bool)) {a : Srt standard} (sort : PlainSort a) (s t : T S.frame Γ a)
    (plainS : Plain S s) (plainT : Plain S t) (plain : ∀ q ∈ hs, Plain S q) :
    FamilyFormation.Derives (signature standard) S.frame C ⟨Γ, hs.map «theorem», equal s t⟩ ↔
      Proves Standard (hs.map (names.term S)).toFinset (names.term S (Comb (Comb (Equal a) s) t)) :=
  (standard_matches.agreement_equal S C names hs sort s t plainS plainT plain).trans (proves_standard_iff _).symm

/-- **The page and the checking file agree**: what the page derives is what one obtains by asking `HOLProofs` about
proofs that start from HOL Light's definitions and axioms. -/
theorem agreement_obtained (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature standard) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      ∃ out : Theorem, Obtained HOLProofs.host HOLProofs.definition HOLProofs.Value.states (HOLProofs.Axiom Standard) out ∧
        out.sequent = ⟨(hs.map (names.term S)).toFinset, names.term S p⟩ :=
  (agreement S C names hs p plain).trans (proves_iff_obtained _ _ _)

/-- **The translated page is HOL Light.** The program that the general translation gives for the page answers a sequent
exactly when HOL Light proves it. -/
theorem execution_agreement (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    (∃ tree, CallReturn.Evaluation (FamilyFormation.program (signature standard) S.frame C)
        (.call ⟨Γ, hs.map «theorem», «theorem» p⟩) () tree) ↔
      Proves Standard (hs.map (names.term S)).toFinset (names.term S p) :=
  (FamilyFormation.execution_iff (signature standard) S.frame C _).trans (agreement S C names hs p plain)
end

/-- **Every sequent of HOL Light can be asked of the page**, and is derived exactly when HOL Light proves it. -/
theorem exists_question (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) (boolean : concl.IsBool)
    (booleans : ∀ t ∈ hyp, t.IsBool) :
    ∃ (Γ : List (Srt standard)) (names : Naming Γ) (hs : List (T allConstants.frame Γ bool))
      (p : T allConstants.frame Γ bool), Asks Standard names hs p hyp concl ∧
        ∀ C, FamilyFormation.Derives (signature standard) allConstants.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
          Proves Standard hyp concl := by
  obtain ⟨Γ, names, hs, p, asks, answer⟩ := standard_matches.exists_question hyp concl boolean booleans
  exact ⟨Γ, names, hs, p, asks, fun C => (answer C).trans (proves_standard_iff concl).symm⟩

/-! ## The ten inferences alone -/

namespace Primitive

section
variable (S : Constants primitive) (C : GuardedPremises.Interpretation S.frame) {Γ : List (Srt primitive)}
  (names : Naming Γ)

/-- **The page's theory `HOL` is HOL Light's primitive logic**: it derives what the ten inferences prove. -/
theorem agreement (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      Proves (fun _ => False) (hs.map (names.term S)).toFinset (names.term S p) :=
  (primitive_matches.agreement S C names hs p plain).trans (proves_primitive_iff _).symm

theorem agreement_equal (hs : List (T S.frame Γ bool)) {a : Srt primitive} (sort : PlainSort a) (s t : T S.frame Γ a)
    (plainS : Plain S s) (plainT : Plain S t) (plain : ∀ q ∈ hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C ⟨Γ, hs.map «theorem», equal s t⟩ ↔
      Proves (fun _ => False) (hs.map (names.term S)).toFinset (names.term S (Comb (Comb (Equal a) s) t)) :=
  (primitive_matches.agreement_equal S C names hs sort s t plainS plainT plain).trans (proves_primitive_iff _).symm

/-- This theory and the checking file agree, for proofs without axioms. -/
theorem agreement_obtained (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      ∃ out : Theorem, Obtained HOLProofs.host HOLProofs.definition HOLProofs.Value.states
        (HOLProofs.Axiom fun _ => False) out ∧
          out.sequent = ⟨(hs.map (names.term S)).toFinset, names.term S p⟩ :=
  (agreement S C names hs p plain).trans (proves_iff_obtained _ _ _)

theorem execution_agreement (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    (∃ tree, CallReturn.Evaluation (FamilyFormation.program (signature primitive) S.frame C)
        (.call ⟨Γ, hs.map «theorem», «theorem» p⟩) () tree) ↔
      Proves (fun _ => False) (hs.map (names.term S)).toFinset (names.term S p) :=
  (FamilyFormation.execution_iff (signature primitive) S.frame C _).trans (agreement S C names hs p plain)
end

/-- **Every sequent of HOL Light can be asked of this theory as it is.** -/
theorem exists_question (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) (boolean : concl.IsBool)
    (booleans : ∀ t ∈ hyp, t.IsBool) :
    ∃ (Γ : List (Srt primitive)) (names : Naming Γ) (hs : List (T allConstants.frame Γ bool))
      (p : T allConstants.frame Γ bool),
      (hs.map (names.term allConstants)).toFinset = hyp ∧ names.term allConstants p = concl ∧
        ∀ C, FamilyFormation.Derives (signature primitive) allConstants.frame C ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
          Proves (fun _ => False) hyp concl := by
  obtain ⟨Γ, names, hs, p, direct, rfl, rfl⟩ := exists_sequent (E := primitive) hyp concl boolean booleans
  exact ⟨Γ, names, hs, p, rfl, rfl, fun C => agreement allConstants C names hs p fun q mem =>
    (direct q mem).plain (primitive_new allConstants)⟩

end Primitive

/-! ## Examples -/

/-- `⊢ (λx. (λy. y) x) = (λx. x)`: a computation below a binder. The ten inferences derive it. -/
theorem Primitive.beta_below {B : Frame (Constructor.signature (Terms primitive) AtomicTy)}
    (C : GuardedPremises.Interpretation B) (Γ : List (Srt primitive)) (a : Srt primitive) :
    FamilyFormation.Derives (signature primitive) B C
      ⟨Γ, [], equal (Abs (a := a) (Comb (Abs (.var .zero)) (.var .zero))) (Abs (.var .zero))⟩ :=
  (derives_closed primitive_matches.reads).abs [] _ _ ((derives_closed primitive_matches.reads).beta _ _ _)

/-- `(λx. f x) = f` for a variable `f`. In HOL Light this is an axiom, ETA_AX. -/
def eta {E : Extension} (B : Frame (Constructor.signature (Terms E) AtomicTy)) (a b : Srt E) : J B [fn a b] :=
  equal (Abs (Comb (.var (.succ .zero)) (.var .zero))) (.var .zero)

/-- The page derives it, … -/
theorem eta_derived {B : Frame (Constructor.signature (Terms standard) AtomicTy)}
    (C : GuardedPremises.Interpretation B) (a b : Srt standard) :
    FamilyFormation.Derives (signature standard) B C ⟨[fn a b], [], eta B a b⟩ :=
  (page_parts C).2.2.eta [] (.var .zero)

/-- **… and the ten inferences alone do not**, at any types. -/
theorem Primitive.eta_not_derived (S : Constants primitive) (C : GuardedPremises.Interpretation S.frame)
    {a b : Srt primitive} (plainA : PlainSort a) (plainB : PlainSort b) :
    ¬ FamilyFormation.Derives (signature primitive) S.frame C ⟨[fn a b], [], eta S.frame a b⟩ := by
  intro derived
  let names : Naming [fn a b] := {
    name := fun _ _ => ⟨[], "f"⟩
    plain := fun _ x => match x with | .zero => .fn plainA plainB
    distinct := fun _ x y _ => match x, y with | .zero, .zero => rfl }
  have direct : Direct S (Abs (Comb (.var (.succ .zero)) (.var .zero)) : T S.frame [fn a b] (fn a b)) :=
    .abs plainA plainB (.comb plainA plainB (.var _) (.var _))
  have h := (agreement_equal S C names [] (.fn plainA plainB) _ (.var .zero) (direct.plain (primitive_new S)) trivial
    (fun _ mem => absurd mem List.not_mem_nil)).mp derived
  obtain ⟨out, derived, same⟩ := (kernelProvable_iff_derives_sequent _).mp ((proves_primitive_iff _).mp h)
  exact Eta.eta_not_derivable ⟨[], "f"⟩ (kind a) (kind b) derived (same.trans (congrArg _ (CanonicalTerm.ext_term rfl)))

/-- `⊢ T`, from the definition of `T`. -/
theorem truth_derived {B : Frame (Constructor.signature (Terms standard) AtomicTy)}
    (C : GuardedPremises.Interpretation B) (Γ : List (Srt standard)) :
    FamilyFormation.Derives (signature standard) B C ⟨Γ, [], «theorem» Page.T⟩ :=
  truth_holds (page_parts C).1 (page_parts C).2.1

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource

#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.language_eq
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.inferences_read
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.agreement_equal
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.agreement_obtained
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.execution_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.exists_question
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.falsity_not_derived
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive.language_eq
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive.agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive.exists_question
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive.eta_not_derived
#print axioms Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive.nonempty_needed
