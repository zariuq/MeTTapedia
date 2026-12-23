module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesEncoding
public import Mettapedia.GSLT.Compilation.Correctness.StructuralEquality

/-!
# The page's example is simple type theory in the λΠ-calculus modulo rewriting

`SimpleTypeTheory` in `DeduktiLogic.module` extends the logic of Dedukti by nine constants and four equations. This
file compares the theory that the loader reads with the λΠ-calculus modulo the rewrite rules of simple type theory
(`simpleTypes`, taken from the literature).

* `agreement`: for every context, term and type, the example derives `t ∈ A` from the hypotheses of the context
  exactly when `t` has the type `A` modulo the four rewrite rules. `agreement_equal` says that `l == r` is
  convertibility, and `execution_agreement` that the translated program gives the same answers. The nine constants are
  the operations of the page. Any other constant is a name about which the page says nothing, so no term is excluded.
* `agreement_over_constants`, `agreement_equal_over_constants` and `execution_agreement_over_constants` say the same
  without any names, for terms whose constants are among the nine. In a context of such types every typed term is one,
  and so is its type (`over_constants_of_typing`).

As for the core, a context is a list of terms in scope (`InScope`); that its entries are types is not needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.GSLT.Dedukti (Theory Conv HasType LambdaPiModulo)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open ParametricSource (ParameterTerms)
open GuardedPremises (Query Facts)
open FamilyFormation (equation Instances Equality EqualityLaw DerivesWith programWith executionWith_iff)

variable {V N : Type}

/-! ## The inferences of the one side on the other -/

section
variable (spelled : N → String) {D : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V)) → Prop}

/-- The first two indices of a rewrite rule, at chosen expressions. -/
def pair {Γ : List (Ty H V)} (x y : DeduktiLogicSource.T (DeduktiLogicSource.names (V := V)) Γ expr) :
    DeduktiLogicSource.Choice Γ
  | 0 => y
  | _ + 1 => x

/-- The type of a constant of simple type theory. -/
theorem type_of_declared (declared : Instances.Holds (Declared simpleTypes) D) {Γ : List (Ty H V)}
    (hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ) (c : String) {A : LF.Term}
    (found : simpleTypes.constType c = some A) :
    D ⟨Γ, hs, DeduktiLogicSource.typed (DeduktiLogicSource.constant c)
      (DeduktiLogicSource.encode (fun _ => DeduktiLogicSource.sort DeduktiLogicSource.type) A)⟩ :=
  declared [] _ (.constant hs _ found) fun _ impossible => absurd impossible List.not_mem_nil

/-- The equation of a rewrite rule of simple type theory. -/
theorem equation_of_declared (declared : Instances.Holds (Declared simpleTypes) D) {Γ : List (Ty H V)}
    (hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ) (κ : DeduktiLogicSource.Choice Γ)
    {r : Mettapedia.GSLT.Dedukti.RewriteRule} (member : r ∈ rewriteRules) :
    D ⟨Γ, hs, equation (js := DeduktiLogicSource.judgments) (DeduktiLogicSource.encode κ r.lhs)
      (DeduktiLogicSource.encode κ r.rhs)⟩ :=
  declared [] _ (.rule hs κ member) fun _ impossible => absurd impossible List.not_mem_nil

/-- **What the example says is true of the core with the signature.** If a set of sequents of the core is closed under
its inferences and under the types and the rewrite rules of simple type theory, then the sequents of the example that
are sent into it are closed under the example's equations and inferences. -/
theorem closed_toCore (closed : DeduktiLogicSource.Closed D) (declared : Instances.Holds (Declared simpleTypes) D) :
    Closed fun q => D ((toCore spelled).sequent q) where
  hypothesis mem := closed.hypothesis (List.mem_map_of_mem mem)
  beta hs A t a := (congrArg (fun y => D ⟨_, (toCore spelled).facts hs,
      equation (js := DeduktiLogicSource.judgments) ((toCore spelled).term (App (Lam A t) a)) y⟩)
    ((toCore spelled).term_inst t a)).mpr (closed.beta _ _ _ _)
  «universe» hs := closed.universe _
  product hs A P s h k := closed.product _ _ _ _ h
    ((congrArg₂ (fun hs s => D ⟨_, hs, DeduktiLogicSource.typed ((toCore spelled).term P)
      (DeduktiLogicSource.sort s)⟩) (toCore_assuming A hs) ((toCore spelled).term_weaken s)).mp k)
  abstraction hs A t P s h k l := closed.abstraction _ _ _ _ _ h
    ((congrArg₂ (fun hs s => D ⟨_, hs, DeduktiLogicSource.typed ((toCore spelled).term P)
      (DeduktiLogicSource.sort s)⟩) (toCore_assuming A hs) ((toCore spelled).term_weaken s)).mp k)
    ((congrArg (fun hs => D ⟨_, hs, DeduktiLogicSource.typed ((toCore spelled).term t)
      ((toCore spelled).term P)⟩) (toCore_assuming A hs)).mp l)
  application hs f a A P h k := (congrArg (fun y => D ⟨_, (toCore spelled).facts hs,
      DeduktiLogicSource.typed ((toCore spelled).term (App f a)) y⟩)
    ((toCore spelled).term_inst P a)).mpr (closed.application _ _ _ _ _ h k)
  conversion hs t A A' s h k l := closed.conversion _ _ _ _ _ h k l
  prfImp hs p q := (congrArg (fun y => D ⟨_, (toCore spelled).facts hs,
      equation (js := DeduktiLogicSource.judgments) ((toCore spelled).term (App prf (App (App imp p) q)))
        (DeduktiLogicSource.Pi ((toCore spelled).term (App prf p))
          (DeduktiLogicSource.App ((toCore spelled).term prf) y))⟩) ((toCore spelled).term_weaken q)).mpr
    (equation_of_declared declared _ (pair ((toCore spelled).term p) ((toCore spelled).term q))
      (r := impRule) (by simp [rewriteRules]))
  prfAll hs a p := (congrArg (fun y => D ⟨_, (toCore spelled).facts hs,
      equation (js := DeduktiLogicSource.judgments) ((toCore spelled).term (App prf (App (App all a) p)))
        (DeduktiLogicSource.Pi ((toCore spelled).term (App el a)) (DeduktiLogicSource.App
          ((toCore spelled).term prf) (DeduktiLogicSource.App y (.var .zero))))⟩)
      ((toCore spelled).term_weaken p)).mpr
    (equation_of_declared declared _ (pair ((toCore spelled).term a) ((toCore spelled).term p))
      (r := allRule) (by simp [rewriteRules]))
  elO hs := equation_of_declared declared _ (fun _ => DeduktiLogicSource.sort DeduktiLogicSource.type)
    (r := oRule) (by simp [rewriteRules])
  elArr hs a b := (congrArg (fun y => D ⟨_, (toCore spelled).facts hs,
      equation (js := DeduktiLogicSource.judgments) ((toCore spelled).term (App el (App (App arr a) b)))
        (DeduktiLogicSource.Pi ((toCore spelled).term (App el a))
          (DeduktiLogicSource.App ((toCore spelled).term el) y))⟩) ((toCore spelled).term_weaken b)).mpr
    (equation_of_declared declared _ (pair ((toCore spelled).term a) ((toCore spelled).term b))
      (r := arrRule) (by simp [rewriteRules]))
  propType hs := type_of_declared declared _ "Prop" rfl
  prfType hs := type_of_declared declared _ "Prf" rfl
  impType hs := type_of_declared declared _ "imp" rfl
  allType hs := type_of_declared declared _ "all" rfl
  setType hs := type_of_declared declared _ "Set" rfl
  elType hs := type_of_declared declared _ "El" rfl
  iType hs := type_of_declared declared _ "i" rfl
  oType hs := type_of_declared declared _ "o" rfl
  arrType hs := type_of_declared declared _ "arr" rfl
end

section
variable (further : String → Option N) {D : Query Judged (names (V := V) N) → Prop}

/-- **What the core says is true of the example.** -/
theorem closed_fromCore (closed : Closed D) : DeduktiLogicSource.Closed fun q => D ((fromCore further).sequent q) where
  hypothesis mem := closed.hypothesis (List.mem_map_of_mem mem)
  beta hs A t a := (congrArg (fun y => D ⟨_, (fromCore further).facts hs, equation (js := judgments)
      ((fromCore further).term (DeduktiLogicSource.App (DeduktiLogicSource.Lam A t) a)) y⟩)
    ((fromCore further).term_inst t a)).mpr (closed.beta _ _ _ _)
  «universe» _ := closed.universe _
  product hs A P s h k := closed.product _ _ _ _ h
    ((congrArg₂ (fun hs s => D ⟨_, hs, typed ((fromCore further).term P) (sort s)⟩)
      (fromCore_assuming A hs) ((fromCore further).term_weaken s)).mp k)
  abstraction hs A t P s h k l := closed.abstraction _ _ _ _ _ h
    ((congrArg₂ (fun hs s => D ⟨_, hs, typed ((fromCore further).term P) (sort s)⟩)
      (fromCore_assuming A hs) ((fromCore further).term_weaken s)).mp k)
    ((congrArg (fun hs => D ⟨_, hs, typed ((fromCore further).term t) ((fromCore further).term P)⟩)
      (fromCore_assuming A hs)).mp l)
  application hs f a _ P h k := (congrArg (fun y => D ⟨_, (fromCore further).facts hs,
      typed ((fromCore further).term (DeduktiLogicSource.App f a)) y⟩)
    ((fromCore further).term_inst P a)).mpr (closed.application _ _ _ _ _ h k)
  conversion _ _ _ _ _ h k l := closed.conversion _ _ _ _ _ h k l

/-- **So are the types and the rewrite rules of simple type theory.** -/
theorem declared_fromCore (closed : Closed D) :
    Instances.Holds (Declared simpleTypes) fun q => D ((fromCore further).sequent q) := by
  rintro _ _ (⟨hs, κ, found⟩ | ⟨hs, κ, found⟩ | @⟨_, hs, κ, r, member⟩) _
  · have member := declared found
    simp only [declarations, List.mem_cons, Mettapedia.GSLT.LanguageDef.LFTyping.Decl.const.injEq, List.not_mem_nil,
      or_false] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact closed.setType _
    · exact closed.elType _
    · exact closed.propType _
    · exact closed.prfType _
    · exact closed.impType _
    · exact closed.allType _
    · exact closed.iType _
    · exact closed.oType _
    · exact closed.arrType _
  · rw [undefined] at found
    cases found
  · have member : r ∈ rewriteRules := member
    simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (congrArg (fun y => D ⟨_, (fromCore further).facts hs, equation (js := judgments)
        (App prf (App (App imp ((fromCore further).term (κ 1))) ((fromCore further).term (κ 0))))
        (Pi (App prf ((fromCore further).term (κ 1))) (App prf y))⟩)
          ((fromCore further).term_weaken (κ 0))).mpr (closed.prfImp _ _ _)
    · exact (congrArg (fun y => D ⟨_, (fromCore further).facts hs, equation (js := judgments)
        (App prf (App (App all ((fromCore further).term (κ 1))) ((fromCore further).term (κ 0))))
        (Pi (App el ((fromCore further).term (κ 1))) (App prf (App y (.var .zero))))⟩)
          ((fromCore further).term_weaken (κ 0))).mpr (closed.prfAll _ _ _)
    · exact closed.elO _
    · exact (congrArg (fun y => D ⟨_, (fromCore further).facts hs, equation (js := judgments)
        (App el (App (App arr ((fromCore further).term (κ 1))) ((fromCore further).term (κ 0))))
        (Pi (App el ((fromCore further).term (κ 1))) (App el y))⟩)
          ((fromCore further).term_weaken (κ 0))).mpr (closed.elArr _ _ _)
end

/-! ## Derivations on both sides -/

/-- **What the example derives**: its equations generate `==`, and nothing else is added to what the page says. -/
abbrev Derives [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) N)) :=
  DerivesWith (FamilyFormation.reconstructed signature) (names N) C EqualityLaw

section
variable [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V) N)}
  {C' : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))}

theorem derives_all (C : GuardedPremises.Interpretation (names (V := V) N)) :
    Closed (Derives C) ∧ Equality (js := judgments) (Derives C) := by
  obtain ⟨closed, equality⟩ := derives_closed (C := C) (EqualityLaw (js := judgments))
  exact ⟨closed, (FamilyFormation.equality_iff _).mp equality⟩

/-- A derivation of the example is one of the core with the signature. -/
theorem derives_toCore (spelled : N → String) {q : Query Judged (names (V := V) N)} (h : Derives C q) :
    DeduktiLogicSource.Derives simpleTypes C' ((toCore spelled).sequent q) := by
  obtain ⟨closed, equality, declared⟩ := DeduktiLogicSource.derives_all C' simpleTypes
  exact (derives_iff _ q).mp h _ (closed_toCore spelled closed declared)
    ((FamilyFormation.equality_iff _).mpr ((toCore spelled).equality equality))

/-- A derivation of the core with the signature is one of the example. -/
theorem derives_fromCore (further : String → Option N)
    {q : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))}
    (h : DeduktiLogicSource.Derives simpleTypes C' q) : Derives C ((fromCore further).sequent q) := by
  obtain ⟨closed, equality⟩ := derives_all C
  exact (DeduktiLogicSource.derives_iff _ q).mp h _ (closed_fromCore further closed)
    ((Instances.holds_sup _ _ _).mpr ⟨(FamilyFormation.equality_iff _).mpr ((fromCore further).equality equality),
      declared_fromCore further closed⟩)
end

/-! ## The agreement -/

/-- The core has no conditions that a frame would have to interpret, so any interpretation will do. -/
def anyInterpretation [DecidableEq V] : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V)) where
  elements :=
    letI : DecidableEq (Schemes.ofList DeduktiLogicSource.constructors).Site := inferInstanceAs (DecidableEq (Fin 6))
    PremiseValues.canonical _
  atom _ := none

section
variable [DecidableEq V] {further : String → Option N} {spelled : N → String}
  (C : GuardedPremises.Interpretation (names (V := V) N)) {Δ : Ctx} (context : InScope Δ)
  (known : ∀ A ∈ Δ, Over (Written further spelled) A)
include context known

/-- The agreement for terms whose constants are all written, whatever names there are. -/
theorem typed_iff {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A)
    (inTerm : Over (Written further spelled) t) (inType : Over (Written further spelled) A) :
    Derives C ⟨scopeOf Δ, hypotheses further Δ,
        typed (encode further (variableAt Δ) t) (encode further (variableAt Δ) A)⟩ ↔
      LambdaPiModulo simpleTypes Δ t A := by
  have agree := DeduktiLogicSource.agreement (V := V) anyInterpretation closedBodies closedTypes context term type
  constructor
  · intro h
    refine agree.mp ((congrArg (DeduktiLogicSource.Derives simpleTypes _) ?_).mp (derives_toCore spelled h))
    exact FamilyFormation.query (toCore_hypotheses known)
      (congrArg₂ DeduktiLogicSource.typed (toCore_written inTerm) (toCore_written inType))
  · intro h
    refine (congrArg (Derives C) ?_).mp (derives_fromCore further (agree.mpr h))
    exact FamilyFormation.query (fromCore_hypotheses Δ) (congrArg₂ typed (fromCore_written Δ t) (fromCore_written Δ A))

/-- The same for equations. -/
theorem equal_iff {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r)
    (inLeft : Over (Written further spelled) l) (inRight : Over (Written further spelled) r) :
    Derives C ⟨scopeOf Δ, hypotheses further Δ,
        equation (encode further (variableAt Δ) l) (encode further (variableAt Δ) r)⟩ ↔ Conv simpleTypes l r := by
  have agree :=
    DeduktiLogicSource.agreement_equal (V := V) anyInterpretation closedBodies closedTypes context left right
  constructor
  · intro h
    refine agree.mp ((congrArg (DeduktiLogicSource.Derives simpleTypes _) ?_).mp (derives_toCore spelled h))
    exact FamilyFormation.query (toCore_hypotheses known)
      (congrArg₂ (equation (js := DeduktiLogicSource.judgments)) (toCore_written inLeft) (toCore_written inRight))
  · intro h
    refine (congrArg (Derives C) ?_).mp (derives_fromCore further (agree.mpr h))
    exact FamilyFormation.query (fromCore_hypotheses Δ)
      (congrArg₂ (equation (js := judgments)) (fromCore_written Δ l) (fromCore_written Δ r))
end

/-! ### Every term: further constants are names -/

/-- With a name for every string, each constant is written: the nine as operations, any other as its name. -/
theorem over_written : ∀ t : LF.Term, Over (Written some id) t
  | .var _ => trivial
  | .con _ => .inr rfl
  | .srt _ => trivial
  | .pi A P => ⟨over_written A, over_written P⟩
  | .lam A t => ⟨over_written A, over_written t⟩
  | .app f a => ⟨over_written f, over_written a⟩

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String)) {Δ : Ctx} (context : InScope Δ)
include context

/-- **The page's example is simple type theory in the λΠ-calculus modulo rewriting.** For every context, term and
type, the example derives `t ∈ A` from the hypotheses of the context exactly when `t` has the type `A`, modulo the
four rewrite rules of simple type theory. The nine constants are the operations of the page. A constant that the
theory does not declare is a name, about which the page says nothing; on the other side it has no type. -/
theorem agreement {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    Derives C ⟨scopeOf Δ, hypotheses some Δ, typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ ↔
      LambdaPiModulo simpleTypes Δ t A :=
  typed_iff C context (fun A _ => over_written A) term type (over_written t) (over_written A)

/-- The example's `==` is convertibility modulo β and the four rewrite rules. -/
theorem agreement_equal {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r) :
    Derives C ⟨scopeOf Δ, hypotheses some Δ,
      equation (encode some (variableAt Δ) l) (encode some (variableAt Δ) r)⟩ ↔ Conv simpleTypes l r :=
  equal_iff C context (fun A _ => over_written A) left right (over_written l) (over_written r)

/-- **The translated example is simple type theory in the λΠ-calculus modulo rewriting.** The program that the
general translation gives for it answers `t ∈ A` exactly when `t` has the type `A`. -/
theorem execution_agreement {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed signature) (names String) C EqualityLaw)
      (.call ⟨scopeOf Δ, hypotheses some Δ,
        typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩) () tree) ↔
      LambdaPiModulo simpleTypes Δ t A :=
  (executionWith_iff _ _ _ _ _).trans (agreement C context term type)
end

/-! ### Terms over the nine constants: no names

A term that has no other constants than the nine is written with the operations of the page alone, in a frame without
names. In a context of such types, every typed term and its type are of this kind (`over_constants_of_typing`). -/

/-- There are no names for further constants. -/
abbrev unnamed : String → Option Empty := fun _ => none

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) Empty)) {Δ : Ctx} (context : InScope Δ)
  (known : ∀ A ∈ Δ, Over (· ∈ constants) A)
include context known

/-- **The agreement on the page's own terms.** For contexts, terms and types over the nine constants, the example
derives `t ∈ A` without any names exactly when `t` has the type `A`. -/
theorem agreement_over_constants {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A)
    (inTerm : Over (· ∈ constants) t) (inType : Over (· ∈ constants) A) :
    Derives C ⟨scopeOf Δ, hypotheses unnamed Δ,
        typed (encode unnamed (variableAt Δ) t) (encode unnamed (variableAt Δ) A)⟩ ↔
      LambdaPiModulo simpleTypes Δ t A :=
  typed_iff (spelled := Empty.elim) C context (fun A mem => (known A mem).mono fun _ => .inl) term type
    (inTerm.mono fun _ => .inl) (inType.mono fun _ => .inl)

theorem agreement_equal_over_constants {l r : LF.Term} (left : LF.WellScoped Δ.length l)
    (right : LF.WellScoped Δ.length r) (inLeft : Over (· ∈ constants) l) (inRight : Over (· ∈ constants) r) :
    Derives C ⟨scopeOf Δ, hypotheses unnamed Δ,
      equation (encode unnamed (variableAt Δ) l) (encode unnamed (variableAt Δ) r)⟩ ↔ Conv simpleTypes l r :=
  equal_iff (spelled := Empty.elim) C context (fun A mem => (known A mem).mono fun _ => .inl) left right
    (inLeft.mono fun _ => .inl) (inRight.mono fun _ => .inl)

theorem execution_agreement_over_constants {t A : LF.Term} (term : LF.WellScoped Δ.length t)
    (type : LF.WellScoped Δ.length A) (inTerm : Over (· ∈ constants) t) (inType : Over (· ∈ constants) A) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed signature) (names Empty) C EqualityLaw)
      (.call ⟨scopeOf Δ, hypotheses unnamed Δ,
        typed (encode unnamed (variableAt Δ) t) (encode unnamed (variableAt Δ) A)⟩) () tree) ↔
      LambdaPiModulo simpleTypes Δ t A :=
  (executionWith_iff _ _ _ _ _).trans (agreement_over_constants C context known term type inTerm inType)
end

section
variable {P : String → Prop}

theorem Over.lift (d : Nat) : ∀ {t : LF.Term} (c : Nat), Over P t → Over P (LFTyping.lift d c t)
  | .var _, _, _ => trivial
  | .con _, _, h => h
  | .srt _, _, _ => trivial
  | .pi _ _, c, h => ⟨h.1.lift d c, h.2.lift d (c + 1)⟩
  | .lam _ _, c, h => ⟨h.1.lift d c, h.2.lift d (c + 1)⟩
  | .app _ _, c, h => ⟨h.1.lift d c, h.2.lift d c⟩

theorem Over.subst : ∀ {t s : LF.Term} (n : Nat), Over P t → Over P s → Over P (LFTyping.subst n s t)
  | .var k, s, n, _, hs => by
    simp only [LFTyping.subst]
    split
    · exact hs
    · split <;> trivial
  | .con _, _, _, h, _ => h
  | .srt _, _, _, _, _ => trivial
  | .pi _ _, _, n, h, hs => ⟨h.1.subst n hs, h.2.subst (n + 1) (hs.lift 1 0)⟩
  | .lam _ _, _, n, h, hs => ⟨h.1.subst n hs, h.2.subst (n + 1) (hs.lift 1 0)⟩
  | .app _ _, _, n, h, hs => ⟨h.1.subst n hs, h.2.subst n hs⟩

/-- A typed term has only declared constants, and so has its type. -/
theorem over_of_typing (types : ∀ c A, simpleTypes.constType c = some A → P c ∧ Over P A) {Δ : Ctx} {t A : LF.Term}
    (typing : LambdaPiModulo simpleTypes Δ t A) : (∀ B ∈ Δ, Over P B) → Over P t ∧ Over P A := by
  induction typing with
  | sort _ => exact fun _ => ⟨trivial, trivial⟩
  | var found =>
    intro known
    rw [Mettapedia.GSLT.Dedukti.ctxLookup_eq_getElem?] at found
    obtain ⟨B, at_, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨trivial, (known B (List.mem_of_getElem? at_)).lift _ 0⟩
  | con found => exact fun _ => types _ _ found
  | pi _ _ _ domain body =>
    intro known
    have inDomain := (domain known).1
    exact ⟨⟨inDomain, (body (List.forall_mem_cons.mpr ⟨inDomain, known⟩)).1⟩, trivial⟩
  | lam _ _ _ _ domain bodyType body =>
    intro known
    have inDomain := (domain known).1
    have inBody := body (List.forall_mem_cons.mpr ⟨inDomain, known⟩)
    exact ⟨⟨inDomain, inBody.1⟩, inDomain, inBody.2⟩
  | app _ _ function argument =>
    intro known
    have inFunction := function known
    have inArgument := argument known
    exact ⟨⟨inFunction.1, inArgument.1⟩, inFunction.2.2.subst 0 inArgument.1⟩
  | conv _ _ _ term target => exact fun known => ⟨(term known).1, (target known).1⟩
end

/-- **Typed terms are terms over the nine constants**, and so are their types, if the types in the context are. -/
theorem over_constants_of_typing {Δ : Ctx} {t A : LF.Term} (known : ∀ B ∈ Δ, Over (· ∈ constants) B)
    (typing : LambdaPiModulo simpleTypes Δ t A) : Over (· ∈ constants) t ∧ Over (· ∈ constants) A := by
  refine over_of_typing (fun c A found => ?_) typing known
  have member := declared found
  simp only [declarations, List.mem_cons, Mettapedia.GSLT.LanguageDef.LFTyping.Decl.const.injEq, List.not_mem_nil,
    or_false] at member
  rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Over, constants, Calculus.set, Calculus.el, Calculus.prop]

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
