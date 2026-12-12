module

public import Mettapedia.GSLT.Compilation.Correctness.FrameDeclarations

/-!
# Hypothetical judgments: premises under local hypotheses

A premise may assume hypotheses: `fresh x:A in {with j(x) in {…}}` asks for a judgment in the object
context extended by `x`, under the hypothesis `j(x)`. What such a premise asks is a **sequent**
`Γ ; Φ ⊢ j` (`Sequent`): hypotheses `Φ` and a conclusion `j`, all in the object context `Γ`, with
binders native.

**What a hypothetical presentation derives** (`HypotheticalPresentation.Derives`). A sequent holds when
its conclusion is one of its hypotheses, or when it is the conclusion of an instance of a rule occurrence
whose premises hold. Each premise is asked in the context its binders extend, under its own hypotheses in
front of the caller's, which are weakened past its binders (`HypotheticalPremise.sequent`). So a
hypothesis reaches every premise above it and nothing beside it, and the eigenvariable condition is
structural: a fresh variable is a new position of the context, which no caller's hypothesis mentions.

**The sequent presentation** (`HypotheticalPresentation.sequents`). A sequent is a judgment whose head
names the heads of its hypotheses and of its conclusion, and whose arguments are theirs side by side
(`Sequent.encode`). This is a bijection commuting with instantiation (`Sequent.decode_encode`,
`Sequent.encode_decode`, `Sequent.encode_instantiate`). Each rule occurrence is read at the heads of every
caller's hypotheses, as rule occurrences are read at every ambient context: the caller's hypotheses are
unknowns of the read rule, passed unchanged to its conclusion and weakened into each premise by native
renaming (`ruleAt`). The use of a hypothesis is one rule per object context, heads and position, whose
conclusion repeats the hypothesis at that position (`hypothesisRule`).

**The theorem** (`holds_iff_derives`): the sequent presentation derives exactly the encodings of the
sequents the hypothetical presentation derives. Hence the transform step of its compiled program answers
exactly those sequents (`transform_iff_derives`). Nothing is assumed of the rules: they may overlap, and
nothing chooses among them or among the hypotheses.

**Controls** (`Controls`): natural deduction for implication and conjunction, with a quantifier over
formulas that binds a variable, its rules read at every object context. The presentation derives exactly
what natural deduction derives (`derives_iff`). Positive: `p ⇒ (q ⇒ p)` (`weakening`), `∀x. x ⇒ x`, whose
hypothesis is on the fresh variable (`identity_all`, answered by the transform step:
`identity_all_answered`), and `p ⇒ ∀x. p`, whose hypothesis is weakened past the binder
(`hypothesis_under_binder`). Negative: an atom with no hypothesis (`atom_underivable`); `(p ⇒ p) ∧ p`,
where the left conjunct's hypothesis does not reach the right conjunct (`escape_underivable`, and the
transform step does not answer it: `escape_unanswered`); and `∀x. x`, whose fresh variable carries no
hypothesis (`fresh_underivable`).

Not covered here: hypotheses that are themselves hypothetical or bind variables (the higher-order
hypotheses of LF), and reading the authored `fresh` and `with` premises of a module into a hypothetical
presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments

open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity renameArgs renameArgs_id weakenVar)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator instantiateArgs
  instantiate_generator instantiateArgs_renameArgs instantiateArgs_comp Judgment)
open Mettapedia.OSLF.Binding.IntrinsicScopedLocalCongruence (getArg tabulateArgs tabulateArgs_getArg)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual (extend
  weakenNames canonicalOpening copair)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open FrameDeclarations (instantiateArgs_tabulateArgs)

/-- Instantiation of the unknowns of a term (the term-level operation). -/
local notation "inst" => Mettapedia.OSLF.Binding.ContextualFamily.instantiate

/-! ## Arguments side by side -/

section Arguments

variable {T : Signature} {Γ : Ctx T}

/-- Two lists of arguments side by side. -/
def appendArgs : {first second : List (MetaArity T)} → Args T first Γ → Args T second Γ →
    Args T (first ++ second) Γ
  | _, _, .nil, rest => rest
  | _, _, .cons head tail, rest => .cons head (appendArgs tail rest)

/-- The two parts of arguments side by side. -/
def splitArgs : (first : List (MetaArity T)) → {second : List (MetaArity T)} →
    Args T (first ++ second) Γ → Args T first Γ × Args T second Γ
  | [], _, args => (.nil, args)
  | _ :: first, _, .cons head tail => (.cons head (splitArgs first tail).1, (splitArgs first tail).2)

theorem splitArgs_appendArgs : ∀ {first second : List (MetaArity T)} (left : Args T first Γ)
    (right : Args T second Γ), splitArgs first (appendArgs left right) = (left, right)
  | _, _, .nil, _ => rfl
  | _, _, .cons head tail, right => by
      show (Args.cons head (splitArgs _ (appendArgs tail right)).1, (splitArgs _ (appendArgs tail right)).2) = _
      rw [splitArgs_appendArgs tail right]

theorem appendArgs_splitArgs : ∀ (first : List (MetaArity T)) {second : List (MetaArity T)}
    (args : Args T (first ++ second) Γ), appendArgs (splitArgs first args).1 (splitArgs first args).2 = args
  | [], _, _ => rfl
  | _ :: first, _, .cons head tail => congrArg (Args.cons head) (appendArgs_splitArgs first tail)

theorem appendArgs_heq {first first' second : List (MetaArity T)} {left : Args T first Γ}
    {left' : Args T first' Γ} (same : first = first') (sameArgs : HEq left left') (right : Args T second Γ) :
    HEq (appendArgs left right) (appendArgs left' right) := by
  subst same
  cases sameArgs
  rfl

end Arguments

section Instantiation

variable {S : Signature} {V W : Type} {source : V → MetaArity S} {target : W → MetaArity S}
  (σ : Assignment source target)

theorem instantiateArgs_appendArgs : ∀ {first second : List (MetaArity S)} {Γ : Ctx S}
    (left : Args (signature S source) first Γ) (right : Args (signature S source) second Γ),
    instantiateArgs σ (appendArgs left right) = appendArgs (instantiateArgs σ left) (instantiateArgs σ right)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ tail, right => congrArg (Args.cons _) (instantiateArgs_appendArgs tail right)

theorem splitArgs_instantiateArgs (first : List (MetaArity S)) {second : List (MetaArity S)} {Γ : Ctx S}
    (args : Args (signature S source) (first ++ second) Γ) :
    splitArgs (T := signature S target) first (instantiateArgs σ args) =
      (instantiateArgs σ (splitArgs (T := signature S source) first args).1,
        instantiateArgs σ (splitArgs (T := signature S source) first args).2) := by
  conv_lhs => rw [← appendArgs_splitArgs (T := signature S source) first args]
  rw [instantiateArgs_appendArgs, splitArgs_appendArgs]

end Instantiation

variable {S : Signature} {Head : Type}

/-! ## Judgments in an object context, and sequents -/

/-- **A judgment in an object context**: a head and its intrinsically sorted arguments there. -/
structure JudgmentAt (arity : Head → List (MetaArity S)) (F : Frame S) (Γ : Ctx S) where
  head : Head
  arguments : Args (signature S F.arity) (arity head) Γ

variable {arity : Head → List (MetaArity S)}

namespace JudgmentAt

variable {F G H : Frame S} {Γ : Ctx S}

/-- Instantiation of the unknowns; the head and the object context stay. -/
def instantiate (σ : Assignment F.arity G.arity) (j : JudgmentAt arity F Γ) : JudgmentAt arity G Γ :=
  ⟨j.head, instantiateArgs σ j.arguments⟩

/-- **Weakening past binders**: the same judgment in the object context the binders extend. -/
def weaken (binders : Ctx S) (j : JudgmentAt arity F Γ) : JudgmentAt arity F (binders ++ Γ) :=
  ⟨j.head, renameArgs (S := signature S F.arity) (fun _ position => weakenVar binders position) j.arguments⟩

theorem instantiate_instantiate (f : Assignment F.arity G.arity) (g : Assignment G.arity H.arity)
    (j : JudgmentAt arity F Γ) :
    (j.instantiate f).instantiate g = j.instantiate (fun name => inst g (f name)) :=
  congrArg (JudgmentAt.mk j.head) (instantiateArgs_comp f g j.arguments)

theorem instantiate_weaken (σ : Assignment F.arity G.arity) (binders : Ctx S) (j : JudgmentAt arity F Γ) :
    (j.weaken binders).instantiate σ = (j.instantiate σ).weaken binders :=
  congrArg (JudgmentAt.mk j.head) (instantiateArgs_renameArgs σ _ j.arguments)

/-- Weakening past no binders does nothing. -/
theorem weaken_nil (j : JudgmentAt arity F Γ) : j.weaken [] = j :=
  congrArg (JudgmentAt.mk j.head) (renameArgs_id j.arguments)

theorem map_weaken_nil (hypotheses : List (JudgmentAt arity F Γ)) : hypotheses.map (·.weaken []) = hypotheses := by
  induction hypotheses with
  | nil => rfl
  | cons j rest ih => exact congrArg₂ List.cons (weaken_nil j) ih

end JudgmentAt

/-- **A sequent** `Γ ; Φ ⊢ j`: hypotheses and a conclusion in one object context. -/
structure Sequent (arity : Head → List (MetaArity S)) (F : Frame S) where
  context : Ctx S
  hypotheses : List (JudgmentAt arity F context)
  conclusion : JudgmentAt arity F context

/-- Instantiation of the unknowns of a sequent. -/
def Sequent.instantiate {F G : Frame S} (σ : Assignment F.arity G.arity) (s : Sequent arity F) :
    Sequent arity G :=
  ⟨s.context, s.hypotheses.map (·.instantiate σ), s.conclusion.instantiate σ⟩

/-! ## Hypothetical presentations -/

/-- **A premise under binders and hypotheses**: `fresh binders in {with hypotheses in {judgment}}`, in the
object context the binders extend. -/
structure HypotheticalPremise (arity : Head → List (MetaArity S)) (F : Frame S) (Γ : Ctx S) where
  binders : Ctx S
  hypotheses : List (JudgmentAt arity F (binders ++ Γ))
  judgment : JudgmentAt arity F (binders ++ Γ)

/-- **What a premise asks** at an instance of its rule and the caller's hypotheses: its judgment in the
context its binders extend, under its own hypotheses in front of the caller's, weakened past its binders. -/
def HypotheticalPremise.sequent {F B : Frame S} {Γ : Ctx S} (premise : HypotheticalPremise arity F Γ)
    (σ : Assignment F.arity B.arity) (hypotheses : List (JudgmentAt arity B Γ)) : Sequent arity B :=
  ⟨premise.binders ++ Γ, premise.hypotheses.map (·.instantiate σ) ++ hypotheses.map (·.weaken premise.binders),
    premise.judgment.instantiate σ⟩

theorem HypotheticalPremise.sequent_instantiate {F G B : Frame S} {Γ : Ctx S}
    (premise : HypotheticalPremise arity F Γ) (f : Assignment F.arity G.arity)
    (hypotheses : List (JudgmentAt arity G Γ)) (g : Assignment G.arity B.arity) :
    (premise.sequent f hypotheses).instantiate g =
      premise.sequent (fun name => inst g (f name)) (hypotheses.map (·.instantiate g)) := by
  have own : (premise.hypotheses.map (·.instantiate f)).map (·.instantiate g) =
      premise.hypotheses.map (·.instantiate (fun name => inst g (f name))) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => JudgmentAt.instantiate_instantiate f g j
  have caller : (hypotheses.map (·.weaken premise.binders)).map (·.instantiate g) =
      (hypotheses.map (·.instantiate g)).map (·.weaken premise.binders) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun j _ => JudgmentAt.instantiate_weaken g premise.binders j
  show (⟨premise.binders ++ Γ,
      (premise.hypotheses.map (·.instantiate f) ++ hypotheses.map (·.weaken premise.binders)).map
        (·.instantiate g), (premise.judgment.instantiate f).instantiate g⟩ : Sequent arity B) = _
  rw [List.map_append, own, caller, JudgmentAt.instantiate_instantiate]
  rfl

/-- **A hypothetical inference**: its unknowns, the object context of its conclusion, its ordered premises
under binders and hypotheses, and its conclusion. -/
structure HypotheticalInference (arity : Head → List (MetaArity S)) where
  frame : Frame S
  context : Ctx S
  premises : List (HypotheticalPremise arity frame context)
  conclusion : JudgmentAt arity frame context

/-- **A hypothetical presentation**: rule occurrences and, at each, a hypothetical inference. -/
structure HypotheticalPresentation (arity : Head → List (MetaArity S)) where
  Site : Type
  rule : Site → HypotheticalInference arity

namespace HypotheticalPresentation

variable (G : HypotheticalPresentation arity) {B : Frame S}

/-- **What a hypothetical presentation derives**: the least set of sequents that contains every sequent
whose conclusion is one of its hypotheses, and is closed under every instance of every rule occurrence at
every caller's hypotheses. -/
inductive Derives : Sequent arity B → Prop
  | hypothesis {Γ : Ctx S} {hypotheses : List (JudgmentAt arity B Γ)} {conclusion : JudgmentAt arity B Γ}
      (assumed : conclusion ∈ hypotheses) : Derives ⟨Γ, hypotheses, conclusion⟩
  | rule (site : G.Site) (assignment : Assignment (G.rule site).frame.arity B.arity)
      (hypotheses : List (JudgmentAt arity B (G.rule site).context)) :
      (∀ premise ∈ (G.rule site).premises, Derives (premise.sequent assignment hypotheses)) →
      Derives ⟨(G.rule site).context, hypotheses, (G.rule site).conclusion.instantiate assignment⟩

end HypotheticalPresentation

/-! ## Sequents as judgments -/

variable (arity) in
/-- The places of hypotheses with the given heads, side by side. -/
@[elab_without_expected_type]
def hypothesesArity : List Head → List (MetaArity S)
  | [] => []
  | head :: heads => arity head ++ hypothesesArity heads

variable (arity) in
/-- The places of a sequent whose hypotheses and conclusion have the given heads: those of its hypotheses,
then those of its conclusion. -/
@[elab_without_expected_type]
abbrev sequentArity (head : List Head × Head) : List (MetaArity S) :=
  hypothesesArity arity head.1 ++ arity head.2

/-- The arguments of hypotheses, side by side. -/
def encodeHypotheses {F : Frame S} {Γ : Ctx S} : (hypotheses : List (JudgmentAt arity F Γ)) →
    Args (signature S F.arity) (hypothesesArity arity (hypotheses.map JudgmentAt.head)) Γ
  | [] => .nil
  | hypothesis :: rest => appendArgs hypothesis.arguments (encodeHypotheses rest)

/-- The hypotheses with the given heads whose arguments are side by side. -/
def decodeHypotheses {F : Frame S} {Γ : Ctx S} : (heads : List Head) →
    Args (signature S F.arity) (hypothesesArity arity heads) Γ → List (JudgmentAt arity F Γ)
  | [], _ => []
  | head :: heads, args =>
      ⟨head, (splitArgs (T := signature S F.arity) (arity head) args).1⟩ ::
        decodeHypotheses heads (splitArgs (T := signature S F.arity) (arity head) args).2

theorem decodeHypotheses_encodeHypotheses {F : Frame S} {Γ : Ctx S} :
    ∀ hypotheses : List (JudgmentAt arity F Γ),
      decodeHypotheses (hypotheses.map JudgmentAt.head) (encodeHypotheses hypotheses) = hypotheses
  | [] => rfl
  | hypothesis :: rest => by
      show (⟨hypothesis.head, (splitArgs (T := signature S F.arity) (arity hypothesis.head)
          (appendArgs hypothesis.arguments (encodeHypotheses rest))).1⟩ ::
        decodeHypotheses (rest.map JudgmentAt.head) (splitArgs (T := signature S F.arity)
          (arity hypothesis.head) (appendArgs hypothesis.arguments (encodeHypotheses rest))).2) = _
      rw [splitArgs_appendArgs]
      exact congrArg (List.cons hypothesis) (decodeHypotheses_encodeHypotheses rest)

theorem encodeHypotheses_decodeHypotheses {F : Frame S} {Γ : Ctx S} :
    ∀ (heads : List Head) (args : Args (signature S F.arity) (hypothesesArity arity heads) Γ),
      (decodeHypotheses heads args).map JudgmentAt.head = heads ∧
        HEq (encodeHypotheses (decodeHypotheses heads args)) args
  | [], .nil => ⟨rfl, HEq.rfl⟩
  | head :: heads, args => by
      obtain ⟨sameHeads, same⟩ :=
        encodeHypotheses_decodeHypotheses heads (splitArgs (T := signature S F.arity) (arity head) args).2
      refine ⟨congrArg (List.cons head) sameHeads, ?_⟩
      have rest : HEq (appendArgs (splitArgs (T := signature S F.arity) (arity head) args).1
          (encodeHypotheses (decodeHypotheses heads (splitArgs (T := signature S F.arity) (arity head) args).2)))
          (appendArgs (splitArgs (T := signature S F.arity) (arity head) args).1
            (splitArgs (T := signature S F.arity) (arity head) args).2) := by
        have indices := congrArg (hypothesesArity arity) sameHeads
        revert same
        generalize encodeHypotheses
          (decodeHypotheses heads (splitArgs (T := signature S F.arity) (arity head) args).2) = encoded
        revert encoded
        rw [indices]
        intro encoded same
        cases same
        rfl
      exact rest.trans (heq_of_eq (appendArgs_splitArgs (T := signature S F.arity) (arity head) args))

theorem decodeHypotheses_instantiateArgs {F G : Frame S} {Γ : Ctx S} (σ : Assignment F.arity G.arity) :
    ∀ (heads : List Head) (args : Args (signature S F.arity) (hypothesesArity arity heads) Γ),
      decodeHypotheses heads (instantiateArgs σ args) = (decodeHypotheses heads args).map (·.instantiate σ)
  | [], _ => rfl
  | head :: heads, args => by
      show (⟨head, (splitArgs (T := signature S G.arity) (arity head) (instantiateArgs σ args)).1⟩ ::
        decodeHypotheses heads (splitArgs (T := signature S G.arity) (arity head) (instantiateArgs σ args)).2) = _
      rw [splitArgs_instantiateArgs σ (arity head) args]
      exact congrArg (List.cons _) (decodeHypotheses_instantiateArgs σ heads _)

namespace Sequent

/-- **A sequent as a judgment**: its head names the heads of its hypotheses and of its conclusion, and its
arguments are theirs side by side. -/
def encode {F : Frame S} (s : Sequent arity F) : Judgment (sequentArity arity) F :=
  ⟨(s.hypotheses.map JudgmentAt.head, s.conclusion.head), s.context,
    appendArgs (encodeHypotheses s.hypotheses) s.conclusion.arguments⟩

/-- The sequent a judgment of sequents encodes. -/
def decode {F : Frame S} (J : Judgment (sequentArity arity) F) : Sequent arity F :=
  ⟨J.context,
    decodeHypotheses J.head.1 (splitArgs (T := signature S F.arity) (hypothesesArity arity J.head.1) J.arguments).1,
    ⟨J.head.2, (splitArgs (T := signature S F.arity) (hypothesesArity arity J.head.1) J.arguments).2⟩⟩

theorem decode_encode {F : Frame S} (s : Sequent arity F) : decode s.encode = s := by
  obtain ⟨Γ, hypotheses, conclusion⟩ := s
  show (⟨Γ, decodeHypotheses (hypotheses.map JudgmentAt.head)
      (splitArgs (T := signature S F.arity) _ (appendArgs (encodeHypotheses hypotheses) conclusion.arguments)).1,
      ⟨conclusion.head,
        (splitArgs (T := signature S F.arity) _ (appendArgs (encodeHypotheses hypotheses) conclusion.arguments)).2⟩⟩ :
        Sequent arity F) = _
  rw [splitArgs_appendArgs]
  exact congrArg (fun hypotheses => (⟨Γ, hypotheses, conclusion⟩ : Sequent arity F))
    (decodeHypotheses_encodeHypotheses hypotheses)

theorem encode_decode {F : Frame S} (J : Judgment (sequentArity arity) F) : (decode J).encode = J := by
  obtain ⟨⟨heads, head⟩, Γ, args⟩ := J
  obtain ⟨sameHeads, same⟩ := encodeHypotheses_decodeHypotheses heads
    (splitArgs (T := signature S F.arity) (hypothesesArity arity heads) args).1
  have sameArgs := (appendArgs_heq (T := signature S F.arity) (congrArg (hypothesesArity arity) sameHeads) same
    (splitArgs (T := signature S F.arity) (hypothesesArity arity heads) args).2).trans
      (heq_of_eq (appendArgs_splitArgs (T := signature S F.arity) (hypothesesArity arity heads) args))
  show (⟨((decodeHypotheses heads
      (splitArgs (T := signature S F.arity) (hypothesesArity arity heads) args).1).map JudgmentAt.head, head), Γ,
      appendArgs (encodeHypotheses (decodeHypotheses heads (splitArgs (T := signature S F.arity) _ args).1))
        (splitArgs (T := signature S F.arity) (hypothesesArity arity heads) args).2⟩ :
      Judgment (sequentArity arity) F) = ⟨(heads, head), Γ, args⟩
  revert sameArgs
  generalize appendArgs (encodeHypotheses (decodeHypotheses heads (splitArgs (T := signature S F.arity) _ args).1))
    (splitArgs (T := signature S F.arity) (hypothesesArity arity heads) args).2 = encoded
  revert encoded
  rw [sameHeads]
  intro encoded sameArgs
  cases sameArgs
  rfl

theorem decode_instantiate {F G : Frame S} (σ : Assignment F.arity G.arity)
    (J : Judgment (sequentArity arity) F) : decode (J.instantiate σ) = (decode J).instantiate σ := by
  obtain ⟨⟨heads, head⟩, Γ, args⟩ := J
  show (⟨Γ, decodeHypotheses heads
      (splitArgs (T := signature S G.arity) (hypothesesArity arity heads) (instantiateArgs σ args)).1,
      ⟨head, (splitArgs (T := signature S G.arity) (hypothesesArity arity heads) (instantiateArgs σ args)).2⟩⟩ :
      Sequent arity G) = _
  rw [splitArgs_instantiateArgs, decodeHypotheses_instantiateArgs]
  rfl

theorem encode_instantiate {F G : Frame S} (σ : Assignment F.arity G.arity) (s : Sequent arity F) :
    s.encode.instantiate σ = (s.instantiate σ).encode := by
  rw [← encode_decode (s.encode.instantiate σ), decode_instantiate, decode_encode]

end Sequent

/-! ## The caller's hypotheses as unknowns -/

variable (arity) in
/-- **The unknowns of a caller's hypotheses** with the given heads, in the object context `Γ`: one per place
of each hypothesis, over `Γ` and the binders of its place. -/
abbrev callerFrame (heads : List Head) (Γ : Ctx S) : Frame S :=
  ⟨Fin (hypothesesArity arity heads).length,
    fun place => (((hypothesesArity arity heads).get place).1 ++ Γ, ((hypothesesArity arity heads).get place).2)⟩

/-- **The caller's hypotheses**, each place its own unknown. -/
def callerHypotheses (heads : List Head) (Γ : Ctx S) : List (JudgmentAt arity (callerFrame arity heads Γ) Γ) :=
  decodeHypotheses heads (tabulateArgs (S := signature S (callerFrame arity heads Γ).arity)
    (hypothesesArity arity heads) (fun place => generator (callerFrame arity heads Γ).arity place))

/-- **The caller's hypotheses as an assignment** of their unknowns. -/
def callerAssignment {B : Frame S} {Γ : Ctx S} (hypotheses : List (JudgmentAt arity B Γ)) :
    Assignment (callerFrame arity (hypotheses.map JudgmentAt.head) Γ).arity B.arity :=
  getArg (encodeHypotheses hypotheses)

theorem callerHypotheses_instantiate {B : Frame S} {Γ : Ctx S} (hypotheses : List (JudgmentAt arity B Γ)) :
    (callerHypotheses (hypotheses.map JudgmentAt.head) Γ).map (·.instantiate (callerAssignment hypotheses)) =
      hypotheses := by
  rw [callerHypotheses, ← decodeHypotheses_instantiateArgs, instantiateArgs_tabulateArgs]
  have images : (fun place => inst (callerAssignment hypotheses)
      (generator (callerFrame arity (hypotheses.map JudgmentAt.head) Γ).arity place)) =
        getArg (encodeHypotheses hypotheses) :=
    funext fun place => instantiate_generator (callerAssignment hypotheses) place
  rw [images, tabulateArgs_getArg, decodeHypotheses_encodeHypotheses]

/-- The rule's own unknowns, read in the extended frame, then instantiated. -/
theorem copair_own {F N B : Frame S} (g : Assignment F.arity B.arity) (h : Assignment N.arity B.arity) :
    (fun name => inst (copair S g h) (weakenNames S F N name)) = g :=
  funext fun name => instantiate_generator (copair S g h) (.inl name)

/-- The caller's unknowns, read in the extended frame, then instantiated. -/
theorem copair_opening {F N B : Frame S} (g : Assignment F.arity B.arity) (h : Assignment N.arity B.arity) :
    (fun name => inst (copair S g h) (canonicalOpening S F N name)) = h :=
  funext fun name => instantiate_generator (copair S g h) (.inr name)

/-! ## The sequent presentation -/

namespace HypotheticalPresentation

variable (G : HypotheticalPresentation arity)

/-- **The use of a hypothesis**: for hypotheses with the given heads in the object context `Γ`, the sequent
whose conclusion is the hypothesis at `position`. -/
def hypothesisRule (Γ : Ctx S) (heads : List Head)
    (position : Fin (callerHypotheses (arity := arity) heads Γ).length) :
    ContextualInference (sequentArity arity) where
  frame := callerFrame arity heads Γ
  premises := []
  conclusion := Sequent.encode ⟨Γ, callerHypotheses heads Γ, (callerHypotheses heads Γ).get position⟩

/-- The unknowns of a rule occurrence read at a caller's hypotheses: its own and the caller's. -/
abbrev ruleFrame (site : G.Site) (heads : List Head) : Frame S :=
  extend S (G.rule site).frame (callerFrame arity heads (G.rule site).context)

/-- The caller's hypotheses in the frame of a rule occurrence read at them. -/
def callerIn (site : G.Site) (heads : List Head) :
    List (JudgmentAt arity (G.ruleFrame site heads) (G.rule site).context) :=
  (callerHypotheses heads (G.rule site).context).map
    (·.instantiate (canonicalOpening S (G.rule site).frame (callerFrame arity heads (G.rule site).context)))

/-- **A rule occurrence read at a caller's hypotheses** with the given heads: the caller's hypotheses pass
unchanged to the conclusion, and into each premise behind its own hypotheses, weakened past its binders. -/
def ruleAt (site : G.Site) (heads : List Head) : ContextualInference (sequentArity arity) where
  frame := G.ruleFrame site heads
  premises := (G.rule site).premises.map fun premise =>
    (premise.sequent (weakenNames S (G.rule site).frame (callerFrame arity heads (G.rule site).context))
      (G.callerIn site heads)).encode
  conclusion := Sequent.encode ⟨(G.rule site).context, G.callerIn site heads,
    (G.rule site).conclusion.instantiate
      (weakenNames S (G.rule site).frame (callerFrame arity heads (G.rule site).context))⟩

/-- The sites of the sequent presentation: the use of a hypothesis at each object context, heads and
position, and each rule occurrence read at the heads of every caller's hypotheses. -/
inductive SequentSite where
  | hypothesis (context : Ctx S) (heads : List Head)
      (position : Fin (callerHypotheses (arity := arity) heads context).length)
  | rule (site : G.Site) (heads : List Head)

/-- **The sequent presentation** of a hypothetical presentation. -/
def sequents : Presentation (sequentArity arity) where
  Site := G.SequentSite
  rule
    | .hypothesis context heads position => hypothesisRule context heads position
    | .rule site heads => G.ruleAt site heads

variable {G} {B : Frame S}

/-- **Soundness**: what the sequent presentation derives encodes a derived sequent. -/
theorem derives_of_holds {J : Judgment (sequentArity arity) B} (holds : G.sequents.Holds J) :
    G.Derives (Sequent.decode J) := by
  induction holds with
  | rule site assignment _ ih =>
    cases site with
    | hypothesis context heads position =>
      have used : ∀ σ : Assignment (callerFrame arity heads context).arity B.arity,
          G.Derives (Sequent.decode ((Sequent.encode ⟨context, callerHypotheses heads context,
            (callerHypotheses heads context).get position⟩).instantiate σ)) := by
        intro σ
        rw [Sequent.encode_instantiate, Sequent.decode_encode]
        exact .hypothesis (List.mem_map.mpr ⟨_, List.mem_iff_get.mpr ⟨position, rfl⟩, rfl⟩)
      exact used assignment
    | rule site heads =>
      have fired : ∀ σ : Assignment (G.ruleFrame site heads).arity B.arity,
          (∀ premise ∈ (G.rule site).premises, G.Derives (Sequent.decode
            ((premise.sequent (weakenNames S (G.rule site).frame (callerFrame arity heads (G.rule site).context))
              (G.callerIn site heads)).encode.instantiate σ))) →
          G.Derives (Sequent.decode ((Sequent.encode ⟨(G.rule site).context, G.callerIn site heads,
            (G.rule site).conclusion.instantiate
              (weakenNames S (G.rule site).frame (callerFrame arity heads (G.rule site).context))⟩).instantiate
                σ)) := by
        intro σ asked
        rw [Sequent.encode_instantiate, Sequent.decode_encode]
        change G.Derives ⟨(G.rule site).context, (G.callerIn site heads).map (·.instantiate σ),
          ((G.rule site).conclusion.instantiate _).instantiate σ⟩
        rw [JudgmentAt.instantiate_instantiate]
        refine .rule site _ _ fun premise member => ?_
        have premiseAsked := asked premise member
        rw [Sequent.encode_instantiate, Sequent.decode_encode, HypotheticalPremise.sequent_instantiate]
          at premiseAsked
        exact premiseAsked
      exact fired assignment fun premise member => ih _ (List.mem_map.mpr ⟨premise, member, rfl⟩)

/-- **Completeness**: the sequent presentation derives the encoding of every derived sequent. -/
theorem holds_of_derives {s : Sequent arity B} (derived : G.Derives s) : G.sequents.Holds s.encode := by
  induction derived with
  | @hypothesis Γ hypotheses conclusion assumed =>
    have recovered := callerHypotheses_instantiate hypotheses
    rw [← recovered] at assumed
    obtain ⟨found, member, rfl⟩ := List.mem_map.mp assumed
    obtain ⟨position, rfl⟩ := List.mem_iff_get.mp member
    have concluded := Presentation.Holds.rule (G := G.sequents)
      (.hypothesis Γ (hypotheses.map JudgmentAt.head) position) (callerAssignment hypotheses)
      (fun _ member => nomatch member)
    change G.sequents.Holds ((Sequent.encode ⟨Γ, callerHypotheses (hypotheses.map JudgmentAt.head) Γ,
      (callerHypotheses (hypotheses.map JudgmentAt.head) Γ).get position⟩).instantiate
        (callerAssignment hypotheses)) at concluded
    rw [Sequent.encode_instantiate] at concluded
    change G.sequents.Holds (Sequent.encode ⟨Γ,
      (callerHypotheses (hypotheses.map JudgmentAt.head) Γ).map (·.instantiate (callerAssignment hypotheses)),
      ((callerHypotheses (hypotheses.map JudgmentAt.head) Γ).get position).instantiate
        (callerAssignment hypotheses)⟩) at concluded
    rw [recovered] at concluded
    exact concluded
  | rule site own hypotheses _ ih =>
    have opened : (G.callerIn site (hypotheses.map JudgmentAt.head)).map
        (·.instantiate (copair S own (callerAssignment hypotheses))) = hypotheses := by
      rw [callerIn, List.map_map]
      have each : ∀ j ∈ callerHypotheses (hypotheses.map JudgmentAt.head) (G.rule site).context,
          ((·.instantiate (copair S own (callerAssignment hypotheses))) ∘
            (·.instantiate (canonicalOpening S (G.rule site).frame
              (callerFrame arity (hypotheses.map JudgmentAt.head) (G.rule site).context)))) j =
            j.instantiate (callerAssignment hypotheses) := fun j _ => by
        change (j.instantiate _).instantiate (copair S own (callerAssignment hypotheses)) = _
        rw [JudgmentAt.instantiate_instantiate, copair_opening]
      rw [List.map_congr_left each]
      exact callerHypotheses_instantiate hypotheses
    have premisesHold : ∀ premise ∈ (G.ruleAt site (hypotheses.map JudgmentAt.head)).premises,
        G.sequents.Holds (premise.instantiate (copair S own (callerAssignment hypotheses))) := by
      intro premise member
      obtain ⟨premise, present, rfl⟩ := List.mem_map.mp member
      rw [Sequent.encode_instantiate, HypotheticalPremise.sequent_instantiate, copair_own, opened]
      exact ih premise present
    have concluded := Presentation.Holds.rule (G := G.sequents)
      (.rule site (hypotheses.map JudgmentAt.head)) (copair S own (callerAssignment hypotheses)) premisesHold
    change G.sequents.Holds ((Sequent.encode ⟨(G.rule site).context,
      G.callerIn site (hypotheses.map JudgmentAt.head),
      (G.rule site).conclusion.instantiate (weakenNames S (G.rule site).frame
        (callerFrame arity (hypotheses.map JudgmentAt.head) (G.rule site).context))⟩).instantiate
          (copair S own (callerAssignment hypotheses))) at concluded
    rw [Sequent.encode_instantiate] at concluded
    change G.sequents.Holds (Sequent.encode ⟨(G.rule site).context,
      (G.callerIn site (hypotheses.map JudgmentAt.head)).map
        (·.instantiate (copair S own (callerAssignment hypotheses))),
      ((G.rule site).conclusion.instantiate (weakenNames S (G.rule site).frame
        (callerFrame arity (hypotheses.map JudgmentAt.head) (G.rule site).context))).instantiate
          (copair S own (callerAssignment hypotheses))⟩) at concluded
    rw [opened, JudgmentAt.instantiate_instantiate, copair_own] at concluded
    exact concluded

variable (G)

/-- **The sequent presentation derives exactly the encodings of the derived sequents.** -/
theorem holds_iff_derives (s : Sequent arity B) : G.sequents.Holds s.encode ↔ G.Derives s :=
  ⟨fun holds => Sequent.decode_encode s ▸ derives_of_holds holds, holds_of_derives⟩

/-- **The transform step of the compiled sequent presentation answers exactly the derived sequents**, when
every sequent is a label. -/
theorem transform_iff_derives {Request Value : Type} [DecidableEq Value]
    (label : Request → Value → Sequent arity B) (surjective : ∀ s : Sequent arity B, ∃ q v, label q v = s)
    (q : Request) (v : Value) :
    (G.sequents.firings (fun q v => (label q v).encode)).calls.leastModel q v ↔ G.Derives (label q v) := by
  refine (Presentation.transform_iff_holds G.sequents (fun q v => (label q v).encode) (fun J => ?_) q v).trans
    (holds_iff_derives G (label q v))
  obtain ⟨q', v', found⟩ := surjective (Sequent.decode J)
  exact ⟨q', v', by rw [found, Sequent.encode_decode]⟩

end HypotheticalPresentation

/-! ## Controls -/

namespace Controls

open HypotheticalPresentation

/-- Formulas: two atoms, implication, conjunction, and a quantifier over formulas. -/
inductive Op : Unit → Type where
  | p : Op ()
  | q : Op ()
  | imp : Op ()
  | conj : Op ()
  | all : Op ()

/-- The quantifier binds one variable in its body. -/
def opArity : {s : Unit} → Op s → List (List Unit × Unit)
  | _, .p => []
  | _, .q => []
  | _, .imp => [([], ()), ([], ())]
  | _, .conj => [([], ()), ([], ())]
  | _, .all => [([()], ())]

/-- The signature of formulas. -/
abbrev sig : Signature := ⟨Unit, Op, opArity⟩

/-- One judgment, `true(φ)`. -/
inductive Judge where
  | truth

/-- `true` has one argument, a formula. -/
def judgeArity : Judge → List (MetaArity sig)
  | .truth => [([], ())]

/-- No unknowns. -/
abbrev closed : Frame sig := ⟨Empty, Empty.elim⟩

/-- The one variable a quantifier binds. -/
abbrev bound : Ctx sig := [()]

/-- Formulas in an object context. -/
abbrev Fm (Γ : Ctx sig) : Type := Term (signature sig closed.arity) Γ ()

section Formulas

variable {F : Frame sig} {Γ : Ctx sig}

/-- `true(φ)`. -/
def truth (formula : Term (signature sig F.arity) Γ ()) : JudgmentAt judgeArity F Γ :=
  ⟨.truth, .cons formula .nil⟩

/-- The atom `p`. -/
def pF : Term (signature sig F.arity) Γ () := .op (.inl Op.p) .nil

/-- The atom `q`. -/
def qF : Term (signature sig F.arity) Γ () := .op (.inl Op.q) .nil

/-- `a ⇒ b`. -/
def impF (a b : Term (signature sig F.arity) Γ ()) : Term (signature sig F.arity) Γ () :=
  .op (.inl Op.imp) (.cons a (.cons b .nil))

/-- `a ∧ b`. -/
def conjF (a b : Term (signature sig F.arity) Γ ()) : Term (signature sig F.arity) Γ () :=
  .op (.inl Op.conj) (.cons a (.cons b .nil))

/-- `∀x. body`. -/
def allF (body : Term (signature sig F.arity) (() :: Γ) ()) : Term (signature sig F.arity) Γ () :=
  .op (.inl Op.all) (.cons body .nil)

/-- The variable a quantifier binds. -/
def xF : Term (signature sig F.arity) (() :: Γ) () := .var .zero

end Formulas

/-- Two unknowns over the ambient context: an antecedent and a consequent, or two conjuncts. -/
abbrev pairFrame (Γ : Ctx sig) : Frame sig := ⟨Bool, fun _ => (Γ, ())⟩

/-- One unknown over the ambient context and the bound variable: the body of a quantifier. -/
abbrev bodyFrame (Γ : Ctx sig) : Frame sig := ⟨Unit, fun _ => (() :: Γ, ())⟩

/-- `with true(a) in {true(b)}`. -/
def impPremise (Γ : Ctx sig) : HypotheticalPremise judgeArity (pairFrame Γ) Γ :=
  ⟨[], [truth (generator (pairFrame Γ).arity false)], truth (generator (pairFrame Γ).arity true)⟩

/-- `true(a ⇒ b)`. -/
def impConclusion (Γ : Ctx sig) : JudgmentAt judgeArity (pairFrame Γ) Γ :=
  truth (impF (generator (pairFrame Γ).arity false) (generator (pairFrame Γ).arity true))

/-- `true(a)`, or `true(b)`. -/
def conjPremise (Γ : Ctx sig) (which : Bool) : HypotheticalPremise judgeArity (pairFrame Γ) Γ :=
  ⟨[], [], truth (generator (pairFrame Γ).arity which)⟩

/-- `true(a ∧ b)`. -/
def conjConclusion (Γ : Ctx sig) : JudgmentAt judgeArity (pairFrame Γ) Γ :=
  truth (conjF (generator (pairFrame Γ).arity false) (generator (pairFrame Γ).arity true))

/-- `fresh x in {true(φ(x))}`. -/
def allPremise (Γ : Ctx sig) : HypotheticalPremise judgeArity (bodyFrame Γ) Γ :=
  ⟨[()], [], truth (generator (bodyFrame Γ).arity ())⟩

/-- `true(∀x. φ(x))`. -/
def allConclusion (Γ : Ctx sig) : JudgmentAt judgeArity (bodyFrame Γ) Γ :=
  truth (allF (generator (bodyFrame Γ).arity ()))

/-- The introduction rules. -/
inductive Kind where
  | impIntro
  | conjIntro
  | allIntro

/-- Each introduction rule, read at an object context. -/
def rule : Kind × Ctx sig → HypotheticalInference judgeArity
  | (.impIntro, Γ) => ⟨pairFrame Γ, Γ, [impPremise Γ], impConclusion Γ⟩
  | (.conjIntro, Γ) => ⟨pairFrame Γ, Γ, [conjPremise Γ false, conjPremise Γ true], conjConclusion Γ⟩
  | (.allIntro, Γ) => ⟨bodyFrame Γ, Γ, [allPremise Γ], allConclusion Γ⟩

/-- Natural deduction for implication, conjunction and the quantifier, at every object context. -/
def logic : HypotheticalPresentation judgeArity := ⟨Kind × Ctx sig, rule⟩

/-- The antecedent and the consequent, or the two conjuncts. -/
def pick {Γ : Ctx sig} (a b : Fm Γ) : Assignment (pairFrame Γ).arity closed.arity
  | false => a
  | true => b

/-- The body of a quantifier. -/
def single {Γ : Ctx sig} (body : Fm (() :: Γ)) : Assignment (bodyFrame Γ).arity closed.arity :=
  fun _ => body

theorem impIntro_premise (Γ : Ctx sig) (σ : Assignment (pairFrame Γ).arity closed.arity)
    (hypotheses : List (JudgmentAt judgeArity closed Γ)) :
    (impPremise Γ).sequent σ hypotheses = ⟨Γ, truth (σ false) :: hypotheses, truth (σ true)⟩ := by
  show (⟨Γ, truth (inst σ (generator (pairFrame Γ).arity false)) :: hypotheses.map (·.weaken []),
    truth (inst σ (generator (pairFrame Γ).arity true))⟩ : Sequent judgeArity closed) = _
  rw [instantiate_generator, instantiate_generator, JudgmentAt.map_weaken_nil]

theorem impIntro_conclusion (Γ : Ctx sig) (σ : Assignment (pairFrame Γ).arity closed.arity) :
    (impConclusion Γ).instantiate σ = truth (impF (σ false) (σ true)) := by
  show truth (impF (inst σ (generator (pairFrame Γ).arity false))
    (inst σ (generator (pairFrame Γ).arity true))) = _
  rw [instantiate_generator, instantiate_generator]

theorem conjIntro_premise (Γ : Ctx sig) (which : Bool) (σ : Assignment (pairFrame Γ).arity closed.arity)
    (hypotheses : List (JudgmentAt judgeArity closed Γ)) :
    (conjPremise Γ which).sequent σ hypotheses = ⟨Γ, hypotheses, truth (σ which)⟩ := by
  show (⟨Γ, hypotheses.map (·.weaken []), truth (inst σ (generator (pairFrame Γ).arity which))⟩ :
    Sequent judgeArity closed) = _
  rw [instantiate_generator, JudgmentAt.map_weaken_nil]

theorem conjIntro_conclusion (Γ : Ctx sig) (σ : Assignment (pairFrame Γ).arity closed.arity) :
    (conjConclusion Γ).instantiate σ = truth (conjF (σ false) (σ true)) := by
  show truth (conjF (inst σ (generator (pairFrame Γ).arity false))
    (inst σ (generator (pairFrame Γ).arity true))) = _
  rw [instantiate_generator, instantiate_generator]

theorem allIntro_premise (Γ : Ctx sig) (σ : Assignment (bodyFrame Γ).arity closed.arity)
    (hypotheses : List (JudgmentAt judgeArity closed Γ)) :
    (allPremise Γ).sequent σ hypotheses = ⟨() :: Γ, hypotheses.map (·.weaken bound), truth (σ ())⟩ := by
  show (⟨() :: Γ, hypotheses.map (·.weaken bound), truth (inst σ (generator (bodyFrame Γ).arity ()))⟩ :
    Sequent judgeArity closed) = _
  rw [instantiate_generator]

theorem allIntro_conclusion (Γ : Ctx sig) (σ : Assignment (bodyFrame Γ).arity closed.arity) :
    (allConclusion Γ).instantiate σ = truth (allF (σ ())) := by
  show truth (allF (inst σ (generator (bodyFrame Γ).arity ()))) = _
  rw [instantiate_generator]

/-- A rule instance with its conclusion named. -/
theorem fire (site : logic.Site) (σ : Assignment (logic.rule site).frame.arity closed.arity)
    (hypotheses : List (JudgmentAt judgeArity closed (logic.rule site).context))
    {conclusion : JudgmentAt judgeArity closed (logic.rule site).context}
    (concludes : (logic.rule site).conclusion.instantiate σ = conclusion)
    (premises : ∀ premise ∈ (logic.rule site).premises, logic.Derives (premise.sequent σ hypotheses)) :
    logic.Derives ⟨(logic.rule site).context, hypotheses, conclusion⟩ := by
  subst concludes
  exact .rule site σ hypotheses premises

/-- The last step of a derivation: a hypothesis, or an introduction from its premises. -/
theorem derives_inv {s : Sequent judgeArity closed} (derived : logic.Derives s) :
    s.conclusion ∈ s.hypotheses ∨
      (∃ a b : Fm s.context, s.conclusion = truth (impF a b) ∧
        logic.Derives ⟨s.context, truth a :: s.hypotheses, truth b⟩) ∨
      (∃ a b : Fm s.context, s.conclusion = truth (conjF a b) ∧
        logic.Derives ⟨s.context, s.hypotheses, truth a⟩ ∧ logic.Derives ⟨s.context, s.hypotheses, truth b⟩) ∨
      (∃ body : Fm (() :: s.context), s.conclusion = truth (allF body) ∧
        logic.Derives ⟨() :: s.context, s.hypotheses.map (·.weaken bound), truth body⟩) := by
  cases derived with
  | hypothesis assumed => exact .inl assumed
  | rule site σ hypotheses premises =>
    obtain ⟨kind, Γ⟩ := site
    cases kind with
    | impIntro =>
      have asked : logic.Derives ((impPremise Γ).sequent σ hypotheses) := premises _ (.head _)
      rw [impIntro_premise Γ σ hypotheses] at asked
      exact .inr (.inl ⟨σ false, σ true, impIntro_conclusion Γ σ, asked⟩)
    | conjIntro =>
      have left : logic.Derives ((conjPremise Γ false).sequent σ hypotheses) := premises _ (.head _)
      have right : logic.Derives ((conjPremise Γ true).sequent σ hypotheses) := premises _ (.tail _ (.head _))
      rw [conjIntro_premise Γ false σ hypotheses] at left
      rw [conjIntro_premise Γ true σ hypotheses] at right
      exact .inr (.inr (.inl ⟨σ false, σ true, conjIntro_conclusion Γ σ, left, right⟩))
    | allIntro =>
      have asked : logic.Derives ((allPremise Γ).sequent σ hypotheses) := premises _ (.head _)
      rw [allIntro_premise Γ σ hypotheses] at asked
      exact .inr (.inr (.inr ⟨σ (), allIntro_conclusion Γ σ, asked⟩))

/-- **The presentation derives exactly what natural deduction derives**: a sequent holds when its
conclusion is a hypothesis, or it introduces an implication from the consequent under the antecedent as a
new hypothesis, a conjunction from both conjuncts under the same hypotheses, or a quantifier from its body
at a fresh variable, under the hypotheses weakened past it. -/
theorem derives_iff {Γ : Ctx sig} (hypotheses : List (JudgmentAt judgeArity closed Γ))
    (conclusion : JudgmentAt judgeArity closed Γ) :
    logic.Derives ⟨Γ, hypotheses, conclusion⟩ ↔
      conclusion ∈ hypotheses ∨
      (∃ a b : Fm Γ, conclusion = truth (impF a b) ∧ logic.Derives ⟨Γ, truth a :: hypotheses, truth b⟩) ∨
      (∃ a b : Fm Γ, conclusion = truth (conjF a b) ∧ logic.Derives ⟨Γ, hypotheses, truth a⟩ ∧
        logic.Derives ⟨Γ, hypotheses, truth b⟩) ∨
      (∃ body : Fm (() :: Γ), conclusion = truth (allF body) ∧
        logic.Derives ⟨() :: Γ, hypotheses.map (·.weaken bound), truth body⟩) := by
  constructor
  · exact derives_inv
  · rintro (assumed | ⟨a, b, rfl, derived⟩ | ⟨a, b, rfl, left, right⟩ | ⟨body, rfl, derived⟩)
    · exact .hypothesis assumed
    · refine fire (.impIntro, Γ) (pick a b) hypotheses (impIntro_conclusion Γ (pick a b)) fun premise member => ?_
      rw [List.mem_singleton.mp member]
      show logic.Derives ((impPremise Γ).sequent (pick a b) hypotheses)
      rw [impIntro_premise Γ (pick a b) hypotheses]
      exact derived
    · refine fire (.conjIntro, Γ) (pick a b) hypotheses (conjIntro_conclusion Γ (pick a b))
        fun premise member => ?_
      rcases List.mem_cons.mp member with same | member
      · rw [same]
        show logic.Derives ((conjPremise Γ false).sequent (pick a b) hypotheses)
        rw [conjIntro_premise Γ false (pick a b) hypotheses]
        exact left
      · rw [List.mem_singleton.mp member]
        show logic.Derives ((conjPremise Γ true).sequent (pick a b) hypotheses)
        rw [conjIntro_premise Γ true (pick a b) hypotheses]
        exact right
    · refine fire (.allIntro, Γ) (single body) hypotheses (allIntro_conclusion Γ (single body))
        fun premise member => ?_
      rw [List.mem_singleton.mp member]
      show logic.Derives ((allPremise Γ).sequent (single body) hypotheses)
      rw [allIntro_premise Γ (single body) hypotheses]
      exact derived

/-- **`p ⇒ (q ⇒ p)`**: the outer hypothesis reaches the inner premise. -/
theorem weakening : logic.Derives (B := closed) ⟨[], [], truth (impF pF (impF qF pF))⟩ :=
  (derives_iff _ _).mpr (.inr (.inl ⟨pF, impF qF pF, rfl,
    (derives_iff _ _).mpr (.inr (.inl ⟨qF, pF, rfl, (derives_iff _ _).mpr (.inl (.tail _ (.head _)))⟩))⟩))

/-- **`∀x. x ⇒ x`**: the hypothesis is on the fresh variable. -/
theorem identity_all : logic.Derives (B := closed) ⟨[], [], truth (allF (impF xF xF))⟩ :=
  (derives_iff _ _).mpr (.inr (.inr (.inr ⟨impF xF xF, rfl,
    (derives_iff _ _).mpr (.inr (.inl ⟨xF, xF, rfl, (derives_iff _ _).mpr (.inl (.head _))⟩))⟩)))

/-- **`p ⇒ ∀x. p`**: the hypothesis is weakened past the binder. -/
theorem hypothesis_under_binder : logic.Derives (B := closed) ⟨[], [], truth (impF pF (allF pF))⟩ :=
  (derives_iff _ _).mpr (.inr (.inl ⟨pF, allF pF, rfl,
    (derives_iff _ _).mpr (.inr (.inr (.inr ⟨pF, rfl, (derives_iff _ _).mpr (.inl (.head _))⟩)))⟩))

/-- **An atom with no hypothesis is not derived**, in any object context. -/
theorem atom_underivable {Γ : Ctx sig} : ¬ logic.Derives (B := closed) ⟨Γ, [], truth pF⟩ := by
  intro derived
  rcases (derives_iff _ _).mp derived with assumed | ⟨a, b, same, _⟩ | ⟨a, b, same, _⟩ | ⟨body, same, _⟩
  · cases assumed
  · cases same
  · cases same
  · cases same

/-- **`(p ⇒ p) ∧ p` is not derived**: the left conjunct's hypothesis does not reach the right conjunct. -/
theorem escape_underivable : ¬ logic.Derives (B := closed) ⟨[], [], truth (conjF (impF pF pF) pF)⟩ := by
  intro derived
  rcases (derives_iff _ _).mp derived with assumed | ⟨a, b, same, _⟩ | ⟨a, b, same, _, right⟩ |
    ⟨body, same, _⟩
  · cases assumed
  · cases same
  · cases same
    exact atom_underivable right
  · cases same

/-- **`∀x. x` is not derived**: its fresh variable carries no hypothesis. -/
theorem fresh_underivable : ¬ logic.Derives (B := closed) ⟨[], [], truth (allF xF)⟩ := by
  intro derived
  rcases (derives_iff _ _).mp derived with assumed | ⟨a, b, same, _⟩ | ⟨a, b, same, _⟩ | ⟨body, same, inner⟩
  · cases assumed
  · cases same
  · cases same
  · cases same
    rcases (derives_iff _ _).mp inner with assumed | ⟨a, b, same, _⟩ | ⟨a, b, same, _⟩ | ⟨body, same, _⟩
    · cases assumed
    · cases same
    · cases same
    · cases same

/-- Every sequent is asked for itself. -/
def ask (s : Sequent judgeArity closed) (_ : Unit) : Sequent judgeArity closed := s

/-- **The transform step answers `∀x. x ⇒ x`.** -/
theorem identity_all_answered :
    (logic.sequents.firings (fun q v => (ask q v).encode)).calls.leastModel
      ⟨[], [], truth (allF (impF xF xF))⟩ () :=
  (transform_iff_derives logic ask (fun s => ⟨s, (), rfl⟩) _ ()).mpr identity_all

/-- **The transform step does not answer `(p ⇒ p) ∧ p`.** -/
theorem escape_unanswered :
    ¬ (logic.sequents.firings (fun q v => (ask q v).encode)).calls.leastModel
      ⟨[], [], truth (conjF (impF pF pF) pF)⟩ () :=
  fun answered => escape_underivable ((transform_iff_derives logic ask (fun s => ⟨s, (), rfl⟩) _ ()).mp answered)

end Controls

/-! ## Axiom audit -/

#print axioms HypotheticalPresentation.holds_iff_derives
#print axioms HypotheticalPresentation.transform_iff_derives
#print axioms Sequent.encode_decode
#print axioms Controls.derives_iff
#print axioms Controls.weakening
#print axioms Controls.identity_all
#print axioms Controls.hypothesis_under_binder
#print axioms Controls.atom_underivable
#print axioms Controls.escape_underivable
#print axioms Controls.fresh_underivable
#print axioms Controls.identity_all_answered
#print axioms Controls.escape_unanswered

end Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments
