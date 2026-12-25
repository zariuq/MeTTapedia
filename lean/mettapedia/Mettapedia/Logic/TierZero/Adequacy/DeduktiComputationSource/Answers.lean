module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Judgments
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Kernel
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Developments
import all Init.Data.Repr

/-!
# What follows from a signature, and what Dedukti's kernel answers

A signature `Θ` gives types to constants, defines some of them, and has rewrite rules. The kernel answers with sequents
of its own page. `Follows Θ` says which of them are right: those that belong to every set of sequents in which the
logic, the signature and the definitions of the kernel's judgments hold.

* `follows_iff_derives`: for judgments of the logic this is what the logic derives from the signature.
* `typed_of_follows`, `convertible_of_follows`: so where the variables are declared with the types of a context, it is
  typing and conversion in the λΠ-calculus modulo rewriting.
* `follows_of_answer`: what the kernel answers follows from the signature, if everything that it is told does. This is
  said for all judgments with a claim. The kernel can be told inferences with premises, and it can be told anything
  about the judgments without a claim.

Nothing is asked of the rewrite rules: they may be not confluent, and an ill-typed rule makes many terms typed. Then the
kernel and the calculus have them both.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx ctxLookup)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory LambdaPiModulo Conv)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit)
open CodedDerivations (AnswersWith Concerns kernelLines kernelSequent inKernel follows_of_derived)
open FamilyFormation (Instances equation)
open FamilyFormation.WrittenOut (T noSorts)
open DeduktiLogicSource (scopeOf variableAt hypotheses InScope encode)
open SuppliedJudgments (moved_unit)

variable {V : Type}

/-! ## Terms and judgments of the logic for the kernel -/

/-- The names of the constants, for the kernel. -/
abbrev names : Frame (Constructor.signature Terms V) :=
  movedFrame logic.withSplices (DeduktiLogicSource.names (V := V))

/-- **A term of the logic for the kernel.** -/
def read {Γ : List (Ty DeduktiLogicSource.H V)} {a : Ty DeduktiLogicSource.H V}
    (t : DeduktiLogicSource.T DeduktiLogicSource.names Γ a) :
    T names (Γ.map (Ty.weaken extends_logic)) (a.weaken extends_logic) :=
  mapTerm ((logic.withSplices.morphism V).withFamily DeduktiLogicSource.names.arity)
    (fun s x => mapVar (Ty.weaken extends_logic) s x) t

/-- The variables of a context of the calculus, for the kernel. -/
abbrev scopeIn (Δ : Ctx) : List (Ty K V) := (scopeOf Δ).map (Ty.weaken extends_logic)

/-- **A term of the λΠ-calculus for the kernel**, with the variables of a context. -/
abbrev expression (Δ : Ctx) (t : LF.Term) : T (names (V := V)) (scopeIn Δ) expr := read (encode (variableAt Δ) t)

section
variable {Γ : List (Ty DeduktiLogicSource.H V)}

set_option smartUnfolding false in
/-- The judgments of the logic on the kernel's page. -/
abbrev spoken : TableMap Terms
    (JudgmentsWithProofs.table (weakened extends_logic (declared DeduktiLogicSource.signature.judgments)) (claims K))
    (JudgmentsWithProofs.table (declared kernel.judgments) (claims K)) := logic.declared.withTests (claims K)

set_option smartUnfolding false in
theorem spoken_typed (t A : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr) :
    spoken.judgment (inKernel logic (DeduktiLogicSource.typed t A)) = typed (read t) (read A) := by
  refine .trans (b := typedAt (fun x => (DeduktiLogicSource.noSorts x).weaken extends_logic) (read t) (read A))
    (by kernel_rfl) ?_
  rw [FamilyFormation.WrittenOut.sorts_none fun x => (DeduktiLogicSource.noSorts x).weaken extends_logic]

set_option smartUnfolding false in
theorem spoken_equation (l r : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr) :
    spoken.judgment (inKernel logic (equation (js := DeduktiLogicSource.judgments) l r)) =
      equals (read l) (read r) := by
  kernel_rfl

set_option smartUnfolding false in
/-- Hypotheses of the logic on the kernel's page. -/
abbrev spokenAll (hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ) :
    Facts Judged (names (V := V)) (Γ.map (Ty.weaken extends_logic)) :=
  (hs.map (inKernel logic)).map spoken.judgment
end

/-! ## What follows from a signature -/

set_option smartUnfolding false in
/-- **The sequent `q` follows from the signature `Θ`**: it belongs to every set in which the logic, the signature and
the definitions of the kernel's judgments hold. -/
def Follows (Θ : Theory) (q : Query Judged (names (V := V))) : Prop :=
  logic.Follows meanings (kernelLines logic (DeduktiLogicSource.Line Θ)) q

section
variable {Θ : Theory} {Γ : List (Ty K V)} {hs : Facts Judged (names (V := V)) Γ}

set_option smartUnfolding false in
/-- The set of what follows is one of these sets. -/
theorem follows_holds (Θ : Theory) :
    logic.DefinitionsHold meanings (kernelLines logic (DeduktiLogicSource.Line Θ)) (Follows (V := V) Θ) :=
  logic.definitionsHold_follows _ _

set_option smartUnfolding false in
/-- What is assumed follows. -/
theorem follows_assumed {j : J (names (V := V)) Γ} (mem : j ∈ hs) : Follows Θ ⟨Γ, hs, j⟩ :=
  (follows_holds Θ).defined.hypothesis mem

set_option smartUnfolding false in
/-- What follows from hypotheses that follow, follows. -/
theorem follows_cut : Cut (Follows (V := V) Θ) := (follows_holds Θ).cuts

variable [DecidableEq V]

set_option smartUnfolding false in
/-- **What the logic derives from the signature follows from it.** -/
theorem follows_derived (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
    (C₀ : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V)))
    {q : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))}
    (derived : DeduktiLogicSource.Derives Θ C₀ q) : Follows Θ (kernelSequent logic q) :=
  follows_of_derived DeduktiLogicSource.core_fits C₀
    ((DeduktiLogicSource.derives_iff_lines bodies types C₀ q).mp derived)

section Derived
variable (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
  (C₀ : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))) {Γ : List (Ty DeduktiLogicSource.H V)}
  {hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ}
include bodies types C₀

set_option smartUnfolding false in
/-- The judgment `t ∈ A`, where the logic derives it. -/
theorem follows_typed {t A : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr}
    (derived : DeduktiLogicSource.Derives Θ C₀ ⟨Γ, hs, DeduktiLogicSource.typed t A⟩) :
    Follows Θ ⟨Γ.map (Ty.weaken extends_logic), spokenAll hs, typed (read t) (read A)⟩ :=
  cast (congrArg (fun j => Follows Θ ⟨_, _, j⟩) (spoken_typed t A)) (follows_derived bodies types C₀ derived)

set_option smartUnfolding false in
/-- The judgment `l == r`, where the logic derives it. -/
theorem follows_equation {l r : DeduktiLogicSource.T DeduktiLogicSource.names Γ DeduktiLogicSource.expr}
    (derived : DeduktiLogicSource.Derives Θ C₀ ⟨Γ, hs, equation (js := DeduktiLogicSource.judgments) l r⟩) :
    Follows Θ ⟨Γ.map (Ty.weaken extends_logic), spokenAll hs, equals (read l) (read r)⟩ :=
  cast (congrArg (fun j => Follows Θ ⟨_, _, j⟩) (spoken_equation l r)) (follows_derived bodies types C₀ derived)
end Derived
end

/-! ## The way back -/

/-- All sort formers that the logic does not have go to the expressions. -/
abbrev wayBack (V : Type) : Retraction extends_logic V := .onto extends_logic DeduktiLogicSource.expr

theorem expr_goes : (wayBack V).back expr = DeduktiLogicSource.expr := by kernel_rfl

/-- Whether a sort is the sort of expressions. -/
def isExpr {U : Type} : SortExpr U → Bool
  | .con name [] => name == "Expr"
  | _ => false

theorem isExpr_eq {U : Type} {s : SortExpr U} (is : isExpr s = true) : s = .con "Expr" [] := by
  unfold isExpr at is
  split at is
  · rw [eq_of_beq is]
  · cases is

/-- Every operation that the logic does not have gives a term of a new sort, or an expression. -/
theorem new_results : (kernel.constructors.drop DeduktiLogicSource.signature.constructors.length).all (fun s =>
    s.body.result.expr.isNew DeduktiLogicSource.H || isExpr s.body.result.expr) = true := by
  kernel_reflexivity

/-- So its result goes to the expressions. -/
theorem new_goes {o : Constructor.Operator Terms V} (new : (wayBack V).operator logic.withSplices o = none) :
    (wayBack V).back o.result = DeduktiLogicSource.expr := by
  obtain ⟨i, τ, rfl, none⟩ := (wayBack V).operator_none new
  match i with
  | .inr s => exact (none (.inr s) rfl).elim
  | .inl ⟨k, bound⟩ =>
      by_cases old : k < DeduktiLogicSource.signature.constructors.length
      · exact (none (.inl ⟨k, old⟩) rfl).elim
      · have here := List.all_eq_true.mp new_results (kernel.constructors[k]) (List.mem_of_getElem?
          (i := k - DeduktiLogicSource.signature.constructors.length) (by
            rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt old)]
            exact List.getElem?_eq_getElem bound))
        rcases Bool.or_eq_true_iff.mp here with isNew | is
        · exact Retraction.onto_isNew extends_logic DeduktiLogicSource.expr isNew τ
        · refine Eq.trans (congrArg (wayBack V).back (Ty.ext ?_)) expr_goes
          exact (congrArg (SortExpr.subst fun x => (τ x).expr) (isExpr_eq is)).trans rfl

/-- Every new operation goes to the expression `Type`. -/
def ground : Replacements logic.withSplices (wayBack V) DeduktiLogicSource.names := fun _ new =>
  CommonABT.castSort (new_goes new).symm (DeduktiLogicSource.sort DeduktiLogicSource.type)

section
variable {Θ : Theory} [DecidableEq V] (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
include bodies types

set_option smartUnfolding false in
/-- **A sequent of the logic follows from the signature exactly if the logic derives it from the signature.** So the
judgments of the kernel add nothing. -/
theorem follows_iff_derives (C₀ : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V)))
    (q : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))) :
    Follows Θ (kernelSequent logic q) ↔ DeduktiLogicSource.Derives Θ C₀ q :=
  (meanings_define.follows_iff_derived DeduktiLogicSource.core_fits (wayBack V) ground C₀ q).trans
    (DeduktiLogicSource.derives_iff_lines bodies types C₀ q).symm
end

/-! ## In a context -/

/-- **The kernel has the variables of a context with their types**: every hypothesis is `declared(x, A)` for a variable
`x` of the context and its type `A`. -/
def HasContext (Δ : Ctx) (hs : Facts Judged (names (V := V)) (scopeIn Δ)) : Prop :=
  ∀ h ∈ hs, ∃ i A, ctxLookup Δ i = some A ∧ h = declares (expression Δ (.var i)) (expression Δ A)

theorem hasContext_nil {Δ : Ctx} : HasContext (V := V) Δ [] := fun _ mem => (List.not_mem_nil mem).elim

section
variable {Θ : Theory} [DecidableEq V] (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {Δ : Ctx}
  {hs : Facts Judged (names (V := V)) (scopeIn Δ)} (declared : HasContext Δ hs)
include bodies types declared

set_option smartUnfolding false in
/-- What follows under the declarations of a context, the logic derives under the hypotheses of the context. -/
theorem derives_in_context (C₀ : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V)))
    {j : DeduktiLogicSource.J DeduktiLogicSource.names (scopeOf Δ)}
    (follows : Follows Θ ⟨scopeIn Δ, hs, spoken.judgment (inKernel logic j)⟩) :
    DeduktiLogicSource.Derives Θ C₀ ⟨scopeOf Δ, hypotheses Δ, j⟩ := by
  refine (follows_iff_derives bodies types C₀ _).mp ?_
  refine cast (congrArg (fun j => Follows Θ ⟨scopeIn Δ, spokenAll (hypotheses Δ), j⟩) (moved_unit _))
    (follows_cut (unit names) follows fun h mem => ?_)
  refine cast (congrArg (fun j => Follows Θ ⟨scopeIn Δ, spokenAll (hypotheses Δ), j⟩) (moved_unit h).symm) ?_
  obtain ⟨i, A, found, rfl⟩ := declared h mem
  exact (declares_iff (follows_holds Θ)).mpr (follows_assumed (List.mem_map.mpr
    ⟨_, List.mem_map_of_mem (DeduktiLogicSource.lookup_hypotheses Δ i A found), spoken_typed _ _⟩))

variable (context : InScope Δ) {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A)
include context term type

set_option smartUnfolding false in
/-- **A typing that follows from the signature holds in the λΠ-calculus modulo it.** -/
theorem typed_of_follows (follows : Follows Θ ⟨scopeIn Δ, hs, typed (expression Δ t) (expression Δ A)⟩) :
    LambdaPiModulo Θ Δ t A := by
  obtain ⟨C₀⟩ := exists_interpretation (DeduktiLogicSource.names (V := V))
  exact (DeduktiLogicSource.agreement C₀ bodies types context term type).mp
    (derives_in_context bodies types declared C₀
      (cast (congrArg (fun j => Follows Θ ⟨scopeIn Δ, hs, j⟩) (spoken_typed _ _).symm) follows))

set_option smartUnfolding false in
/-- **An equation that follows from the signature is a conversion modulo it.** -/
theorem convertible_of_follows (follows : Follows Θ ⟨scopeIn Δ, hs, equals (expression Δ t) (expression Δ A)⟩) :
    Conv Θ t A := by
  obtain ⟨C₀⟩ := exists_interpretation (DeduktiLogicSource.names (V := V))
  exact (DeduktiLogicSource.agreement_equal C₀ bodies types context term type).mp
    (derives_in_context bodies types declared C₀
      (cast (congrArg (fun j => Follows Θ ⟨scopeIn Δ, hs, j⟩) (spoken_equation _ _).symm) follows))
end

/-! ## What the kernel answers -/

set_option smartUnfolding false in
/-- **What Dedukti's kernel answers follows from the signature**, if everything that it is told does. `told` are the
inferences that the kernel is told, with their premises. Each of them has to lead from premises that follow to a
conclusion that follows, and it must not ask for a judgment without a claim. About the judgments without a claim the
kernel can be told anything. -/
theorem follows_of_answer {Θ : Theory} [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))}
    {told : Instances Judged (names (V := V))}
    (asked : ∀ ps q, told ps q → Concerns formers claimed q → ∀ a ∈ ps, Concerns formers claimed a)
    (known : ∀ ps q, told ps q → Concerns formers claimed q → (∀ a ∈ ps, Follows Θ a) → Follows Θ q)
    {q : Query Judged (names (V := V))} (here : Concerns formers claimed q)
    (answered : AnswersWith kernel C told q) : Follows Θ q :=
  own_part.member kernel_sound (follows_holds Θ) asked known here answered

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
