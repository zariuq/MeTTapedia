module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackOrigins
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Restricting primitive uses by the issued scheme

A rule asking for an inductive group, a quotient installation or
a text format cannot get it from a collection of bare constants.
The check uses the operation at the root of the actual scheme in
the required premise. Other fields, including the body of a binder,
can still be arbitrary.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Restriction header)

namespace ReadbackOwnerGuards

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {selection : List (Scheme H ParametricDecode.Rule)}
    {C : GuardedPremises.Interpretation (Names N)} {D : Query Judged (Names N) → Prop}
    {operations sites : List Nat}

def asks (operations : List Nat) : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ _ (.cons _ (.node (.inl (.operation i _)) _) _)) =>
    operations.contains i
  | _ => false

def needs (ops : List Nat) (r : Reading (withRules logicText selection)) : Bool :=
  r.body.1.any fun
    | .claim q => q.binders.isEmpty && q.hypotheses.isEmpty && match q.judgment.head.index with
      | .inl n => n.val == saysJudgment && asks ops (codeScheme LogicRange.numbers
          (Listed.parameters r.names).number (Places.fin r.scope.context.length).number (plain q.judgment))
      | .inr _ => false
    | _ => false

def checks (ops sites : List Nat) :=
  match readings (withRules logicText (part logicText.rules sites)) with
  | .error _ => false
  | .ok rs => rs.all (needs ops)

theorem at_sites (bound : sites.all (Nat.blt · logicText.rules.length) = true)
    (test : checks operations sites = true) {r : Reading logicText}
    (mem : r ∈ part (found logicText) sites) : needs operations r = true := by
  have within : ∀ i ∈ sites, i < logicText.rules.length :=
    fun i m => Nat.blt_eq.mp (List.all_eq_true.mp bound _ m)
  unfold checks at test
  rw [readings_part logic_coded.1 within] at test
  exact List.all_eq_true.mp test _ (List.mem_map_of_mem mem)

theorem visible {t : SchemeTree} (ok : asks operations t = true)
    (ss : List SortCode) (vs : List Tree) :
    ∃ i ∈ operations, (secondOf (instanceOf ss vs 0 t)).bind operationOf = some i := by
  match t,ok with
  | .node (.inl (.judgment j js)) (.cons b x (.cons c (.node (.inl (.operation i ls)) fs) rest)),ok =>
    exact ⟨i,List.contains_iff_mem.mp ok,rfl⟩

theorem impossible (outside : Restriction operations old) {r : Reading logicText}
    (guard : needs operations r = true)
    {σ : Parameter r.names → Ty H Empty} {θ : Given r σ (Names N) Ω}
    (ps : ∀ p ∈ r.body.1, GuardedPremises.Requires C σ θ (From (Issued old)) p
      (unit (Names N)) (empty (Names N)) hs) : ¬ Locals hs := by
  intro locals
  obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp guard
  cases p with
  | claim q =>
    obtain ⟨bs,extra,j⟩ := q
    simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
    obtain ⟨⟨rfl,rfl⟩,ok⟩ := ok
    have read := (requires_claim C σ θ _ hs _).mp (ps _ mem)
    change From (Issued old) ⟨Ω,writtenHyps hs,SuppliedJudgments.read σ θ [] j⟩ at read
    rw [writtenHyps_eq] at read
    split at ok
    · rename_i _ n eq
      obtain ⟨idx,bad⟩ := Bool.and_eq_true_iff.mp ok
      have nEq : n = (judgment% "says") := Fin.ext (beq_iff_eq.mp idx)
      obtain ⟨ss,vs,shapes⟩ := shape_read LogicRange.numbers (Listed.parameters r.names)
        (Places.fin r.scope.context.length).toListed σ θ
      obtain ⟨i,hit,constant⟩ := visible bad ss vs
      refine outside.permitted locals read (eq.trans (congrArg Sum.inl nEq)) ?_ hit
      exact (congrArg (fun t => (secondOf t).bind operationOf) (shapes [] (plain j))).trans constant
    · cases ok
  | _ => cases ok

structure Requires (operations sites : List Nat) : Prop where
  bound : sites.all (Nat.blt · logicText.rules.length) = true
  check : checks operations sites = true

theorem Requires.stops (guard : Requires operations sites) (outside : Restriction operations old)
    (C : GuardedPremises.Interpretation (Names N)) (D : Query Judged (Names N) → Prop)
    (otherwise : ∀ q, (Locals q.hypotheses → False) → D q) :
    ∀ r ∈ part (found logicText) sites, r.Holds (Names N) C (fun q => From (Issued old) q ∧ D q) := by
  intro r mem Γ σ θ facts ps
  have hit := mem_of_part mem
  have projected := ReadbackGuards.project hit ps
  exact ⟨ReadbackGuards.supported C hit Γ σ θ facts projected,
    otherwise _ (impossible outside (at_sites guard.bound guard.check mem) projected)⟩

theorem Requires.steps (guard : Requires operations sites) (R : Book N U) {D : ReadbackScope.Reader N U R.names}
    (C : GuardedPremises.Interpretation (Names N)) (outside : Restriction operations R.old) :
    R.Steps C sites D := by
  refine guard.stops outside C (R.Good D) ?_
  intro _ blocked a b w eq env Γ path ctx
  exact (blocked ctx.locals).elim

def families : List Nat := evaluated% [operationNames.idxOf "Inductive"]
def quotient : List Nat := evaluated% [operationNames.idxOf "Quotient"]
def strings : List Nat := evaluated% (["Texts","Encoded"].map operationNames.idxOf)
def primitive := families ++ quotient

theorem fields : Requires families (evaluated% [names.idxOf "InstanceStart"]) :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

theorem numbers : Requires families (evaluated% [names.idxOf "Numerals"]) :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

theorem computation : Requires families CoreReadback.equations :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

theorem lift : Requires quotient CoreReadback.quotient :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

theorem formats : Requires strings WrittenReading.forms :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

theorem representations : Requires strings WrittenReading.sites :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

theorem generated : Requires primitive HeadInstantiation.others :=
  ⟨by kernel_reflexivity,by kernel_reflexivity⟩

end
end ReadbackOwnerGuards
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
