module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorUse
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientReduction
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a computation rule at its actual arguments

A recursor needs its family, a target universe, the corresponding
constructor row and both permissions. Quotient computation uses the
partial lift and the representative. A computation under a telescope
is closed one binder at a time.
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
open UnseenValues (expr level head headSays convert sortAt)
open FieldIndices (Scope)
open Elimination (inside block)
open ConstructorLookup (pos)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From)
open CodedDerivations
open AppliedFamily (field appAt)
open Spec (Expr)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Observation Spelled)
open ContextualAssumptions (Locals)
open SelectedSpine (TermAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open RecursorConclusions (demand)
open InductiveAdmission (declaration)
open MethodSources (ruleOfAt)
open CopiedConstructors (nameAt)
open QuotientAgreement (edition)
open QuotientMembers (quotientSchemeRaw)
open QuotientReduction (liftPartial liftDomain liftRedex)

namespace PrimitiveEquation

noncomputable section

variable {N : Type} {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {df : Spec.Equation} {ls : List VLevel}
    {x y A : TermAt N Ω}

/-- None of the requests asks for a comparison of the two ends of
the equation. In the recursor case the relevant row is identified by
its constructor and family positions. -/
inductive Input (old : Library N) : {Ω : List (Ty H Empty)} →
    Facts Judged (Names N) Ω → TermAt N Ω → TermAt N Ω → TermAt N Ω → Prop where
  | recursor {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {h : T (Names N) Ω head}
      {k i : T (Names N) Ω pos} {l m : T (Names N) Ω level}
      {e : T (Names N) Ω elimination} {r : T (Names N) Ω recTy} {b : T (Names N) Ω block}
      {x y A : TermAt N Ω} :
      Observation old hs (headSays h (declaration l e r b)) →
      Observation old hs (RecursorTarget.ask e m) →
      Observation old hs (demand h m r b (ruleOfAt noSorts (nameAt noSorts h k i)) x y A) →
      Observation old hs (EquationPermission.ask e) → Observation old hs (MajorInputs.ask b k) →
      Input old hs x y A
  | quotient {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {h e : T (Names N) Ω head}
      {u v : T (Names N) Ω level} {A R B f p a : TermAt N Ω} {t : T (Names N) Ω edition} :
      Observation old hs (headSays h (quotientSchemeRaw e u t)) →
      Observation old hs (convert a a A) →
      Observation old hs (convert (liftPartial h v A R B f p) (liftPartial h v A R B f p)
        (liftDomain h A R B)) →
      Input old hs (liftRedex h v A R B f p a) (appAt noSorts f a) B
  | binder {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {A : TermAt N Ω} {u : T (Names N) Ω level}
      {b c T : TermAt N (expr :: Ω)} :
      Observation old hs (convert A A (sortAt noSorts u)) →
      Input old (inside hs A) b c T →
      Input old hs (Scope.lam A b) (Scope.lam A c) (field A T)

theorem Input.read (M : Places N) (locals : Locals hs) (ok : Input old hs x y A) :
    From (Issued old) ⟨Ω,hs,convert x y A⟩ := by
  induction ok with
  | recursor line target row permitted major =>
    exact RecursorUse.computation (pageOf logicText).derivesBy_closed
      (line.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (target.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (row.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (permitted.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (major.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
  | quotient line argument lift =>
    exact QuotientReduction.liftOfClass_from
      (line.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (argument.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (lift.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
  | binder domain _ ih =>
    exact BinderDischarge.abstracted (pageOf logicText).derivesBy_closed
      (domain.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)) (ih (locals.inside _))

def Row (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (df : Spec.Equation) (ls : List VLevel) :=
  Spelled env (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) (Input old hs)

theorem Row.read (M : Places N) (locals : Locals hs) (row : Row old env hs df ls) :
    Compared old env hs (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) := by
  obtain ⟨_,_,_,l,r,t,p⟩ := row
  exact ⟨_,_,_,l,r,t,p.read M locals⟩

theorem Row.enabled (M : Places N) (locals : Locals hs) (ordered : (old.map Prod.fst).Nodup)
    {t : Spec.Revision.Theory} {U : Nat} {s : _root_.Lean.DefinitionSafety}
    (row : Row old env hs df ls) (registered : t.equations df) (safe : Spec.eqAllowed s df)
    (levels : df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars)
    (actual : ∀ u ∈ ls, u.WF U) (count : ls.length = df.uvars) :
    MixedTransport.Enabled old t U s env hs df ls := by
  obtain ⟨l,r,a,x,y,z,p⟩ := row.read M locals
  exact ⟨registered,safe,levels,actual,count,l,r,a,x,y,z,MixedAnswers.observe M ordered
    (fun _ m => m) p⟩

end
end PrimitiveEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
