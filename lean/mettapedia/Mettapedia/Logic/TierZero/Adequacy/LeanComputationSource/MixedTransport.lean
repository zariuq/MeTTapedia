module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedAnswers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reusing a comparison below an additional binder

A transported comparison must move its type together with both endpoints. Symmetry and transitivity check the same spelling of the shared term and type, and unfolding asks the library for the body.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace MixedTransport

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (headSays saying sameHead const convert sortAt defined)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open AppliedFamily (field appAt)
open Elimination (inside)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (Answer Host TermAt)
open MixedAnswers (Observation Spelled Compared Aligned)
open Spec (Expr LocalDecl ConstInfo Revision)
open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {N : Type} {M : Places N} {t : Revision.Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {s : DefinitionSafety}
    {x y z A : Expr} {d : TermAt N Ω}

noncomputable section

/-- Library lines are closed. Hence a change of the surrounding
variables moves only the hypotheses and the actual question. -/
theorem move (old : Library N) :
    Substitutive (decl := declared logicText.judgments) (tests := claims H) (G := Names N) (From (Issued old)) := by
  exact LocalSubstitution.move (Issued old)

theorem insert (answer : Compared old env hs x y A) {next : Facts Judged (Names N) (expr :: Ω)}
    (keep : FamilyFormation.below expr hs ⊆ next) :
    Compared old env.push next x.lift y.lift A.lift := by
  obtain ⟨l,r,T,a,b,t,p⟩ := answer
  have step := Substitutive.weaken (move old) [expr] p
  refine ⟨under l,under r,under T,ArithmeticContext.lift a,ArithmeticContext.lift b,ArithmeticContext.lift t,?_⟩
  exact Substitutive.more (move old) step (fun _ m => keep m)

theorem shift (answer : Compared old env hs x y A) (d : TermAt N Ω) :
    Compared old env.push (inside hs d) x.lift y.lift A.lift :=
  insert answer (fun _ m => List.mem_cons_of_mem _ m)

theorem shiftLet (answer : Compared old env hs x y A) (d w : TermAt N Ω) :
    Compared old env.push (letFacts hs d w) x.lift y.lift A.lift :=
  insert answer (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

/-- The generic test uses two independent variables, both at the
original domain. Its spelling is determined by the two successive
extensions of the scope. -/
theorem specialize (ty : env.write A = some d)
    (left : Compared old env hs x x A) (right : Compared old env hs y y A)
    (generic : Compared old env.push.push (inside (inside hs d) (under d))
      (.bvar 1) (.bvar 0) (A.liftN 2)) : Compared old env hs x y A := by
  obtain ⟨_,_,_,l,l',t,p⟩ := left
  obtain ⟨_,_,_,r,r',t',q⟩ := right
  obtain ⟨_,_,_,f,g,u,h⟩ := generic
  obtain rfl := Option.some.inj (l.symm.trans l')
  obtain rfl := Option.some.inj (r.symm.trans r')
  obtain rfl := Option.some.inj (ty.symm.trans t)
  obtain rfl := Option.some.inj (ty.symm.trans t')
  have twice : env.push.push.write (A.liftN 2) = some (under (under d)) := by
    rw [← Expr.liftN_liftN_merge A 1 1 0 0 (by decide) (by decide)]
    exact ArithmeticContext.lift (ArithmeticContext.lift ty)
  obtain rfl := Option.some.inj (twice.symm.trans u)
  cases f
  cases g
  exact ⟨_,_,_,l,r,ty,LocalSubstitution.specialize h p q⟩

theorem supply {a B : Expr} (body : Compared old env.push (inside hs d) x y B)
    (ty : env.write A = some d) (arg : Compared old env hs a a A) :
    Compared old env hs (x.inst a) (y.inst a) (B.inst a) := by
  obtain ⟨_,_,_,l,r,t,p⟩ := body
  obtain ⟨_,_,_,v,v',w,q⟩ := arg
  obtain rfl := Option.some.inj (v.symm.trans v')
  obtain rfl := Option.some.inj (ty.symm.trans w)
  exact ⟨_,_,_,ScopeSubstitution.plug l v,ScopeSubstitution.plug r v,ScopeSubstitution.plug t v,
    LocalSubstitution.discharge p q⟩

theorem supplyLet {a v B : Expr} {w : TermAt N Ω}
    (body : Compared old env.push (letFacts hs d w) x y B)
    (ty : env.write A = some d) (value : env.write v = some w) (arg : Compared old env hs a v A) :
    Compared old env hs (x.inst a) (y.inst a) (B.inst a) := by
  obtain ⟨_,_,_,l,r,t,p⟩ := body
  obtain ⟨_,_,_,i,k,v',q⟩ := arg
  obtain rfl := Option.some.inj (value.symm.trans k)
  obtain rfl := Option.some.inj (ty.symm.trans v')
  exact ⟨_,_,_,ScopeSubstitution.plug l i,ScopeSubstitution.plug r i,ScopeSubstitution.plug t i,
    LocalSubstitution.dischargeLet p q⟩

theorem symmetric (answer : Compared old env hs x y A) : Compared old env hs y x A := by
  obtain ⟨l,r,T,left,right,ty,out⟩ := answer
  exact ⟨_,_,_,right,left,ty,BinderDischarge.reverse (pageOf logicText).derivesBy_closed out⟩

theorem transitive (left : Compared old env hs x y A) (right : Compared old env hs y z A) :
    Compared old env hs x z A := by
  obtain ⟨_,_,_,a,b,u,p⟩ := left
  obtain ⟨_,_,_,c,d,v,q⟩ := right
  cases Option.some.inj (b.symm.trans c)
  cases Option.some.inj (u.symm.trans v)
  exact ⟨_,_,_,a,d,u,BinderDischarge.compose (pageOf logicText).derivesBy_closed p q⟩

/-- The selected head must expose the actual definition, with the
type at exactly the universes at which it was called. -/
def Body (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (n : Lean.Name) (ls : List VLevel) (x A : Expr) :=
  ∃ l T, env.write x = some l ∧ env.write A = some T ∧
    Observation old hs (headSays (env.constantAt n ls) (saying T (defined l)))

theorem unfold_at (M : Places N) (locals : Locals hs) {n : Lean.Name} {ls : List VLevel}
    (given : Body old env hs n ls x A) : Compared old env hs (.const n ls) x A := by
  obtain ⟨l,T,left,ty,observed⟩ := given
  have declared := observed.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  obtain ⟨I⟩ := exists_interpretation (Names N)
  refine ⟨const (env.constantAt n ls),l,T,rfl,left,ty,(Ordinary.from_iff I _).mpr ?_⟩
  intro D closed further
  have holds := ((closed_iff_readings (readings_found logic_coded.1) (Names N) I D).mp closed).2
  exact (UnseenValues.unfold_use hs noSorts (three (kernel! (env.constantAt n ls)) (kernel! T)
    (kernel! l))).mp (UnseenValues.unfold_holds holds _ _ _ hs)
    (((Ordinary.from_iff I _).mp declared) D closed further)

/-- The selected comparison names the entire specialized
equation. The receiving library supplies the permission at
its actual safety level and the level bounds of the schema. -/
structure Enabled (old : Library N) (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) (df : Spec.Equation)
    (ls : List VLevel) : Prop where
  registered : t.equations df
  safe : Spec.eqAllowed s df
  levels : df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars
  actual : ∀ u ∈ ls, u.WF U
  count : ls.length = df.uvars
  compared : Spelled env (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
    fun a b T => Observation old hs (convert a b T)

theorem Enabled.read (M : Places N) (locals : Locals hs) {df : Spec.Equation} {ls : List VLevel}
    (seen : Enabled old t U s env hs df ls) (Γ : List LocalDecl) :
    Compared old env hs (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) ∧
    Revision.Derives t U s Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) := by
  obtain ⟨l,r,T,left,right,ty,component⟩ := seen.compared
  exact ⟨⟨l,r,T,left,right,ty,component.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)⟩,
    .extra seen.registered seen.safe seen.levels.1 seen.levels.2.1 seen.levels.2.2 seen.actual seen.count⟩

theorem Enabled.disabled {df : Spec.Equation} {ls : List VLevel}
    (noRule : ¬ t.equations df) : ¬ Enabled old t U s env hs df ls :=
  fun yes => noRule yes.registered

theorem Enabled.unsafe_row {df : Spec.Equation} {ls : List VLevel}
    (bad : df.isUnsafe = true) : ¬ Enabled old t U .safe env hs df ls := by
  intro allowed
  cases allowed.safe bad

theorem Enabled.wrong_count {df : Spec.Equation} {ls : List VLevel}
    (bad : ls.length ≠ df.uvars) : ¬ Enabled old t U s env hs df ls :=
  fun allowed => bad allowed.count

end

end MixedTransport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
