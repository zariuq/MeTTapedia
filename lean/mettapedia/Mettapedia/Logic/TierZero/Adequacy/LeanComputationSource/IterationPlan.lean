module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticContext
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IterationReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PredecessorReading
public import Mettapedia.Languages.Lean.Spec.Versions.IterationPermission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Computations assembled from dependent equations and helpers

Each step supplies the very expression it calls, in the same scope as the recursive function. Each arithmetic answer can be checked using a different host and a separate slice of the earlier library.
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

namespace IterationPlan

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Arithmetic (digits Statement Written numeral Operation)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open MixedAnswers (Observation Compared Spelled Aligned)
open IndependentWitnesses (Piece)
open SelectedSpine (Host TermAt)
open Spec (Revision LocalDecl Expr)
open Spec.Revision (Theory)
open Spec.Revision.LiteralFunctions
open Spec.NatLitArith (natE litE zeroE succE binTy)
open _root_.Lean (DefinitionSafety)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)
open NumericImport (Family Installed natural zero successor)
open Elimination (inside)
open AppliedFamily (appAt)
open IterationReading (Shape helperAt)
open AdditionImport (at_terms)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y f g : Expr}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {M : Places N}
    {d : T (Names N) Ω digits} {m n : Nat} {fn arg : TermAt N Ω} {q : Shape} {o : Operation}

noncomputable section

def initial : Shape → Expr
  | .mul => zeroE
  | .pow => succE zeroE
  | _ => .bvar 0

def update (f g : Expr) : Shape → Expr
  | .sub => .app g.lift.lift (current f)
  | .mul | .pow => apply₂ g.lift.lift (current f) (.bvar 1)
  | .left => apply₂ f.lift.lift (apply₂ g.lift.lift (twice zeroE) (.bvar 1)) (.bvar 0)
  | .right => apply₂ g.lift.lift (current f) (twice zeroE)

structure Plan (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (q : Shape) (f g : Expr) : Prop where
  signature : Piece M old t U s env hs Γ f f (binTy natE)
  zero : Piece M old t U s env.push (inside hs (natural env))
    (.cdecl natE::Γ) (start f) (initial q) natE
  next : Piece M old t U s env.push.push (inside (inside hs (natural env)) (under (natural env)))
    (.cdecl natE::.cdecl natE::Γ) (following f) (update f g q) natE

open ArithmeticContext (app lift)

theorem base (mapped : env.write f = some fn)
    (proof : Compared old env.push (inside hs (natural env)) (start f) (initial q) natE) :
    From (Issued old) ⟨expr::Ω,inside hs (natural env),
      IterationReading.start q fn (zero env) (successor env) (natural env)⟩ := by
  cases q <;> refine at_terms proof ?_ rfl rfl <;> exact app (app (lift mapped) rfl) rfl

theorem next (mapped : env.write f = some fn) (other : env.write g = some arg)
    (proof : Compared old env.push.push (inside (inside hs (natural env)) (under (natural env)))
      (following f) (update f g q) natE) :
    From (Issued old) ⟨expr::expr::Ω,inside (inside hs (natural env)) (under (natural env)),
      IterationReading.step q fn arg (zero env) (successor env) (natural env)⟩ := by
  have high := lift (lift mapped)
  have aux := lift (lift other)
  have here : env.push.push.write (current f) = some
      (appAt noSorts (appAt noSorts (under (under fn)) (.var (.succ .zero))) (.var .zero)) :=
    app (app high rfl) rfl
  cases q <;> refine at_terms proof (app (app high rfl) rfl) ?_ rfl
  · exact app aux here
  · exact app (app aux here) rfl
  · exact app (app aux here) rfl
  · exact app (app high (app (app aux rfl) rfl)) rfl
  · exact app (app aux here) rfl

def Meaning (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (g : Expr) : Shape → Prop
  | .sub => Predecessor t U s Γ g
  | .mul => Revision.IterationPermission.Function t U s Γ g Nat.add
  | .pow | .left => Revision.IterationPermission.Function t U s Γ g Nat.mul
  | .right => Revision.IterationPermission.Function t U s Γ g Nat.div

theorem certified (ok : Basis t U s Γ)
    (eqs : Recursion t U s Γ f (initial q) (update f g q))
    (helper : Meaning t U s Γ g q) :
    Revision.IterationPermission.Function t U s Γ f q.operation.apply := by
  cases q
  · exact Revision.IterationPermission.subtraction ok eqs helper
  · exact Revision.IterationPermission.multiplication ok eqs helper
  · exact Revision.IterationPermission.exponentiation ok eqs helper
  · exact Revision.IterationPermission.shiftLeft ok eqs helper
  · exact Revision.IterationPermission.shiftRight ok eqs helper

/-- The selected computation and its typed behavior are tied
to one function in the receiver's scope. -/
structure Binary (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (o : Operation) (f : Expr) : Prop where
  signature : Compared old env hs f f (binTy natE)
  source : ∃ fn, env.write f = some fn ∧ From (Issued old) ⟨Ω,hs,computesAt noSorts h o.term fn⟩
  typed : Revision.IterationPermission.Function t U s Γ f o.apply

structure Auxiliary (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (q : Shape) (g : Expr) : Prop where
  source : ∃ arg, env.write g = some arg ∧
    From (Issued old) ⟨Ω,hs,computesAt noSorts h (helperAt noSorts q) arg⟩
  typed : Meaning t U s Γ g q

theorem addition (evidence : AdditionImport.Plan M old t U s env hs Γ f)
    (ok : Aligned N env hs Γ) (family : Family old env hs h) (installed : Installed t) :
    Binary old t U s env hs Γ h .add f := by
  obtain ⟨fn,mapped,yes,law⟩ := AdditionImport.formation evidence ok family
  cases law with
  | add eqs => exact ⟨(evidence.signature.assemble ok).1,⟨_,mapped,yes⟩,
      Revision.IterationPermission.addition installed.basis eqs⟩

theorem predecessor (evidence : PredecessorReading.Plan M old t U s env hs Γ g)
    (ok : Aligned N env hs Γ) (family : Family old env hs h) :
    Auxiliary old t U s env hs Γ h .sub g := by
  obtain ⟨arg,mapped,yes,law⟩ := PredecessorReading.formation evidence ok family
  exact ⟨⟨arg,mapped,yes⟩,law⟩

theorem Binary.multiplier (helper : Binary old t U s env hs Γ h .add g) :
    Auxiliary old t U s env hs Γ h .mul g :=
  ⟨helper.source,helper.typed⟩

theorem Binary.exponent (helper : Binary old t U s env hs Γ h .mul g) :
    Auxiliary old t U s env hs Γ h .pow g :=
  ⟨helper.source,helper.typed⟩

theorem Binary.doubling (helper : Binary old t U s env hs Γ h .mul g) :
    Auxiliary old t U s env hs Γ h .left g :=
  ⟨helper.source,helper.typed⟩

theorem Binary.halving (helper : Binary old t U s env hs Γ h .div g) :
    Auxiliary old t U s env hs Γ h .right g :=
  ⟨helper.source,helper.typed⟩

theorem formation (plan : Plan M old t U s env hs Γ q f g) (ok : Aligned N env hs Γ)
    (family : Family old env hs h) (installed : Installed t)
    (aux : Auxiliary old t U s env hs Γ h q g) :
    Binary old t U s env hs Γ h q.operation f := by
  obtain ⟨signature,typed⟩ := plan.signature.assemble ok
  have one := ok.bind (A := natE) (a := natural env) rfl
  have two := one.bind (A := natE) (a := under (natural env)) rfl
  obtain ⟨low,a⟩ := plan.zero.assemble one
  obtain ⟨high,b⟩ := plan.next.assemble two
  refine ⟨signature,?_,certified installed.basis ⟨typed,a,b⟩ aux.typed⟩
  obtain ⟨fn,_,_,mapped,_⟩ := signature
  obtain ⟨arg,other,helper⟩ := aux.source
  exact ⟨fn,mapped,IterationReading.iteration q (family.natural_numbers M ok.locals)
    helper (base mapped low) (next mapped other high)⟩

/-- The observed digits may come from a different host and slice
than either argument. The same calculation justifies the answer
both in the authored system and at the chosen Lean revision. -/
theorem compute (ok : Aligned N env hs Γ) (family : Family old env hs h)
    (license : Binary old t U s env hs Γ h o f)
    (left : Piece M old t U s env hs Γ x (litE m) natE)
    (right : Piece M old t U s env hs Γ y (litE n) natE)
    (answer : Observation old hs (Statement.gives o (numeral m) (numeral n) d).judgment) :
    let k := o.apply m n
    Written d k ∧ Compared old env hs (apply₂ f x y) (litE k) natE ∧
    Revision.Derives t U s Γ (apply₂ f x y) (litE k) natE := by
  obtain ⟨fn,mapped,yes⟩ := license.source
  obtain ⟨digits,gives⟩ := NumericImport.normalize M ok.locals answer
  have act := NumericReading.conversion (family.natural_numbers M ok.locals) yes gives
  have compared : Compared old env hs (call f m n) (litE (o.apply m n)) natE :=
    ⟨_,_,_,family.call mapped m n,family.spelling _,by rw [natE,Scope.write]; rfl,act⟩
  obtain ⟨a,p⟩ := left.assemble ok
  obtain ⟨b,r⟩ := right.assemble ok
  have pair : Compared old env hs (apply₂ f x y) (call f m n) natE := (license.signature.app a).app b
  exact ⟨digits,MixedTransport.transitive pair compared,Revision.IterationPermission.call_at license.typed p r⟩

end

end IterationPlan
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
