module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Carrying a closed contribution below any telescope

Each local declaration extends the spelling and typing contexts together. The original directory and universe parameters remain fixed throughout. Local variables are introduced one at a time.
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

namespace OpenContributions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Files (Names Issued)
open Ordinary (From params context)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned)
open IndependentWitnesses (Piece)
open Spec (Revision LocalDecl Expr EnvClosed TypedDefEq)
open Spec.Revision (Theory)
open _root_.Lean (DefinitionSafety)
open Elimination (inside)
open ContextualAssumptions (letFacts)
open SelectedSpine (TermAt)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y A A' B z : Expr}
    {env : Scope (Names N) Ω} {M : Places N} {v : TermAt N Ω}
    {root : Scope (Names N) (params U)}

noncomputable section

/-- A telescope remembers where its free names come from.
A change to the original dictionary cannot silently enter the
scope of a temporary variable. -/
inductive Extension (root : Scope (Names N) (params U)) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Facts Judged (Names N) Ω → List LocalDecl → Prop where
  | start : (∀ i, root.localAt i = none) → Extension root root (context N U) []
  | next {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
      {Γ : List LocalDecl} {A : Expr} {a : TermAt N Ω} :
      Extension root env hs Γ → env.write A = some a →
      Extension root env.push (inside hs a) (.cdecl A :: Γ)
  | letE {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
      {Γ : List LocalDecl} {A v : Expr} {a w : TermAt N Ω} :
      Extension root env hs Γ → env.write A = some a → env.write v = some w →
      Extension root env.push (letFacts hs a w) (.ldecl A v :: Γ)

theorem aligned (path : Extension root env hs Γ) : Aligned N env hs Γ := by
  induction path with
  | start clean => exact .start clean
  | next _ w ih => exact ih.bind w
  | letE _ a v ih => exact ih.letE a v

theorem at_start (path : Extension root env hs Γ) :
    Aligned N root (context N U) [] := by
  induction path with
  | start clean => exact .start clean
  | next _ _ ih | letE _ _ _ ih => exact ih

/-- A closed answer stays usable below the telescope, including
the result type. Closedness is obtained from typing. -/
theorem reuse (path : Extension root env hs Γ) (closed : EnvClosed t.visible t.equations)
    (answer : Piece M old t U s root (context N U) [] x y A) :
    Piece M old t U s env hs Γ x y A := by
  have typed := (answer.current (at_start path) closed).2
  obtain ⟨left,right,ty⟩ := TypedDefEq.closedN closed typed trivial
  induction path with
  | start => exact answer
  | next prior map ih =>
    have step := Piece.shift closed (aligned prior) map ih
    simp only [Expr.lift,left.liftN_eq (Nat.zero_le _),right.liftN_eq (Nat.zero_le _),
      ty.liftN_eq (Nat.zero_le _)] at step
    exact step
  | letE prior domain val ih =>
    have step := Piece.shiftLet closed (aligned prior) domain val ih
    simp only [Expr.lift,left.liftN_eq (Nat.zero_le _),right.liftN_eq (Nat.zero_le _),
      ty.liftN_eq (Nat.zero_le _)] at step
    exact step

theorem introduce (path : Extension root env hs Γ)
    (head : Piece M old t U s env hs Γ x y A) :
    ∃ a, env.write A = some a ∧ Extension root env.push (inside hs a) (.cdecl A :: Γ) := by
  obtain ⟨_,_,a,_,_,ok,_⟩ := (head.assemble (aligned path)).1
  exact ⟨a,ok,path.next ok⟩

theorem open_type (path : Extension root env hs Γ) {u : Lean4Lean.VLevel}
    (dom : Piece M old t U s env hs Γ A A' (.sort u)) :
    ∃ a, env.write A = some a ∧ Extension root env.push (inside hs a) (.cdecl A :: Γ) := by
  obtain ⟨a,_,_,ok,_⟩ := (dom.assemble (aligned path)).1
  exact ⟨a,ok,path.next ok⟩

/-- The receiving context chooses its own spelling for the new
variable. The contributor only needs to work for that spelling. -/
theorem abstraction (path : Extension root env hs Γ) {u : Lean4Lean.VLevel}
    (dom : Piece M old t U s env hs Γ A A' (.sort u))
    (body : ∀ a, env.write A = some a → Extension root env.push (inside hs a) (.cdecl A :: Γ) →
      Piece M old t U s env.push (inside hs a) (.cdecl A :: Γ) x y B) :
    Piece M old t U s env hs Γ (.lam A x) (.lam A' y) (.forallE A B) := by
  obtain ⟨a,w,ext⟩ := open_type path dom
  exact .abstraction w dom (body a w ext)

theorem reduce (path : Extension root env hs Γ)
    (arg : Piece M old t U s env hs Γ z z A)
    (body : ∀ a, env.write A = some a → Extension root env.push (inside hs a) (.cdecl A :: Γ) →
      Piece M old t U s env.push (inside hs a) (.cdecl A :: Γ) x x B) :
    Piece M old t U s env hs Γ (.app (.lam A x) z) (x.inst z) (B.inst z) := by
  obtain ⟨a,w,ext⟩ := introduce path arg
  exact .reduce w (body a w ext) arg

theorem product (path : Extension root env hs Γ) {u v : Lean4Lean.VLevel}
    (levels : env.universeAt (.imax u v) =
      ProjectionInputs.productAt noSorts (env.universeAt u) (env.universeAt v))
    (dom : Piece M old t U s env hs Γ A A' (.sort u))
    (body : ∀ a, env.write A = some a → Extension root env.push (inside hs a) (.cdecl A :: Γ) →
      Piece M old t U s env.push (inside hs a) (.cdecl A :: Γ) x y (.sort v)) :
    Piece M old t U s env hs Γ (.forallE A x) (.forallE A' y) (.sort (.imax u v)) := by
  obtain ⟨a,w,ext⟩ := open_type path dom
  exact .product w levels dom (body a w ext)

theorem open_value (path : Extension root env hs Γ) {z' : Expr}
    (arg : Piece M old t U s env hs Γ z z' A) :
    ∃ a w, env.write A = some a ∧ env.write z = some w ∧
      Extension root env.push (letFacts hs a w) (.ldecl A z :: Γ) := by
  obtain ⟨w,_,a,v,_,ty,_⟩ := (arg.assemble (aligned path)).1
  exact ⟨a,w,ty,v,path.letE ty v⟩

theorem letE (path : Extension root env hs Γ) {u : Lean4Lean.VLevel} {z' : Expr}
    (dom : Piece M old t U s env hs Γ A A' (.sort u))
    (arg : Piece M old t U s env hs Γ z z' A)
    (body : ∀ a w, env.write A = some a → env.write z = some w →
      Extension root env.push (letFacts hs a w) (.ldecl A z :: Γ) →
      Piece M old t U s env.push (letFacts hs a w) (.ldecl A z :: Γ) x y B) :
    Piece M old t U s env hs Γ (.letE A z x) (.letE A' z' y) (B.inst z) := by
  obtain ⟨a,w,ty,val,ext⟩ := open_value path arg
  exact .letE ty val dom arg (body a w ty val ext)

theorem zeta (path : Extension root env hs Γ)
    (arg : Piece M old t U s env hs Γ z z A)
    (body : ∀ a w, env.write A = some a → env.write z = some w →
      Extension root env.push (letFacts hs a w) (.ldecl A z :: Γ) →
      Piece M old t U s env.push (letFacts hs a w) (.ldecl A z :: Γ) x x B) :
    Piece M old t U s env hs Γ (.letE A z x) (x.inst z) (B.inst z) := by
  obtain ⟨a,w,ty,val,ext⟩ := open_value path arg
  exact .zeta ty val arg (body a w ty val ext)

theorem unique (path : Extension root env hs Γ) (rev : t.revision = .v438)
    (left : Piece M old t U s env hs Γ x x A) (right : Piece M old t U s env hs Γ y y A)
    (test : ∀ d, env.write A = some d →
      Extension root env.push.push (inside (inside hs d) (under d)) (Spec.GenericPair.context Γ A) →
      Piece M old t U s env.push.push (inside (inside hs d) (under d))
        (Spec.GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2)) :
    Piece M old t U s env hs Γ x y A := by
  obtain ⟨a,w,ext⟩ := introduce path left
  exact .unique rev w left right (test a w (ext.next (ArithmeticContext.lift w)))

/-- Specializing a pair of compared abstractions can use
independent evidence for the two bodies. Both reduce at the same
argument and to the same instantiated type. -/
theorem specialize (path : Extension root env hs Γ)
    (functions : Piece M old t U s env hs Γ (.lam A x) (.lam A y) (.forallE A B))
    (arg : Piece M old t U s env hs Γ z z A)
    (left : ∀ a, env.write A = some a → Extension root env.push (inside hs a) (.cdecl A :: Γ) →
      Piece M old t U s env.push (inside hs a) (.cdecl A :: Γ) x x B)
    (right : ∀ a, env.write A = some a → Extension root env.push (inside hs a) (.cdecl A :: Γ) →
      Piece M old t U s env.push (inside hs a) (.cdecl A :: Γ) y y B) :
    Piece M old t U s env hs Γ (x.inst z) (y.inst z) (B.inst z) :=
  .chain (.reverse (reduce path arg left)) (.chain (.apply functions arg) (reduce path arg right))

end

end OpenContributions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
