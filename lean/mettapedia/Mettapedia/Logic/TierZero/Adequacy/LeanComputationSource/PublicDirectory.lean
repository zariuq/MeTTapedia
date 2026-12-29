module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyControls
import all Init.Data.Repr
import all Lean.Level

/-!
# Identifying an expression across library directories

Directory agreement is required only on the active addresses. The result is exact for terms containing constants, nested applications, binding forms, record projections and literals.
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

namespace PublicDirectory

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open CodedDerivations (Places)
open Files (Names)
open Ordinary (params)
open UnseenValues (head declared)
open FamilyControls (Directory environment)
open HeadDirectory (Address Arrangement Site Target order render)
open ScopeReflection (Separates)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open _root_.Lean (Name Literal)

variable {N : Type} {P Q : Name → Prop} {U : Nat}

/-- The public address of a name and the placement of recursor
levels are independent observations. A request missing a target
level keeps its own raw name for the subsequent arity check. -/
structure Book (N : Type) where
  names : Directory N
  address : Name → Address N
  target : Arrangement N

noncomputable section

def Book.atName (D : Book N) (M : Places N) (U : Nat) (c : Name) (ls : List VLevel) :
    T (Names N) (params U) head :=
  (render M U D.target (D.address c) ls).getD
    (HeadLevels.spine (LevelFacts.read M U) (D.names.names c) ls)

def Book.scope (D : Book N) (M : Places N) (U : Nat) : Scope (Names N) (params U) :=
  { environment M D.names U with constantAt := D.atName M U }

def Has (D : Book N) (c : Name) (slot : Address N) :=
  D.address c = slot ∨ (D.names.names c,Site.ordinary) = slot

/-- Only fields that can be observed dictate agreement. In particular
the extra universe convention is read on a recursor, nowhere else. -/
structure Shared (P Q : Name → Prop) (D E : Book N) : Prop where
  label : ∀ c d a, P c → Q d → Has D c a → Has E d a → c = d
  target : ∀ c d a, P c → Q d → Has D c a → Has E d a →
    order D.target a.1 a.2 = order E.target a.1 a.2
  field : ∀ c d, P c → Q d → D.names.fields c = E.names.fields d → c = d

variable {D E : Book N} {M : Places N} {c d : Name} {ls ms : List VLevel}

theorem resolves (D : Book N) (M : Places N) (U : Nat) (c : Name) (ls : List VLevel) :
    ∃ a, Has D c a ∧ render M U D.target a ls = some (D.atName M U c ls) := by
  unfold Book.atName
  cases h : render M U D.target (D.address c) ls with
  | none => exact ⟨_,Or.inr rfl,HeadDirectory.ordinary _ _ _ _ _⟩
  | some t => exact ⟨_,Or.inl rfl,h⟩

theorem Shared.constant (same : Shared P Q D E) (pc : P c) (qd : Q d)
    (left : HeadDirectory.Good U ls) (right : HeadDirectory.Good U ms)
    (equal : D.atName M U c ls = E.atName M U d ms) :
    c = d ∧ ls = ms := by
  obtain ⟨a,useA,readA⟩ := resolves D M U c ls
  obtain ⟨b,useB,readB⟩ := resolves E M U d ms
  have placement : a = b → order D.target a.1 a.2 = order E.target b.1 b.2 := by
    intro eq
    subst b
    exact same.target _ _ _ pc qd useA useB
  rw [equal] at readA
  obtain ⟨rfl,args⟩ := HeadDirectory.across placement left right readA readB
  exact ⟨same.label _ _ _ pc qd useA useB,args⟩

theorem literal {Ω : List (Ty H Empty)} {x y x' y' : T (Names N) Ω head} {a b : Literal}
    (eq : LiteralSyntax.encode x y a = LiteralSyntax.encode x' y' b) : a = b := by
  cases a <;> cases b <;> rw [LiteralSyntax.encode,LiteralSyntax.encode] at eq
  · exact congrArg Literal.natVal (LiteralSyntax.number_iff.mp eq).2
  · cases eq
  · cases eq
  · exact congrArg Literal.strVal ((LiteralSyntax.utf8 _ _).mp (LiteralSyntax.written_iff.mp eq).2)

theorem Shared.separates (same : Shared P Q D E) (M : Places N) (U : Nat) :
    Separates U P Q (D.scope M U) (E.scope M U) where
  left _ _ h := by cases h
  right _ _ h := by cases h
  slot _ _ _ h := by cases h
  level _ _ x y eq := HeadDirectory.levels M x y eq
  name _ _ _ _ pc qd x y eq := same.constant (M := M) pc qd x y eq
  record c d pc qd eq := same.field c d pc qd
    (Prod.ext (HeadDirectory.symbol (N := N) (Ω := params U) (congrArg Prod.fst eq))
      (ProjectionTrace.positions (B := Names N) (Γ := params U) (congrArg Prod.snd eq)))
  data _ _ eq := literal (N := N) (Ω := params U) eq

theorem original {x y : Spec.Expr} {w : T (Names N) (params U) expr}
    (same : Shared P Q D E) (left : x.LevelWF U) (right : y.LevelWF U)
    (first : x.NamesIn P) (second : y.NamesIn Q)
    (a : (D.scope M U).write x = some w) (b : (E.scope M U).write y = some w) :
    x = y := ScopeReflection.reflect (same.separates M U) left right first second a b

end

end PublicDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
