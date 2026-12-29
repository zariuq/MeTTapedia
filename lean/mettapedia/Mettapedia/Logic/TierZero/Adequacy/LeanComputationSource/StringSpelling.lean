module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RepresentationLink
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Edition-sensitive spelling of text

Earlier literals contain Unicode scalar values. The revised string representation carries UTF-8 bytes. The two spellings are each injective and their ranges overlap.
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

namespace StringSpelling

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head const)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open Spec Spec.Revision
open _root_.Lean (Name Literal)
open SelectedSpine (TermAt)
open LiteralSyntax (number bytes prepend stop)
open WrittenReading (literalAt)
open Arithmetic (numeral)
open AppliedFamily (appAt)
open ScopeReflection (Separates)
open PublicDirectory (Book Shared)
open NumeralHeader (named)

variable {N : Type} {old : Library N} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {U : Nat}
    {env : Scope (Names N) Ω} {v : Revision}
    {h k h' k' : T (Names N) Ω head} {f e c : TermAt N Ω}

noncomputable section

/-- Each character occupies one position, including characters whose
numeric value does not fit in a byte. -/
def scalars : List Char → T (Names N) Ω LiteralSyntax.seqBytes
  | [] => stop
  | a :: xs => prepend (numeral a.toNat) (scalars xs)

theorem scalar_injective : Function.Injective (scalars (N := N) (Ω := Ω)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys same
    cases ys with
    | nil => rfl
    | cons => rw [scalars,scalars] at same; cases same
  | cons a xs ih =>
    intro ys same
    cases ys with
    | nil => rw [scalars,scalars] at same; cases same
    | cons b ys =>
      have parts {x y : T (Names N) Ω Arithmetic.digits} {s t : T (Names N) Ω LiteralSyntax.seqBytes}
          (same : prepend x s = prepend y t) : x = y ∧ s = t := by cases same; exact ⟨rfl,rfl⟩
      rw [scalars,scalars] at same
      have eq := parts same
      exact congrArg₂ List.cons (Char.toNat_inj.mp (Arithmetic.numeral_injective eq.1)) (ih eq.2)

def payload : Revision → String → T (Names N) Ω LiteralSyntax.seqBytes
  | .v436, s => scalars s.toList
  | .v438, s => bytes (Text.utf8 s)

theorem injective (v : Revision) : Function.Injective (payload (N := N) (Ω := Ω) v) := by
  intro s t same
  cases v
  · exact String.toList_inj.mp (scalar_injective same)
  · exact (LiteralSyntax.utf8 s t).mp (LiteralSyntax.bytes_injective same)

def encode (v : Revision) (h k : T (Names N) Ω head) : Literal → T (Names N) Ω FieldIndices.lit
  | .natVal n => number h (numeral n)
  | .strVal s => LiteralSyntax.written k (payload v s)

theorem newer (l : Literal) : encode .v438 h k l = LiteralSyntax.encode h k l := by
  cases l <;> rfl

theorem identifies {a b : Literal} (same : encode v h k a = encode v h' k' b) : a = b := by
  cases a <;> cases b <;> rw [encode,encode] at same
  · exact congrArg Literal.natVal (LiteralSyntax.number_iff.mp same).2
  · cases same
  · cases same
  · have parts {s t : T (Names N) Ω LiteralSyntax.seqBytes}
        (eq : LiteralSyntax.written k s = LiteralSyntax.written k' t) : s = t := by cases eq; rfl
    exact congrArg Literal.strVal (injective v (parts same))

def scopeAt (book : Book N) (M : Places N) (U : Nat) (v : Revision) :
    Scope (Names N) (params U) :=
  {book.scope M U with literalAt := encode v (named book.names.numbers) (named book.names.texts)}

theorem separates {P Q : Name → Prop} {D E : Book N} (same : Shared P Q D E)
    (M : Places N) (U : Nat) (v : Revision) :
    Separates U P Q (scopeAt D M U v) (scopeAt E M U v) := by
  have before := same.separates M U
  exact ⟨before.left,before.right,before.slot,before.level,before.name,before.record,
    fun _ _ eq => identifies eq⟩

theorem original {P Q : Name → Prop} {D E : Book N} {M : Places N}
    {x y : Expr} {w : TermAt N (params U)}
    (same : Shared P Q D E) (left : x.LevelWF U) (right : y.LevelWF U)
    (first : x.NamesIn P) (second : y.NamesIn Q)
    (a : (scopeAt D M U v).write x = some w) (b : (scopeAt E M U v).write y = some w) :
    x = y := ScopeReflection.reflect (separates same M U v) left right first second a b

/-- The same sequence can be read as two earlier characters or one
revised character. The revision is therefore part of the key. -/
theorem crossing :
    payload (N := N) (Ω := Ω) .v436 "Å¾" = payload .v438 "ž" := by
  change scalars "Å¾".toList = bytes (Text.utf8 "ž")
  rw [show "Å¾".toList = ['Å','¾'] by decide +kernel,
    show Text.utf8 "ž" = [197,190] by decide +kernel]
  rfl

theorem same_revision (v : Revision) :
    payload (N := N) (Ω := Ω) v "Å¾" ≠ payload v "ž" :=
  fun eq => (show "Å¾" ≠ "ž" by decide +kernel) (injective v eq)

end

end StringSpelling
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
