module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicExtension
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Literal syntax in a declaration scope

A natural number carries its family head and its binary digits. A text
carries its own head and the ordered numbers of its UTF-8 bytes.
This concerns the syntax. Proofs about arithmetic and encoding are
separate judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace LiteralSyntax

open UnseenValues (head declared)
open Files (Names)
open FieldIndices (Scope lit)
open Ordinary (params)
open ConstructorLookup (pos)
open Mettapedia.Languages.Lean
open Arithmetic (digits numeral)

theorem sequence_arity : H "Sequence" = some 0 := by decide +kernel
abbrev seqBytes : Ty H Empty := .con "Sequence" [] sequence_arity

variable {N : Type} {Γ : List (Ty H Empty)} {B : Frame (Constructor.signature Terms Empty)}

def number (h : T B Γ head) (n : T B Γ digits) : T B Γ lit :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Number"),noSorts⟩,rfl⟩)
    (.cons h (.cons n .nil))

def written (h : T B Γ head) (s : T B Γ seqBytes) : T B Γ lit :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Written"),noSorts⟩,rfl⟩)
    (.cons h (.cons s .nil))

def stop : T B Γ seqBytes :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Empty"),noSorts⟩,rfl⟩) .nil

def prepend (n : T B Γ digits) (rest : T B Γ seqBytes) : T B Γ seqBytes :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Then"),noSorts⟩,rfl⟩)
    (.cons n (.cons rest .nil))

noncomputable def bytes : List UInt8 → T B Γ seqBytes
  | [] => stop
  | b :: rest => prepend (numeral b.toNat) (bytes rest)

noncomputable def encode (naturals strings : T B Γ head) : Lean.Literal → T B Γ lit
  | .natVal n => number naturals (numeral n)
  | .strVal s => written strings (bytes s.toUTF8.data.toList)

/-- A family owner resolves a literal, independently of whether a
particular library is able to supply a proof for it. -/
noncomputable def scope (M : Places N) (n : Nat) (external : Lean.Name → N)
    (fields : Lean.Name → N × Nat) (naturals strings : N) : Scope (Names N) (params n) where
  localAt _ := none
  universeAt := LevelFacts.read M n
  constantAt name levels := HeadLevels.spine (LevelFacts.read M n) (external name) levels
  recordAt name := (constant (fields name).1,Scope.position (fields name).2)
  literalAt := encode (declared (constant naturals)) (declared (constant strings))

theorem number_iff {h k : T B Γ head} {m n : Nat} :
    number h (numeral m) = number k (numeral n) ↔ h = k ∧ m = n := by
  constructor
  · intro eq
    have parts {x y : T B Γ digits} (same : number h x = number k y) :
        h = k ∧ x = y := by cases same; exact ⟨rfl,rfl⟩
    exact ⟨(parts eq).1,Arithmetic.numeral_injective (parts eq).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem next_iff {x y : UInt8} {s t : T B Γ seqBytes} :
    prepend (numeral x.toNat) s = prepend (numeral y.toNat) t ↔ x = y ∧ s = t := by
  constructor
  · intro eq
    have parts {u v : T B Γ digits} (same : prepend u s = prepend v t) :
        u = v ∧ s = t := by cases same; exact ⟨rfl,rfl⟩
    have same := Arithmetic.numeral_injective (parts eq).1
    exact ⟨UInt8.toNat_inj.mp same,(parts eq).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem bytes_injective : Function.Injective (bytes (B := B) (Γ := Γ)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys same
    cases ys with
    | nil => rfl
    | cons => rw [bytes,bytes] at same; cases same
  | cons x xs ih =>
    intro ys same
    cases ys with
    | nil => rw [bytes,bytes] at same; cases same
    | cons y ys =>
      rw [bytes,bytes,next_iff] at same
      exact congrArg₂ List.cons same.1 (ih same.2)

theorem written_iff {h k : T B Γ head} {xs ys : List UInt8} :
    written h (bytes xs) = written k (bytes ys) ↔ h = k ∧ xs = ys := by
  constructor
  · intro eq
    have parts {s t : T B Γ seqBytes} (same : written h s = written k t) :
        h = k ∧ s = t := by cases same; exact ⟨rfl,rfl⟩
    exact ⟨(parts eq).1,bytes_injective (parts eq).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem utf8 (s t : String) : s.toUTF8.data.toList = t.toUTF8.data.toList ↔ s = t := by
  constructor
  · intro eq
    apply String.toByteArray_inj.mp
    change s.toUTF8 = t.toUTF8
    exact ByteArray.ext (Array.toList_inj.mp eq)
  · rintro rfl
    rfl

theorem distinct (naturals strings : T B Γ head) :
    Function.Injective (encode naturals strings) := by
  intro a b same
  cases a <;> cases b <;> rw [encode,encode] at same
  · exact congrArg Lean.Literal.natVal (number_iff.mp same).2
  · cases same
  · cases same
  · exact congrArg Lean.Literal.strVal ((utf8 _ _).mp (written_iff.mp same).2)

end LiteralSyntax
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
