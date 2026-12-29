module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SequenceReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericImport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticContext
public import Mettapedia.Languages.Lean.Spec.Versions.StringObservations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Identifying a byte list from an observed sequence judgment

The actual list supplied by the source determines the octets. The reference types that same list from the installed signatures of its operations.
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

namespace ByteListing

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned Observation)
open Spec Spec.Revision
open Spec.Revision.Bytes (Constructors withByte elements byteOf)
open Spec.NatLitArith (litE)
open ContextualAssumptions (Locals)
open SelectedSpine (TermAt)
open SequenceReading (listedAt clear expand)
open AppliedFamily (appAt)
open ArithmeticContext (app)

variable {N : Type} {t : Theory} {U : Nat} {k : Constructors}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {M : Places N} {env : Scope (Names N) Ω}
    {h : T (Names N) Ω head} {f e c l : TermAt N Ω} {xs ys : List UInt8}

noncomputable section

abbrev listed (h : T (Names N) Ω head) (f e c : TermAt N Ω) (xs : List UInt8) (l : TermAt N Ω) :=
  listedAt noSorts h f e c (LiteralSyntax.bytes xs) l

theorem clean : ∀ j, Issued old j → clear j := by
  rintro _ ⟨_,_,rfl⟩
  nofun

theorem quiet (locals : Locals hs) : ∀ j ∈ hs, clear j := by
  intro j hit
  cases locals _ hit <;> nofun

/-- Only the two list clauses can give this observation. A proof
from a shorter retained prefix cannot substitute another list. -/
theorem observed (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs) :
    Observation old hs (listed h f e c xs l) ↔ l = expand h f e c xs := by
  have yes := SequenceReading.builds h f e c xs
  constructor
  · intro obs
    have read := obs.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
    exact ((SequenceReading.derived_iff clean (quiet locals)).mp read).unique yes
  · intro eq
    subst l
    exact MixedAnswers.observe M ordered (fun _ m => m) (SequenceReading.derive yes)

theorem contents (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs) :
    Observation old hs (listed h f e c xs (expand h f e c ys)) ↔ xs = ys := by
  rw [observed M ordered locals,SequenceReading.order,eq_comm]

def fromNat (env : Scope (Names N) Ω) := const (env.constantAt `UInt8.ofNat [])

def overByte (env : Scope (Names N) Ω) (name : _root_.Lean.Name) :=
  appAt noSorts (const (env.constantAt name [.zero])) (const (env.constantAt `UInt8 []))

abbrev octets (env : Scope (Names N) Ω) (h : T (Names N) Ω head) (xs : List UInt8) :=
  expand h (fromNat env) (overByte env listNilName) (overByte env listConsName) xs

theorem write_list (family : NumericImport.Family old env hs h) (xs : List UInt8) :
    env.write (elements xs) = some (octets env h xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have byte : env.write (byteOf x) =
        some (appAt noSorts (fromNat env) (NumericReading.numeralAt noSorts h (Arithmetic.numeral x.toNat))) :=
      app rfl (family.spelling x.toNat)
    exact app (app (show env.write (withByte listConsName) = some (overByte env listConsName) from rfl) byte) ih

theorem list_iff (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (locals : Locals hs) (family : NumericImport.Family old env hs h) :
    Observation old hs (listed h (fromNat env) (overByte env listNilName)
      (overByte env listConsName) xs l) ↔ env.write (elements xs) = some l := by
  rw [observed M ordered locals,write_list family,Option.some.injEq,eq_comm]

theorem original (family : NumericImport.Family old env hs h) :
    env.write (elements xs) = env.write (elements ys) ↔ xs = ys := by
  rw [write_list family,write_list family,Option.some.injEq]
  exact SequenceReading.order _ _ _ _

theorem same_text (family : NumericImport.Family old env hs h) (s u : String) :
    env.write (elements (Text.utf8 s)) = env.write (elements (Text.utf8 u)) ↔ s = u :=
  (original family).trans (LiteralSyntax.utf8 s u)

theorem checked (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (locals : Locals hs) (family : NumericImport.Family old env hs h)
    (ready : Bytes.Ready t.visible k) (xs : List UInt8) :
    (∃ l, env.write (elements xs) = some l ∧
      Observation old hs (listed h (fromNat env) (overByte env listNilName) (overByte env listConsName) xs l)) ∧
    Revision.Derives t 0 .safe Γ (elements xs) (elements xs) Bytes.list :=
  ⟨⟨_,write_list family xs,(list_iff M ordered locals family).mpr (write_list family xs)⟩,
    ready.elements_revised xs⟩

def arrayTerm (env : Scope (Names N) Ω) (data : TermAt N Ω) :=
  appAt noSorts (overByte env `Array.mk) data

def packTerm (env : Scope (Names N) Ω) (k : Constructors) (data : TermAt N Ω) :=
  appAt noSorts (const (env.constantAt k.pack [])) (arrayTerm env data)

/-- The list cited by the selected answer is the argument to the
array constructor. Checking that projection needs the installed
representation. Eta is only used by the full comparison. -/
theorem payload (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (locals : Locals hs) (family : NumericImport.Family old env hs h)
    (access : Bytes.Access t k)
    (selected : Observation old hs (listed h (fromNat env) (overByte env listNilName)
      (overByte env listConsName) xs l)) :
    env.write (Bytes.data xs) = some (arrayTerm env l) ∧
    env.write (Bytes.expand k xs) = some (packTerm env k l) ∧
    Bytes.Observed t k Γ xs (Bytes.expand k xs) := by
  have lg := (list_iff M ordered locals family).mp selected
  have ar : env.write (Bytes.data xs) = some (arrayTerm env l) :=
    app (show env.write (withByte `Array.mk) = some (overByte env `Array.mk) from rfl) lg
  exact ⟨ar,app rfl ar,access.realize xs⟩

theorem whole (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (locals : Locals hs) (family : NumericImport.Family old env hs h)
    (allow : Bytes.compareConstructor t k)
    (selected : Observation old hs (listed h (fromNat env) (overByte env listNilName)
      (overByte env listConsName) xs l)) {x : Expr} (seen : Bytes.Observed t k Γ xs x) :
    env.write (Bytes.expand k xs) = some (packTerm env k l) ∧
    Revision.Derives t 0 .safe Γ x (Bytes.expand k xs) Bytes.bytes := by
  have access := Bytes.payload_sound (Bool.and_eq_true_iff.mp allow).1
  exact ⟨(payload (Γ := Γ) M ordered locals family access selected).2.1,seen.to_constructor allow⟩

theorem stale (M : Places N) (locals : Locals hs)
    (one : Observation old hs (listed h f e c xs l)) (two : Observation old hs (listed h f e c ys l)) :
    xs = ys := by
  have read := one.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  have again := two.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  exact LiteralSyntax.bytes_injective
    (((SequenceReading.derived_iff clean (quiet locals)).mp read).injective
      ((SequenceReading.derived_iff clean (quiet locals)).mp again) rfl)

end

end ByteListing
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
