module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSource
-- Upstream Init/Batteries bodies needed for kernel reduction in decide proofs.
import all Batteries.Data.List.Basic
import all Init.Data.Array.Basic
import all Init.Data.Array.Lex.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Char.Basic
import all Init.Data.List.Sort.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Compare
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.ToSlice
import all Init.Data.UInt.Basic
import all Init.Prelude

/-! # Independent source declarations and native replay of polymorphic signatures -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph
open HOLNativeInference HOLNativeCompleteness.Compiler SignatureFormation

protected def box : TypeOp := .mk (.global "box") .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (box)
protected def opaqueTy : TypeOp := .mk (.global "unused_type") .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (opaqueTy)
protected def f : Const := .mk (.global "f") .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (f)
protected def spare : Const := .mk (.global "unused_constant") .undefined
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (spare)
protected def α := Ty.var (.global "A")
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (α)
protected def boxed (t : Ty) := Ty.op box [t]
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (boxed)
protected def schema := Ty.function (boxed α) (boxed α)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (schema)
protected def unused := Ty.op opaqueTy []
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (unused)
protected def signed : Manifest :=
  { operators := #[(TypeOp.function,2),(TypeOp.bool,0),(box,1),(opaqueTy,0)]
    constants := #[(Const.equality,Ty.equality α),(f,schema),(spare,unused)] }
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (signed)

protected def externalSignature : Signature where
  typeOperators op := if op.same TypeOp.function then some 2 else if op.same TypeOp.bool then some 0
    else if op.same box then some 1 else if op.same opaqueTy then some 0 else none
  constants sym := if sym.same Const.equality then some (Ty.equality α) else if sym.same f then some schema
    else if sym.same spare then some unused else none
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (externalSignature)

protected def witnesses : InstanceWitnesses := fun _ _ => ⟨[(.global "A",Ty.bool)]⟩
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (witnesses)

protected def input (actual : Ty) : Option (Theorem × ProofSystem.Certificate) := do
  let op : RuleRequest := .inference (.refl (CanonicalTerm.constant f actual))
  let claim ← op.check (fun _ => False)
  let cert : ProofSystem.Certificate := ([⟨claim,op,[],("manifest-refl",0)⟩],0)
  guard ((ProofSystem.checker (fun _ => False)).check claim cert)
  return (claim,cert)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (input)

/-- The declaration for unused_constant mentions an operator which is absent
from the proof and enters only during the manifest's final schema emission. -/
protected def crossing : Option Bool := do
  let actual := Ty.function (boxed Ty.bool) (boxed Ty.bool)
  let (claim,cert) ← input actual
  let before ← compile signed.vocabulary #[] claim cert
  let (w,_) ← signed.prepare claim cert
  let arityOK := HOLNativeHosted.licensedGraph w.registry w.initial
  let d ← fixedReplay .dag signed claim cert
  let fl ← fixedReplay .flat signed claim cert
  let fr ← fixedReplay .frames signed claim cert
  let badArity := {signed with operators := signed.operators.setIfInBounds 2 (box,2)}
  let (bad,_) ← badArity.prepare claim cert
  let wrong := Ty.function (boxed Ty.bool) unused
  let (wrongClaim,wrongCert) ← input wrong
  let (badInst,_) ← signed.prepare wrongClaim wrongCert
  let noUnused := !(before.graph.types.contains (.op 3 []))
  return annotationsFormedB externalSignature witnesses (.const f actual) && arityOK &&
    noUnused && w.initial.types.contains (.op 3 []) && d.proofs == fl.proofs && d.proofs == fr.proofs &&
    !(HOLNativeHosted.licensedGraph bad.registry bad.initial) &&
    (fixedReplay .dag badArity claim cert).isNone &&
    !(annotationsFormedB externalSignature witnesses (.const f wrong)) &&
    !(HOLNativeHosted.licensedGraph badInst.registry badInst.initial) &&
    (fixedReplay .frames signed wrongClaim wrongCert).isNone
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls (crossing)

theorem unused_schema_and_two_independent_refusals : crossing = some true := by decide +kernel

/-- No choice of simultaneous substitution can split this repeated domain
variable into two different carrier types. This failure is independent of
the source witness supplied to the executable check. -/
theorem incompatible_result_is_not_a_source_instance :
    ¬ ConstantInstance externalSignature f (Ty.function (boxed Ty.bool) unused) := by
  rintro ⟨sch,σ,decl,eq⟩
  have diff : f.same Const.equality = false := by decide +kernel
  have self := (Const.same_eq_true_iff f f).mpr rfl
  have known : externalSignature.constants f = some schema := by simp [externalSignature,diff,self]
  cases Option.some.inj (decl.symm.trans known)
  rw [show schema = Ty.function (boxed α) (boxed α) from rfl,TypeSubst.apply_function] at eq
  have ends := Ty.function_inj eq
  have bad : boxed Ty.bool = unused := ends.1.symm.trans ends.2
  have impossible := (Ty.op.inj bad).2
  contradiction

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature.Controls
