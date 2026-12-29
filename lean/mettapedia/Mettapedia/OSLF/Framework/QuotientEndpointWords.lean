module

public import Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
public import Mettapedia.OSLF.Syntax.BindingWireBinary
public import Mettapedia.GSLT.Core.StructuralIsomorphism
public import Mathlib.Data.List.Dedup

/-!
# Finite-alphabet semantics of quotient endpoints

Given a proved normalizer and complete enumeration, choose a representative
computably, encode the distinct target classes and reject noncanonical words.
The resulting transition system on its admitted words is structurally
isomorphic to the semantic quotient. This concerns endpoint observations.
Proof occurrences with equal endpoints are deliberately identified here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.QuotientEndpointWords

open Mettapedia.GSLT Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Binding.WireCodec
open LanguageIndexedModalFunctor.EffectiveStructure

variable {T : GSLT.{0}} (R : QuotientEndpointRuntime T) (C : Codec (SemanticTerm T))

abbrev Word := List Binary.Alphabet

def representative : SemanticTerm T → T.Term :=
  Quotient.lift R.equationNormalizer.normalize
    (fun x y h => (R.equationNormalizer.complete x y).mp h)

theorem represents (x : SemanticTerm T) :
    Quotient.mk _ (representative R x) = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact Quotient.sound (T.equations.iseqv.symm (R.equationNormalizer.sound x))

def targets (x : SemanticTerm T) : List (SemanticTerm T) :=
  R.successorClasses.quotientSuccessorsAt (representative R x)

theorem targets_iff (x y : SemanticTerm T) :
    y ∈ targets R x ↔ SemanticStep T x y := by
  induction y using Quotient.inductionOn with
  | _ y =>
    rw [targets, SuccessorClassEnumeration.mem_quotientSuccessorsAt_iff_semanticStep, represents]

def code (x : SemanticTerm T) : Word := Binary.encodeWith C x

def put (x : T.Term) : Word := code C (Quotient.mk _ x)

theorem put_iff (x y : T.Term) : put C x = put C y ↔ T.Equiv x y :=
  (Binary.encodeWith_injective C).eq_iff.trans
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def run (input : Word) : Option (List Word) := do
  let x ← Binary.canonicalDecodeWith C input
  return ((targets R x).map (code C)).dedup

theorem run_code (x : SemanticTerm T) :
    run R C (code C x) = some (((targets R x).map (code C)).dedup) := by
  rw [run, code, Binary.canonicalDecodeWith_encodeWith]
  rfl

theorem defined (w : Word) :
    (run R C w).isSome ↔ ∃ x : SemanticTerm T, code C x = w := by
  constructor
  · intro h
    cases e : Binary.canonicalDecodeWith C w with
    | none => simp [run, e] at h
    | some x => exact ⟨x, (Binary.canonicalDecodeWith_exact C _ _).mp e⟩
  · rintro ⟨x, rfl⟩
    rw [run_code]
    rfl

theorem trailing_refused (x : SemanticTerm T) (tail : Word) (h : tail.isEmpty = false) :
    run R C (code C x ++ tail) = none := by
  rw [run, code, Binary.canonicalDecodeWith_trailing_refused _ _ _ h]
  rfl

theorem nodup (w : Word) {ys : List Word} (h : run R C w = some ys) : ys.Nodup := by
  obtain ⟨x,rfl⟩ := (defined R C w).mp (by rw [h]; rfl)
  rw [run_code] at h
  rw [← Option.some.inj h]
  exact List.nodup_dedup _

def Fires (input output : Word) : Prop :=
  ∃ ys, run R C input = some ys ∧ output ∈ ys

theorem fires_code (x : SemanticTerm T) (w : Word) :
    Fires R C (code C x) w ↔ ∃ y : SemanticTerm T, SemanticStep T x y ∧ code C y = w := by
  simp only [Fires, run_code, Option.some.injEq, exists_eq_left', List.mem_dedup, List.mem_map,
    targets_iff]

theorem fires_iff (x y : SemanticTerm T) :
    Fires R C (code C x) (code C y) ↔ SemanticStep T x y := by
  rw [fires_code]
  constructor
  · rintro ⟨z,h,e⟩
    exact (Binary.encodeWith_injective C e) ▸ h
  · exact fun h => ⟨y,h,rfl⟩

theorem raw_iff (x y : T.Term) :
    Fires R C (put C x) (put C y) ↔ T.Step x y :=
  (fires_iff R C _ _).trans (semanticStep_mk_iff_step T x y)

theorem arbitrary_iff (u v : Word) :
    Fires R C u v ↔
      ∃ x y : T.Term, put C x = u ∧ put C y = v ∧ T.Step x y := by
  constructor
  · intro h
    have ok : (run R C u).isSome := by
      obtain ⟨_,e,_⟩ := h
      rw [e]
      rfl
    obtain ⟨x,rfl⟩ := (defined R C u).mp ok
    obtain ⟨y,step,rfl⟩ := (fires_code R C x v).mp h
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact ⟨x,y,rfl,rfl,(semanticStep_mk_iff_step T x y).mp step⟩
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact (raw_iff R C x y).mpr h

abbrev Admitted := { w : Word // (Binary.canonicalDecodeWith C w).isSome }

def syntaxEquiv : SemanticTerm T ≃ Admitted C where
  toFun x := ⟨code C x, by rw [code,Binary.canonicalDecodeWith_encodeWith]; rfl⟩
  invFun w := (Binary.canonicalDecodeWith C w.val).get w.property
  left_inv x := Option.get_of_eq_some _ (Binary.canonicalDecodeWith_encodeWith _ _)
  right_inv w := Subtype.ext ((Binary.canonicalDecodeWith_exact _ _ _).mp
    (Option.some_get w.property).symm)

def wordTheory : GSLT where
  Term := Admitted C
  equations := ⟨Eq, Eq.refl, Eq.symm, Eq.trans⟩
  rewrites x y := Fires R C x.val y.val
  rewrites_resp_left := by
    intro x y z e h
    cases e
    exact ⟨z,h,rfl⟩
  rewrites_resp_right := by
    intro x y z h e
    cases e
    exact h

def isomorphism : GSLT.StructuralIsomorphism (semanticTheory T) (wordTheory R C) where
  termEquiv := syntaxEquiv C
  equiv_iff := fun _ _ => (syntaxEquiv C).injective.eq_iff
  step_iff := fires_iff R C

end Mettapedia.OSLF.Framework.QuotientEndpointWords

