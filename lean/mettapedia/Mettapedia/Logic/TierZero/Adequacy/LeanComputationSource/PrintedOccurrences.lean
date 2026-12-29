module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrintedNames

/-!
# Exact name occurrences of printed expressions

Names retain order and multiplicity. A projection mentions the owner
of the record and a literal mentions the owner of its representation.
The written let constructor puts the value before the annotation.
Locally bound variables never add public dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names)
open UnseenValues (expr)
open FamilyControls (Directory environment)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean.Spec (Expr)
open CodedDerivations (Places)

namespace PrintedNames

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {d : Directory N}
    {env : Scope (Names N) Γ} {e : Expr} {x : T (Names N) Γ expr}

def owner (d : Directory N) : Lean.Literal → N
  | .natVal _ => d.numbers
  | .strVal _ => d.texts

def occurrences (d : Directory N) : Expr → List N
  | .bvar _ | .sort _ => []
  | .const c _ => [d.names c]
  | .app f x | .lam f x | .forallE f x => occurrences d f ++ occurrences d x
  | .letE A v b => occurrences d v ++ (occurrences d A ++ occurrences d b)
  | .proj c _ x => (d.fields c).1 :: occurrences d x
  | .lit l => [owner d l]

theorem numeral (n : Nat) :
    used (Arithmetic.numeral (F := Names N) (Γ := Γ) n) = [] := by
  unfold Arithmetic.numeral
  induction (Arithmetic.Digits.number n : Arithmetic.Digits Empty) with
  | other x => cases x
  | zero => rfl
  | even _ ih | odd _ ih => exact (List.append_nil _).trans ih

theorem bytes (s : List UInt8) :
    used (LiteralSyntax.bytes (B := Names N) (Γ := Γ) s) = [] := by
  induction s with
  | nil => rfl
  | cons b s ih => exact congrArg₂ List.append (numeral b.toNat) ((List.append_nil _).trans ih)

theorem position (i : Nat) :
    used (Scope.position (B := Names N) (Ω := Γ) i) = [] := by
  induction i with
  | zero => rfl
  | succ _ ih => exact (List.append_nil _).trans ih

structure Represents (d : Directory N) (env : Scope (Names N) Γ) : Prop where
  bound : ∀ i w, env.localAt i = some w → used w = []
  level : ∀ l, used (env.universeAt l) = []
  name : ∀ c ls, used (env.constantAt c ls) = [d.names c]
  field : ∀ c, used (env.recordAt c).1 = [(d.fields c).1] ∧ used (env.recordAt c).2 = []
  value : ∀ l, used (env.literalAt l) = [owner d l]

theorem initial (M : Places N) (d : Directory N) (U : Nat) : Represents d (environment M d U) where
  bound _ _ hit := nomatch hit
  level := level_names M U
  name c := constant M U (d.names c)
  field c := ⟨rfl,position _⟩
  value := by
    intro l
    cases l with
    | natVal n =>
      exact congrArg (List.append [d.numbers]) ((List.append_nil _).trans (numeral n))
    | strVal s =>
      exact congrArg (List.append [d.texts]) ((List.append_nil _).trans (bytes s.toUTF8.data.toList))

theorem Represents.bind (ok : Represents d env) : Represents d env.push where
  bound := by
    intro i w hit
    cases i with
    | zero => cases hit; rfl
    | succ i =>
      obtain ⟨v,present,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact (shift _).trans (ok.bound _ _ present)
  level l := (shift _).trans (ok.level l)
  name c ls := (shift _).trans (ok.name c ls)
  field c := ⟨(shift _).trans (ok.field c).1,(shift _).trans (ok.field c).2⟩
  value l := (shift _).trans (ok.value l)

theorem written (ok : Represents d env) (word : env.write e = some x) :
    used x = occurrences d e := by
  induction e generalizing Γ with
  | bvar i => exact ok.bound i _ word
  | sort l =>
    rw [Scope.write] at word
    cases word
    exact (List.append_nil _).trans (ok.level l)
  | const c ls =>
    rw [Scope.write] at word
    cases word
    exact (List.append_nil _).trans (ok.name c ls)
  | lit l =>
    rw [Scope.write] at word
    cases word
    exact (List.append_nil _).trans (ok.value l)
  | app _ _ a b | lam _ _ a b | forallE _ _ a b =>
    rw [Scope.write] at word
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at word
    obtain ⟨_,u,_,v,rfl⟩ := word
    first
    | exact congrArg₂ List.append (a ok u) ((List.append_nil _).trans (b ok v))
    | exact congrArg₂ List.append (a ok u) ((List.append_nil _).trans (b ok.bind v))
  | letE _ _ _ a b c =>
    rw [Scope.write] at word
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at word
    obtain ⟨_,u,_,v,_,w,rfl⟩ := word
    exact congrArg₂ List.append (b ok v)
      (congrArg₂ List.append (a ok u) ((List.append_nil _).trans (c ok.bind w)))
  | proj c i _ a =>
    rw [Scope.write] at word
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at word
    obtain ⟨_,u,rfl⟩ := word
    exact congrArg₂ List.append (ok.field c).1 (congrArg₂ List.append (ok.field c).2
      (congrArg₂ List.append (position i) ((List.append_nil _).trans (a ok u))))

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
