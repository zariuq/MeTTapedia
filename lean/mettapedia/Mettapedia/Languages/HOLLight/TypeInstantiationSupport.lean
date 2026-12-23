module

public import Mettapedia.Languages.HOLLight.SubstitutionSupport

/-!
# Type instantiation under a changed HOL binder

Disjointness from the type substitution domain shows that the
subterm's types stay fixed. A separate comparison protects it from
capture by the image of an enclosing variable. A changed binder is
recorded at its destination. Coincident old names alone say nothing
about that collision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.SubstitutionSupport

open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord
open RuleModulePrimitives RuleModuleComparisonLaws RuleModuleInterning RuleModuleKernelSyntax

variable (lane : Lane Str)

mutual
def typeWord : HTy → Word
  | .Tyvar n => bit (lane n)
  | .Tyapp _ more => arguments more

def arguments : Tys → Word
  | .tynil => 0
  | .tycons ty more => typeWord ty ||| arguments more
end

def typeDomain : TyPairs → Word
  | .nil => 0
  | .cons _ (.Tyvar n) rest => bit (lane n) ||| typeDomain rest
  | .cons _ (.Tyapp ..) rest => typeDomain rest

def typeSupport : HTerm → Word
  | .Var _ ty | .Const _ ty => typeWord lane ty
  | .Abs v b | .Comb v b => typeSupport v ||| typeSupport b

theorem untouched (s : TyPairs) (n : Str)
    (miss : separated (typeDomain lane s) (bit (lane n))) :
    typRevAssocD (.Tyvar n) s (.Tyvar n) = .Tyvar n := by
  induction s with
  | nil => rfl
  | cons value key rest ih =>
    rw [typRevAssocD]
    cases hit : tyEq key (.Tyvar n) with
    | no =>
      apply ih
      cases key with
      | Tyvar => exact right miss
      | Tyapp => exact miss
    | yes =>
      cases (tyEq_eq_yes_iff _ _).mp hit
      exact (Bool.false_ne_true ((collision (lane n)).symm.trans (left miss))).elim

mutual
theorem unchanged (s : TyPairs) : ∀ t : HTy,
    separated (typeDomain lane s) (typeWord lane t) → typeSubst s t = t
  | .Tyvar n,h => untouched lane s n h
  | .Tyapp n tys,h => by rw [typeSubst,unchanged_list s tys h]

theorem unchanged_list (s : TyPairs) : ∀ ts : Tys,
    separated (typeDomain lane s) (arguments lane ts) → typeSubstList s ts = ts
  | .tynil,_ => rfl
  | .tycons t ts,h => by
    rw [arguments] at h
    rw [typeSubstList,unchanged s t (flip (left (flip h))),
      unchanged_list s ts (flip (right (flip h)))]
end

variable (termLane : Lane HTerm)

/-- The first coordinate is the old variable. Reverse lookup compares
the second coordinate, which is the instantiated variable. -/
def changed : TmPairs → Word
  | .nil => 0
  | .cons old image rest =>
    match tmEq old image with
    | .yes => changed rest
    | .no => bit (termLane image) ||| changed rest

theorem no_capture (env : TmPairs) (v : HTerm)
    (clear : separated (changed termLane env) (bit (termLane v))) :
    tmpRevAssocD v env v = v := by
  induction env with
  | nil => rfl
  | cons old image rest ih =>
    rw [changed] at clear
    rw [tmpRevAssocD]
    cases same : tmEq old image with
    | yes =>
      rw [same] at clear
      cases found : tmEq image v with
      | no => exact ih clear
      | yes => exact ((tmEq_eq_yes_iff _ _).mp same).trans ((tmEq_eq_yes_iff _ _).mp found)
    | no =>
      rw [same] at clear
      cases found : tmEq image v with
      | no => exact ih (right clear)
      | yes =>
        cases (tmEq_eq_yes_iff _ _).mp found
        exact (Bool.false_ne_true ((collision (termLane v)).symm.trans (left clear))).elim

theorem inst_unchanged (env : TmPairs) (s : TyPairs) (e : HTerm)
    (valid : ValidBinders e)
    (types : separated (typeDomain lane s) (typeSupport lane e))
    (images : separated (changed termLane env) (term termLane e)) :
    InstRec env s e (.ok e) := by
  induction e generalizing env with
  | Var n ty =>
    have same := unchanged lane s ty types
    have lookup := no_capture termLane env (.Var n ty) images
    have step : InstRec env s (.Var n ty) (.ok (.Var n (typeSubst s ty))) :=
      .varOk (by rw [same,lookup,tmEq_refl])
    rwa [same] at step
  | Const n ty =>
    have step := InstRec.const (env := env) (tyin := s) (n := n) (ty := ty)
    rwa [unchanged lane s ty types] at step
  | Comb f a fn arg =>
    rw [typeSupport] at types
    rw [term] at images
    exact .combOk (fn env valid.1 (flip (left (flip types))) (flip (left (flip images))))
      (arg env valid.2 (flip (right (flip types))) (flip (right (flip images))))
  | Abs v b _ body =>
    cases v with
    | Const | Comb | Abs => contradiction
    | Var n ty =>
      rw [typeSupport,typeSupport] at types
      have same := unchanged lane s ty (flip (left (flip types)))
      have step : InstRec env s (.Abs (.Var n ty) b) (.ok (.Abs (.Var n (typeSubst s ty)) b)) := by
        apply InstRec.absOk
        apply body _ valid (flip (right (flip types)))
        rw [same,changed,tmEq_refl]
        exact images
      rwa [same] at step

theorem typed_inst {ρ : SymEnv} {e : HTerm}
    (checked : WTerm ρ e) (env : TmPairs) (s : TyPairs)
    (types : separated (typeDomain lane s) (typeSupport lane e))
    (images : separated (changed termLane env) (term termLane e)) :
    InstRec env s e (.ok e) :=
  inst_unchanged lane termLane env s e checked.validBinders types images

end Mettapedia.Languages.HOLLight.SubstitutionSupport
