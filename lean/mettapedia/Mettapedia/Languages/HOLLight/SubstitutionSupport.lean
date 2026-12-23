module

public import Mettapedia.Machines.SupportWord
public import Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax

/-!
# Free-variable summaries for HOL terms

The summary of an abstraction keeps the body's word unchanged.
Removing the binder's bit could also remove a free occurrence assigned
to the same lane. A hit therefore needs the original named-binder test.
The same conservative summary can skip an entire substitution when its
domain is disjoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.SubstitutionSupport

open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord
open RuleModulePrimitives RuleModuleComparisonLaws RuleModuleInterning RuleModuleKernelSyntax

variable (lane : Lane HTerm)

def term : HTerm → Word
  | .Var n ty => bit (lane (.Var n ty))
  | .Const _ _ => 0
  | .Abs _ body => term body
  | .Comb f x => term f ||| term x

def domain : TmPairs → Word
  | .nil => 0
  | .cons _ key rest => bit (lane key) ||| domain rest

theorem covers_free (n : Str) (ty : HTy) (e : HTerm)
    (yes : vfreeIn (.Var n ty) e = .yes) :
    (term lane e).getLsbD (lane (.Var n ty)).val := by
  induction e with
  | Var a t =>
    rw [vfreeIn,tmEq_eq_yes_iff] at yes
    rw [term,yes]
    exact bit_own _
  | Const =>
    rw [vfreeIn,tmEq_eq_yes_iff] at yes
    contradiction
  | Comb f x left right =>
    rw [term,BitVec.getLsbD_or,Bool.or_eq_true]
    rw [vfreeIn] at yes
    cases chk : vfreeIn (.Var n ty) f with
    | yes => exact .inl (left chk)
    | no => rw [chk] at yes; exact .inr (right yes)
  | Abs v b _ body =>
    rw [vfreeIn] at yes
    split at yes
    · contradiction
    · exact body yes

def occurs (n : Str) (ty : HTy) (e : HTerm) : Flag :=
  if separated (bit (lane (.Var n ty))) (term lane e) then .no
  else vfreeIn (.Var n ty) e

theorem occurs_exact (n : Str) (ty : HTy) (e : HTerm) :
    occurs lane n ty e = vfreeIn (.Var n ty) e := by
  unfold occurs
  split
  · rename_i clear
    cases observed : vfreeIn (.Var n ty) e with
    | no => rfl
    | yes =>
      have miss := separated_iff.mp clear _ (bit_own _)
      exact (Bool.false_ne_true (miss.symm.trans (covers_free lane n ty e observed))).elim
  · rfl

theorem occurs_iff (n : Str) (ty : HTy) (e : HTerm) :
    occurs lane n ty e = .yes ↔ .Var n ty ∈ tmsToList (frees e) := by
  rw [occurs_exact,vfreeIn_var_iff_mem_frees]

theorem lookup_miss (x : HTerm) (pairs : TmPairs)
    (clear : separated (domain lane pairs) (bit (lane x))) :
    tmpRevAssocD x pairs x = x := by
  induction pairs with
  | nil => rfl
  | cons repl key rest ih =>
    rw [domain] at clear
    rw [tmpRevAssocD]
    cases compare : tmEq key x with
    | no => exact ih (right clear)
    | yes =>
      rw [tmEq_eq_yes_iff] at compare
      subst key
      exact (Bool.false_ne_true ((collision (lane x)).symm.trans (left clear))).elim

theorem filtered {w : Word} (pairs : TmPairs) (x : HTerm)
    (clear : separated (domain lane pairs) w) :
    separated (domain lane (vsFilter pairs x)) w := by
  induction pairs with
  | nil => exact clear
  | cons repl key rest ih =>
    rw [domain] at clear
    rw [vsFilter]
    split
    · exact ih (right clear)
    · exact combine (left clear) (ih (right clear))

/-- The shortcut establishes the original recursive judgment. It
does not bypass validation of substitution pairs at the public rule. -/
theorem skipped (pairs : TmPairs) (e : HTerm)
    (clear : separated (domain lane pairs) (term lane e)) :
    VsubstRec pairs e e := by
  induction e generalizing pairs with
  | Var n ty =>
    have step := VsubstRec.var (n := n) (ty := ty) (il := pairs)
    rw [lookup_miss lane _ _ clear] at step
    exact step
  | Const => exact .const
  | Comb f x step arg =>
    rw [term] at clear
    exact .comb (step _ (flip (left (flip clear)))) (arg _ (flip (right (flip clear))))
  | Abs v b _ step =>
    have smaller := filtered lane pairs v clear
    rw [term] at smaller
    cases eq : vsFilter pairs v with
    | nil => exact .absNil eq
    | cons val key rest =>
      rw [eq] at smaller
      exact .absSame eq (step _ smaller) (tmEq_refl b)

end Mettapedia.Languages.HOLLight.SubstitutionSupport
