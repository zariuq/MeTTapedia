module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrintedOccurrences

/-!
# Name scope under local instantiation

Lifting and universe substitution preserve the complete list of
public occurrences. Ordinary term substitution can repeat occurrences
of its argument, but cannot introduce a new public address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open FamilyControls (Directory)
open Lean4Lean (VLevel)

namespace PrintedNames

def Within {N : Type} (d : Directory N) (past : List N) (e : Expr) := occurrences d e ⊆ past

def Context {N : Type} (d : Directory N) (past : List N) : List LocalDecl → Prop
  | [] => True
  | .cdecl A :: rest => Within d past A ∧ Context d past rest
  | .ldecl A v :: rest => Within d past A ∧ Within d past v ∧ Context d past rest

variable {N : Type} {d : Directory N} {past next : List N} {Γ : List LocalDecl}
    {x y A a : Expr} {i : Nat}

theorem levels (d : Directory N) (e : Expr) (ls : List VLevel) :
    occurrences d (e.instL ls) = occurrences d e := by
  induction e <;> simp_all only [Expr.instL,occurrences]

theorem lifted (d : Directory N) (e : Expr) (n k : Nat) :
    occurrences d (e.liftN n k) = occurrences d e := by
  induction e generalizing k <;> simp_all only [Expr.liftN,occurrences]

theorem Within.more (h : Within d past x) (includeNames : past ⊆ next) : Within d next x :=
  List.Subset.trans h includeNames

theorem Within.levels (h : Within d past x) (ls : List VLevel) : Within d past (x.instL ls) := by
  rw [Within,PrintedNames.levels]; exact h

theorem Within.shift (h : Within d past x) (n k : Nat) : Within d past (x.liftN n k) := by
  rw [Within,lifted]; exact h

theorem Within.fill (h : Within d past x) (arg : Within d past a) (k : Nat) :
    Within d past (x.inst a k) := by
  induction x generalizing k with
  | bvar i =>
    rw [Expr.inst_bvar]
    split
    · exact List.nil_subset _
    · split
      · exact arg.shift _ _
      · exact List.nil_subset _
  | const | sort | lit => exact h
  | app _ _ f b | lam _ _ f b | forallE _ _ f b =>
    obtain ⟨left,right⟩ := List.append_subset.mp h
    exact List.append_subset.mpr ⟨f left _,b right _⟩
  | letE _ _ _ l m r =>
    obtain ⟨val,other⟩ := List.append_subset.mp h
    obtain ⟨dom,body⟩ := List.append_subset.mp other
    exact List.append_subset.mpr ⟨m val _,List.append_subset.mpr ⟨l dom _,r body _⟩⟩
  | proj _ _ _ ih =>
    obtain ⟨name,obj⟩ := List.cons_subset.mp h
    exact List.cons_subset.mpr ⟨name,ih obj _⟩

theorem Context.cdecl (ctx : Context d past Γ) (dom : Within d past A) :
    Context d past (.cdecl A :: Γ) := ⟨dom,ctx⟩

theorem Context.ldecl (ctx : Context d past Γ) (dom : Within d past A) (val : Within d past a) :
    Context d past (.ldecl A a :: Γ) := ⟨dom,val,ctx⟩

theorem Context.tail {decl : LocalDecl} (ctx : Context d past (decl::Γ)) : Context d past Γ := by
  cases decl with
  | cdecl => exact ctx.2
  | ldecl => exact ctx.2.2

theorem Context.type (ctx : Context d past Γ) (hit : LocalTyLookup Γ i A) : Within d past A := by
  induction hit with
  | zeroC | zeroL => exact ctx.1.shift 1 0
  | succ _ ih => exact (ih ctx.tail).shift 1 0

theorem Context.value (ctx : Context d past Γ) (hit : LocalValLookup Γ i x A) :
    Within d past x ∧ Within d past A := by
  induction hit with
  | zero => exact ⟨ctx.2.1.shift 1 0,ctx.1.shift 1 0⟩
  | succ _ ih =>
    obtain ⟨val,ty⟩ := ih ctx.tail
    exact ⟨val.shift 1 0,ty.shift 1 0⟩

end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
