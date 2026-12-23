module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion

/-!
# Exclusion of unavailable projections

Projection permission must hold through conversions, including uses
under other constructors. Track the computational parts of terms and
both sides of products. Lambda and let annotations are excluded because
the beta and zeta equations themselves need no typing of an unused
binder annotation. A separate formation judgment checks the annotation
when the abstraction is typed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Expr
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

variable {t : Theory} {Γ : List LocalDecl} {U : Nat} {s : DefinitionSafety}
    {x y T : Expr} {n : Name} {i : Nat}

namespace Theory

def permitted (t : Theory) : Expr → Bool
  | .app f x | .forallE f x => permitted t f && permitted t x
  | .lam _ b => permitted t b
  | .letE _ v b => permitted t v && permitted t b
  | .proj n _ x => t.allow Features.projections n && permitted t x
  | _ => true

theorem lift_ok (e : Expr) (n k : Nat) :
    t.permitted (e.liftN n k) = t.permitted e := by
  induction e generalizing k with
  | bvar => rw [liftN_bvar]; split <;> rfl
  | app _ _ f a | forallE _ _ f a => simp only [liftN,permitted,f,a]
  | lam _ _ _ b => simp only [liftN,permitted,b]
  | letE _ _ _ _ v b => simp only [liftN,permitted,v,b]
  | proj _ _ _ obj => simp only [liftN,permitted,obj]
  | _ => rfl

theorem levels_ok (e : Expr) (ls : List VLevel) :
    t.permitted (e.instL ls) = t.permitted e := by
  induction e with
  | app _ _ f a | forallE _ _ f a => simp only [instL,permitted,f,a]
  | lam _ _ _ b => simp only [instL,permitted,b]
  | letE _ _ _ _ v b => simp only [instL,permitted,v,b]
  | proj _ _ _ obj => simp only [instL,permitted,obj]
  | _ => rfl

theorem inst_ok (a : t.permitted x) (b : t.permitted y) (k : Nat) :
    t.permitted (x.inst y k) := by
  induction x generalizing k with
  | bvar =>
    rw [inst_bvar]
    split
    · rfl
    · split
      · rwa [lift_ok]
      · rfl
  | app _ _ f arg | forallE _ _ f arg =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨f l _,arg r _⟩
  | lam _ _ _ body => exact body a _
  | letE _ _ _ _ val body =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨val l _,body r _⟩
  | proj _ _ _ obj =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨l,obj r _⟩
  | _ => rfl

def locals (t : Theory) (Γ : List LocalDecl) : Prop :=
  ∀ ⦃A v⦄, LocalDecl.ldecl A v ∈ Γ → t.permitted v

theorem locals.cdecl (h : t.locals Γ) {A : Expr} : t.locals (.cdecl A :: Γ) := by
  intro _ _ m
  exact h ((List.mem_cons.mp m).resolve_left nofun)

theorem locals.ldecl (h : t.locals Γ) {A : Expr} (yes : t.permitted x) :
    t.locals (.ldecl A x :: Γ) := by
  intro _ _ m
  rcases List.mem_cons.mp m with eq | m
  · cases eq
    exact yes
  · exact h m

theorem locals.lookup (h : t.locals Γ) (read : LocalValLookup Γ i x T) : t.permitted x := by
  induction read with
  | zero => rw [lift,lift_ok]; exact h List.mem_cons_self
  | succ _ ih =>
    rw [lift,lift_ok]
    exact ih fun _ _ m => h (List.mem_cons_of_mem _ m)

structure Scoped (t : Theory) : Prop where
  delta : ∀ ⦃n ci v⦄, t.visible.lookup n = some ci → ci.deltaValue? = some v → t.permitted v
  extra : ∀ ⦃df⦄, t.equations df → t.permitted df.lhs ∧ t.permitted df.rhs

end Theory

open Theory

theorem Derives.permitted (history : t.Scoped) (localValues : t.locals Γ)
    (proof : Derives t U s Γ x y T) : t.permitted x ∧ t.permitted y := by
  induction proof with
  | bvar | constDF | sortDF => exact ⟨rfl,rfl⟩
  | symm _ ih => exact (ih localValues).symm
  | trans _ _ left right => exact ⟨(left localValues).1,(right localValues).2⟩
  | appDF _ _ f a =>
    have fn := f localValues
    have arg := a localValues
    exact ⟨Bool.and_eq_true_iff.mpr ⟨fn.1,arg.1⟩,Bool.and_eq_true_iff.mpr ⟨fn.2,arg.2⟩⟩
  | forallEDF _ _ dom body =>
    have d := dom localValues
    have b := body localValues.cdecl
    exact ⟨Bool.and_eq_true_iff.mpr ⟨d.1,b.1⟩,Bool.and_eq_true_iff.mpr ⟨d.2,b.2⟩⟩
  | lamDF _ _ _ body => exact body localValues.cdecl
  | defeqDF _ _ _ ih => exact ih localValues
  | beta _ _ ihb iha =>
    have b := (ihb localValues.cdecl).1
    have a := (iha localValues).1
    exact ⟨Bool.and_eq_true_iff.mpr ⟨b,a⟩,inst_ok b a _⟩
  | eta _ ih =>
    have e := (ih localValues).1
    exact ⟨by simp [Theory.permitted,lift,lift_ok,e],e⟩
  | proofIrrel _ _ _ _ a b => exact ⟨(a localValues).1,(b localValues).1⟩
  | unique _ _ _ _ a b _ => exact ⟨(a localValues).1,(b localValues).1⟩
  | delta found _ value _ _ _ _ => exact ⟨rfl,by rw [levels_ok]; exact history.delta found value⟩
  | extra law _ _ _ _ _ _ => rw [levels_ok,levels_ok]; exact history.extra law
  | bvarZeta read => exact ⟨rfl,localValues.lookup read⟩
  | letDF _ _ _ _ ihv ihb =>
    have v := ihv localValues
    have b := ihb (localValues.ldecl v.1)
    exact ⟨Bool.and_eq_true_iff.mpr ⟨v.1,b.1⟩,Bool.and_eq_true_iff.mpr ⟨v.2,b.2⟩⟩
  | zeta _ _ ihv ihb =>
    have v := (ihv localValues).1
    have b := (ihb (localValues.ldecl v)).1
    exact ⟨Bool.and_eq_true_iff.mpr ⟨v,b⟩,inst_ok b v _⟩
  | natLitDF _ _ ih | strLitDF _ _ _ ih => exact ⟨rfl,(ih localValues).1⟩
  | projDF grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ objects _ _ =>
    have obj := objects localValues
    exact ⟨Bool.and_eq_true_iff.mpr ⟨grant,obj.1⟩,Bool.and_eq_true_iff.mpr ⟨grant,obj.2⟩⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lhs rhs =>
    exact ⟨(lhs localValues).1,(rhs localValues).1⟩
  | structEta _ _ _ _ _ _ _ _ _ lhs rhs => exact ⟨(lhs localValues).1,(rhs localValues).1⟩

theorem unavailable_projection (history : t.Scoped) (localValues : t.locals Γ)
    (disabled : t.allow Features.projections n = false) :
    ¬ Derives t U s Γ (.proj n i x) y T := by
  intro proof
  have yes := (proof.permitted history localValues).1
  simp [Theory.permitted,disabled] at yes

end Mettapedia.Languages.Lean.Spec.Revision
