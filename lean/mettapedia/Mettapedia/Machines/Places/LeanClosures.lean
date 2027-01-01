module

public import Mettapedia.Languages.Lean.Spec.ClosureReadback
public import Mettapedia.Machines.Places.LeanHeadService

/-!
# Lean evaluation from compact closures

Capture one place for each surrounding variable used by the code.
This makes the operational closure independent of the full length and
layout of the originating environment. Supplied arguments retain their
own scopes. The theorem on head evaluation uses the language's admitted
rules for unfolding, projections, recursors and arithmetic.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanClosures

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open LeanExpr Whnf LeanHeadService

abbrev Cell (Node : Type) := Place Node ExprHead

variable {B Node : Type} {V : Backing exprSyntax B Node}
    {d origin : Nat} {e : Expr} {loc : Node} {row : Nat → Cell Node}

def packed (loc : Node) (e : Expr) (row : Nat → Cell Node) (origin : Nat) : Cell Node :=
  .clos loc ((slots e).map row) origin

/-- Only the visited cells need to be in scope. -/
theorem valid_iff (loc : Node) (e : Expr) (row : Nat → Cell Node) (d origin : Nat) :
    (packed loc e row origin).Valid exprSyntax d ↔
      origin ≤ d ∧ ∀ i, e.hasLooseBVar i = true → (row i).Valid exprSyntax d := by
  simp only [packed,Place.Valid,Place.WF,Place.WellShaped,List.mem_map,member]
  constructor
  · rintro ⟨⟨bound,safe⟩,shape⟩
    exact ⟨bound,fun i h => ⟨safe _ ⟨i,h,rfl⟩,shape _ ⟨i,h,rfl⟩⟩⟩
  rintro ⟨bound,cells⟩
  refine ⟨⟨bound,?_⟩,?_⟩
  · rintro _ ⟨i,h,rfl⟩; exact (cells i h).1
  · rintro _ ⟨i,h,rfl⟩; exact (cells i h).2

theorem read (store : B) (code : V.denoteNode store loc = body e)
    (row : Nat → Cell Node) (d origin : Nat) :
    denoteAt V store d (packed loc e row origin) =
      esubst (denoteAt V store d ∘ row) e := by
  rw [packed,denoteAt_clos_eq_substAll,code,row_read]

def opened (loc : Node) (e : Expr) (arg : Cell Node) (row : Nat → Cell Node)
    (origin : Nat) : Cell Node :=
  .clos loc (arg :: (captures e).map row) origin

theorem beta (store : B) (code : V.denoteNode store loc = abstractBody e)
    (arg : Cell Node) (row : Nat → Cell Node) (d origin : Nat) :
    denoteAt V store d (opened loc e arg row origin) =
      (esubst (Subst.lift (denoteAt V store d ∘ row)) e).inst (denoteAt V store d arg) := by
  rw [opened,denoteAt_clos_eq_substAll,code,Closures.enter]

theorem opened_valid (start : origin ≤ d) (loc : Node)
    {arg : Cell Node} (actual : arg.Valid exprSyntax d)
    (valid : ∀ i, e.hasLooseBVar (i+1) = true → (row i).Valid exprSyntax d) :
    (opened loc e arg row origin).Valid exprSyntax d := by
  simp only [opened,Place.Valid,Place.WF,Place.WellShaped,List.mem_cons,List.mem_map,captured]
  refine ⟨⟨start,?_⟩,?_⟩
  · rintro _ (rfl|⟨i,h,rfl⟩)
    · exact actual.1
    · exact (valid _ h).1
  · rintro _ (rfl|⟨i,h,rfl⟩)
    · exact actual.2
    · exact (valid _ h).2

variable {ext : Bool} (s : LeanStore V ext)
  (code : V.denoteNode s.store loc = body e)
  (start : origin ≤ d)
  (live : ∀ i, e.hasLooseBVar i = true → (row i).Valid exprSyntax d)

def evaluate (loc : Node) (e : Expr) (row : Nat → Cell Node) (origin d fuel : Nat) :=
  runWhnf (leanHeadService V ext) s d fuel (packed loc e row origin)

include start code live in
/-- Evaluation can terminate with exactly the head forms reachable
from the full substitution. This is an existence theorem for a
sufficient allowance, independent of how the closure is laid out. -/
theorem evaluation (y : Expr) :
    (∃ n w, evaluate s loc e row origin d n = some w ∧
        denoteAt (leanBacking V ext) s d w = y) ↔
      Relation.ReflTransGen (fun x z => leanFastStep s.cfg x = some z)
        (esubst (denoteAt (leanBacking V ext) s d ∘ row) e) y ∧
      leanFastStep s.cfg y = none := by
  have valid := (valid_iff loc e row d origin).mpr ⟨start,live⟩
  have saved : (leanBacking V ext).denoteNode s loc = body e := code
  unfold evaluate
  rw [whnfPlace_iff _ _ _ valid, read s saved]
  rfl

variable {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (admitted : CfgAdmitted ext pg s.cfg eqs)

include start code live admitted in
theorem evaluate_typed {fuel : Nat} {w : Cell Node} {A : Expr}
    (typed : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (esubst (denoteAt (leanBacking V ext) s d ∘ row) e) A)
    (finished : evaluate s loc e row origin d fuel = some w) :
    w.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (esubst (denoteAt (leanBacking V ext) s d ∘ row) e)
      (denoteAt (leanBacking V ext) s d w) A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (denoteAt (leanBacking V ext) s d w) A ∧
    leanFastStep s.cfg (denoteAt (leanBacking V ext) s d w) = none := by
  have valid := (valid_iff loc e row d origin).mpr ⟨start,live⟩
  have saved : (leanBacking V ext).denoteNode s loc = body e := code
  rw [← read s saved row d origin] at typed ⊢
  exact leanWhnfPlace_typed_sound V s admitted valid typed finished

end Mettapedia.Machines.Places.LeanClosures
