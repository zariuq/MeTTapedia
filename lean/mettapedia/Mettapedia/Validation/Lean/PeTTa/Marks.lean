module

public import Mettapedia.Languages.Lean.Spec.Expr
public import Mettapedia.Validation.Lean.PeTTa.TermShape

/-!
# When a traversal may skip a term

The stored binder count is the least cutoff at which opening a bound
variable can do no work. The level bit records exactly whether the
term contains parameters. Both facts refer to the specification’s
expressions, including projections and the two children of a let value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Mettapedia.Languages.Lean.Spec (Expr)

structure Marks where
  bound : Nat
  locals : Nat
  levels : Bool
  lets : Bool
  deriving DecidableEq

namespace Marks

def row (m : Marks) :=
  form "Marks" [number m.bound,number m.locals,Effects.boolean m.levels,Effects.boolean m.lets]

def combine (k : Branch) (l r : Marks) : Marks :=
  ⟨max l.bound (r.bound - k.under),max l.locals r.locals,l.levels || r.levels,
    k == .letE || l.lets || r.lets⟩

def closed : Marks := ⟨0,0,false,false⟩

def summary : Expr → Marks
  | .bvar i => ⟨i+1,0,false,false⟩
  | .lit _ => closed
  | .sort u => ⟨0,0,Universe.uses u,false⟩
  | .const _ us => ⟨0,0,us.any Universe.uses,false⟩
  | .app f a => combine .app (summary f) (summary a)
  | .lam a b => combine .lam (summary a) (summary b)
  | .forallE a b => combine .pi (summary a) (summary b)
  | .letE a v b => combine .letE (combine .typed (summary a) (summary v)) (summary b)
  | .proj _ _ a => combine .app closed (summary a)

theorem bound_iff (e : Expr) (k : Nat) : (summary e).bound ≤ k ↔ e.ClosedN k := by
  induction e generalizing k <;>
    simp [summary,combine,Branch.under,Expr.ClosedN,closed, max_le_iff, *]

theorem levels_iff (e : Expr) : (summary e).levels = false ↔ e.LevelWF 0 := by
  induction e <;> simp [summary,combine,Expr.LevelWF,closed,Universe.uses_iff,and_assoc, *]

theorem no_locals (e : Expr) : (summary e).locals = 0 := by
  induction e <;> simp [summary,combine,closed, *]

theorem skip_open {e : Expr} {i : Nat} (ok : (summary e).bound ≤ i) (x : Expr) :
    e.inst x i = e :=
  ((bound_iff e i).mp ok).inst_eq (Nat.le_refl i)

theorem under_binder :
    (summary (.lam (.bvar 0) (.bvar 0))).bound = 1 ∧
    (summary (.lam (.sort .zero) (.bvar 0))).bound = 0 ∧
    (summary (.letE (.sort .zero) (.bvar 2) (.bvar 0))).bound = 3 := by decide +kernel

open Lean4Lean (VLevel)

private theorem constant_level (ls : List VLevel) (u : VLevel) (h : u.WF 0) : u.inst ls = u := by
  induction u with
  | zero => rfl
  | param => simp [VLevel.WF] at h
  | succ _ ih => rw [VLevel.inst,ih h]
  | max _ _ l r | imax _ _ l r => rw [VLevel.inst,l h.1,r h.2]

theorem skip_levels {e : Expr} (ok : (summary e).levels = false) (ls : List VLevel) :
    e.instL ls = e := by
  rw [levels_iff] at ok
  induction e with
  | bvar | lit => rfl
  | sort u => rw [Expr.instL,constant_level ls u ok]
  | const c us =>
    have same : us.map (VLevel.inst ls) = us := by
      calc
        _ = us.map id := List.map_congr_left fun u hu => constant_level ls u (ok u hu)
        _ = us := List.map_id _
    rw [Expr.instL,same]
  | app _ _ l r | lam _ _ l r | forallE _ _ l r => rw [Expr.instL,l ok.1,r ok.2]
  | letE _ _ _ a v b => rw [Expr.instL,a ok.1,v ok.2.1,b ok.2.2]
  | proj _ _ _ ih => rw [Expr.instL,ih ok]

end Marks

end Terms

end Mettapedia.Validation.Lean.PeTTa
