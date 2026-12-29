module

public import Mettapedia.Languages.Lean.Spec.ApplicationSpine
public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction

/-!
# Resuming an application in a different context

Each argument is checked at the type left by its predecessors. A
pending suffix can be moved under local binders or supplied with an
earlier answer. Every intermediate conversion carries its permissions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Revision
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {A T f g : Expr} {xs ys : List Expr} {k : Nat}

theorem Revision.Derives.spine
    (fn : Derives t U s Γ f g A) (args : ApplicationSpine (Derives t U s Γ) A xs ys T) :
    Derives t U s Γ (f.appN xs) (g.appN ys) T := by
  induction args generalizing f g with
  | nil => exact fn
  | arg a _ ih => exact ih (.appDF fn a)
  | convert c _ ih => exact ih (.defeqDF c fn)

namespace ApplicationSpine

/-- Transport the pending arguments themselves. Commutation with
instantiation is needed at every dependent result, even if a different
type is requested immediately afterwards. -/
theorem move {R P : Expr → Expr → Expr → Prop} (o : ContextAction)
    (k : Nat) (args : ApplicationSpine R A xs ys T)
    (moves : ∀ {a b D}, R a b D → P (o.term k a) (o.term k b) (o.term k D)) :
    ApplicationSpine P (o.term k A) (xs.map (o.term k)) (ys.map (o.term k)) (o.term k T) := by
  induction args with
  | nil => exact .nil
  | arg h _ ih =>
    rw [o.put] at ih
    rw [o.pi,List.map_cons,List.map_cons]
    exact .arg (moves h) ih
  | convert eq _ ih =>
    have c := moves eq
    rw [o.sort] at c
    exact .convert c ih

theorem under {n : Nat}
    (args : ApplicationSpine (Derives t U s Γ) A xs ys T)
    (closed : EnvClosed t.visible t.equations) (ctx : LiftCtx n k Γ Δ) :
    ApplicationSpine (Derives t U s Δ) (A.liftN n k)
      (xs.map (·.liftN n k)) (ys.map (·.liftN n k)) (T.liftN n k) :=
  args.move (.insert n) k (fun h => h.weakN closed ctx)

theorem supply {base : List LocalDecl} {d : LocalDecl} {a : Expr}
    (args : ApplicationSpine (Derives t U s Γ) A xs ys T)
    (closed : EnvClosed t.visible t.equations)
    (ok : Supplies t U s base a d) (ctx : InstCtx base d a k Γ Δ) :
    ApplicationSpine (Derives t U s Δ) (A.inst a k)
      (xs.map (·.inst a k)) (ys.map (·.inst a k)) (T.inst a k) :=
  args.move (.supply a) k (fun h => h.supply closed ok ctx)

/-- Two contributors may supply the checked head and the rest of the
application in either order. The shared earlier answer substitutes into
both argument lists and their types before assembly. -/
theorem resume {base : List LocalDecl} {d : LocalDecl} {a : Expr}
    (args : ApplicationSpine (Derives t U s Γ) A xs ys T)
    (closed : EnvClosed t.visible t.equations)
    (ok : Supplies t U s base a d) (ctx : InstCtx base d a k Γ Δ)
    (fn : Derives t U s Δ f g (A.inst a k)) :
    Derives t U s Δ (f.appN (xs.map (·.inst a k))) (g.appN (ys.map (·.inst a k))) (T.inst a k) :=
  fn.spine (args.supply closed ok ctx)

end ApplicationSpine

end Mettapedia.Languages.Lean.Spec
