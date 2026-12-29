module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
public import Mettapedia.OSLF.MeTTaIL.PassageCollections

/-!
# Comparing declared and computed result slots

A compiled declaration stores a binding occurrence and a use. Opening
the value in its least ambient context and then extending that context
has the same result as opening it directly in the common support of
the bindings. Thus the same passage comparison covers both static
applications and uses whose arguments depend on premise replies.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResultDependencies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open OccurrenceDependencies
open ScopedPatterns

def declared (op : Application) (ambient : ℕ) : Passage :=
  match op.domains, op.parameters, op.arguments with
  | some ds, some xs, some ys => .apply ds op.source xs op.target ys ambient
  | _, _, _ => .blocked

/-- This includes failure of the inverse at the binding site. -/
theorem reclose (ds : List TypeExpr) (d : ℕ) (xs : List Pattern) (p : Pattern) {m : ℕ}
    (room : p.looseBVarRange - d ≤ m) :
    (recoverValue? ds (p.looseBVarRange - d) d xs p).map (fun v => {v with ambient := m}) =
      recoverValue? ds m d xs p := by
  cases h : recoverValue? ds (p.looseBVarRange - d) d xs p with
  | some v =>
    rw [recoverValue?_weaken h room, Option.map_some]
    have eq := (recoverValue?_instance h).1
    exact congrArg some (congrArg (fun w : ContextualValue => {w with ambient := m}) eq)
  | none =>
    cases wider : recoverValue? ds m d xs p with
    | none => rfl
    | some v =>
      have fits : p.isWellScopedAt (d + (p.looseBVarRange - d)) = true :=
        (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
      have smaller := recoverValue?_strengthen wider fits
      rw [h] at smaller
      contradiction

theorem declared_read (op : Application) (bs : Bindings) (ambient : ℕ)
    (room : ∀ value, bs.lookup op.name = some value →
      value.looseBVarRange - op.source ≤ ambient) :
    op.resolve ambient bs = (bs.lookup op.name).bind (declared op ambient).act := by
  rw [Application.resolve, Bindings.lookup]
  cases found : bs.find? (·.1 == op.name) with
  | none => rfl
  | some entry =>
    obtain ⟨key, value⟩ := entry
    have le := room value (by rw [Bindings.lookup, found]; rfl)
    simp only [Application.close, le, ↓reduceIte, declared, Option.map_some,
      Option.bind_eq_bind, Option.bind_some]
    cases op.domains with
    | none => rfl
    | some ds =>
      cases op.parameters with
      | none => rfl
      | some xs =>
        cases op.arguments with
        | none =>
          simp only [Option.bind_some]
          cases recoverValue? ds (value.looseBVarRange - op.source) op.source xs value <;> rfl
        | some ys =>
          simp only [Passage.act, max_eq_left le, Option.bind_eq_bind, Option.bind_some]
          rw [← reclose ds op.source xs value le]
          cases recoverValue? ds (value.looseBVarRange - op.source) op.source xs value <;> rfl

theorem declared_at (r : RewriteRule) (b : RuleBindingSpec) (sites : Pattern) (bs : Bindings)
    (name : String) (path : List ℕ) (d : ℕ) :
    let op := application r b sites name path d
    let ambient := support (depths sites) bs
    op.resolve ambient bs = (bs.lookup name).bind (declared op ambient).act := by
  intro op ambient
  apply declared_read
  intro v hv
  obtain ⟨⟨key,w⟩, got, same⟩ := Option.map_eq_some_iff.mp hv
  cases same
  have hit := List.find?_some got
  have keyEq : key = name := beq_iff_eq.mp hit
  subst key
  unfold ambient
  rw [support_exact]
  exact DeclaredInstantiation.reach_le_support (sites := sites) (List.mem_of_find?_eq_some got)

theorem computed_at (f : Frame) (bs : Bindings) (name : String) (path : List ℕ) (d : ℕ) :
    readFinal bs (produceAt f name path d) =
      (bs.lookup name).bind (produced f bs name path d).act := by
  rw [readFinal_exact]
  rfl

/-- An operation can be replaced by direct movement on all inputs
exactly when no separating pattern is returned. -/
def movable (sites : Pattern) (name : String) (depth : ℕ) (op : Passage) : Bool :=
  transports op ((captureDepth name 0 sites).getD depth) depth

theorem movable_iff (sites : Pattern) (name : String) (depth : ℕ) (op : Passage) :
    movable sites name depth op ↔ ∀ v, op.act v =
      (displacement (captureDepth name 0 sites) depth).read v := by
  rw [movable, transports_iff]
  cases captureDepth name 0 sites with
  | some n => rw [displacement_act]; rfl
  | none => simp [moveBVars, Substitution.liftBVars_zero, displacement, Capture.read]

end Mettapedia.GSLT.Compilation.Correctness.ResultDependencies
