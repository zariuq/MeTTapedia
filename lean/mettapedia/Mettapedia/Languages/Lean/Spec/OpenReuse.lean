module

public import Mettapedia.Languages.Lean.Spec.OpenConversion
public import Mettapedia.Languages.Lean.Spec.InferenceSupport
public import Mettapedia.Languages.Lean.Spec.Invariants

/-!
# Reusing comparisons across contexts and declaration boundaries

Inside one world, every branch of the search commutes with naming. In a
larger world it is the mathematical content of a success that survives.
A head result transports typings formed even in the larger world. This
last claim requires the actual reduction steps. A bare implication about
typings from the smaller world would have the wrong direction.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

open NatLitArith (NatOp)
variable {L : List Equation} {ops : List NatOp} {τ : Nat → Nat}
    {r : Registry} {fuel : Nat} {s t s' t' A B : Expr}

/-- The whole computed comparison, with the returned type read in the
shared vocabulary. A simultaneous shortage of depth stays visible. -/
theorem compare_named (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ)
    (hs : ren ρ s = ren τ s') (ht : ren ρ t = ren τ t') :
    (run ext pg E L ops U safety fuel (.synth Γ s t)).map (ren ρ) =
      (run ext pg E L ops U safety fuel (.synth Δ s' t')).map (ren τ) := by
  have law := natural_run (ext := ext) (pg := pg) (ops := ops) (U := U) (safety := safety)
    hE allow fuel
  rw [← law.compare left.embedding, ← law.compare right.embedding, hs, ht]

theorem head_named (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ) (hs : ren ρ s = ren τ s') :
    (run ext pg E L ops U safety fuel (.whnfTy Γ s)).map (ren ρ) =
      (run ext pg E L ops U safety fuel (.whnfTy Δ s')).map (ren τ) := by
  have law := natural_run (ext := ext) (pg := pg) (ops := ops) (U := U) (safety := safety)
    hE allow fuel
  rw [← law.head left.embedding, ← law.head right.embedding, hs]

/-- A caller-supplied result has to agree in its own right. -/
theorem at_type (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ)
    (hs : ren ρ s = ren τ s') (ht : ren ρ t = ren τ t') (target : ren ρ A = ren τ B) :
    checkRes ext pg E L ops U safety fuel Γ s t A =
      checkRes ext pg E L ops U safety fuel Δ s' t' B := by
  rw [← check_ren hE allow left.embedding, ← check_ren hE allow right.embedding, hs, ht, target]

variable {E' : Env} {eqs' : Equation → Prop}

/-- Consume a successful comparison in the second scope and an extended
theory. It is enough that old declarations retain their meanings and every
previously authorized equation remains available. -/
theorem compare_extension (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U safety)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ)
    (hs : ren ρ s = ren τ s') (ht : ren ρ t = ren τ t')
    (growth : E.LE E') (keep : ∀ df, eqs df → eqs' df)
    (ok : run ext pg E L ops U safety fuel (.synth Γ s t) = .ok A) :
    ∃ B, ren τ B = ren ρ A ∧ TypedDefEq ext pg E' eqs' U safety Δ s' t' B := by
  have named := compare_named (fuel := fuel) (ext := ext) (pg := pg) (ops := ops)
    (U := U) (safety := safety) hE allow left right hs ht
  rw [ok, map_ok] at named
  obtain ⟨B, hit, eq⟩ := Res.map_eq_ok named.symm
  have answer : TypedDefEq ext pg E eqs U safety Δ s' t' B := run_sound allow arith _ _ _ hit
  exact ⟨B, eq, answer.envMono growth.lookup keep⟩

private theorem carry_step {tail : Task → Res Expr}
    (service : ResSound ext pg E eqs U safety rec)
    (allow : ∀ df ∈ L, eqs df) (arith : ∀ op ∈ ops, op.Family ext pg E eqs U safety)
    (growth : E.LE E') (keep : ∀ df, eqs df → eqs' df)
    (following : ∀ {w}, tail (.whnfTy Γ w) = .ok B → Lift ext pg E' eqs' U safety Γ w B)
    (ok : whnfStep ext pg E L ops U safety rec tail Γ A = .ok B) :
    Lift ext pg E' eqs' U safety Γ A B := by
  unfold whnfStep at ok
  split at ok
  · cases ok; exact Lift.refl _
  · cases ok; exact Lift.refl _
  · rcases Res.bindElse_eq_ok ok with ⟨⟨w, S⟩, hs, more⟩ | ⟨-, done⟩
    · obtain ⟨u, hu, rest⟩ := Res.bind_eq_ok more
      have typed := toSort_sound service hu _ _ (stepJ_sound service allow arith hs)
      exact Lift.trans (Lift.of_sort (typed.envMono growth.lookup keep)) (following rest)
    · cases done; exact Lift.refl _

private theorem carry_chain (service : ResSound ext pg E eqs U safety rec)
    (allow : ∀ df ∈ L, eqs df) (arith : ∀ op ∈ ops, op.Family ext pg E eqs U safety)
    (growth : E.LE E') (keep : ∀ df, eqs df → eqs' df)
    (n : Nat) (ok : runChainAt ext pg E L ops U safety rec n true (.whnfTy Γ A) = .ok B) :
    Lift ext pg E' eqs' U safety Γ A B := by
  induction n generalizing A with
  | zero =>
    rw [runChainAt, stepAt] at ok
    exact carry_step service allow arith growth keep (fun h => by cases h) ok
  | succ n ih =>
    rw [runChainAt, stepAt] at ok
    exact carry_step service allow arith growth keep (fun h => ih h) ok

theorem head_extension (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U safety)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ) (hs : ren ρ s = ren τ s')
    (growth : E.LE E') (keep : ∀ df, eqs df → eqs' df)
    (ok : run ext pg E L ops U safety fuel (.whnfTy Γ s) = .ok A) :
    ∃ B, ren τ B = ren ρ A ∧ Lift ext pg E' eqs' U safety Δ s' B := by
  have named := head_named (fuel := fuel) (ext := ext) (pg := pg) (ops := ops)
    (U := U) (safety := safety) hE allow left right hs
  rw [ok, map_ok] at named
  obtain ⟨B, hit, eq⟩ := Res.map_eq_ok named.symm
  refine ⟨B, eq, ?_⟩
  cases fuel with
  | zero => cases hit
  | succ k =>
    rw [run, runChain] at hit
    exact carry_chain (run_sound allow arith _) allow arith growth keep _ hit

theorem infer_extension (hE : EnvClosed E eqs)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ) (hs : ren ρ s = ren τ s')
    (growth : E.LE E') (keep : ∀ df, eqs df → eqs' df)
    (ok : infer ext E U safety fuel Γ s = some A) :
    ∃ B, ren τ B = ren ρ A ∧ TypedHasType ext pg E' eqs' U safety Δ s' B := by
  have named := infer_named (ext := ext) (U := U) (safety := safety) hE.type_closed left right hs fuel
  rw [ok, Option.map_some] at named
  obtain ⟨B, hit, eq⟩ := Option.map_eq_some_iff.mp named.symm
  exact ⟨B, eq, (infer_sound hit).envMono growth.lookup keep⟩

end Mettapedia.Languages.Lean.Spec.OpenTerms
