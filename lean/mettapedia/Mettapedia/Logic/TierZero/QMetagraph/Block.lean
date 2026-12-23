module

public import Mettapedia.OSLF.Syntax.BindingSignature

/-!
# Simultaneously bound equations over a binding signature

A block introduces one telescope of private ports. Every body sees the
whole telescope and the outer context. The exit selects a result. Each
local port has exactly one defining body of its own sort, even when it
refers forward or to itself. Substitution for free variables must fix
every local port and lift through each operator's own binders.

These are scoped equations. A solution must be supplied or constructed
in the chosen semantics. A recursive occurrence confers no proof right.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph
open Mettapedia.OSLF
open Mettapedia.OSLF.Binding (Signature Ctx Var Term liftSub weaken)

variable {S : Signature} {Γ Δ Θ L : Ctx S} {s : S.Srt}

/-- A single simultaneous binding form. The empty local context is the
ordinary, nonrecursive fragment. -/
structure Block (S : Signature) (Γ L : Ctx S) (s : S.Srt) where
  equations : Binding.Sub S L (L ++ Γ)
  result : Term S (L ++ Γ) s

namespace Block

/-- Plug a whole vector of local values into a body. The ambient variables
retain their positions relative to the surrounding context. -/
def plug : {L : Ctx S} → Binding.Sub S L Γ → Binding.Sub S (L ++ Γ) Γ
  | [], _, _, x => .var x
  | _ :: _, ρ, _, .zero => ρ _ .zero
  | _ :: _, ρ, _, .succ x => plug (fun t v => ρ t (.succ v)) _ x

def transport (σ : Binding.Sub S Γ Δ) (ρ : Binding.Sub S L Γ) : Binding.Sub S L Δ :=
  fun t v => Binding.bind σ (ρ t v)

def reindex (σ : Binding.Sub S Γ Δ) (b : Block S Γ L s) : Block S Δ L s where
  equations := transport (liftSub σ L) b.equations
  result := Binding.bind (liftSub σ L) b.result

def step (b : Block S Γ L s) (ρ : Binding.Sub S L Γ) : Binding.Sub S L Γ :=
  transport (plug ρ) b.equations

def exit (b : Block S Γ L s) (ρ : Binding.Sub S L Γ) : Term S Γ s :=
  Binding.bind (plug ρ) b.result

theorem reindex_id (b : Block S Γ L s) :
    b.reindex (fun _ x => .var x) = b := by
  cases b
  unfold reindex transport
  simp [Binding.liftSub_var, Binding.bind_id]

theorem reindex_comp (b : Block S Γ L s) (σ : Binding.Sub S Γ Δ) (τ : Binding.Sub S Δ Θ) :
    (b.reindex σ).reindex τ = b.reindex (transport τ σ) := by
  unfold reindex transport
  simp only [Binding.bind_comp, Binding.liftSub_comp]

theorem plug_weaken {t : S.Srt} (ρ : Binding.Sub S (t :: L) Γ) (u : Term S (L ++ Γ) s) :
    Binding.bind (plug ρ) (weaken u) =
      Binding.bind (plug (fun a v => ρ a (.succ v))) u := by
  rw [weaken, Binding.bind_rename]
  rfl

theorem plug_lift (σ : Binding.Sub S Γ Δ) (ρ : Binding.Sub S L Γ) :
    (fun t x => Binding.bind (plug (transport σ ρ)) (liftSub σ L t x)) =
      transport σ (plug ρ) := by
  induction L with
  | nil =>
    funext t x
    simp [liftSub, plug, transport, Binding.bind_id, Binding.bind]
  | cons a L ih =>
    funext t x
    cases x with
    | zero => rfl
    | succ y =>
      rw [liftSub, plug_weaken]
      exact congrFun (congrFun (ih (fun u v => ρ u (.succ v))) t) y

/-- Moving through an enclosing substitution and opening the recursive
scope commute. This includes nested binders in every local equation. -/
theorem step_natural (b : Block S Γ L s) (σ : Binding.Sub S Γ Δ) (ρ : Binding.Sub S L Γ) :
    (b.reindex σ).step (transport σ ρ) = transport σ (b.step ρ) := by
  funext t x
  change Binding.bind _ (Binding.bind (liftSub σ L) _) =
    Binding.bind σ (Binding.bind (plug ρ) _)
  rw [Binding.bind_comp, Binding.bind_comp, plug_lift]
  rfl

theorem exit_natural (b : Block S Γ L s) (σ : Binding.Sub S Γ Δ) (ρ : Binding.Sub S L Γ) :
    (b.reindex σ).exit (transport σ ρ) = Binding.bind σ (b.exit ρ) := by
  simp only [exit, reindex, Binding.bind_comp, plug_lift]
  rfl

theorem transport_solution (b : Block S Γ L s) (σ : Binding.Sub S Γ Δ)
    {ρ : Binding.Sub S L Γ} (fixed : b.step ρ = ρ) :
    (b.reindex σ).step (transport σ ρ) = transport σ ρ := by
  rw [step_natural, fixed]

/-- Every finite unfolding commutes with substitution, even if a finite
syntactic solution does not exist. -/
theorem unfold_natural (b : Block S Γ L s) (σ : Binding.Sub S Γ Δ)
    (ρ : Binding.Sub S L Γ) (n : Nat) :
    (b.reindex σ).exit ((b.reindex σ).step^[n] (transport σ ρ)) =
      Binding.bind σ (b.exit (b.step^[n] ρ)) := by
  have move : (b.reindex σ).step^[n] (transport σ ρ) = transport σ (b.step^[n] ρ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_natural]
  rw [move, exit_natural]

def plain (t : Term S Γ s) : Block S Γ [] s :=
  ⟨(fun _ x => nomatch x), t⟩

theorem plain_exit (t : Term S Γ s) (ρ : Binding.Sub S [] Γ) :
    (plain t).exit ρ = t := by
  simp [plain, exit, plug, Binding.bind_id]

/-- The nonrecursive fragment has exactly its original terms. -/
def emptyEquiv (S : Signature) (Γ : Ctx S) (s : S.Srt) :
    Block S Γ [] s ≃ Term S Γ s where
  toFun := result
  invFun := plain
  left_inv b := by
    cases b with
    | mk eqs t =>
      unfold plain
      congr 1
      funext a x
      cases x
  right_inv _ := rfl

end Block
end Mettapedia.Logic.TierZero.QMetagraph
