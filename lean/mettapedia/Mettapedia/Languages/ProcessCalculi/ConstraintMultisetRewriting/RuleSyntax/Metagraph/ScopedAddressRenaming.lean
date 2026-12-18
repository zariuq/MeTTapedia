module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddressEdits

/-! # A shared variable context for reads and edits

A change of variable coordinates for the whole root induces a change at
the selected part, lifted under exactly the binders crossed on that path.
Both the original part and every proposed replacement use this same map.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddress

open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope argumentsAt assembleArguments)
open PartTransfer (atAs? locate)

variable {S : Signature} {Γ Δ : Ctx S} {s : S.Srt}

theorem argumentsAt_rename (ρ : Ren S Γ Δ) :
    ∀ {ds : List (MetaArity S)} (xs : Args S ds Γ) (i : Fin ds.length),
    argumentsAt (renameArgs ρ xs) i =
      rename (liftRen ρ (ds.get i).1) (argumentsAt xs i)
  | _, .nil, i => Fin.elim0 i
  | _, .cons _ xs, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact argumentsAt_rename ρ xs i

theorem setArg_rename (ρ : Ren S Γ Δ) {ds : List (MetaArity S)}
    (xs : Args S ds Γ) (i : Fin ds.length)
    (v : Term S ((ds.get i).1 ++ Γ) (ds.get i).2) :
    setArg (renameArgs ρ xs) i (rename (liftRen ρ (ds.get i).1) v) =
      renameArgs ρ (setArg xs i v) := by
  suffices ∀ j, argumentsAt (setArg (renameArgs ρ xs) i
        (rename (liftRen ρ (ds.get i).1) v)) j =
      argumentsAt (renameArgs ρ (setArg xs i v)) j by
    have e := congrArg (assembleArguments Δ ds) (funext this)
    simpa only [ScopedEncoding.assemble_argumentsAt] using e
  intro j
  rw [get_set, argumentsAt_rename, get_set]
  by_cases same : j = i
  · subst j
    simp
  · rw [Function.update_of_ne same, Function.update_of_ne same, argumentsAt_rename]

variable [DecidableEq S.Srt]

/-- Every checked read determines one reversible encoding at the hole.
The encoding is independent of the replacement, even for an open term. -/
theorem read_put_rename {ρ : Ren S Γ Δ} (inv : Strengthener ρ)
    {t : Term S Γ s} {p : Path} {h : Scope S} {v : At h}
    (hit : read t p h = some v) :
    ∃ (Θ : Ctx S) (σ : Ren S h.1 Θ), Nonempty (Strengthener σ) ∧
      read (rename ρ t) p (Θ,h.2) = some (rename σ v) ∧
      ∀ w : At h, put (rename ρ t) p (Θ,h.2) (rename σ w) =
        (put t p h w).map (rename ρ) := by
  induction p generalizing Γ Δ s with
  | nil =>
    by_cases same : (Γ,s) = h
    · subst h
      simp [read, atAs?, locate] at hit
      subst v
      refine ⟨Δ, ρ, ⟨inv⟩, ?_, ?_⟩
      · simp [read, atAs?, locate]
      · intro w
        simp [put, atAs?, locate, ScopedEncoding.fillContext]
        rfl
    · simp [read, atAs?, locate, same] at hit
  | cons i p ih =>
    cases t with
    | var => simp [read, atAs?, locate] at hit
    | op op xs =>
      by_cases good : i < (S.arity op).length
      · let j : Fin (S.arity op).length := ⟨i, good⟩
        rw [read_child op xs j] at hit
        obtain ⟨Θ, σ, back, viewed, edited⟩ :=
          ih (inv.liftS ((S.arity op).get j).1) hit
        refine ⟨Θ, σ, back, ?_, ?_⟩
        · rw [rename, read_child op _ j, argumentsAt_rename, viewed]
        · intro w
          rw [rename, put_child op _ j, argumentsAt_rename, edited, put_child op xs j]
          simp only [Option.map_map, Function.comp_def, setArg_rename, rename]
      · simp [read, outside op xs p h good] at hit

/-- Decode only at the return boundary. The original host and replacement
need not be closed. An unsuccessful edit cannot become a successful one. -/
theorem read_put_decode {ρ : Ren S Γ Δ} (inv : Strengthener ρ)
    {t : Term S Γ s} {p : Path} {h : Scope S} {v : At h}
    (hit : read t p h = some v) :
    ∃ (Θ : Ctx S) (σ : Ren S h.1 Θ) (back : Strengthener σ),
      (read (rename ρ t) p (Θ,h.2)).bind (strengthenT back) = some v ∧
      ∀ w : At h, (put (rename ρ t) p (Θ,h.2) (rename σ w)).bind (strengthenT inv) =
        put t p h w := by
  obtain ⟨Θ, σ, ⟨back⟩, viewed, edited⟩ := read_put_rename inv hit
  refine ⟨Θ, σ, back, ?_, ?_⟩
  · rw [viewed]
    exact strengthenT_rename back v
  · intro w
    rw [edited]
    cases put t p h w with
    | none => rfl
    | some out => exact strengthenT_rename inv out

omit [DecidableEq S.Srt] in
/-- Two variables assigned a single slot cannot both round-trip. -/
theorem collision_no_decoder (ρ : Ren S Γ Δ) {x y : Var Γ s}
    (apart : x ≠ y) (same : ρ s x = ρ s y) : ¬ Nonempty (Strengthener ρ) := by
  rintro ⟨inv⟩
  have h := inv.un_rho s x
  rw [same, inv.un_rho] at h
  exact apart (Option.some.inj h.symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddress
