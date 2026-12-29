module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenDomains
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralLaws

/-!
# Composition before erasing written domains

Moving a term through an interface and then supplying the environment
must act on annotations as well as on bodies. All four interaction
laws lift the substitutions at each local binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ATm

variable {H : Type} {n m k : Nat}

private theorem renRen (ρ : Ren m k) (ι : Ren n m) :
    (fun i => liftRen ρ (liftRen ι i)) = liftRen (fun i => ρ (ι i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem rename_comp (ρ : Ren m k) (ι : Ren n m) (t : ATm H n) :
    rename ρ (rename ι t) = rename (fun i => ρ (ι i)) t := by
  induction t generalizing m k <;> simp only [rename, *, renRen]

private theorem subRen (σ : ASub H m k) (ρ : Ren n m) :
    (fun i => liftSub σ (liftRen ρ i)) = liftSub (fun i => σ (ρ i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem subst_rename (σ : ASub H m k) (ρ : Ren n m) (t : ATm H n) :
    subst σ (rename ρ t) = subst (fun i => σ (ρ i)) t := by
  induction t generalizing m k <;> simp only [subst, rename, *, subRen]

private theorem renSubLift (ρ : Ren m k) (σ : ASub H n m) :
    (fun i => rename (liftRen ρ) (liftSub σ i)) = liftSub (fun i => rename ρ (σ i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [liftSub, Fin.cases_succ, rename_comp]
  rfl

theorem rename_subst (ρ : Ren m k) (σ : ASub H n m) (t : ATm H n) :
    rename ρ (subst σ t) = subst (fun i => rename ρ (σ i)) t := by
  induction t generalizing m k <;> simp only [subst, rename, *, renSubLift]

theorem subst_liftSub_wk (σ : ASub H n m) (t : ATm H n) :
    subst (liftSub σ) (rename wk t) = rename wk (subst σ t) := by
  rw [subst_rename, rename_subst]
  rfl

private theorem subSub (τ : ASub H m k) (σ : ASub H n m) :
    (fun i => subst (liftSub τ) (liftSub σ i)) = liftSub (fun i => subst τ (σ i)) := by
  funext i
  exact Fin.cases rfl (fun j => subst_liftSub_wk τ (σ j)) i

theorem subst_comp (τ : ASub H m k) (σ : ASub H n m) (t : ATm H n) :
    subst τ (subst σ t) = subst (fun i => subst τ (σ i)) t := by
  induction t generalizing m k <;> simp only [subst, *, subSub]

theorem inst0_rename_wk (a t : ATm H n) : inst0 a (rename wk t) = t := by
  unfold inst0
  rw [subst_rename]
  exact subst_ids t

theorem subst_inst0 (σ : ASub H n m) (a : ATm H n) (b : ATm H (n+1)) :
    subst σ (inst0 a b) = inst0 (subst σ a) (subst (liftSub σ) b) := by
  unfold inst0
  rw [subst_comp, subst_comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => (inst0_rename_wk (subst σ a) (σ j)).symm) i

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ATm
