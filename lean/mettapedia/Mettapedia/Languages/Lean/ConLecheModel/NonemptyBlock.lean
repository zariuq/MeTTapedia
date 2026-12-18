module

public import Mettapedia.Languages.Lean.ConLecheModel.IffBlock
public import Mettapedia.Languages.Lean.Spec.CheckDeclControls

/-!
# Canonical nonemptiness and a model for the standard axiom history

Nonempty eliminates only into propositions. Its proof, its introduction
function and its recursor all denote the proof point. The witness used
by choice is a member of the underlying set.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Lean4Lean Mettapedia.Languages.Lean.Spec
open VModel Block Check CheckDeclControls

universe u
variable {V : Type u} [SetTheory V]

namespace NonemptyBlock

noncomputable def family (u : Nat) (a : V) := app (nonemptyVal u) a
noncomputable def motive (u : Nat) (a : V) := piV (family u a) fun _ => univ 0
noncomputable def minor (a m : V) := piV a fun _ => app m pt

theorem small_elimination : nonemptyDecl.eraseV.largeElim = false := by rfl

theorem intro_mem (u : Nat) :
    (pt : V) ∈ˢ piV (univ u) (fun a => piV a (fun _ => family u a)) := by
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun a ha => ?_)
  rw [family,nonempty_apply ha]
  exact (pt_mem_piV_iff (fun _ _ => Or.inl (truthVal_mem_univZero _))).mpr
    fun x hx => pt_mem_truthVal ⟨x,hx⟩

theorem rec_mem (u : Nat) :
    (pt : V) ∈ˢ piV (univ u) (fun a => piV (motive u a) (fun m =>
      piV (minor a m) (fun _ => piV (family u a) (fun p => app m p)))) := by
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun a ha => ?_)
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun m hm => ?_)
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun k hk => ?_)
  refine (pt_mem_piV_iff (A := family u a) (B := fun p => app m p) (fun p hp => IsTy_of_mem_univ
    (app_mem_piV (B := fun _ => univ 0) hm hp))).mpr (fun p hp => ?_)
  have hc : app m p ∈ˢ univ 0 := app_mem_piV (B := fun _ => univ 0) hm hp
  rw [family,nonempty_apply ha] at hp
  obtain ⟨x,hx⟩ := of_mem_truthVal hp
  have ht : app k x ∈ˢ app m pt := app_mem_piV (B := fun _ => app m pt) hk hx
  rw [univ_zero,eq_pt_of_mem_truthVal hp] at hc
  rw [eq_pt_of_mem_truthVal hp]
  rwa [eq_pt_of_mem_univZero hc ht] at ht

noncomputable def extend (M : VModel V) : VModel V :=
  ((M.update nonemptyName (fun ls => nonemptyVal (ls.getD 0 0))).update
    nonemptyIntroName (fun _ => pt)).update (recName nonemptyName) (fun _ => pt)

theorem value (M : VModel V) (u : Nat) :
    (extend M).const nonemptyName [u] = nonemptyVal u := by
  simp [extend,nonemptyName,nonemptyIntroName,recName,List.getD]

theorem introVal (M : VModel V) (u : Nat) :
    (extend M).const nonemptyIntroName [u] = pt := by
  simp [extend,nonemptyName,nonemptyIntroName,recName]

theorem recVal (M : VModel V) (u : Nat) :
    (extend M).const (recName nonemptyName) [u] = pt := by simp [extend]

theorem constants (M : VModel V) :
    ∀ c ∈ allConsts nonemptyDecl.eraseV, ∀ ls : List Nat, ls.length = c.2.uvars →
      (extend M).const c.1 ls ∈ˢ (extend M).eval ls [] c.2.type := by
  rintro c hc ls hn
  change c ∈ [(nonemptyName,⟨1,canonicalNonemptyType.eraseV⟩),
    (nonemptyIntroName,⟨1,canonicalNonemptyIntroType.eraseV⟩),
    (recName nonemptyName,⟨1,nonemptyDecl.eraseV.recType 0⟩)] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hn
    rw [value]
    exact nonempty_mem u
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hn
    change (extend M).const nonemptyIntroName [u] ∈ˢ piV (univ u) (fun a =>
      piV a fun _ => app ((extend M).const nonemptyName [u]) a)
    rw [introVal,value]
    exact intro_mem u
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hn
    let N := extend M
    change N.const (recName nonemptyName) [u] ∈ˢ piV (univ u) (fun a =>
      piV (piV (app (N.const nonemptyName [u]) a) (fun _ => univ 0)) (fun m =>
        piV (piV a (fun x => app m (app (app (N.const nonemptyIntroName [u]) a) x)))
          (fun _ => piV (app (N.const nonemptyName [u]) a) (fun p => app m p))))
    unfold N
    simp only [recVal,value,introVal,app_pt]
    exact rec_mem u

private def ctor := nonemptyDecl.eraseV.ctors[0].2

theorem equations (M : VModel V) :
    ∀ df ∈ nonemptyDecl.eraseV.iotaRules ++ nonemptyDecl.eraseV.etaRules, ∀ ls : List Nat,
      ls.length = df.uvars → (extend M).eval ls [] df.lhs = (extend M).eval ls [] df.rhs := by
  intro df h ls hl
  change df ∈ [nonemptyDecl.eraseV.iotaRule 0 0 ctor] at h
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hl
  let N := extend M
  refine lamV_congr (A := univ u) (fun a ha => ?_)
  refine lamV_congr (A := piV (app (N.const nonemptyName [u]) a) (fun _ => univ 0))
    (fun m hm => ?_)
  refine lamV_congr (A := piV a (fun x => app m (app (app (N.const nonemptyIntroName [u]) a) x)))
    (fun k hk => ?_)
  refine lamV_congr (A := a) (fun x hx => ?_)
  change app (app (app (app (N.const (recName nonemptyName) [u]) a) m) k)
    (app (app (N.const nonemptyIntroName [u]) a) x) = app k x
  unfold N at *
  simp only [value,recVal,introVal,app_pt] at hm hk ⊢
  have hp : pt ∈ˢ app (nonemptyVal u) a := by
    rw [nonempty_apply ha]
    exact pt_mem_truthVal ⟨x,hx⟩
  have hc : app m pt ∈ˢ univ 0 := app_mem_piV (B := fun _ => univ 0) hm hp
  rw [univ_zero] at hc
  exact (eq_pt_of_mem_univZero hc (app_mem_piV (B := fun _ => app m pt) hk hx)).symm

variable {E E' : Env} {eqs eqs' : Equation → Prop} {v v' : VEnv}
  {M : VModel V} {pg : ProjGuardPolicy}

theorem install (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    (i : Realization.Installation E eqs v E' eqs' v' nonemptyDecl.eraseV) :
    Realization E' eqs' v' (extend M) ∧
      ∀ c ls, v.contains c → (extend M).const c ls = M.const c ls := by
  refine r.installValues hist i (extend M) ?_ ?_ ?_ (fun _ _ => value M) (constants M) (equations M)
  · intro c outside ls
    change c ∉ [nonemptyName,nonemptyIntroName,recName nonemptyName] at outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    simp only [extend,update_ne _ outside.2.2,update_ne _ outside.2.1,update_ne _ outside.1]
  · intro h
    change eqName ∈ [nonemptyName,nonemptyIntroName,recName nonemptyName] at h
    simp [nonemptyName,eqName,nonemptyIntroName,recName] at h
  · intro h
    change iffName ∈ [nonemptyName,nonemptyIntroName,recName nonemptyName] at h
    simp [nonemptyName,iffName,nonemptyIntroName,recName] at h

#print axioms install
end NonemptyBlock

end Mettapedia.Languages.Lean.ConLecheModel
