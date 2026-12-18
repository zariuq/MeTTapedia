module

public import Mettapedia.Languages.Lean.ConLecheModel.Admission
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Interpreting the Eq block, including its generated recursor and equation

The Eq family denotes the truth value of equality. At an equality proof the
indices coincide and its proof denotes the unique point. Transport can
therefore return the value supplied at reflexivity at any motive universe.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Lean4Lean Mettapedia.Languages.Lean.Spec
open VModel

universe u
variable {V : Type u} [SetTheory V]

namespace EqualityBlock

noncomputable def family (u : Nat) (A a b : V) :=
  app (app (app (eqVal [u]) A) a) b

noncomputable def motive (w u : Nat) (A a : V) :=
  piV A fun b => piV (family u A a b) fun _ => univ w

noncomputable def recursor (w u : Nat) : V :=
  lamV (univ u) fun A => lamV A fun a =>
    lamV (motive w u A a) fun m => lamV (app (app m a) pt) fun z =>
      lamV A fun b => lamV (family u A a b) fun _ => z

theorem refl_mem {u : Nat} {A a : V} (hA : A ∈ˢ univ u) (ha : a ∈ˢ A) :
    pt ∈ˢ family u A a a := by
  rw [family,app3_eqVal hA ha ha]
  exact pt_mem_eqv_self _

theorem intro_mem (u : Nat) : (pt : V) ∈ˢ piV (univ u)
    (fun A => piV A (fun a => family u A a a)) := by
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr ?_
  intro A hA
  apply (pt_mem_piV_iff _).mpr
  · intro a ha; exact refl_mem hA ha
  · intro a ha; rw [family,app3_eqVal hA ha ha]; exact IsTy_eqv _ _

theorem rec_mem (w u : Nat) : (recursor w u : V) ∈ˢ
    piV (univ u) (fun A => piV A (fun a => piV (motive w u A a) (fun m =>
    piV (app (app m a) pt) (fun _ => piV A (fun b =>
    piV (family u A a b) fun p => app (app m b) p))))) := by
  unfold recursor
  refine lamV_mem (fun A hA => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun a ha => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun m hm => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun z hz => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun b hb => ?_) (fun _ _ => IsTy_piV)
  unfold motive at hm
  have mb : app m b ∈ˢ piV (family u A a b) (fun _ => univ w) :=
    app_mem_piV (B := fun b => piV (family u A a b) fun _ => univ w) hm hb
  refine lamV_mem (fun p hp => ?_) (fun p hp =>
    IsTy_of_mem_univ (app_mem_piV (B := fun _ => univ w) mb hp))
  rw [family, app3_eqVal hA ha hb] at hp
  have beq := eq_of_mem_eqv hp
  have peq := eq_pt_of_mem_univZero (eqv_mem_univZero a b) hp
  rwa [← beq,peq]

theorem iota (w u : Nat) {A a m z : V} (hA : A ∈ˢ univ u) (ha : a ∈ˢ A)
    (hm : m ∈ˢ motive w u A a) (hz : z ∈ˢ app (app m a) pt) :
    app (app (app (app (app (app (recursor w u) A) a) m) z) a) pt = z := by
  rw [recursor,app_lamV hA,app_lamV ha,app_lamV hm,app_lamV hz,
    app_lamV ha,app_lamV (refl_mem hA ha)]

private theorem two {ls : List Nat} (h : ls.length = 2) : ∃ w u, ls = [w,u] := by
  rcases ls with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp_all

/-- Denotations of all the constants installed by the block. -/
noncomputable def extend (M : VModel V) : VModel V :=
  ((M.update eqName eqVal).update eqReflName (fun _ => pt)).update (recName eqName)
    (fun ls => recursor (ls.getD 0 0) (ls.getD 1 0))

theorem eq (M : VModel V) (u : Nat) :
    (extend M).const eqName [u] = eqVal [u] := by
  simp [extend, eqName,eqReflName,recName]

theorem refl (M : VModel V) (u : Nat) :
    (extend M).const eqReflName [u] = pt := by
  simp [extend, eqName,eqReflName,recName]

theorem recVal (M : VModel V) (w u : Nat) :
    (extend M).const (recName eqName) [w,u] = recursor w u := by
  simp [extend,List.getD]

theorem constants (M : VModel V) :
    ∀ c ∈ allConsts eqDecl.eraseV, ∀ ls : List Nat, ls.length = c.2.uvars →
      (extend M).const c.1 ls ∈ˢ (extend M).eval ls [] c.2.type := by
  rintro c hc ls hn
  change c ∈ [(eqName,eqConst), (eqReflName,⟨1,canonicalEqReflType.eraseV⟩),
    (recName eqName,⟨2,eqRecType.eraseV⟩)] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · change ls.length = 1 at hn
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hn
    rw [eq]
    exact eqVal_mem u
  · change ls.length = 1 at hn
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hn
    change (extend M).const eqReflName [u] ∈ˢ piV (univ u)
      (fun A => piV A fun a => app (app (app ((extend M).const eqName [u]) A) a) a)
    rw [refl,eq]
    exact intro_mem u
  · change ls.length = 2 at hn
    obtain ⟨w,u,rfl⟩ := two hn
    let N := extend M
    change N.const (recName eqName) [w,u] ∈ˢ
      piV (univ u) (fun A => piV A (fun a =>
        piV (piV A fun b => piV (app (app (app (N.const eqName [u]) A) a) b) fun _ => univ w)
          (fun m => piV (app (app m a) (app (app (N.const eqReflName [u]) A) a)) (fun _ =>
            piV A (fun b => piV (app (app (app (N.const eqName [u]) A) a) b)
              fun p => app (app m b) p)))))
    unfold N
    simp only [recVal,eq,refl,app_pt]
    exact rec_mem w u

theorem equations (M : VModel V) :
    ∀ df ∈ eqDecl.eraseV.iotaRules ++ eqDecl.eraseV.etaRules, ∀ ls : List Nat,
      ls.length = df.uvars → (extend M).eval ls [] df.lhs = (extend M).eval ls [] df.rhs := by
  intro df h ls hl
  change df ∈ [⟨2,eqIotaEqn.lhs.eraseV,eqIotaEqn.rhs.eraseV,eqIotaEqn.type.eraseV⟩] at h
  obtain rfl := List.mem_singleton.mp h
  change ls.length = 2 at hl
  obtain ⟨w,u,rfl⟩ := two hl
  let N := extend M
  refine lamV_congr (A := univ u) (fun A hA => ?_)
  refine lamV_congr (A := A) (fun a ha => ?_)
  refine lamV_congr (A := piV A fun b =>
    piV (app (app (app (N.const eqName [u]) A) a) b) fun _ => univ w) (fun m hm => ?_)
  refine lamV_congr (A := app (app m a) (app (app (N.const eqReflName [u]) A) a))
    (fun z hz => ?_)
  change app (app (app (app (app (app (N.const (recName eqName) [w,u]) A) a) m) z) a)
    (app (app (N.const eqReflName [u]) A) a) = z
  unfold N at *
  simp only [eq,refl,recVal,app_pt] at hm hz ⊢
  exact iota w u hA ha hm hz

variable {E E' : Env} {eqs eqs' : Equation → Prop} {v v' : VEnv}
  {M : VModel V} {pg : ProjGuardPolicy}

/-- Installation includes reflexivity, the recursor and its computation law. -/
theorem install (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    (i : Realization.Installation E eqs v E' eqs' v' eqDecl.eraseV) :
    Realization E' eqs' v' (extend M) ∧
      ∀ c ls, v.contains c → (extend M).const c ls = M.const c ls := by
  refine r.installValues hist i (extend M) ?_ (fun _ _ => eq M) ?_ ?_ (constants M) (equations M)
  · intro c outside ls
    change c ∉ [eqName,eqReflName,recName eqName] at outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    simp only [extend,update_ne _ outside.2.2,update_ne _ outside.2.1,update_ne _ outside.1]
  · intro h
    change iffName ∈ [eqName,eqReflName,recName eqName] at h
    simp [iffName,eqName,eqReflName,recName] at h
  · intro h
    change nonemptyName ∈ [eqName,eqReflName,recName eqName] at h
    simp [nonemptyName,eqName,eqReflName,recName] at h

theorem from_empty :
    ∃ v, Realization eqEnvI eqEqs v (extend (VModel.empty (V := V))) := by
  have r := Realization.empty (V := V)
  obtain ⟨v,i⟩ := r.installImage (eqDecl_wf _) eq_nodup (fun _ _ => rfl)
  exact ⟨v,(install r (pg := .semEqZero) (.refl _) i).1⟩

/-- The actual ordered history admitting Eq, then all four quotient constants. -/
theorem with_quotient :
    ∃ v, ∃ M : VModel V, Realization QuotEnv.env QuotEnv.eqs v M := by
  obtain ⟨v,r⟩ := from_empty (V := V)
  obtain ⟨v',N,r',_⟩ := r.quotient (QuotEnv.eqEnvI_history false .semEqZero .standard)
    eqEnvI_installed (fun ci h => eqEnvI_lookup_quot (isQuotFamily_of_mem_quotInfos h))
  exact ⟨v',N,r'⟩

#print axioms install
#print axioms with_quotient

end EqualityBlock

end Mettapedia.Languages.Lean.ConLecheModel
