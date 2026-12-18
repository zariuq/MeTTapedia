module

public import Mettapedia.Languages.Lean.ConLecheModel.EqualityBlock

/-!
# The Iff block and its canonical extensionality axiom

The proof of an equivalence denotes the unique proof point. Its two
directions also denote that point. The recursor may eliminate into any
universe, so the minor premise may return data. Both its equation and the
generated structure eta equation must hold.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Lean4Lean Mettapedia.Languages.Lean.Spec
open VModel

universe u
variable {V : Type u} [SetTheory V]

namespace IffBlock
open StdAxioms (iffDecl)

noncomputable def rel (a b : V) := app (app iffVal a) b
noncomputable def arrow (a b : V) := piV a (fun _ => b)
noncomputable def motive (w : Nat) (a b : V) := piV (rel a b) (fun _ => univ w)
noncomputable def minor (a b m : V) :=
  piV (arrow a b) fun _ => piV (arrow b a) fun _ => app m pt

noncomputable def recursor (w : Nat) : V :=
  lamV (univ 0) fun a => lamV (univ 0) fun b =>
    lamV (motive w a b) fun m => lamV (minor a b m) fun k =>
      lamV (rel a b) fun _ => app (app k pt) pt

theorem arrow_prop {a b : V} (hb : b ∈ˢ univ 0) : arrow a b ∈ˢ univZero := by
  rw [univ_zero] at hb
  rw [arrow,piV_eq_zero (fun _ _ => hb),piR_zero]
  exact truthVal_mem_univZero _

theorem rel_pt {a b p : V} (ha : a ∈ˢ univ 0) (hb : b ∈ˢ univ 0)
    (hp : p ∈ˢ rel a b) : p = pt := by
  rw [rel,iff_apply ha hb] at hp
  exact eq_pt_of_mem_univZero (eqv_mem_univZero a b) hp

theorem intro_mem : (pt : V) ∈ˢ piV (univ 0) (fun a =>
    piV (univ 0) (fun b => piV (arrow a b) (fun _ =>
      piV (arrow b a) (fun _ => rel a b)))) := by
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun a ha => ?_)
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun b hb => ?_)
  refine (pt_mem_piV_iff (fun _ _ => IsTy_piV)).mpr (fun f hf => ?_)
  refine (pt_mem_piV_iff (fun _ _ => ?_)).mpr (fun g hg => ?_)
  · rw [rel, iff_apply ha hb]; exact IsTy_eqv _ _
  · unfold rel
    apply (iff_truth ha hb).mpr
    unfold arrow at hf hg
    constructor
    · rintro ⟨x,hx⟩; exact ⟨_,app_mem_piV hf hx⟩
    · rintro ⟨y,hy⟩; exact ⟨_,app_mem_piV hg hy⟩

theorem rec_mem (w : Nat) :
    (recursor w : V) ∈ˢ piV (univ 0) (fun a => piV (univ 0) (fun b =>
      piV (motive w a b) (fun m => piV (minor a b m) (fun _ =>
        piV (rel a b) (fun p => app m p))))) := by
  unfold recursor
  refine lamV_mem (fun a ha => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun b hb => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun m hm => ?_) (fun _ _ => IsTy_piV)
  refine lamV_mem (fun k hk => ?_) (fun _ _ => IsTy_piV)
  unfold motive at hm
  refine lamV_mem (fun p hp => ?_)
    (fun p hp => IsTy_of_mem_univ (app_mem_piV (B := fun _ => univ w) hm hp))
  have pEq := rel_pt ha hb hp
  rw [rel,iff_apply ha hb] at hp
  have ab := eq_of_mem_eqv hp
  subst b
  rw [pEq]
  have self : pt ∈ˢ arrow a a := by
    refine (pt_mem_piV_iff (fun _ _ => IsTy_of_mem_univ ha)).mpr ?_
    intro x hx
    rw [univ_zero] at ha
    rwa [← eq_pt_of_mem_univZero ha hx]
  unfold minor at hk
  have arg := app_mem_piV (B := fun _ => piV (arrow a a) fun _ => app m pt) hk self
  exact app_mem_piV (B := fun _ => app m pt) arg self

noncomputable def extend (M : VModel V) : VModel V :=
  ((M.update iffName (fun _ => iffVal)).update iffIntroName (fun _ => pt)).update
    (recName iffName) (fun ls => recursor (ls.getD 0 0))

theorem value (M : VModel V) : (extend M).const iffName [] = iffVal := by
  simp [extend,iffName,iffIntroName,recName]

theorem introVal (M : VModel V) : (extend M).const iffIntroName [] = pt := by
  simp [extend,iffName,iffIntroName,recName]

theorem recVal (M : VModel V) (w : Nat) :
    (extend M).const (recName iffName) [w] = recursor w := by simp [extend,List.getD]

theorem constants (M : VModel V) :
    ∀ c ∈ allConsts iffDecl.eraseV, ∀ ls : List Nat, ls.length = c.2.uvars →
      (extend M).const c.1 ls ∈ˢ (extend M).eval ls [] c.2.type := by
  rintro c hc ls hn
  change c ∈ [(iffName,⟨0,canonicalIffType.eraseV⟩),
    (iffIntroName,⟨0,canonicalIffIntroType.eraseV⟩),
    (recName iffName,⟨1,iffDecl.eraseV.recType 0⟩)] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain rfl := List.length_eq_zero_iff.mp hn
    rw [value]
    exact iff_mem
  · obtain rfl := List.length_eq_zero_iff.mp hn
    change (extend M).const iffIntroName [] ∈ˢ piV (univ 0) (fun a =>
      piV (univ 0) (fun b => piV (arrow a b) (fun _ => piV (arrow b a)
        (fun _ => app (app ((extend M).const iffName []) a) b))))
    rw [introVal,value]
    exact intro_mem
  · obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hn
    let N := extend M
    change N.const (recName iffName) [w] ∈ˢ piV (univ 0) (fun a => piV (univ 0) (fun b =>
      piV (piV (app (app (N.const iffName []) a) b) (fun _ => univ w)) (fun m =>
        piV (piV (arrow a b) (fun x => piV (arrow b a) fun y =>
          app m (app (app (app (app (N.const iffIntroName []) a) b) x) y))) (fun _ =>
          piV (app (app (N.const iffName []) a) b) (fun p => app m p)))))
    unfold N
    simp only [recVal,value,introVal,app_pt]
    exact rec_mem w

private def ctor := iffDecl.eraseV.ctors[0].2

theorem equations (M : VModel V) :
    ∀ df ∈ iffDecl.eraseV.iotaRules ++ iffDecl.eraseV.etaRules, ∀ ls : List Nat,
      ls.length = df.uvars → (extend M).eval ls [] df.lhs = (extend M).eval ls [] df.rhs := by
  intro df h ls hl
  change df ∈ [iffDecl.eraseV.iotaRule 0 0 ctor, iffDecl.eraseV.etaRule 0 ctor] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  let N := extend M
  rcases h with rfl | rfl
  · obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
    refine lamV_congr (A := univ 0) (fun a ha => ?_)
    refine lamV_congr (A := univ 0) (fun b hb => ?_)
    refine lamV_congr (A := piV (app (app (N.const iffName []) a) b) (fun _ => univ w))
      (fun m hm => ?_)
    refine lamV_congr (A := piV (arrow a b) (fun x => piV (arrow b a) fun y =>
      app m (app (app (app (app (N.const iffIntroName []) a) b) x) y))) (fun k hk => ?_)
    refine lamV_congr (A := arrow a b) (fun x hx => ?_)
    refine lamV_congr (A := arrow b a) (fun y hy => ?_)
    change app (app (app (app (app (N.const (recName iffName) [w]) a) b) m) k)
      (app (app (app (app (N.const iffIntroName []) a) b) x) y) = app (app k x) y
    have hab := (iff_truth ha hb).mpr
      ⟨fun ⟨_,h⟩ => ⟨_,app_mem_piV (B := fun _ => b) hx h⟩,
       fun ⟨_,h⟩ => ⟨_,app_mem_piV (B := fun _ => a) hy h⟩⟩
    unfold N at *
    simp only [value,introVal,recVal,app_pt] at hm hk ⊢
    change m ∈ˢ motive w a b at hm
    change k ∈ˢ minor a b m at hk
    change pt ∈ˢ rel a b at hab
    rw [recursor,app_lamV ha,app_lamV hb,app_lamV hm,app_lamV hk,app_lamV hab,
      eq_pt_of_mem_univZero (arrow_prop hb) hx,eq_pt_of_mem_univZero (arrow_prop ha) hy]
  · obtain rfl := List.length_eq_zero_iff.mp hl
    refine lamV_congr (A := univ 0) (fun a ha => ?_)
    refine lamV_congr (A := univ 0) (fun b hb => ?_)
    refine lamV_congr (A := app (app (N.const iffName []) a) b) (fun p hp => ?_)
    change p = app (app (app (app (N.const iffIntroName []) a) b) _) _
    unfold N at *
    rw [value] at hp
    rw [introVal, app_pt, app_pt, app_pt, app_pt]
    exact rel_pt ha hb hp

variable {E E' : Env} {eqs eqs' : Equation → Prop} {v v' : VEnv}
  {M : VModel V} {pg : ProjGuardPolicy}

/-- Install the entire Iff block while preserving every old interpretation. -/
theorem install (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    (i : Realization.Installation E eqs v E' eqs' v' iffDecl.eraseV) :
    Realization E' eqs' v' (extend M) ∧
      ∀ c ls, v.contains c → (extend M).const c ls = M.const c ls := by
  refine r.installValues hist i (extend M) ?_ ?_ (fun _ _ => value M) ?_ (constants M) (equations M)
  · intro c outside ls
    change c ∉ [iffName,iffIntroName,recName iffName] at outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    simp only [extend,update_ne _ outside.2.2,update_ne _ outside.2.1,update_ne _ outside.1]
  · intro h
    change eqName ∈ [iffName,iffIntroName,recName iffName] at h
    simp [iffName,eqName,iffIntroName,recName] at h
  · intro h
    change nonemptyName ∈ [iffName,iffIntroName,recName iffName] at h
    simp [nonemptyName,iffName,iffIntroName,recName] at h

theorem after_eq :
    ∃ v, Realization StdAxioms.env StdAxioms.eqs v
      (extend (EqualityBlock.extend (VModel.empty (V := V)))) := by
  obtain ⟨v,r⟩ := EqualityBlock.from_empty (V := V)
  obtain ⟨v',h⟩ := r.installImage (StdAxioms.iffDecl_wf _) StdAxioms.iff_nodup StdAxioms.iff_fresh
  exact ⟨v',(install r (QuotEnv.eqEnvI_history false .semEqZero .standard) h).1⟩

/-- A concrete admitted history with both recursors and propositional extensionality. -/
theorem with_propext :
    ∃ v, ∃ M : VModel V, Realization
      (StdAxioms.env.extend (.axiomInfo propextName 0 canonicalPropextType false))
      StdAxioms.eqs v M := by
  obtain ⟨v,r⟩ := after_eq (V := V)
  have hist : CoreHistory .semEqZero StdAxioms.env StdAxioms.eqs :=
    .step (QuotEnv.eqEnvI_history false .semEqZero .standard) (StdAxioms.admit_iff _ _ _)
  obtain ⟨u,ht⟩ := StdAxioms.propext_typed .semEqZero
  obtain ⟨v',N,h,_⟩ := r.standardAxiom hist StdAxioms.env_lookup_propext
    ⟨by simp [isQuotFamily, propextName, quotName, quotMkName, quotLiftName, quotIndName],
      fun h => (nomatch h), by simp [AxiomPolicy.standard]⟩
    ⟨fun _ => ⟨rfl,rfl,StdAxioms.eqInstalled,StdAxioms.iffInstalled⟩,
      fun h => absurd h (by simp [propextName,choiceName]),
      fun h => absurd h (by simp [propextName,quotSoundName])⟩ ht
  exact ⟨v',N,h⟩

#print axioms install
#print axioms with_propext

end IffBlock

end Mettapedia.Languages.Lean.ConLecheModel
