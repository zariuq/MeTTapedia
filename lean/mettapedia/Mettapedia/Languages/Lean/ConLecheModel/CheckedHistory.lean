module

public import Mettapedia.Languages.Lean.ConLecheModel.NonemptyBlock

/-!
# Interpreting executable core admission histories

The checker accepts a list of actual declarations. Restrict its inductive
inputs to the three specified blocks, comparing the entire stripped
declaration. Definitions, theorems, opaques and the quotient are unrestricted
within safe core admission and the standard axiom policy.

Every accepted list in this fragment has an ordered erasure and a model.
The large-cardinal hypothesis enters only at the concrete ZFSet instance.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.CheckedHistory

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Lean4Lean Mettapedia.Languages.Lean.Spec
open VModel Block Check CheckDeclControls

universe u
variable {V : Type u} [SetTheory V]
  {E : Env} {eqs : Equation → Prop} {v : VEnv} {M : VModel V}
  {pg : ProjGuardPolicy} {eqL : List Equation} {fuel : Nat}

def canonical (b : InductDecl) : Prop :=
  b.strip = InductDecl.ofV eqDecl.eraseV ∨
  b.strip = InductDecl.ofV StdAxioms.iffDecl.eraseV ∨
  b.strip = InductDecl.ofV nonemptyDecl.eraseV

/-- This restriction checks syntax only, including constructors and field data. -/
def supported (ds : List Decl) : Prop :=
  ∀ x b, Decl.inductDecl x b ∈ ds → canonical b

theorem block (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    (envEq : ∀ df ∈ eqL, eqs df) {b : InductDecl} (known : canonical b)
    (h : checkDecl false pg .standard E eqL [] fuel (.inductDecl false b) = true) :
    ∃ v', ∃ N : VModel V,
      Realization ((blockInfos b false).foldl Env.extend E)
        (fun df => eqs df ∨ df ∈ blockEqns b false) v' N := by
  simp only [checkDecl,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    Option.isNone_iff_eq_none,Bool.or_eq_true] at h
  obtain ⟨⟨⟨_,hn⟩,hnd⟩,hb⟩ := h
  rw [extendN_eq] at hb
  have fresh : ∀ ci ∈ blockInfos b false, E.lookup ci.name = none := fun c h => (hn c h).2
  have nd := nodup_of_namesNodupB hnd
  obtain ⟨d,hd,wf⟩ := (blockWF_core_iff (isUnsafe := false) (pg := pg) (decl := b) r.erasure
    (fun ci hci => fresh ci (typeInfos_sublist _ _ ci hci)) (typeInfos_nodup nd)).mp
      (Check.checkB_wf envEq hb _)
  have same : blockInfos b false = blockInfos (InductDecl.ofV d) false := by
    rw [← blockInfos_strip b false,hd]
  have sameEq : blockEqns b false = blockEqns (InductDecl.ofV d) false := by
    rw [← blockEqns_strip b false,hd]
  rw [same] at fresh nd
  rw [same,sameEq]
  obtain ⟨v',i⟩ := r.installImage wf nd fresh
  have unique : ∀ b', b.strip = InductDecl.ofV b' → d = b' := by
    intro b' h
    simpa only [InductDecl.eraseV_ofV] using congrArg InductDecl.eraseV (hd.symm.trans h)
  rcases known with eq | eq | eq
  · obtain rfl := unique _ eq
    exact ⟨v',_,(EqualityBlock.install r hist i).1⟩
  · obtain rfl := unique _ eq
    exact ⟨v',_,(IffBlock.install r hist i).1⟩
  · obtain rfl := unique _ eq
    exact ⟨v',_,(NonemptyBlock.install r hist i).1⟩

theorem next (r : Realization E eqs v M) (hist : CoreHistory pg E eqs)
    (envEq : ∀ df ∈ eqL, eqs df) (d : Decl) (ok : supported [d])
    (h : checkDecl false pg .standard E eqL [] fuel d = true) :
    ∃ v', ∃ N : VModel V, Realization (d.env E) (d.eqs eqs) v' N := by
  cases d with
  | inductDecl x b =>
    cases x with
    | true => simp [checkDecl,AxiomPolicy.standard] at h
    | false => exact block r hist envEq (ok _ _ (List.mem_singleton_self _)) h
  | axiomDecl nm U ty x =>
    simp only [checkDecl,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.or_eq_true,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨fresh,pol⟩,std⟩,_⟩,u,hu⟩ := h
    have allowed := axiomAllowed_of_B pol
    have : x = false := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (allowed.2.1 h))
    subst x
    have canonical := stdCanonical_of_B (std.resolve_left (by decide))
    obtain ⟨v',N,r',_⟩ := r.standardAxiom hist fresh allowed canonical
      (sortChecked_sound (arithL := []) envEq (fun _ h => nomatch h) hu)
    exact ⟨v',N,r'⟩
  | defnDecl nm U ty val s =>
    simp only [checkDecl,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hf,_⟩,hpol⟩,_⟩,_⟩,hb⟩ := h
    have pol := safetyAllowed_of_B hpol
    cases s with
    | «unsafe» => cases pol.1 rfl
    | «partial» => cases pol.2 rfl
    | safe =>
      simp only [reduceCtorEq,ite_false,Bool.and_eq_true,Option.isSome_iff_exists] at hb
      obtain ⟨⟨u,ht⟩,hv⟩ := hb
      obtain ⟨v',N,r',_⟩ := r.delta (ci := .defnInfo nm U ty val .safe) (u := u) hist hf
        (by nofun) ⟨by nofun,by nofun⟩ rfl (sortChecked_sound (arithL := []) envEq (fun _ h => nomatch h) ht)
        (check_sound (arithL := []) envEq (fun _ h => nomatch h) hv)
      exact ⟨v',N,r'⟩
  | thmDecl nm U ty val =>
    simp only [checkDecl,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hf,_⟩,_⟩,_⟩,hs⟩,hv⟩ := h
    split at hs
    · next u ht =>
      obtain ⟨v',N,r',_⟩ := r.delta (ci := .thmInfo nm U ty val) (u := u) hist hf
        (by nofun) ⟨by nofun,by nofun⟩ rfl (sortChecked_sound (arithL := []) envEq (fun _ h => nomatch h) ht)
        (check_sound (arithL := []) envEq (fun _ h => nomatch h) hv)
      exact ⟨v',N,r'⟩
    · cases hs
  | opaqueDecl nm U ty val x =>
    simp only [checkDecl,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
      Bool.or_eq_true,Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨hf,_⟩,hu⟩,_⟩,u,ht⟩,hv⟩ := h
    obtain rfl := hu.resolve_right (by decide)
    obtain ⟨v',N,r',_⟩ := r.opaqueValue hist hf
      (sortChecked_sound (arithL := []) envEq (fun _ h => nomatch h) ht)
      (check_sound (arithL := []) envEq (fun _ h => nomatch h) hv)
    exact ⟨v',N,r'⟩
  | quotDecl =>
    simp only [checkDecl,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      Option.isNone_iff_eq_none] at h
    obtain ⟨v',N,r',_⟩ := r.quotient hist (eqInstalled_of_B h.1.2) h.2
    exact ⟨v',N,r'⟩
  | mutualDecl U s defs =>
    simp only [checkDecl,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_,hs⟩,hp⟩,_⟩,_⟩,_⟩ := h
    have pol := safetyAllowed_of_B hp
    cases s with
    | safe => exact absurd rfl hs
    | «unsafe» => cases pol.1 rfl
    | «partial» => cases pol.2 rfl

/-- Preserve the actual environment and equation sequence threaded through
the checker. In particular every prefix uses the preceding erasure. -/
theorem extend {rcis : List ConstInfo} {q : Bool}
    (r : Realization (envOf rcis q) eqs v M) (hist : CoreHistory pg (envOf rcis q) eqs)
    (envEq : ∀ df ∈ eqL, eqs df) {ds : List Decl} (ok : supported ds)
    (h : checkDecls false pg .standard fuel rcis q eqL ds = true) :
    ∃ v', ∃ N : VModel V, Realization (Decl.envs ds (envOf rcis q,eqs)).1
      (Decl.envs ds (envOf rcis q,eqs)).2 v' N := by
  induction ds generalizing rcis q eqs eqL v M with
  | nil => exact ⟨v,M,r⟩
  | cons d ds ih =>
    rw [checkDecls,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨v',N,r'⟩ := next r hist envEq d
      (fun x b hb => ok x b (List.mem_cons.mpr (.inl (List.mem_singleton.mp hb)))) h.1.1
    have step := checkDecl_sound (arithL := []) envEq (fun _ _ _ h => nomatch h) h.1.1 h.1.2
    rw [Decl.env_envOf] at r' step
    rw [Decl.envs,Decl.env_envOf]
    exact ih r' (.step hist step) (Decl.eqns_sound envEq d)
      (fun x b hb => ok x b (List.mem_cons_of_mem _ hb)) h.2

abbrev result (ds : List Decl) := Decl.envs ds (envOf [] false,fun _ => False)

/-- Model construction requires no semantic witnesses from the caller. -/
theorem model {ds : List Decl} (ok : supported ds)
    (h : checkDecls false pg .standard fuel [] false [] ds = true) :
    ∃ v, ∃ M : VModel V, Realization (result ds).1 (result ds).2 v M :=
  extend (V := V) (eqs := fun _ => False) (rcis := []) (q := false) (eqL := [])
    Realization.empty (.refl _) (fun _ h => nomatch h) ok h

theorem consistent (hω : OmegaInaccessibles.{u}) {ds : List Decl} (ok : supported ds)
    (h : checkDecls false pg .standard fuel [] false [] ds = true) (U : Nat) :
    ¬ ∃ e, TypedHasType false pg (result ds).1 (result ds).2 U .safe [] e falseExpr := by
  obtain ⟨κ,mono,inacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ mono inacc
  obtain ⟨_,_,r⟩ := model (V := ZFSet.{u}) ok h
  exact typedSpec_no_false_of_model r.erasure.1 r.models r.erasure.2.1

theorem standard_supported : supported stdPrelude := by
  intro x b hb
  simp only [stdPrelude,List.mem_cons,List.mem_nil_iff,or_false,reduceCtorEq,
    Decl.inductDecl.injEq,false_or] at hb
  rcases hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem standard_checked (pg : ProjGuardPolicy) :
    checkDecls false pg .standard 12 [] false [] stdPrelude = true := by
  cases pg <;> decide +kernel

/-- Eq, Iff, propext, Nonempty, choice, Quot and Quot.sound. -/
theorem standard_model :
    ∃ v, ∃ M : VModel V, Realization (result stdPrelude).1 (result stdPrelude).2 v M :=
  model standard_supported (standard_checked .semEqZero)

theorem standard_consistent (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) (U : Nat) :
    ¬ ∃ e, TypedHasType false pg (result stdPrelude).1 (result stdPrelude).2 U .safe [] e falseExpr :=
  consistent hω standard_supported (standard_checked pg) U

#print axioms model
#print axioms standard_model
#print axioms standard_consistent

end Mettapedia.Languages.Lean.ConLecheModel.CheckedHistory
