module

public import Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness
public import Mettapedia.Languages.Lean.Spec.AdmissionErasure

/-!
# Canonical statements of the standard axioms

At a pair of propositions the interpretation of Iff is truth of equality
of their denotations. At a type the interpretation of Nonempty is truth
of existence of a member. The types below use the very constants appearing
in the checked declaration records. Their meaning is required only when
the corresponding inductive records are installed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Lean4Lean Mettapedia.Languages.Lean.Spec
open VModel

universe u
variable {V : Type u} [SetTheory V]

noncomputable def iffVal : V :=
  lamV (univ 0) fun a => lamV (univ 0) fun b => eqv a b

noncomputable def nonemptyVal (u : Nat) : V :=
  lamV (univ u) fun a => truthVal (∃ x, x ∈ˢ a)

theorem iff_apply {a b : V} (ha : a ∈ˢ univ 0) (hb : b ∈ˢ univ 0) :
    app (app iffVal a) b = eqv a b := by
  rw [iffVal, app_lamV ha, app_lamV hb]

theorem nonempty_apply {u : Nat} {a : V} (ha : a ∈ˢ univ u) :
    app (nonemptyVal u) a = truthVal (∃ x, x ∈ˢ a) := by
  rw [nonemptyVal, app_lamV ha]

theorem iff_mem : (iffVal : V) ∈ˢ piV (univ 0) (fun _ => piV (univ 0) (fun _ => univ 0)) := by
  refine lamV_mem (fun a _ => ?_) (fun _ _ => IsTy_piV)
  exact lamV_mem (fun b _ => eqv_mem_univ a b) (fun _ _ => IsTy_univ 0)

theorem nonempty_mem (u : Nat) :
    (nonemptyVal u : V) ∈ˢ piV (univ u) (fun _ => univ 0) := by
  apply lamV_mem _ (fun _ _ => IsTy_univ 0)
  intro a _
  rw [univ_zero]
  exact truthVal_mem_univZero _

/-- Extensionality of propositions in the model. -/
theorem iff_truth {a b : V} (ha : a ∈ˢ univ 0) (hb : b ∈ˢ univ 0) :
    pt ∈ˢ app (app iffVal a) b ↔ ((∃ x, x ∈ˢ a) ↔ ∃ x, x ∈ˢ b) := by
  rw [iff_apply ha hb]
  constructor
  · intro h
    have e : a = b := eq_of_mem_eqv h
    rw [e]
  · intro e
    rw [univ_zero] at ha hb
    have ab : a = b := SetTheory.ext fun x => by
      constructor
      · intro hx
        obtain ⟨y,hy⟩ := e.mp ⟨x,hx⟩
        rwa [eq_pt_of_mem_univZero ha hx, ← eq_pt_of_mem_univZero hb hy]
      · intro hx
        obtain ⟨y,hy⟩ := e.mpr ⟨x,hx⟩
        rwa [eq_pt_of_mem_univZero hb hx, ← eq_pt_of_mem_univZero ha hy]
    rw [ab]
    exact pt_mem_eqv_self b

def canonicalPropext : VConstant :=
  ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero)
    (.forallE (.app (.app (.const iffName []) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.const eqName [.succ .zero]) (.sort .zero)) (.bvar 2)) (.bvar 1))))⟩

def canonicalChoice : VConstant :=
  ⟨1, .forallE (.sort (.param 0))
    (.forallE (.app (.const nonemptyName [.param 0]) (.bvar 0)) (.bvar 1))⟩

theorem propext_read : toV canonicalPropextType = some canonicalPropext.type := rfl
theorem choice_read : toV canonicalChoiceType = some canonicalChoice.type := rfl
theorem quotSound_read : toV canonicalQuotSoundType = some quotSoundConst.type := rfl

theorem propext_mem (M : VModel V)
    (he : M.const eqName [1] = eqVal [1]) (hi : M.const iffName [] = iffVal) :
    pt ∈ˢ M.eval [] [] canonicalPropext.type := by
  change (pt : V) ∈ˢ piV (univ 0) (fun a =>
    piV (univ 0) (fun b =>
      piV (app (app (M.const iffName []) a) b)
        fun _ => app (app (app (M.const eqName [1]) (univ 0)) a) b))
  rw [he,hi]
  have helper (a b : V) (ha : a ∈ˢ univ 0) (hb : b ∈ˢ univ 0) :
      piV (app (app iffVal a) b) (fun _ =>
        app (app (app (eqVal [1]) (univ 0)) a) b) =
      piV (eqv a b) (fun _ => eqv a b) := by
    rw [iff_apply ha hb,app3_eqVal (univ_mem_univ 0) ha hb]
  have zero (a b : V) (ha : a ∈ˢ univ 0) (hb : b ∈ˢ univ 0) :
      piV (app (app iffVal a) b) (fun _ =>
        app (app (app (eqVal [1]) (univ 0)) a) b) ∈ˢ univZero := by
    rw [helper a b ha hb, piV_eq_zero (fun _ _ => eqv_mem_univZero a b), piR_zero]
    exact truthVal_mem_univZero _
  rw [piV_eq_zero]
  · refine pt_mem_piR_zero fun a ha => ⟨pt,?_⟩
    rw [piV_eq_zero (fun b hb => zero a b ha hb)]
    refine pt_mem_piR_zero fun b hb => ⟨pt,?_⟩
    rw [helper a b ha hb,piV_eq_zero (fun _ _ => eqv_mem_univZero a b)]
    exact pt_mem_piR_zero (fun x hx => ⟨x,hx⟩)
  · intro a ha
    rw [piV_eq_zero (fun b hb => zero a b ha hb),piR_zero]
    exact truthVal_mem_univZero _

noncomputable def choiceVal (u : Nat) : V :=
  lamV (univ u) fun a => lamV (app (nonemptyVal u) a) fun _ => schoice a

theorem choice_mem (M : VModel V) (u : Nat)
    (h : M.const nonemptyName [u] = nonemptyVal u) :
    choiceVal u ∈ˢ M.eval [u] [] canonicalChoice.type := by
  change choiceVal u ∈ˢ piV (univ u) (fun a =>
    piV (app (M.const nonemptyName [u]) a) fun _ => a)
  rw [h]
  refine lamV_mem (fun a ha => ?_) (fun a ha => ?_)
  · refine lamV_mem (fun x hx => ?_) (fun _ _ => IsTy_of_mem_univ ha)
    rw [nonempty_apply ha] at hx
    obtain ⟨_,hy⟩ := of_mem_truthVal hx
    exact schoice_mem hy
  · exact IsTy_piV

/-- The basis is keyed by records in the admitted environment. In particular
a user definition called Eq does not trigger a semantic equality requirement. -/
structure Basis (E : Env) (M : VModel V) : Prop where
  eq : EqInstalled E → ∀ u, M.const eqName [u] = eqVal [u]
  iff : IffInstalled E → M.const iffName [] = iffVal
  nonempty : NonemptyInstalled E → ∀ u, M.const nonemptyName [u] = nonemptyVal u
  quot : E.quotInit = true →
    (∀ u, M.const quotName [u] = quotVal [u]) ∧ (∀ u, M.const quotMkName [u] = quotMkVal [u])

/-- One erasure and one model for the entire environment, including
its declared equations. -/
structure Realization (E : Env) (eqs : Equation → Prop) (v : VEnv) (M : VModel V) : Prop where
  erasure : IsErasure E eqs .safe v
  models : M.Models v
  basis : Basis E M

variable {E E' : Env} {eqs : Equation → Prop} {v v' : VEnv} {M M' : VModel V}

theorem Realization.empty :
    Realization Env.empty (fun _ => False) VEnv.empty (VModel.empty (V := V)) where
  erasure := .empty _
  models := .empty
  basis := by
    constructor
    · rintro ⟨_,_,_,_,_,_,_,_,h,_⟩; cases h
    · intro h; cases h.1
    · intro h; cases h.1
    · intro h; cases h

theorem Realization.equality (r : Realization E eqs v M) (safe : E.NoUnsafe)
    (installed : EqInstalled E) : M.EqStandard v := by
  refine ⟨?_,r.basis.eq installed⟩
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := installed
  exact r.erasure.2.1.const_eq h
    ⟨fun hu => absurd (safe _ _ h) (by rw [hu]; decide),fun hu => by cases hu⟩
    toV_canonicalEqType rfl

/-- A new standard interpretation is needed only for a newly installed
type former. Inherited constructor records cannot be supplied by a later block. -/
theorem Realization.enlarge (r : Realization E eqs v M) (safe : E.NoUnsafe)
    (present : CtorsPresent E) (le : E.LE E')
    (keep : ∀ c ls, v.contains c → M'.const c ls = M.const c ls)
    (newEq : E.lookup eqName = none → EqInstalled E' → ∀ u, M'.const eqName [u] = eqVal [u])
    (newIff : E.lookup iffName = none → IffInstalled E' → M'.const iffName [] = iffVal)
    (newNE : E.lookup nonemptyName = none → NonemptyInstalled E' →
      ∀ u, M'.const nonemptyName [u] = nonemptyVal u)
    (quot : E'.quotInit = true →
      (∀ u, M'.const quotName [u] = quotVal [u]) ∧ (∀ u, M'.const quotMkName [u] = quotMkVal [u])) :
    Basis E' M' := by
  have kept {n ci} (h : E.lookup n = some ci) (np : ci.isPartial = false) (ls) :
      M'.const n ls = M.const n ls := by
    have allowed : constAllowed .safe ci :=
      ⟨fun hu => absurd (safe _ _ h) (by rw [hu]; decide),
       fun hp => absurd np (by rw [hp]; decide)⟩
    obtain ⟨_,_,found⟩ := r.erasure.2.1.const_sim h allowed
    exact keep _ _ ⟨_,found⟩
  have old {n ci} (found : E'.lookup n = some ci) (existsOld : E.lookup n ≠ none) :
      E.lookup n = some ci := by
    cases h : E.lookup n with
    | none => exact (existsOld h).elim
    | some _ => exact (le.lookup h).symm.trans found
  have oldCtor {n ti c ci} (found : E.lookup n = some ti) (mem : c ∈ ti.ctorsOf)
      (installed : E'.lookup c = some ci) : E.lookup c = some ci := by
    obtain ⟨_,before,_⟩ := present found c mem
    exact before.trans ((le.lookup before).symm.trans installed)
  refine ⟨?_,?_,?_,quot⟩
  · intro eq
    by_cases h : E.lookup eqName = none
    · exact newEq h eq
    obtain ⟨np,ni,nn,all,c,recF,reflF,us,ht,ci,hc,hu,hT⟩ := eq
    have a := old ht h
    intro u
    rw [kept a rfl]
    exact r.basis.eq ⟨np,ni,nn,all,c,recF,reflF,us,a,ci,oldCtor a
      (List.mem_singleton_self _) hc,hu,hT⟩ u
  · intro h
    by_cases fresh : E.lookup iffName = none
    · exact newIff fresh h
    have a := old h.1 fresh
    rw [kept a rfl]
    exact r.basis.iff ⟨a,oldCtor a (List.mem_singleton_self _) h.2⟩
  · intro h
    by_cases fresh : E.lookup nonemptyName = none
    · exact newNE fresh h
    have a := old h.1 fresh
    intro u
    rw [kept a rfl]
    exact r.basis.nonempty ⟨a,oldCtor a (List.mem_singleton_self _) h.2⟩ u

/-- If no inductive record was introduced, the installation of a
canonical block was already visible before this extension. -/
theorem Realization.transport (r : Realization E eqs v M) (safe : E.NoUnsafe)
    (present : CtorsPresent E) (le : E.LE E')
    (back : ∀ {n ci}, E'.lookup n = some ci → isInductiveBlockMember ci → E.lookup n = some ci)
    (keep : ∀ c ls, v.contains c → M'.const c ls = M.const c ls)
    (quot : E'.quotInit = true →
      (∀ u, M'.const quotName [u] = quotVal [u]) ∧ (∀ u, M'.const quotMkName [u] = quotMkVal [u])) :
    Basis E' M' := by
  refine r.enlarge safe present le keep ?_ ?_ ?_ quot
  · rintro fresh ⟨_,_,_,_,_,_,_,_,ht,_⟩
    exact absurd (back ht (by trivial)) (by rw [fresh]; simp)
  · intro fresh h
    exact absurd (back h.1 (by trivial)) (by rw [fresh]; simp)
  · intro fresh h
    exact absurd (back h.1 (by trivial)) (by rw [fresh]; simp)

theorem Realization.keepQuot (r : Realization E eqs v M)
    (keep : ∀ c ls, v.contains c → M'.const c ls = M.const c ls)
    (hq : E.quotInit = true → QuotInstalled E) (init : E.quotInit = true) :
    (∀ u, M'.const quotName [u] = quotVal [u]) ∧
    (∀ u, M'.const quotMkName [u] = quotMkVal [u]) := by
    obtain ⟨_,_,records⟩ := hq init
    have available {x : ConstInfo} (hm : x ∈ quotInfos) : v.contains x.name := by
      have ha : constAllowed .safe x := by
        simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨by nofun,by nofun⟩
      obtain ⟨_,_,hit⟩ := r.erasure.2.1.const_sim (records x hm) ha
      exact ⟨_,hit⟩
    obtain ⟨q,mk⟩ := r.basis.quot init
    exact ⟨fun u => (keep _ _ (available (List.mem_cons_self ..))).trans (q u),
      fun u => (keep _ _ (available (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).trans (mk u)⟩

theorem Realization.extendBasis (r : Realization E eqs v M) (safe : E.NoUnsafe)
    (present : CtorsPresent E) {ci : ConstInfo} (fresh : E.lookup ci.name = none)
    (ordinary : ¬isInductiveBlockMember ci)
    (keep : ∀ c ls, v.contains c → M'.const c ls = M.const c ls)
    (hq : E.quotInit = true → QuotInstalled E) : Basis (E.extend ci) M' := by
  refine r.transport safe present (.extend fresh) ?_ keep (r.keepQuot keep hq)
  intro n info h member
  rcases Env.lookup_extend_cases h with rfl | old
  · contradiction
  exact old

#print axioms Realization.transport
#print axioms propext_mem
#print axioms choice_mem

end Mettapedia.Languages.Lean.ConLecheModel
