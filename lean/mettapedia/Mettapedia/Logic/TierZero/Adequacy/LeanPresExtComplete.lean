module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtSound

/-!
# Lean's logic with its extensions as a tier-0 presentation: completeness and adequacy

Every judgment of the specification is derivable in the presentation from cited terms
(`completeX`): a derivation of `TypedDefEq ext pg E eqs U safety Γ e e' A` gives, rule by rule, a
derivation of its encoding in any distinct names. A binder rule, `let` included, extends the names
by one that is not among them (`freshName`); a projection walks the constructor's telescope with
the values `projVal` assigns to the rule's formals (`proj_derivGX`).

**Adequacy** (`derivable_iff_typedDefEq`, `derivable_iff_typedHasType`): for an environment whose
declared types, values and equations are closed, the encoding of `Γ ⊢ e ≡ e' : A` in distinct
names is derivable from cited terms exactly when the specification derives the judgment; typing is
the diagonal. On the core fragment (`ext = false`, lean4lean's terms), for an environment whose
allowed part erases to exactly an ordered lean4lean environment, the presentation derives what
`LeanPres` derives (`derivable_core_iff`), which is lean4lean's judgment
(`derivable_core_iff_isDefEq`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

section Completeness

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Equation → Prop}
  [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety} {fr : Frame}

/-! ## Derivations from cited terms -/

/-- **Derivable from cited terms**: from some `given` facts. -/
def DerivGX (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (U : ℕ) (safety : DefinitionSafety)
    (fr : Frame) (j : Tm) : Prop :=
  ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (extPres ext pg E eqs U safety fr) gs j

theorem derivGX_given (t : Tm) : DerivGX ext pg E eqs U safety fr (givenTm t) :=
  ⟨[givenTm t], by simp [IsGiven], Derivable.hyp (by simp)⟩

theorem derivGX_all : ∀ {js : List Tm}, (∀ j ∈ js, DerivGX ext pg E eqs U safety fr j) →
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      ∀ j ∈ js, Derivable (extPres ext pg E eqs U safety fr) gs j
  | [], _ => ⟨[], by simp, by simp⟩
  | j :: js, h => by
      obtain ⟨gs₁, g₁, d₁⟩ := h j List.mem_cons_self
      obtain ⟨gs₂, g₂, d₂⟩ := derivGX_all (js := js) fun j' m => h j' (List.mem_cons_of_mem _ m)
      refine ⟨gs₁ ++ gs₂, fun g m => ?_, fun j' m => ?_⟩
      · rcases List.mem_append.mp m with m | m
        · exact g₁ g m
        · exact g₂ g m
      · rcases List.mem_cons.mp m with rfl | m
        · exact derivable_mono d₁ fun k mk => List.mem_append_left _ mk
        · exact derivable_mono (d₂ j' m) fun k mk => List.mem_append_right _ mk

/-- **Applying a rule of the table**: values whose premise kinds hold and whose judgment premises
are derivable from cited terms derive the conclusion from cited terms. -/
theorem derivGX_rule {r : RuleNameX} {ru : Rule} (hr : extTable ext pg E eqs U safety r = some ru)
    {a : List Tm} {c : Tm} (len : a.length = ru.nformals)
    (holds : ∀ k ∈ ru.kinds, KindHolds fr (substOf a) k) (hc : ru.concl.inst (substOf a) = some c)
    (noEach : ∀ l x p, Kind.each l x p ∉ ru.kinds)
    (prem : ∀ q, Kind.consume q ∈ ru.kinds → ∀ j, q.inst (substOf a) = some j →
      DerivGX ext pg E eqs U safety fr j) :
    DerivGX ext pg E eqs U safety fr c := by
  obtain ⟨ps, hps⟩ := instKinds_of_holds fr (substOf a) ru.kinds holds
  have hi : (extPres ext pg E eqs U safety fr).inst r a = some (ps, c) := by
    change (match extTable ext pg E eqs U safety r with
      | some ru => ru.instance fr a
      | none => none) = some (ps, c)
    rw [hr]
    exact (instance_iff fr ru a ps c).mpr ⟨len, hps, hc⟩
  have all : ∀ j ∈ ps, DerivGX ext pg E eqs U safety fr j := by
    intro j m
    rcases instKinds_mem fr _ hps j m with ⟨q, mq, iq⟩ | ⟨l, x, p, es, me, -, -⟩
    · exact prem q mq j iq
    · exact absurd me (noEach l x p)
  obtain ⟨gs, given, ds⟩ := derivGX_all all
  exact ⟨gs, given, Derivable.rule hi fun p m _ => ds p m⟩

/-- **A premise is met** at the values: its kind holds, it is not a list premise, and the judgment
it consumes, if any, is derivable from cited terms. -/
def PremOK (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (U : ℕ) (safety : DefinitionSafety)
    (fr : Frame) (σ : Subst ℕ Tm) (pr : Premise) : Prop :=
  KindHolds fr σ pr.kind ∧ (∀ l x p, pr.kind ≠ .each l x p) ∧
    ∀ q, pr.kind = .consume q → ∀ j, q.inst σ = some j → DerivGX ext pg E eqs U safety fr j

/-- **Applying a rule of the table, premise by premise.** -/
theorem derivGX_prems {r : RuleNameX} {ru : Rule} (hr : extTable ext pg E eqs U safety r = some ru)
    {a : List Tm} {c : Tm} (len : a.length = ru.nformals) (hc : ru.concl.inst (substOf a) = some c)
    (ok : ∀ pr ∈ ru.prems, PremOK ext pg E eqs U safety fr (substOf a) pr) :
    DerivGX ext pg E eqs U safety fr c := by
  refine derivGX_rule hr len (fun k mk => ?_) hc (fun l x p mk => ?_) (fun q mq j hj => ?_)
  · obtain ⟨pr, mpr, rfl⟩ := List.mem_map.mp mk
    exact (ok pr mpr).1
  · obtain ⟨pr, mpr, hpr⟩ := List.mem_map.mp mk
    exact (ok pr mpr).2.1 l x p hpr
  · obtain ⟨pr, mpr, hpr⟩ := List.mem_map.mp mq
    exact (ok pr mpr).2.2 q hpr j hj

theorem premOK_judg {σ : Subst ℕ Tm} {p : Pat} {j : Tm} (h : p.inst σ = some j)
    (d : DerivGX ext pg E eqs U safety fr j) : PremOK ext pg E eqs U safety fr σ (.judg p) := by
  refine ⟨?_, fun l x q hk => (by cases hk), fun q hq j' hj' => ?_⟩
  · show (p.inst σ).isSome = true
    rw [h]
    rfl
  · cases hq
    rw [h] at hj'
    cases hj'
    exact d

theorem premOK_open {σ : Subst ℕ Tm} {r b v : Pat} {B V R : Tm} (hb : b.inst σ = some B)
    (hv : v.inst σ = some V) (hr : r.inst σ = some R) (ho : openVal B V = some R) :
    PremOK ext pg E eqs U safety fr σ (.isOpen r b v) :=
  ⟨⟨[B, V], R, by simp [instAll, hb, hv], hr, ho⟩, fun l x q hk => (by cases hk),
    fun q hq => (by cases hq)⟩

/-! ## Side conditions on encodings -/

theorem abstractVal_encX {n : ℕ} {ns : List ℕ} (fresh : n ∉ ns) (e : Expr) :
    abstractVal (fvar n) (encX (n :: ns) 0 e) = some (encX ns 1 e) := by
  simp [abstractVal, supported_fvar, supported_encX, abstractT_encX fresh]

theorem openVal_encX (ns : List ℕ) (b v : Expr) :
    openVal (encX ns 1 b) (encX ns 0 v) = some (encX ns 0 (b.inst v)) := by
  simp [openVal, supported_encX, openT_encX]

attribute [local simp] Rule.kinds Premise.kind KindHolds instAll substOf inst_pex inst_pbnd inst_psym
  inst_pv inst_pnum inst_idx eqJ lookupJ levelJ pjd sortP appP lamP piP snocP zeroP succP imaxP
  givenPat snocLetP letP vlookupJ fstepJ

/-! ## Level facts and lookups -/

theorem level_derivGX {l l' : VLevel} (h : l.WF U ∧ l'.WF U ∧ l ≈ l') :
    DerivGX ext pg E eqs U safety fr (levelT (encL l) (encL l')) := by
  refine derivGX_rule (r := .level l l') (ru := levelRule l l') (a := []) ?_ rfl
    (by simp [levelRule]) ?_ (by simp [levelRule]) (by simp [levelRule])
  · simp [extTable, h]
  · simp only [levelRule]
    exact inst_levelJ_of (inst_levelPat _ l) (inst_levelPat _ l')

theorem levelZero_derivGX (hext : ext = true) {l : VLevel} (h : l ≈ .zero) :
    DerivGX ext pg E eqs U safety fr (levelZeroT (encL l)) := by
  refine derivGX_rule (r := .levelZero l) (ru := levelZeroRule l) (a := []) ?_ rfl
    (by simp [levelZeroRule]) ?_ (by simp [levelZeroRule]) (by simp [levelZeroRule])
  · simp [extTable, hext, h]
  · simp only [levelZeroRule]
    exact inst_levelZeroJ_of (inst_levelPat _ l)

theorem neverProp_derivGX (hext : ext = true) {l : VLevel} (h : projStructNeverProp pg l) :
    DerivGX ext pg E eqs U safety fr (neverPropT (encL l)) := by
  refine derivGX_rule (r := .neverProp l) (ru := neverPropRule l) (a := []) ?_ rfl
    (by simp [neverPropRule]) ?_ (by simp [neverPropRule]) (by simp [neverPropRule])
  · simp [extTable, hext, (neverPropB_iff pg l).mpr h]
  · simp only [neverPropRule]
    exact inst_neverPropJ_of (inst_levelPat _ l)

theorem cons_of_length_succ {ns : List ℕ} {Γ : List LocalDecl} {d : LocalDecl}
    (len : ns.length = (d :: Γ).length) : ∃ n ns', ns = n :: ns' ∧ ns'.length = Γ.length := by
  cases ns with
  | nil => simp at len
  | cons n ns' => exact ⟨n, ns', rfl, by simpa using len⟩

/-- **A context lookup is derivable.** -/
theorem lookup_derivGX : ∀ {Γ : List LocalDecl} {i : ℕ} {A : Expr}, LocalTyLookup Γ i A →
    ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr
        (LeanCore.lookupT (encCtxX ns Γ) (encX ns 0 (.bvar i)) (encX ns 0 A))
  | _, _, _, @LocalTyLookup.zeroC ty Γ, ns, _, len => by
      obtain ⟨n, ns', rfl, -⟩ := cons_of_length_succ len
      have hx : encX (n :: ns') 0 (.bvar 0) = fvar n := by simp [encX, encVar]
      rw [hx, encX_cons_lift]
      refine derivGX_rule (r := .core "lean:lookup.here") (ru := lookupHereRule)
        (a := [encCtxX ns' Γ, fvar n, encX ns' 0 ty]) rfl rfl (by simp [lookupHereRule])
        (by simp [lookupHereRule, encCtxX, LeanCore.lookupT, snocT, jd]) (by simp [lookupHereRule]) ?_
      intro q mq j iq
      simp [lookupHereRule] at mq
      subst mq
      simp at iq
      subst iq
      exact derivGX_given _
  | _, _, _, @LocalTyLookup.zeroL ty val Γ, ns, _, len => by
      obtain ⟨n, ns', rfl, -⟩ := cons_of_length_succ len
      have hx : encX (n :: ns') 0 (.bvar 0) = fvar n := by simp [encX, encVar]
      rw [hx, encX_cons_lift]
      refine derivGX_rule (r := .core "lean:lookup.here-let") (ru := lookupHereLetRule)
        (a := [encCtxX ns' Γ, fvar n, encX ns' 0 ty, encX ns' 0 val]) rfl rfl
        (by simp [lookupHereLetRule])
        (by simp [lookupHereLetRule, encCtxX, LeanCore.lookupT, snocLetT, jd])
        (by simp [lookupHereLetRule]) ?_
      intro q mq j iq
      simp [lookupHereLetRule] at mq
      subst mq
      simp at iq
      subst iq
      exact derivGX_given _
  | _, _, _, @LocalTyLookup.succ d Γ k ty look, ns, nodup, len => by
      obtain ⟨m, ns', rfl, len'⟩ := cons_of_length_succ len
      have ih := lookup_derivGX look ns' nodup.of_cons len'
      rw [encX_bvar_succ, encX_cons_lift]
      cases d with
      | cdecl B =>
          refine derivGX_rule (r := .core "lean:lookup.there") (ru := lookupThereRule)
            (a := [encCtxX ns' Γ, encX ns' 0 (.bvar k), encX ns' 0 ty, fvar m, encX ns' 0 B]) rfl rfl
            (by simp [lookupThereRule]) (by simp [lookupThereRule, encCtxX, LeanCore.lookupT, snocT, jd])
            (by simp [lookupThereRule]) ?_
          intro q mq j iq
          simp [lookupThereRule] at mq
          rcases mq with rfl | rfl <;> simp at iq <;> subst iq
          · exact ih
          · exact derivGX_given _
      | ldecl B W =>
          refine derivGX_rule (r := .core "lean:lookup.there-let") (ru := lookupThereLetRule)
            (a := [encCtxX ns' Γ, encX ns' 0 (.bvar k), encX ns' 0 ty, fvar m, encX ns' 0 B,
              encX ns' 0 W]) rfl rfl
            (by simp [lookupThereLetRule])
            (by simp [lookupThereLetRule, encCtxX, LeanCore.lookupT, snocLetT, jd])
            (by simp [lookupThereLetRule]) ?_
          intro q mq j iq
          simp [lookupThereLetRule] at mq
          rcases mq with rfl | rfl <;> simp at iq <;> subst iq
          · exact ih
          · exact derivGX_given _

/-- **A `let` variable's value is derivable.** -/
theorem vlookup_derivGX (hext : ext = true) : ∀ {Γ : List LocalDecl} {i : ℕ} {v A : Expr},
    LocalValLookup Γ i v A → ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr
        (vlookupT (encCtxX ns Γ) (encX ns 0 (.bvar i)) (encX ns 0 v) (encX ns 0 A))
  | _, _, _, _, @LocalValLookup.zero ty val Γ, ns, _, len => by
      obtain ⟨n, ns', rfl, -⟩ := cons_of_length_succ len
      have hx : encX (n :: ns') 0 (.bvar 0) = fvar n := by simp [encX, encVar]
      rw [hx, encX_cons_lift, encX_cons_lift]
      subst hext
      refine derivGX_rule (r := .core "lean:vlookup.here") (ru := vlookupHereRule)
        (a := [encCtxX ns' Γ, fvar n, encX ns' 0 ty, encX ns' 0 val]) rfl rfl
        (by simp [vlookupHereRule]) (by simp [vlookupHereRule, encCtxX, vlookupT, snocLetT, jd])
        (by simp [vlookupHereRule]) ?_
      intro q mq j iq
      simp [vlookupHereRule] at mq
      subst mq
      simp at iq
      subst iq
      exact derivGX_given _
  | _, _, _, _, @LocalValLookup.succ d Γ k val ty look, ns, nodup, len => by
      obtain ⟨m, ns', rfl, len'⟩ := cons_of_length_succ len
      have ih := vlookup_derivGX hext look ns' nodup.of_cons len'
      rw [encX_bvar_succ, encX_cons_lift, encX_cons_lift]
      subst hext
      cases d with
      | cdecl B =>
          refine derivGX_rule (r := .core "lean:vlookup.there") (ru := vlookupThereRule)
            (a := [encCtxX ns' Γ, encX ns' 0 (.bvar k), encX ns' 0 val, encX ns' 0 ty, fvar m,
              encX ns' 0 B]) rfl rfl
            (by simp [vlookupThereRule]) (by simp [vlookupThereRule, encCtxX, vlookupT, snocT, jd])
            (by simp [vlookupThereRule]) ?_
          intro q mq j iq
          simp [vlookupThereRule] at mq
          rcases mq with rfl | rfl <;> simp at iq <;> subst iq
          · exact ih
          · exact derivGX_given _
      | ldecl B W =>
          refine derivGX_rule (r := .core "lean:vlookup.there-let") (ru := vlookupThereLetRule)
            (a := [encCtxX ns' Γ, encX ns' 0 (.bvar k), encX ns' 0 val, encX ns' 0 ty, fvar m,
              encX ns' 0 B, encX ns' 0 W]) rfl rfl
            (by simp [vlookupThereLetRule]) (by simp [vlookupThereLetRule, encCtxX, vlookupT, snocLetT, jd])
            (by simp [vlookupThereLetRule]) ?_
          intro q mq j iq
          simp [vlookupThereLetRule] at mq
          rcases mq with rfl | rfl <;> simp at iq <;> subst iq
          · exact ih
          · exact derivGX_given _

/-! ## The environment's rules -/

/-- **A constant at levels is derivable.** -/
theorem const_derivGX (closed : Spec.EnvClosed E eqs) {c : Name} {ci : ConstInfo}
    {ls ls' : List VLevel} (hci : E.lookup c = some ci) (hal : constAllowed safety ci)
    (hwf : ci.type.LevelWF ci.uvars) (wls : ∀ l ∈ ls, l.WF U) (wls' : ∀ l ∈ ls', l.WF U)
    (lls : ls.length = ci.uvars) (heq : List.Forall₂ (· ≈ ·) ls ls') (ns : List ℕ)
    (Γ : List LocalDecl) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.const c ls) (.const c ls') (ci.type.instL ls)) := by
  have las : (ls.map encL).length = ci.uvars := by simpa using lls
  have lbs : (ls'.map encL).length = ci.uvars := by simpa [← heq.length_eq] using lls
  obtain ⟨σ0, σa, σb⟩ := substOf_levels (g := encCtxX ns Γ) (as := ls.map encL) (bs := ls'.map encL)
  rw [las] at σb
  have args : LevelArgs (substOf (encCtxX ns Γ :: (ls.map encL ++ ls'.map encL))) 1 ls :=
    levelArgs_of_map (fun i hi => σa i (by simpa using hi))
  have fa := inst_formals_of las (fun i hi => σa i (by rw [las]; exact hi))
  have fb := inst_formals_of lbs (fun i hi => σb i (by rw [lbs]; exact hi))
  have ht := inst_patX args ns ci.type 0 (closed.type_closed hci)
  rw [lls] at ht
  refine derivGX_rule (r := .const c) (ru := constRuleX c ci.uvars ci.type)
    (a := encCtxX ns Γ :: (ls.map encL ++ ls'.map encL))
    (by simp [extTable, constRuleOf, hci, (constAllowedB_iff _ _).mpr hal, hwf])
    (by simp [constRuleX, las, lbs]; omega) ?_ ?_ ?_ ?_
  · intro k mk
    simp only [constRuleX, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
      List.mem_map, List.mem_range, Function.comp_def] at mk
    rcases mk with rfl | ⟨i, hi, rfl⟩
    · simp [KindHolds, givenPat, pjd, inst_pex, inst_psym, inst_pv]
    · have h1 := σa i (by rw [las]; exact hi)
      have h2 := σb i (by rw [lbs]; exact hi)
      simp only [KindHolds]
      rw [inst_levelJ_of (by rw [inst_pv]; exact h1.trans (List.getElem?_eq_getElem (by omega)))
        (by rw [inst_pv]; exact h2.trans (List.getElem?_eq_getElem (by omega)))]
      rfl
  · simp only [constRuleX]
    exact inst_eqJ_of (by rw [inst_pv, σ0]) (inst_constP_of fa) (inst_constP_of fb) ht
  · intro l x p m
    simp [constRuleX] at m
  · intro q mq j iq
    simp only [constRuleX, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
      List.mem_map, List.mem_range, Function.comp_def, Kind.consume.injEq] at mq
    rcases mq with rfl | ⟨i, hi, rfl⟩
    · simp [givenPat, pjd, inst_pex, inst_psym, inst_pv] at iq
      subst iq
      exact derivGX_given _
    · have hil : i < ls.length := by omega
      have hil' : i < ls'.length := by rw [← heq.length_eq]; exact hil
      have h1 := σa i (by rw [las]; exact hi)
      have h2 := σb i (by rw [lbs]; exact hi)
      rw [inst_levelJ_of (L := encL ls[i]) (L' := encL ls'[i])
        (by rw [inst_pv, h1]; simp [hil]) (by rw [inst_pv, h2]; simp [hil'])] at iq
      cases iq
      exact level_derivGX ⟨wls _ (List.getElem_mem hil), wls' _ (List.getElem_mem hil'),
        heq.get hil hil'⟩

/-- **An equation of the table at levels is derivable.** -/
theorem eqn_derivGX {r : RuleNameX} {k : ℕ} {lhs rhs ty : Expr}
    (hr : extTable ext pg E eqs U safety r = some (eqnRule k lhs rhs ty))
    (cl : lhs.ClosedN 0) (cr : rhs.ClosedN 0) (ct : ty.ClosedN 0) {ls : List VLevel}
    (wls : ∀ l ∈ ls, l.WF U) (lls : ls.length = k) (ns : List ℕ) (Γ : List LocalDecl) :
    DerivGX ext pg E eqs U safety fr (eqT (encCtxX ns Γ) (encX ns 0 (lhs.instL ls))
      (encX ns 0 (rhs.instL ls)) (encX ns 0 (ty.instL ls))) := by
  have las : (ls.map encL).length = k := by simpa using lls
  obtain ⟨σ0, σa, -⟩ := substOf_levels (g := encCtxX ns Γ) (as := ls.map encL) (bs := [])
  simp only [List.append_nil] at σ0 σa
  have args : LevelArgs (substOf (encCtxX ns Γ :: ls.map encL)) 1 ls :=
    levelArgs_of_map (fun i hi => σa i (by simpa using hi))
  have hl := inst_patX args ns lhs 0 cl
  have hr' := inst_patX args ns rhs 0 cr
  have ht := inst_patX args ns ty 0 ct
  rw [lls] at hl hr' ht
  refine derivGX_rule hr (a := encCtxX ns Γ :: ls.map encL) (by simp [eqnRule, las]) ?_ ?_ ?_ ?_
  · intro k' mk
    simp only [eqnRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
      List.mem_map, List.mem_range, Function.comp_def] at mk
    rcases mk with rfl | ⟨i, hi, rfl⟩
    · simp [KindHolds, givenPat, pjd, inst_pex, inst_psym, inst_pv]
    · have h1 := σa i (by rw [las]; exact hi)
      simp only [KindHolds]
      rw [inst_levelJ_of (by rw [inst_pv]; exact h1.trans (List.getElem?_eq_getElem (by omega)))
        (by rw [inst_pv]; exact h1.trans (List.getElem?_eq_getElem (by omega)))]
      rfl
  · simp only [eqnRule]
    exact inst_eqJ_of (by rw [inst_pv, σ0]) hl hr' ht
  · intro l x p m
    simp [eqnRule] at m
  · intro q mq j iq
    simp only [eqnRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
      List.mem_map, List.mem_range, Function.comp_def, Kind.consume.injEq] at mq
    rcases mq with rfl | ⟨i, hi, rfl⟩
    · simp [givenPat, pjd, inst_pex, inst_psym, inst_pv] at iq
      subst iq
      exact derivGX_given _
    · have hil : i < ls.length := by omega
      have h1 := σa i (by rw [las]; exact hi)
      rw [inst_levelJ_of (L := encL ls[i]) (L' := encL ls[i])
        (by rw [inst_pv, h1]; simp [hil]) (by rw [inst_pv, h1]; simp [hil])] at iq
      cases iq
      have w := wls _ (List.getElem_mem hil)
      exact level_derivGX ⟨w, w, rfl⟩

/-- **An unfolding is derivable.** -/
theorem delta_derivGX (closed : Spec.EnvClosed E eqs) {c : Name} {ci : ConstInfo} {val : Expr}
    {ls : List VLevel} (hci : E.lookup c = some ci) (hal : constAllowed safety ci)
    (hval : ci.deltaValue? = some val) (hwf : ci.type.LevelWF ci.uvars)
    (hvwf : val.LevelWF ci.uvars) (wls : ∀ l ∈ ls, l.WF U) (lls : ls.length = ci.uvars)
    (ns : List ℕ) (Γ : List LocalDecl) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.const c ls) (val.instL ls) (ci.type.instL ls)) := by
  have hr : extTable ext pg E eqs U safety (.delta c) =
      some (eqnRule ci.uvars (.const c (VLevel.params ci.uvars)) val ci.type) := by
    simp [extTable, deltaRuleOf, hci, hval, (constAllowedB_iff _ _).mpr hal, hwf, hvwf]
  have d := eqn_derivGX (fr := fr) hr trivial (closed.value_closed hci hval) (closed.type_closed hci)
    wls lls ns Γ
  have hl : (Expr.const c (VLevel.params ci.uvars)).instL ls = .const c ls := by
    simp only [Expr.instL, VLevel.inst_map_id lls]
  rw [hl] at d
  exact d

/-- **An equation of the environment is derivable.** -/
theorem extra_derivGX (closed : Spec.EnvClosed E eqs) {df : Equation} {ls : List VLevel}
    (hdf : eqs df) (hal : eqAllowed safety df) (hl : df.lhs.LevelWF df.uvars)
    (hr : df.rhs.LevelWF df.uvars) (ht : df.type.LevelWF df.uvars) (wls : ∀ l ∈ ls, l.WF U)
    (lls : ls.length = df.uvars) (ns : List ℕ) (Γ : List LocalDecl) :
    DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)) := by
  obtain ⟨cl, cr, ct⟩ := closed.eqn_closed hdf
  exact eqn_derivGX (r := .extra df) (by simp [extTable, hdf, hal, hl, hr, ht]) cl cr ct wls lls
    ns Γ

/-! ## `let` -/

/-- **A `let` is derivable** from its type, its value and its body. -/
theorem let_derivGX (hext : ext = true) {Γ : List LocalDecl} {A A' : Expr} {u : VLevel}
    {v v' b b' B : Expr}
    (ih₁ : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr (encEqX ns Γ A A' (.sort u)))
    (ih₂ : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr (encEqX ns Γ v v' A))
    (ih₃ : ∀ ns : List ℕ, ns.Nodup → ns.length = (LocalDecl.ldecl A v :: Γ).length →
      DerivGX ext pg E eqs U safety fr (encEqX ns (.ldecl A v :: Γ) b b' B))
    (ns : List ℕ) (nodup : ns.Nodup) (len : ns.length = Γ.length) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.letE A v b) (.letE A' v' b') (B.inst v)) := by
  subst hext
  have fresh := freshName_not_mem ns
  set n := freshName ns
  have ih₃' := ih₃ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
  refine derivGX_rule (r := .core "lean:let") (ru := letRule)
    (a := [encCtxX ns Γ, encX ns 0 A, encX ns 0 A', encL u, encX ns 0 v, encX ns 0 v', fvar n,
      encX (n :: ns) 0 b, encX (n :: ns) 0 b', encX (n :: ns) 0 B, encX ns 1 b, encX ns 1 b',
      encX ns 1 B, encX ns 0 (B.inst v)]) rfl rfl
    (by simp [letRule, atomKind_fvar, absent_encCtxX Γ fresh, abstractVal_encX fresh, openVal_encX])
    (by simp [letRule, encEqX, eqT, jd, encX, letT]) (by simp [letRule]) ?_
  intro q mq j iq
  simp [letRule] at mq
  rcases mq with rfl | rfl | rfl <;> simp at iq <;> subst iq
  · simpa [encEqX, eqT, jd, encX, sortT] using ih₁ ns nodup len
  · exact ih₂ ns nodup len
  · simpa [encEqX, encCtxX, eqT, jd, snocLetT] using ih₃'

/-- **Zeta is derivable**: a `let` is its body at its value. -/
theorem zeta_derivGX (hext : ext = true) {Γ : List LocalDecl} {A v b B : Expr}
    (ih₁ : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr (encEqX ns Γ v v A))
    (ih₂ : ∀ ns : List ℕ, ns.Nodup → ns.length = (LocalDecl.ldecl A v :: Γ).length →
      DerivGX ext pg E eqs U safety fr (encEqX ns (.ldecl A v :: Γ) b b B))
    (ns : List ℕ) (nodup : ns.Nodup) (len : ns.length = Γ.length) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.letE A v b) (b.inst v) (B.inst v)) := by
  subst hext
  have fresh := freshName_not_mem ns
  set n := freshName ns
  have ih₂' := ih₂ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
  refine derivGX_rule (r := .core "lean:zeta") (ru := zetaRule)
    (a := [encCtxX ns Γ, encX ns 0 v, encX ns 0 A, fvar n, encX (n :: ns) 0 b, encX (n :: ns) 0 B,
      encX ns 1 b, encX ns 1 B, encX ns 0 (b.inst v), encX ns 0 (B.inst v)]) rfl rfl
    (by simp [zetaRule, atomKind_fvar, absent_encCtxX Γ fresh, abstractVal_encX fresh, openVal_encX])
    (by simp [zetaRule, encEqX, eqT, jd, encX, letT]) (by simp [zetaRule]) ?_
  intro q mq j iq
  simp [zetaRule] at mq
  rcases mq with rfl | rfl <;> simp at iq <;> subst iq
  · exact ih₁ ns nodup len
  · simpa [encEqX, encCtxX, eqT, jd, snocLetT] using ih₂'

/-- **A `let` variable is its value.** -/
theorem varZeta_derivGX (hext : ext = true) {Γ : List LocalDecl} {i : ℕ} {val ty : Expr}
    (look : LocalValLookup Γ i val ty) (ns : List ℕ) (nodup : ns.Nodup) (len : ns.length = Γ.length) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.bvar i) val ty) := by
  have hv := vlookup_derivGX (ext := ext) (pg := pg) (E := E) (eqs := eqs) (U := U)
    (safety := safety) (fr := fr) hext look ns nodup len
  subst hext
  refine derivGX_rule (r := .core "lean:var-zeta") (ru := varZetaRule)
    (a := [encCtxX ns Γ, encX ns 0 (.bvar i), encX ns 0 val, encX ns 0 ty]) rfl rfl
    (by simp [varZetaRule]) (by simp [varZetaRule, encEqX, eqT, jd]) (by simp [varZetaRule]) ?_
  intro q mq j iq
  simp [varZetaRule] at mq
  subst mq
  simp at iq
  subst iq
  exact hv

/-! ## Literals -/

/-- **A natural-number literal is its constructor form.** -/
theorem natLit_derivGX (hext : ext = true) (hnat : E.lookup natName = some natInductInfo) (n : ℕ)
    (ns : List ℕ) (Γ : List LocalDecl)
    (ih : DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (natLitToConstructor n) (natLitToConstructor n) (.const natName []))) :
    DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (.lit (.natVal n)) (natLitToConstructor n) (.const natName [])) := by
  have hC := inst_patX_closed (substOf [encCtxX ns Γ]) ns (natLitToConstructor_closed n 0)
    (instL_natLitToConstructor [] n)
  have hN := inst_patX_closed (substOf [encCtxX ns Γ]) ns (e := .const natName []) trivial rfl
  have hg : (pv 0 : Pat).inst (substOf [encCtxX ns Γ]) = some (encCtxX ns Γ) := rfl
  refine derivGX_rule (r := .natLit n) (ru := natLitRule n) (a := [encCtxX ns Γ])
    (by simp [extTable, hext, (natPreludeB_iff E).mpr hnat]) rfl ?_ ?_ (by simp [natLitRule]) ?_
  · intro k mk
    simp only [natLitRule, Rule.kinds, Premise.kind, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at mk
    subst mk
    simp only [KindHolds]
    rw [inst_eqJ_of hg hC hC hN]
    rfl
  · simp only [natLitRule]
    exact inst_eqJ_of hg (inst_litP _ _) hC hN
  · intro q mq j iq
    simp only [natLitRule, Rule.kinds, Premise.kind, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, Kind.consume.injEq] at mq
    subst mq
    rw [inst_eqJ_of hg hC hC hN] at iq
    cases iq
    exact ih

/-- **A string literal is its constructor form.** -/
theorem strLit_derivGX (hext : ext = true)
    (hstr : ∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci) (s : String)
    (ns : List ℕ) (Γ : List LocalDecl)
    (ih : DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (strLitToConstructor s) (strLitToConstructor s) (.const stringName []))) :
    DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (.lit (.strVal s)) (strLitToConstructor s) (.const stringName [])) := by
  have hC := inst_patX_closed (substOf [encCtxX ns Γ]) ns (strLitToConstructor_closed s 0)
    (instL_strLitToConstructor [] s)
  have hN := inst_patX_closed (substOf [encCtxX ns Γ]) ns (e := .const stringName []) trivial rfl
  have hg : (pv 0 : Pat).inst (substOf [encCtxX ns Γ]) = some (encCtxX ns Γ) := rfl
  refine derivGX_rule (r := .strLit s) (ru := strLitRule s) (a := [encCtxX ns Γ])
    (by simp [extTable, hext, (stringDeclaredB_iff safety E).mpr hstr]) rfl ?_ ?_
    (by simp [strLitRule]) ?_
  · intro k mk
    simp only [strLitRule, Rule.kinds, Premise.kind, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at mk
    subst mk
    simp only [KindHolds]
    rw [inst_eqJ_of hg hC hC hN]
    rfl
  · simp only [strLitRule]
    exact inst_eqJ_of hg (inst_litP _ _) hC hN
  · intro q mq j iq
    simp only [strLitRule, Rule.kinds, Premise.kind, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, Kind.consume.injEq] at mq
    subst mq
    rw [inst_eqJ_of hg hC hC hN] at iq
    cases iq
    exact ih

/-! ## Steps past a field, projection reduction and structure eta -/

/-- **A step past a field is derivable** from its typed product and, when the rest of the telescope
mentions the field, from the field's type being a proposition. -/
theorem fstep_derivGX (hext : ext = true) {Γ : List LocalDecl} {r d b : Expr} {l : VLevel}
    (ns : List ℕ) (h₁ : DerivGX ext pg E eqs U safety fr (encEqX ns Γ r (.forallE d b) (.sort l)))
    (h₂ : b.hasLooseBVar 0 = true →
      DerivGX ext pg E eqs U safety fr (encEqX ns Γ d d (.sort .zero))) :
    DerivGX ext pg E eqs U safety fr
      (fstepT (encCtxX ns Γ) (encX ns 0 r) (piT (encX ns 0 d) (encX ns 1 b)) (encL l)) := by
  subst hext
  cases hb : b.hasLooseBVar 0 with
  | false =>
      refine derivGX_rule (r := .core "lean:fstep.free") (ru := fstepFreeRule)
        (a := [encCtxX ns Γ, encX ns 0 r, encX ns 0 d, encX ns 1 b, encL l]) rfl rfl ?_
        (by simp [fstepFreeRule, fstepT, jd, piT]) (by simp [fstepFreeRule]) ?_
      · simp [fstepFreeRule, absentOk, occursIn_idx, freeAt_encX ns b 1 0 (by omega), hb]
      · intro q mq j iq
        simp [fstepFreeRule] at mq
        subst mq
        simp at iq
        subst iq
        simpa [encEqX, eqT, jd, encX, piT, sortT] using h₁
  | true =>
      refine derivGX_rule (r := .core "lean:fstep.prop") (ru := fstepPropRule)
        (a := [encCtxX ns Γ, encX ns 0 r, encX ns 0 d, encX ns 1 b, encL l]) rfl rfl
        (by simp [fstepPropRule]) (by simp [fstepPropRule, fstepT, jd, piT]) (by simp [fstepPropRule]) ?_
      intro q mq j iq
      simp [fstepPropRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, eqT, jd, encX, piT, sortT] using h₁
      · simpa [encEqX, eqT, jd, encX, sortT, encL] using h₂ hb

/-- **Projection reduction is derivable.** -/
theorem projBeta_derivGX (hext : ext = true) {tn : Name} {indU : ℕ} {indTy : Expr} {nP nI nN : ℕ}
    {allNms : List Name} {isRec isRefl uInd : Bool} {ctorNm : Name} {ctorU : ℕ} {ctorTy : Expr}
    {nF : ℕ} {uCtor : Bool} {i : ℕ} {ls : List VLevel} {args : List Expr} {fieldTy val : Expr}
    (htn : E.lookup tn = some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor)) (hi : i < nF)
    (hlen : args.length = nP + nF) (hget : args[nP + i]? = some val) (ns : List ℕ)
    (Γ : List LocalDecl)
    (ih₁ : DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.proj tn i ((Expr.const ctorNm ls).appN args))
      (.proj tn i ((Expr.const ctorNm ls).appN args)) fieldTy))
    (ih₂ : DerivGX ext pg E eqs U safety fr (encEqX ns Γ val val fieldTy)) :
    DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (.proj tn i ((Expr.const ctorNm ls).appN args)) val fieldTy) := by
  have hr : extTable ext pg E eqs U safety (.projBeta tn i) = some (projBetaRule tn ctorNm nP nF i) := by
    simp [extTable, hext, projBetaRuleOf, htn, hctor, hi]
  obtain ⟨vals, hvals⟩ : ∃ vals : List Tm, vals =
      encCtxX ns Γ :: ex (ls.map encL) :: (args.map (encX ns 0) ++ [encX ns 0 fieldTy]) := ⟨_, rfl⟩
  have hlv : vals.length = (projBetaRule tn ctorNm nP nF i).nformals := by
    simp [hvals, projBetaRule, hlen]
  have h0 : (pv 0 : Pat).inst (substOf vals) = some (encCtxX ns Γ) := by
    simp [hvals, inst_pv, substOf]
  have h1 : (pv 1 : Pat).inst (substOf vals) = some (ex (ls.map encL)) := by
    simp [hvals, inst_pv, substOf]
  have h2 : ∀ j, j < nP + nF + 1 →
      (pv (2 + j) : Pat).inst (substOf vals) = (args.map (encX ns 0) ++ [encX ns 0 fieldTy])[j]? := by
    intro j _
    simp only [hvals, inst_pv, substOf]
    rw [show 2 + j = j + 1 + 1 by omega]
    rfl
  have hargs : ((List.range (nP + nF)).map (fun j => pv (2 + j))).mapM (TreePat.inst (substOf vals)) =
      some (args.map (encX ns 0)) := by
    refine inst_formals_of (by simp [hlen]) (fun j hj => ?_)
    have := h2 j (by omega)
    rw [inst_pv] at this
    rw [this, List.getElem?_append_left (by simp; omega)]
  have hred : (projP (nameP tn) i (ctorAppP ctorNm (nP + nF))).inst (substOf vals) =
      some (encX ns 0 (.proj tn i ((Expr.const ctorNm ls).appN args))) := by
    rw [show encX ns 0 (.proj tn i ((Expr.const ctorNm ls).appN args)) =
        projT (encName tn) i (appsT (ex [sym "lean:const", encName ctorNm, ex (ls.map encL)])
          (args.map (encX ns 0))) by simp [encX, encX_appN, constT]]
    exact inst_projP_of i (inst_nameP _ tn) (inst_appsP (inst_constLP_of h1) hargs)
  have hA : (pv (2 + (nP + i)) : Pat).inst (substOf vals) = some (encX ns 0 val) := by
    rw [h2 _ (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_map, hget]
    rfl
  have hF : (pv (2 + (nP + nF)) : Pat).inst (substOf vals) = some (encX ns 0 fieldTy) := by
    rw [h2 _ (by omega), List.getElem?_append_right (by simp; omega)]
    simp [hlen]
  refine derivGX_prems hr hlv (by simp only [projBetaRule]; exact inst_eqJ_of h0 hred hA hF) ?_
  intro pr mpr
  simp only [projBetaRule, List.mem_cons, List.not_mem_nil, or_false] at mpr
  rcases mpr with rfl | rfl
  · exact premOK_judg (inst_eqJ_of h0 hred hred hF) ih₁
  · exact premOK_judg (inst_eqJ_of h0 hA hA hF) ih₂

/-- **Structure eta is derivable.** -/
theorem structEta_derivGX (hext : ext = true) {tn : Name} {indU : ℕ} {indTy : Expr} {nP nN : ℕ}
    {allNms : List Name} {isRefl uInd : Bool} {ctorNm : Name} {ctorU : ℕ} {ctorTy : Expr} {nF : ℕ}
    {uCtor : Bool} {ls : List VLevel} {params : List Expr} {e : Expr}
    (htn : E.lookup tn = some (.inductInfo tn indU indTy nP 0 nN allNms [ctorNm] false isRefl uInd))
    (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor))
    (hlen : params.length = nP) (ns : List ℕ) (Γ : List LocalDecl)
    (ih₁ : DerivGX ext pg E eqs U safety fr (encEqX ns Γ e e ((Expr.const tn ls).appN params)))
    (ih₂ : DerivGX ext pg E eqs U safety fr (encEqX ns Γ
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
      ((Expr.const tn ls).appN params))) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ e
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
      ((Expr.const tn ls).appN params)) := by
  have hr : extTable ext pg E eqs U safety (.structEta tn) = some (structEtaRule tn ctorNm nP nF) := by
    simp [extTable, hext, structEtaRuleOf, htn, hctor]
  obtain ⟨vals, hvals⟩ : ∃ vals : List Tm, vals =
      encCtxX ns Γ :: encX ns 0 e :: ex (ls.map encL) :: params.map (encX ns 0) := ⟨_, rfl⟩
  have hlv : vals.length = (structEtaRule tn ctorNm nP nF).nformals := by
    simp [hvals, structEtaRule, hlen]
  have h0 : (pv 0 : Pat).inst (substOf vals) = some (encCtxX ns Γ) := by
    simp [hvals, inst_pv, substOf]
  have h1 : (pv 1 : Pat).inst (substOf vals) = some (encX ns 0 e) := by
    simp [hvals, inst_pv, substOf]
  have h2 : (pv 2 : Pat).inst (substOf vals) = some (ex (ls.map encL)) := by
    simp [hvals, inst_pv, substOf]
  have hps : ((List.range nP).map (fun j => pv (3 + j))).mapM (TreePat.inst (substOf vals)) =
      some (params.map (encX ns 0)) := by
    refine inst_formals_of (by simp [hlen]) (fun j hj => ?_)
    simp only [hvals, substOf]
    rw [show 3 + j = j + 1 + 1 + 1 by omega]
    rfl
  have hprojs : ((List.range nF).map (fun j => projP (nameP tn) j (pv 1))).mapM
      (TreePat.inst (substOf vals)) =
      some ((List.range nF).map (fun j => projT (encName tn) j (encX ns 0 e))) :=
    inst_mapM_range (fun j _ => inst_projP_of j (inst_nameP _ tn) h1)
  have hT : (etaTyP tn nP).inst (substOf vals) = some (encX ns 0 ((Expr.const tn ls).appN params)) := by
    rw [encX_appN]
    exact inst_appsP (inst_constLP_of h2) hps
  have hK : (etaCtorP tn ctorNm nP nF).inst (substOf vals) = some (encX ns 0
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))) := by
    rw [encX_appN, List.map_append, List.map_map]
    exact inst_appsP (inst_constLP_of h2) (inst_mapM_append hps hprojs)
  refine derivGX_prems hr hlv (by simp only [structEtaRule]; exact inst_eqJ_of h0 h1 hK hT) ?_
  intro pr mpr
  simp only [structEtaRule, List.mem_cons, List.not_mem_nil, or_false] at mpr
  rcases mpr with rfl | rfl
  · exact premOK_judg (inst_eqJ_of h0 h1 h1 hT) ih₁
  · exact premOK_judg (inst_eqJ_of h0 hK hK hT) ih₂

/-! ## Projections -/

theorem getD_of_lt {α : Type} {l : List α} {n : ℕ} {d : α} (hn : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rfl

/-- The value of formal `k` of a projection rule over `b` head formals and `N` steps: the head; the
structure's sort and the two structures; each step's domain, body, level and the type after it; the
field's type, the last body, the last level and the field's sort. -/
def projVal (b N : ℕ) (head : ℕ → Tm) (sL S₁ S₂ : Tm) (D B L R : ℕ → Tm) (F FB FL FF : Tm)
    (k : ℕ) : Tm :=
  if k < b then head k
  else if k = b then sL
  else if k = b + 1 then S₁
  else if k = b + 2 then S₂
  else if k < projFin b N then
    (if (k - (b + 3)) % 4 = 0 then D ((k - (b + 3)) / 4)
    else if (k - (b + 3)) % 4 = 1 then B ((k - (b + 3)) / 4)
    else if (k - (b + 3)) % 4 = 2 then L ((k - (b + 3)) / 4)
    else R ((k - (b + 3)) / 4))
  else if k = projFin b N then F
  else if k = projFin b N + 1 then FB
  else if k = projFin b N + 2 then FL
  else FF

section ProjVal

variable {b N : ℕ} {head : ℕ → Tm} {sL S₁ S₂ : Tm} {D B L R : ℕ → Tm} {F FB FL FF : Tm}

theorem projVal_head {k : ℕ} (hk : k < b) :
    projVal b N head sL S₁ S₂ D B L R F FB FL FF k = head k := by
  simp [projVal, hk]

theorem projVal_mid :
    projVal b N head sL S₁ S₂ D B L R F FB FL FF b = sL ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (b + 1) = S₁ ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (b + 2) = S₂ := by
  have e1 : ¬ (b + 1 < b) := by omega
  have e3 : ¬ (b + 2 < b) := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [projVal]
  · simp [projVal, e1]
  · simp [projVal, e3]

/-- The step region, at the offset `4 t + r` past the structures. -/
theorem projVal_stepAt {t r : ℕ} (ht : t < N) (hr : r < 4) :
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (b + 3 + (4 * t + r)) =
      (if r = 0 then D t else if r = 1 then B t else if r = 2 then L t else R t) := by
  have hpf : projFin b N = b + 3 + 4 * N := rfl
  have e1 : ¬ (b + 3 + (4 * t + r) < b) := by omega
  have e2 : b + 3 + (4 * t + r) ≠ b := by omega
  have e3 : b + 3 + (4 * t + r) ≠ b + 1 := by omega
  have e4 : b + 3 + (4 * t + r) ≠ b + 2 := by omega
  have e5 : b + 3 + (4 * t + r) < projFin b N := by omega
  have e6 : (b + 3 + (4 * t + r) - (b + 3)) % 4 = r := by omega
  have e7 : (b + 3 + (4 * t + r) - (b + 3)) / 4 = t := by omega
  simp only [projVal, e1, e2, e3, e4, e5, e6, e7, ↓reduceIte]

theorem projVal_step {t : ℕ} (ht : t < N) :
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (stepD b t) = D t ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (stepB b t) = B t ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (stepL b t) = L t ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (stepR b t) = R t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show stepD b t = b + 3 + (4 * t + 0) by simp only [stepD]; omega,
      projVal_stepAt ht (by omega)]
    simp
  · rw [show stepB b t = b + 3 + (4 * t + 1) by simp only [stepB]; omega,
      projVal_stepAt ht (by omega)]
    simp
  · rw [show stepL b t = b + 3 + (4 * t + 2) by simp only [stepL]; omega,
      projVal_stepAt ht (by omega)]
    simp
  · rw [show stepR b t = b + 3 + (4 * t + 3) by simp only [stepR]; omega,
      projVal_stepAt ht (by omega)]
    simp

/-- The last region, at the offset `j` past the steps. -/
theorem projVal_finAt {j : ℕ} (hj : j < 4) :
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (projFin b N + j) =
      (if j = 0 then F else if j = 1 then FB else if j = 2 then FL else FF) := by
  have hpf : b + 3 ≤ projFin b N := by simp only [projFin]; omega
  have e0 : ¬ (projFin b N + j < b) := by omega
  have e1 : ¬ (projFin b N + j = b) := by omega
  have e2 : ¬ (projFin b N + j = b + 1) := by omega
  have e3 : ¬ (projFin b N + j = b + 2) := by omega
  have e4 : ¬ (projFin b N + j < projFin b N) := by omega
  have e5 : (projFin b N + j = projFin b N) ↔ j = 0 := by omega
  have e6 : (projFin b N + j = projFin b N + 1) ↔ j = 1 := by omega
  have e7 : (projFin b N + j = projFin b N + 2) ↔ j = 2 := by omega
  unfold projVal
  rw [ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4]
  simp only [e5, e6, e7]

theorem projVal_fin :
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (projFin b N) = F ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (projFin b N + 1) = FB ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (projFin b N + 2) = FL ∧
    projVal b N head sL S₁ S₂ D B L R F FB FL FF (projFin b N + 3) = FF := by
  have h0 := projVal_finAt (head := head) (sL := sL) (S₁ := S₁) (S₂ := S₂) (D := D) (B := B)
    (L := L) (R := R) (F := F) (FB := FB) (FL := FL) (FF := FF) (b := b) (N := N) (j := 0) (by omega)
  have h1 := projVal_finAt (head := head) (sL := sL) (S₁ := S₁) (S₂ := S₂) (D := D) (B := B)
    (L := L) (R := R) (F := F) (FB := FB) (FL := FL) (FF := FF) (b := b) (N := N) (j := 1) (by omega)
  have h2 := projVal_finAt (head := head) (sL := sL) (S₁ := S₁) (S₂ := S₂) (D := D) (B := B)
    (L := L) (R := R) (F := F) (FB := FB) (FL := FL) (FF := FF) (b := b) (N := N) (j := 2) (by omega)
  have h3 := projVal_finAt (head := head) (sL := sL) (S₁ := S₁) (S₂ := S₂) (D := D) (B := B)
    (L := L) (R := R) (F := F) (FB := FB) (FL := FL) (FF := FF) (b := b) (N := N) (j := 3) (by omega)
  simp only [Nat.add_zero, ↓reduceIte, Nat.reduceEqDiff] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

end ProjVal

/-- **A projection is derivable**: its rule's values are read off a derivation of `projDF`, the
guard chosen by the structure's sort. -/
theorem proj_derivGX (closed : Spec.EnvClosed E eqs) (hext : ext = true) {Γ : List LocalDecl}
    {tn : Name} {indU : ℕ} {indTy : Expr} {nP nI nN : ℕ} {allNms : List Name}
    {isRec isRefl uInd : Bool} {ctorNm : Name} {ctorU : ℕ} {ctorTy : Expr} {nF : ℕ} {uCtor : Bool}
    {i : ℕ} {ls : List VLevel} {params indices : List Expr} {s₁ s₂ : Expr}
    {structLvl fieldLvl : VLevel} {fieldTy : Expr} {rTys stepDoms stepBodies : List Expr}
    {stepLvls : List VLevel} {finalLvl : VLevel} {finalBody : Expr}
    (htn : E.lookup tn = some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor)) (hi : i < nF)
    (hpl : params.length = nP) (hil : indices.length = nI) (hlsU : ls.length = indU)
    (hlsC : ls.length = ctorU) (wls : ∀ l ∈ ls, l.WF U) (hwf : ctorTy.LevelWF ctorU)
    (hr0 : rTys[0]? = some (ctorTy.instL ls))
    (hrs : ∀ k : Fin (nP + i), rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
      ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val (.sort .zero))))
    (hallow : projFieldAllowed pg structLvl fieldLvl)
    (ihT : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length → DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ ((Expr.const tn ls).appN (params ++ indices))
        ((Expr.const tn ls).appN (params ++ indices)) (.sort structLvl)))
    (ihS : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length → DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices))))
    (ihsteps : ∀ k : Fin (nP + i), ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr (encEqX ns Γ (rTys.getD k.val (.sort .zero))
        (.forallE (stepDoms.getD k.val (.sort .zero)) (stepBodies.getD k.val (.sort .zero)))
        (.sort (stepLvls.getD k.val .zero))))
    (ihguard : ∀ k : Fin (nP + i), nP ≤ k.val → ¬ projStructNeverProp pg structLvl →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length → DerivGX ext pg E eqs U safety fr
        (encEqX ns Γ (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero))
          (.sort .zero)))
    (ihlast : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length → DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ (rTys.getD (nP + i) (.sort .zero)) (.forallE fieldTy finalBody) (.sort finalLvl)))
    (ihfield : ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length → DerivGX ext pg E eqs U safety fr
      (encEqX ns Γ fieldTy fieldTy (.sort fieldLvl)))
    (ns : List ℕ) (nodup : ns.Nodup) (len : ns.length = Γ.length) :
    DerivGX ext pg E eqs U safety fr (encEqX ns Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy) := by
  obtain rfl : indU = ctorU := hlsU.symm.trans hlsC
  have cl : ctorTy.ClosedN 0 := closed.type_closed hctor
  -- the guard: the structure is ruled out of `Prop`, or every field the rest depends on is checked
  obtain ⟨guarded, hgd⟩ : ∃ g : Bool, g = !neverPropB pg structLvl := ⟨_, rfl⟩
  have gT : guarded = true → ¬ projStructNeverProp pg structLvl := fun h hn => by
    rw [hgd, (neverPropB_iff pg structLvl).mpr hn] at h
    cases h
  have gF : guarded = false → projStructNeverProp pg structLvl := fun h => by
    rw [hgd] at h
    exact (neverPropB_iff pg structLvl).mp (by simpa using h)
  have hr : extTable ext pg E eqs U safety (.proj tn i guarded) =
      some (projRule tn indU nP nI ctorTy i guarded) := by
    simp [extTable, hext, projRuleOf, htn, hctor, hi, hwf]
  -- the values of the formals
  have hb : projBase indU nP nI = 1 + indU + nP + nI := rfl
  have hfin : projFin (projBase indU nP nI) (nP + i) = projBase indU nP nI + 3 + 4 * (nP + i) := rfl
  obtain ⟨head, hhead⟩ : ∃ head : ℕ → Tm, head = fun k =>
      if k = 0 then encCtxX ns Γ
      else if k < 1 + indU then encL (ls.getD (k - 1) .zero)
      else encX ns 0 ((params ++ indices).getD (k - 1 - indU) (.sort .zero)) := ⟨_, rfl⟩
  obtain ⟨val, hval⟩ : ∃ val : ℕ → Tm, val = projVal (projBase indU nP nI) (nP + i) head
      (encL structLvl) (encX ns 0 s₁) (encX ns 0 s₂)
      (fun t => encX ns 0 (stepDoms.getD t (.sort .zero)))
      (fun t => encX ns 1 (stepBodies.getD t (.sort .zero)))
      (fun t => encL (stepLvls.getD t .zero))
      (fun t => encX ns 0 (rTys.getD (t + 1) (.sort .zero)))
      (encX ns 0 fieldTy) (encX ns 1 finalBody) (encL finalLvl) (encL fieldLvl) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : List Tm,
      a = (List.range (projFin (projBase indU nP nI) (nP + i) + 4)).map val := ⟨_, rfl⟩
  have hσ : ∀ k, k < projFin (projBase indU nP nI) (nP + i) + 4 →
      (pv k : Pat).inst (substOf a) = some (val k) := by
    intro k hk
    simp [ha, inst_pv, substOf, List.getElem?_map, List.getElem?_range hk]
  have vh : ∀ k, k < projBase indU nP nI → val k = head k := fun k hk => by
    rw [hval]
    exact projVal_head hk
  have vmid : val (projBase indU nP nI) = encL structLvl ∧
      val (projBase indU nP nI + 1) = encX ns 0 s₁ ∧ val (projBase indU nP nI + 2) = encX ns 0 s₂ := by
    rw [hval]
    exact projVal_mid
  have vstep : ∀ t, t < nP + i →
      val (stepD (projBase indU nP nI) t) = encX ns 0 (stepDoms.getD t (.sort .zero)) ∧
      val (stepB (projBase indU nP nI) t) = encX ns 1 (stepBodies.getD t (.sort .zero)) ∧
      val (stepL (projBase indU nP nI) t) = encL (stepLvls.getD t .zero) ∧
      val (stepR (projBase indU nP nI) t) = encX ns 0 (rTys.getD (t + 1) (.sort .zero)) :=
    fun t ht => by
      rw [hval]
      exact projVal_step ht
  have vfin : val (projFin (projBase indU nP nI) (nP + i)) = encX ns 0 fieldTy ∧
      val (projFin (projBase indU nP nI) (nP + i) + 1) = encX ns 1 finalBody ∧
      val (projFin (projBase indU nP nI) (nP + i) + 2) = encL finalLvl ∧
      val (projFin (projBase indU nP nI) (nP + i) + 3) = encL fieldLvl := by
    rw [hval]
    exact projVal_fin
  -- the formals, as patterns
  have p0 : (pv 0 : Pat).inst (substOf a) = some (encCtxX ns Γ) := by
    rw [hσ 0 (by omega), vh 0 (by omega), hhead]
    simp
  have pL : ∀ j, j < indU → (pv (1 + j) : Pat).inst (substOf a) = some (encL (ls.getD j .zero)) := by
    intro j hj
    rw [hσ _ (by omega), vh _ (by omega), hhead]
    dsimp only
    rw [ite_eq_right (show ¬ (1 + j = 0) by omega), ite_eq_left (show 1 + j < 1 + indU by omega),
      show 1 + j - 1 = j by omega]
  have pA : ∀ j, j < nP + nI → (pv (1 + indU + j) : Pat).inst (substOf a) =
      some (encX ns 0 ((params ++ indices).getD j (.sort .zero))) := by
    intro j hj
    rw [hσ _ (by omega), vh _ (by omega), hhead]
    dsimp only
    rw [ite_eq_right (show ¬ (1 + indU + j = 0) by omega),
      ite_eq_right (show ¬ (1 + indU + j < 1 + indU) by omega),
      show 1 + indU + j - 1 - indU = j by omega]
  have pSL : (pv (projBase indU nP nI) : Pat).inst (substOf a) = some (encL structLvl) := by
    rw [hσ _ (by omega), vmid.1]
  have pS1 : (pv (projBase indU nP nI + 1) : Pat).inst (substOf a) = some (encX ns 0 s₁) := by
    rw [hσ _ (by omega), vmid.2.1]
  have pS2 : (pv (projBase indU nP nI + 2) : Pat).inst (substOf a) = some (encX ns 0 s₂) := by
    rw [hσ _ (by omega), vmid.2.2]
  have pD : ∀ t, t < nP + i → (pv (stepD (projBase indU nP nI) t) : Pat).inst (substOf a) =
      some (encX ns 0 (stepDoms.getD t (.sort .zero))) := fun t ht => by
    rw [hσ _ (by simp only [stepD]; omega), (vstep t ht).1]
  have pB : ∀ t, t < nP + i → (pv (stepB (projBase indU nP nI) t) : Pat).inst (substOf a) =
      some (encX ns 1 (stepBodies.getD t (.sort .zero))) := fun t ht => by
    rw [hσ _ (by simp only [stepB]; omega), (vstep t ht).2.1]
  have pLv : ∀ t, t < nP + i → (pv (stepL (projBase indU nP nI) t) : Pat).inst (substOf a) =
      some (encL (stepLvls.getD t .zero)) := fun t ht => by
    rw [hσ _ (by simp only [stepL]; omega), (vstep t ht).2.2.1]
  have pR : ∀ t, t < nP + i → (pv (stepR (projBase indU nP nI) t) : Pat).inst (substOf a) =
      some (encX ns 0 (rTys.getD (t + 1) (.sort .zero))) := fun t ht => by
    rw [hσ _ (by simp only [stepR]; omega), (vstep t ht).2.2.2]
  have pF0 : (pv (projFin (projBase indU nP nI) (nP + i)) : Pat).inst (substOf a) =
      some (encX ns 0 fieldTy) := by
    rw [hσ _ (by omega), vfin.1]
  have pF1 : (pv (projFin (projBase indU nP nI) (nP + i) + 1) : Pat).inst (substOf a) =
      some (encX ns 1 finalBody) := by
    rw [hσ _ (by omega), vfin.2.1]
  have pF2 : (pv (projFin (projBase indU nP nI) (nP + i) + 2) : Pat).inst (substOf a) =
      some (encL finalLvl) := by
    rw [hσ _ (by omega), vfin.2.2.1]
  have pF3 : (pv (projFin (projBase indU nP nI) (nP + i) + 3) : Pat).inst (substOf a) =
      some (encL fieldLvl) := by
    rw [hσ _ (by omega), vfin.2.2.2]
  -- the structure's type
  have args : LevelArgs (substOf a) 1 ls := fun j hj => by
    have := pL j (by omega)
    rw [inst_pv] at this
    rw [this, getD_of_lt hj]
  have hLS : (projLevelsP indU).mapM (TreePat.inst (substOf a)) = some (ls.map encL) := by
    refine inst_formals_of (by simp [hlsU]) (fun j hj => ?_)
    have := pL j hj
    rw [inst_pv] at this
    rw [this, List.getElem?_map, List.getElem?_eq_getElem (by omega), getD_of_lt (by omega)]
    rfl
  have hARGS : (projArgsP indU (nP + nI)).mapM (TreePat.inst (substOf a)) =
      some ((params ++ indices).map (encX ns 0)) := by
    refine inst_formals_of (by simp [hpl, hil]) (fun j hj => ?_)
    have := pA j hj
    rw [inst_pv] at this
    rw [this, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega),
      getD_of_lt (by simp; omega)]
    rfl
  have hT : (projTyP tn indU nP nI).inst (substOf a) =
      some (encX ns 0 ((Expr.const tn ls).appN (params ++ indices))) := by
    rw [encX_appN]
    exact inst_appsP (inst_constP_of hLS) hARGS
  -- the types before the steps
  have hRt : ∀ t, t ≤ nP + i → (stepRP indU (projBase indU nP nI) ctorTy t).inst (substOf a) =
      some (encX ns 0 (rTys.getD t (.sort .zero))) := by
    intro t ht
    cases t with
    | zero =>
        have h0r : rTys.getD 0 (.sort .zero) = ctorTy.instL ls := by
          simp [List.getD_eq_getElem?_getD, hr0]
        rw [h0r]
        have := inst_patX args ns ctorTy 0 cl
        rw [hlsU] at this
        exact this
    | succ t => exact pR t (by omega)
  -- the arguments of the steps
  have hArg : ∀ t, t < nP + i → (stepArgP tn indU nP (projBase indU nP nI) t).inst (substOf a) =
      some (encX ns 0 ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD t
        (.sort .zero))) := by
    intro t ht
    by_cases htp : t < nP
    · simp only [stepArgP, htp, ↓reduceIte]
      rw [pA t (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · simp only [stepArgP, htp, ↓reduceIte]
      rw [inst_projP_of _ (inst_nameP _ tn) pS1, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hpl, List.getElem?_map,
        List.getElem?_range (by omega)]
      rfl
  have hopen : ∀ t, t < nP + i → openVal (encX ns 1 (stepBodies.getD t (.sort .zero)))
      (encX ns 0 ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD t (.sort .zero))) =
      some (encX ns 0 (rTys.getD (t + 1) (.sort .zero))) := by
    intro t ht
    have h := hrs ⟨t, ht⟩
    dsimp only at h
    rw [openVal_encX, List.getD_eq_getElem?_getD (l := rTys), h]
    rfl
  -- the step judgments
  have hstepJ : ∀ t, t < nP + i → PremOK ext pg E eqs U safety fr (substOf a)
      (.judg (stepJ indU nP (projBase indU nP nI) ctorTy guarded t)) := by
    intro t ht
    have hR := hRt t (by omega)
    have hpi := inst_piP_of (pD t ht) (pB t ht)
    have ih₁ := ihsteps ⟨t, ht⟩ ns nodup len
    cases hg : (guarded && decide (nP ≤ t)) with
    | false =>
        have hj : (stepJ indU nP (projBase indU nP nI) ctorTy guarded t).inst (substOf a) =
            some (eqT (encCtxX ns Γ) (encX ns 0 (rTys.getD t (.sort .zero)))
              (piT (encX ns 0 (stepDoms.getD t (.sort .zero)))
                (encX ns 1 (stepBodies.getD t (.sort .zero))))
              (sortT (encL (stepLvls.getD t .zero)))) := by
          simp only [stepJ, hg, Bool.false_eq_true, ↓reduceIte]
          exact inst_eqJ_of p0 hR hpi (inst_sortP_of (pLv t ht))
        exact premOK_judg hj ih₁
    | true =>
        have hj : (stepJ indU nP (projBase indU nP nI) ctorTy guarded t).inst (substOf a) =
            some (fstepT (encCtxX ns Γ) (encX ns 0 (rTys.getD t (.sort .zero)))
              (piT (encX ns 0 (stepDoms.getD t (.sort .zero)))
                (encX ns 1 (stepBodies.getD t (.sort .zero))))
              (encL (stepLvls.getD t .zero))) := by
          simp only [stepJ, hg, ↓reduceIte]
          exact inst_fstepJ_of p0 hR hpi (pLv t ht)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        exact premOK_judg hj (fstep_derivGX hext ns ih₁
          (fun hlb => ihguard ⟨t, ht⟩ hg.2 (gT hg.1) hlb ns nodup len))
  -- the rule
  have hlen : a.length = (projRule tn indU nP nI ctorTy i guarded).nformals := by
    simp [ha, projRule]
  have hconcl : (projRule tn indU nP nI ctorTy i guarded).concl.inst (substOf a) =
      some (encEqX ns Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy) := by
    simp only [projRule]
    exact inst_eqJ_of p0 (inst_projP_of i (inst_nameP _ tn) pS1)
      (inst_projP_of i (inst_nameP _ tn) pS2) pF0
  refine derivGX_prems hr hlen hconcl (fun pr mpr => ?_)
  simp only [projRule, List.mem_append, List.mem_flatMap, List.mem_range] at mpr
  rcases mpr with (mh | ⟨t, ht, mt⟩) | mf
  · simp only [projHeadPrems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at mh
    rcases mh with (rfl | rfl) | ⟨j, hj, rfl⟩
    · exact premOK_judg (inst_eqJ_of p0 hT hT (inst_sortP_of pSL)) (ihT ns nodup len)
    · exact premOK_judg (inst_eqJ_of p0 pS1 pS2 hT) (ihS ns nodup len)
    · have hjl : j < ls.length := by omega
      have pj : (pv (1 + j) : Pat).inst (substOf a) = some (encL ls[j]) := by
        rw [pL j hj, getD_of_lt hjl]
      have w := wls _ (List.getElem_mem hjl)
      exact premOK_judg (inst_levelJ_of pj pj) (level_derivGX ⟨w, w, rfl⟩)
  · simp only [stepPrems, List.mem_cons, List.not_mem_nil, or_false] at mt
    rcases mt with rfl | rfl
    · exact hstepJ t ht
    · exact premOK_open (pB t ht) (hArg t ht) (pR t ht) (hopen t ht)
  · simp only [projFinalPrems, List.mem_cons, List.not_mem_nil, or_false] at mf
    rcases mf with rfl | rfl | rfl
    · exact premOK_judg (inst_eqJ_of p0 (hRt _ le_rfl) (inst_piP_of pF0 pF1) (inst_sortP_of pF2))
        (ihlast ns nodup len)
    · exact premOK_judg (inst_eqJ_of p0 pF0 pF0 (inst_sortP_of pF3)) (ihfield ns nodup len)
    · cases guarded with
      | true =>
          simp only [↓reduceIte]
          exact premOK_judg (inst_levelZeroJ_of pF3)
            (levelZero_derivGX hext (Or.resolve_left hallow (gT rfl)))
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact premOK_judg (inst_neverPropJ_of pSL) (neverProp_derivGX hext (gF rfl))

/-! ## Completeness -/

/-- **Completeness**: every judgment of the specification over an environment with closed terms is
derivable, in any distinct names, from cited terms. -/
theorem completeX (closed : Spec.EnvClosed E eqs) {Γ : List LocalDecl} {e e' A : Expr}
    (d : TypedDefEq ext pg E eqs U safety Γ e e' A) :
    ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivGX ext pg E eqs U safety fr (encEqX ns Γ e e' A) := by
  induction d with
  | @bvar Γ i A look =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:var") (ru := varRule)
        (a := [encCtxX ns Γ, encX ns 0 (.bvar i), encX ns 0 A]) rfl rfl (by simp [varRule])
        (by simp [varRule, encEqX, eqT, jd]) (by simp [varRule]) ?_
      intro q mq j iq
      simp [varRule] at mq
      subst mq
      simp at iq
      subst iq
      exact lookup_derivGX look ns nodup len
  | @symm Γ e₁ e₂ A _ ih =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:symm") (ru := symmRule)
        (a := [encCtxX ns Γ, encX ns 0 e₁, encX ns 0 e₂, encX ns 0 A]) rfl rfl (by simp [symmRule])
        (by simp [symmRule, encEqX, eqT, jd]) (by simp [symmRule]) ?_
      intro q mq j iq
      simp [symmRule] at mq
      subst mq
      simp at iq
      subst iq
      exact ih ns nodup len
  | @trans Γ e₁ e₂ e₃ A _ _ ih₁ ih₂ =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:trans") (ru := transRule)
        (a := [encCtxX ns Γ, encX ns 0 e₁, encX ns 0 e₂, encX ns 0 e₃, encX ns 0 A]) rfl rfl
        (by simp [transRule]) (by simp [transRule, encEqX, eqT, jd]) (by simp [transRule]) ?_
      intro q mq j iq
      simp [transRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih₁ ns nodup len
      · exact ih₂ ns nodup len
  | @sortDF Γ l l' wl wl' heq =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:sort") (ru := sortRule)
        (a := [encCtxX ns Γ, encL l, encL l']) rfl rfl (by simp [sortRule])
        (by simp [sortRule, encEqX, eqT, jd, encX, sortT, encL]) (by simp [sortRule]) ?_
      intro q mq j iq
      simp [sortRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact derivGX_given _
      · exact level_derivGX ⟨wl, wl', heq⟩
  | @constDF Γ c ci ls ls' hci hal hwf wls wls' lls heq =>
      intro ns _ _
      exact const_derivGX closed hci hal hwf wls wls' lls heq ns Γ
  | @appDF Γ f f' a a' A B _ _ ih₁ ih₂ =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:app") (ru := appRule)
        (a := [encCtxX ns Γ, encX ns 0 f, encX ns 0 f', encX ns 0 a, encX ns 0 a', encX ns 0 A,
          encX ns 1 B, encX ns 0 (B.inst a)]) rfl rfl
        (by simp [appRule, openVal_encX]) (by simp [appRule, encEqX, eqT, jd, encX, appT])
        (by simp [appRule]) ?_
      intro q mq j iq
      simp [appRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, eqT, jd, encX, piT] using ih₁ ns nodup len
      · exact ih₂ ns nodup len
  | @lamDF Γ A A' u body body' B _ _ ih₁ ih₂ =>
      intro ns nodup len
      have fresh := freshName_not_mem ns
      set n := freshName ns
      have ih₂' := ih₂ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
      refine derivGX_rule (r := .core "lean:lam") (ru := lamRule)
        (a := [encCtxX ns Γ, encX ns 0 A, encX ns 0 A', encL u, fvar n, encX (n :: ns) 0 body,
          encX (n :: ns) 0 body', encX (n :: ns) 0 B, encX ns 1 body, encX ns 1 body', encX ns 1 B])
        rfl rfl
        (by simp [lamRule, atomKind_fvar, absent_encCtxX Γ fresh, abstractVal_encX fresh])
        (by simp [lamRule, encEqX, eqT, jd, encX, lamT, piT]) (by simp [lamRule]) ?_
      intro q mq j iq
      simp [lamRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, eqT, jd, encX, sortT] using ih₁ ns nodup len
      · simpa [encEqX, encCtxX, eqT, jd, snocT] using ih₂'
  | @forallEDF Γ A A' u body body' v _ _ ih₁ ih₂ =>
      intro ns nodup len
      have fresh := freshName_not_mem ns
      set n := freshName ns
      have ih₂' := ih₂ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
      refine derivGX_rule (r := .core "lean:pi") (ru := piRule)
        (a := [encCtxX ns Γ, encX ns 0 A, encX ns 0 A', encL u, encL v, fvar n,
          encX (n :: ns) 0 body, encX (n :: ns) 0 body', encX ns 1 body, encX ns 1 body'])
        rfl rfl
        (by simp [piRule, atomKind_fvar, absent_encCtxX Γ fresh, abstractVal_encX fresh])
        (by simp [piRule, encEqX, eqT, jd, encX, piT, sortT, encL]) (by simp [piRule]) ?_
      intro q mq j iq
      simp [piRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, eqT, jd, encX, sortT] using ih₁ ns nodup len
      · simpa [encEqX, encCtxX, eqT, jd, snocT, encX, sortT] using ih₂'
  | @defeqDF Γ A B u e₁ e₂ _ _ ih₁ ih₂ =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:conv") (ru := convRule)
        (a := [encCtxX ns Γ, encX ns 0 A, encX ns 0 B, encL u, encX ns 0 e₁, encX ns 0 e₂]) rfl rfl
        (by simp [convRule]) (by simp [convRule, encEqX, eqT, jd]) (by simp [convRule]) ?_
      intro q mq j iq
      simp [convRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, eqT, jd, encX, sortT] using ih₁ ns nodup len
      · exact ih₂ ns nodup len
  | @beta Γ A e e' B _ _ ih₁ ih₂ =>
      intro ns nodup len
      have fresh := freshName_not_mem ns
      set n := freshName ns
      have ih₁' := ih₁ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
      refine derivGX_rule (r := .core "lean:beta") (ru := betaRule)
        (a := [encCtxX ns Γ, encX ns 0 A, fvar n, encX (n :: ns) 0 e, encX (n :: ns) 0 B,
          encX ns 0 e', encX ns 1 e, encX ns 1 B, encX ns 0 (e.inst e'), encX ns 0 (B.inst e')])
        rfl rfl
        (by simp [betaRule, atomKind_fvar, absent_encCtxX Γ fresh, abstractVal_encX fresh,
          openVal_encX])
        (by simp [betaRule, encEqX, eqT, jd, encX, appT, lamT]) (by simp [betaRule]) ?_
      intro q mq j iq
      simp [betaRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, encCtxX, eqT, jd, snocT] using ih₁'
      · exact ih₂ ns nodup len
  | @eta Γ A B e _ ih =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:eta") (ru := etaRule)
        (a := [encCtxX ns Γ, encX ns 0 e, encX ns 0 A, encX ns 1 B]) rfl rfl
        (by simp [etaRule]) ?_ (by simp [etaRule]) ?_
      · simp [etaRule, encEqX, eqT, jd, encX, lamT, appT, piT, encX_lift, encVar]
      intro q mq j iq
      simp [etaRule] at mq
      subst mq
      simp at iq
      subst iq
      simpa [encEqX, eqT, jd, encX, piT] using ih ns nodup len
  | @proofIrrel Γ p h h' _ _ _ ih₁ ih₂ ih₃ =>
      intro ns nodup len
      refine derivGX_rule (r := .core "lean:proof-irrel") (ru := proofIrrelRule)
        (a := [encCtxX ns Γ, encX ns 0 p, encX ns 0 h, encX ns 0 h']) rfl rfl
        (by simp [proofIrrelRule]) (by simp [proofIrrelRule, encEqX, eqT, jd])
        (by simp [proofIrrelRule]) ?_
      intro q mq j iq
      simp [proofIrrelRule] at mq
      rcases mq with rfl | rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEqX, eqT, jd, encX, sortT, encL] using ih₁ ns nodup len
      · exact ih₂ ns nodup len
      · exact ih₃ ns nodup len
  | @delta Γ c ci val ls hci hal hval hwf hvwf wls lls =>
      intro ns _ _
      exact delta_derivGX closed hci hal hval hwf hvwf wls lls ns Γ
  | @extra Γ df ls hdf hal hl hr ht wls lls =>
      intro ns _ _
      exact extra_derivGX closed hdf hal hl hr ht wls lls ns Γ
  | @bvarZeta Γ i val ty hext look =>
      intro ns nodup len
      exact varZeta_derivGX hext look ns nodup len
  | letDF hext _ _ _ ih₁ ih₂ ih₃ =>
      intro ns nodup len
      exact let_derivGX hext ih₁ ih₂ ih₃ ns nodup len
  | zeta hext _ _ ih₁ ih₂ =>
      intro ns nodup len
      exact zeta_derivGX hext ih₁ ih₂ ns nodup len
  | @natLitDF Γ n hext hnat _ ih =>
      intro ns nodup len
      exact natLit_derivGX hext hnat n ns Γ (ih ns nodup len)
  | @strLitDF Γ s hext hstr _ ih =>
      intro ns nodup len
      exact strLit_derivGX hext hstr s ns Γ (ih ns nodup len)
  | projDF hext htn hctor hi hpl hil hlsU hlsC wls hwf _ _ _ _ _ _ hr0 _ hrs _ _ _ hallow
      ihT ihS ihsteps ihguard ihlast ihfield =>
      intro ns nodup len
      exact proj_derivGX closed hext htn hctor hi hpl hil hlsU hlsC wls hwf hr0 hrs hallow ihT ihS
        ihsteps ihguard ihlast ihfield ns nodup len
  | projBeta hext htn hctor hi hlen hget _ _ ih₁ ih₂ =>
      intro ns nodup len
      exact projBeta_derivGX hext htn hctor hi hlen hget ns _ (ih₁ ns nodup len) (ih₂ ns nodup len)
  | structEta hext htn hctor hlen _ _ ih₁ ih₂ =>
      intro ns nodup len
      exact structEta_derivGX hext htn hctor hlen ns _ (ih₁ ns nodup len) (ih₂ ns nodup len)

end Completeness

/-! ## Adequacy -/

section Adequacy

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Equation → Prop}
  [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety}

/-- **Adequacy of the presentation**: for an environment whose stored terms are closed, in any
claim frame and any distinct names, the encoding of `Γ ⊢ e ≡ e' : A` is derivable from cited terms
exactly when the specification derives it, with the extensions (`ext = true`) or without them. -/
theorem derivable_iff_typedDefEq (closed : Spec.EnvClosed E eqs) (fr : Frame) {ns : List ℕ}
    {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg E eqs U safety fr) gs (encEqX ns Γ e e' A)) ↔
      TypedDefEq ext pg E eqs U safety Γ e e' A :=
  ⟨fun ⟨_, given, d⟩ => soundX closed given nodup len d,
    fun d => completeX closed d ns nodup len⟩

/-- **Typing is the diagonal**: the encoding of `Γ ⊢ e : A` is derivable from cited terms exactly
when the specification types `e` at `A`. -/
theorem derivable_iff_typedHasType (closed : Spec.EnvClosed E eqs) (fr : Frame) {ns : List ℕ}
    {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length) (e A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg E eqs U safety fr) gs (encEqX ns Γ e e A)) ↔
      TypedHasType ext pg E eqs U safety Γ e A :=
  derivable_iff_typedDefEq closed fr nodup len e e A

/-- Adequacy in the canonical names, the de Bruijn levels. -/
theorem derivable_iff_typedDefEq_levels (closed : Spec.EnvClosed E eqs) (fr : Frame)
    (Γ : List LocalDecl) (e e' A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg E eqs U safety fr) gs (encJX Γ e e' A)) ↔
      TypedDefEq ext pg E eqs U safety Γ e e' A :=
  derivable_iff_typedDefEq closed fr (levels_nodup _) (levels_length _) e e' A

/-- **On the core fragment the presentation is the core presentation.** For an environment `E`
whose allowed part erases to exactly an ordered lean4lean environment `venv` and whose stored terms
are closed, on lean4lean's terms and with the extensions off, the encoding of a judgment is
derivable exactly when it is derivable in the core presentation of `venv`. -/
theorem derivable_core_iff {venv : VEnv} [DecidablePred venv.defeqs] (henv : venv.Ordered)
    (hsim : EnvSim E eqs safety venv) (hback : EnvReadBack E eqs safety venv)
    (closed : Spec.EnvClosed E eqs) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres false pg E eqs U safety fr) gs (encEq ns Γ e e' A)) ↔
      ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres venv U fr) gs (encEq ns Γ e e' A) := by
  have lenV : ns.length = (ctxOfV Γ).length := by simp [ctxOfV, len]
  have h := derivable_iff_typedDefEq (ext := false) (pg := pg) (U := U) (safety := safety) closed fr
    nodup lenV (ofV e) (ofV e') (ofV A)
  rw [encEqX_ofV] at h
  exact h.trans ((typedDefEq_core_iff henv hsim hback).trans
    (LeanCore.derivable_iff_isDefEq (LeanCore.EnvClosed.of_ordered henv) fr nodup len e e' A).symm)

/-- **On the core fragment the presentation decides lean4lean's judgment**: with the extensions off,
the encoding of a judgment on lean4lean's terms is derivable exactly when lean4lean derives it. -/
theorem derivable_core_iff_isDefEq {venv : VEnv} (henv : venv.Ordered)
    (hsim : EnvSim E eqs safety venv) (hback : EnvReadBack E eqs safety venv)
    (closed : Spec.EnvClosed E eqs) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres false pg E eqs U safety fr) gs (encEq ns Γ e e' A)) ↔
      venv.IsDefEq U Γ e e' A := by
  have lenV : ns.length = (ctxOfV Γ).length := by simp [ctxOfV, len]
  rw [← encEqX_ofV, derivable_iff_typedDefEq closed fr nodup lenV, typedDefEq_core_iff henv hsim hback]

end Adequacy

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
