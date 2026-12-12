module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresSound
public import Mettapedia.Languages.Lean.TypedConversion
public import Lean4Lean.Theory.Typing.EnvLemmas

/-!
# Lean's logic as a tier-0 presentation: completeness and adequacy

Every lean4lean judgment is derivable in the presentation from cited terms (`complete`): a
derivation of `env.IsDefEq U Γ e e' A` gives, rule by rule, a derivation of its encoding in any
distinct names. A binder rule extends the names by one that is not among them (`freshName`), and
the framework's side conditions compute exactly lean4lean's operations on the encodings
(`LeanPresTerms`).

**Adequacy** (`derivable_iff_isDefEq`, `derivable_iff_hasType`): for an environment whose terms are
closed and a universe count, the encoding of `Γ ⊢ e ≡ e' : A` in distinct names is derivable from
cited terms exactly when lean4lean derives `Γ ⊢ e ≡ e' : A`; typing is the diagonal. Every
environment lean4lean builds from checked declarations has closed terms (`EnvClosed.of_wf`). The
presentation's judgment is the guarded conversion of Lean's laws (`derivable_iff_guarded`). With
the kernel's matching (`LeanPresKernel.accepts_iff_isDefEq`), the tier-0 kernel accepts a proof of
the encoding exactly when lean4lean derives the judgment.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanCore

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Lean4Lean

variable {env : VEnv} [DecidablePred env.defeqs] {U : ℕ} {fr : Frame}

/-! ## Derivations from cited terms -/

/-- **Derivable from cited terms**: from some `given` facts. -/
def DerivG (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) (fr : Frame) (j : Tm) : Prop :=
  ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs j

theorem derivG_given (t : Tm) : DerivG env U fr (givenTm t) :=
  ⟨[givenTm t], by simp [IsGiven], Derivable.hyp (by simp)⟩

theorem derivG_all : ∀ {js : List Tm}, (∀ j ∈ js, DerivG env U fr j) →
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∀ j ∈ js, Derivable (leanPres env U fr) gs j
  | [], _ => ⟨[], by simp, by simp⟩
  | j :: js, h => by
      obtain ⟨gs₁, g₁, d₁⟩ := h j List.mem_cons_self
      obtain ⟨gs₂, g₂, d₂⟩ := derivG_all (js := js) fun j' m => h j' (List.mem_cons_of_mem _ m)
      refine ⟨gs₁ ++ gs₂, fun g m => ?_, fun j' m => ?_⟩
      · rcases List.mem_append.mp m with m | m
        · exact g₁ g m
        · exact g₂ g m
      · rcases List.mem_cons.mp m with rfl | m
        · exact derivable_mono d₁ fun k mk => List.mem_append_left _ mk
        · exact derivable_mono (d₂ j' m) fun k mk => List.mem_append_right _ mk

/-- **Applying a rule of the table**: values whose premise kinds hold and whose judgment premises
are derivable from cited terms derive the conclusion from cited terms. -/
theorem derivG_rule {r : RuleName} {ru : Rule} (hr : leanTable env U r = some ru) {a : List Tm}
    {c : Tm} (len : a.length = ru.nformals) (holds : ∀ k ∈ ru.kinds, KindHolds fr (substOf a) k)
    (hc : ru.concl.inst (substOf a) = some c) (noEach : ∀ l x p, Kind.each l x p ∉ ru.kinds)
    (prem : ∀ q, Kind.consume q ∈ ru.kinds → ∀ j, q.inst (substOf a) = some j → DerivG env U fr j) :
    DerivG env U fr c := by
  obtain ⟨ps, hps⟩ := instKinds_of_holds fr (substOf a) ru.kinds holds
  have hi : (leanPres env U fr).inst r a = some (ps, c) := by
    change (match leanTable env U r with
      | some ru => ru.instance fr a
      | none => none) = some (ps, c)
    rw [hr]
    exact (instance_iff fr ru a ps c).mpr ⟨len, hps, hc⟩
  have all : ∀ j ∈ ps, DerivG env U fr j := by
    intro j m
    rcases instKinds_mem fr _ hps j m with ⟨q, mq, iq⟩ | ⟨l, x, p, es, me, -, -⟩
    · exact prem q mq j iq
    · exact absurd me (noEach l x p)
  obtain ⟨gs, given, ds⟩ := derivG_all all
  exact ⟨gs, given, Derivable.rule hi fun p m _ => ds p m⟩

/-! ## Side conditions on encodings -/

theorem abstractVal_encN {n : ℕ} {ns : List ℕ} (fresh : n ∉ ns) (e : VExpr) :
    abstractVal (fvar n) (encN (n :: ns) 0 e) = some (encN ns 1 e) := by
  simp [abstractVal, supported_fvar, supported_encN, abstractT_encN fresh]

theorem openVal_encN (ns : List ℕ) (b v : VExpr) :
    openVal (encN ns 1 b) (encN ns 0 v) = some (encN ns 0 (b.inst v)) := by
  simp [openVal, supported_encN, openT_encN]

/-- A name past every name of a list. -/
def freshName (ns : List ℕ) : ℕ := ns.sum + 1

theorem le_sum_of_mem : ∀ {ns : List ℕ} {n : ℕ}, n ∈ ns → n ≤ ns.sum
  | _ :: _, _, .head _ => by simp
  | m :: ms, n, .tail _ h => by
      have := le_sum_of_mem h
      simp only [List.sum_cons]
      omega

theorem freshName_not_mem (ns : List ℕ) : freshName ns ∉ ns := fun m => by
  have := le_sum_of_mem m
  simp [freshName] at this

/-! ## The rules in the table -/

theorem table_core {s : String} {ru : Rule} (h : leanRules.lookup s = some ru) :
    leanTable env U (.core s) = some ru := h

attribute [local simp] Rule.kinds Premise.kind KindHolds instAll substOf inst_pex inst_pbnd inst_psym
  inst_pv inst_pnum inst_idx eqJ lookupJ levelJ pjd sortP appP lamP piP snocP zeroP succP imaxP
  givenPat

theorem level_derivG {l l' : VLevel} (h : l.WF U ∧ l'.WF U ∧ l ≈ l') :
    DerivG env U fr (levelT (encL l) (encL l')) := by
  refine derivG_rule (r := .level l l') (ru := levelRule l l') (a := []) ?_ rfl (by simp [levelRule])
    ?_ (by simp [levelRule]) (by simp [levelRule])
  · simp [leanTable, h]
  · simp only [levelRule]
    exact inst_levelJ_of (inst_levelPat _ l) (inst_levelPat _ l')

/-- **A context lookup is derivable.** -/
theorem lookup_derivG : ∀ {Γ : List VExpr} {i : ℕ} {A : VExpr}, Lookup Γ i A →
    ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length →
      DerivG env U fr (lookupT (encCtx ns Γ) (encN ns 0 (.bvar i)) (encN ns 0 A))
  | _, _, _, @Lookup.zero ty Γ, ns, nodup, len => by
      obtain ⟨n, ns', rfl⟩ : ∃ n ns', ns = n :: ns' := by
        cases ns with
        | nil => simp at len
        | cons n ns' => exact ⟨n, ns', rfl⟩
      have hx : encN (n :: ns') 0 (.bvar 0) = fvar n := by simp [encN, encVar]
      rw [hx, encN_cons_lift]
      refine derivG_rule (r := .core "lean:lookup.here") (ru := lookupHereRule)
        (a := [encCtx ns' Γ, fvar n, encN ns' 0 ty]) rfl rfl (by simp [lookupHereRule])
        (by simp [lookupHereRule, encCtx, lookupT, snocT, jd]) (by simp [lookupHereRule]) ?_
      intro q mq j iq
      simp [lookupHereRule] at mq
      subst mq
      simp at iq
      subst iq
      exact derivG_given _
  | _, _, _, @Lookup.succ Γ k ty B look, ns, nodup, len => by
      obtain ⟨m, ns', rfl⟩ : ∃ m ns', ns = m :: ns' := by
        cases ns with
        | nil => simp at len
        | cons m ns' => exact ⟨m, ns', rfl⟩
      have ih := lookup_derivG look ns' nodup.of_cons (by simpa using len)
      have hx : encN (m :: ns') 0 (.bvar (k + 1)) = encN ns' 0 (.bvar k) := by
        have := encN_cons_liftN m ns' (.bvar k) 0
        simp only [VExpr.liftN, liftVar_base'] at this
        exact this
      rw [hx, encN_cons_lift]
      refine derivG_rule (r := .core "lean:lookup.there") (ru := lookupThereRule)
        (a := [encCtx ns' Γ, encN ns' 0 (.bvar k), encN ns' 0 ty, fvar m, encN ns' 0 B]) rfl rfl
        (by simp [lookupThereRule]) (by simp [lookupThereRule, encCtx, lookupT, snocT, jd])
        (by simp [lookupThereRule]) ?_
      intro q mq j iq
      simp [lookupThereRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih
      · exact derivG_given _

/-! ## Completeness -/

/-- **Completeness**: every lean4lean judgment of an environment with closed terms is derivable,
in any distinct names, from cited terms. -/
theorem complete (closed : EnvClosed env) {Γ : List VExpr} {e e' A : VExpr}
    (d : env.IsDefEq U Γ e e' A) :
    ∀ ns : List ℕ, ns.Nodup → ns.length = Γ.length → DerivG env U fr (encEq ns Γ e e' A) := by
  induction d with
  | @bvar Γ i A look =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:var") (ru := varRule)
        (a := [encCtx ns Γ, encN ns 0 (.bvar i), encN ns 0 A]) rfl rfl (by simp [varRule])
        (by simp [varRule, encEq, eqT, jd]) (by simp [varRule]) ?_
      intro q mq j iq
      simp [varRule] at mq
      subst mq
      simp at iq
      subst iq
      exact lookup_derivG look ns nodup len
  | @symm Γ e e' A _ ih =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:symm") (ru := symmRule)
        (a := [encCtx ns Γ, encN ns 0 e, encN ns 0 e', encN ns 0 A]) rfl rfl (by simp [symmRule])
        (by simp [symmRule, encEq, eqT, jd]) (by simp [symmRule]) ?_
      intro q mq j iq
      simp [symmRule] at mq
      subst mq
      simp at iq
      subst iq
      exact ih ns nodup len
  | @trans Γ e₁ e₂ A e₃ _ _ ih₁ ih₂ =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:trans") (ru := transRule)
        (a := [encCtx ns Γ, encN ns 0 e₁, encN ns 0 e₂, encN ns 0 e₃, encN ns 0 A]) rfl rfl
        (by simp [transRule]) (by simp [transRule, encEq, eqT, jd]) (by simp [transRule]) ?_
      intro q mq j iq
      simp [transRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih₁ ns nodup len
      · exact ih₂ ns nodup len
  | @sortDF l l' Γ wl wl' eq =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:sort") (ru := sortRule)
        (a := [encCtx ns Γ, encL l, encL l']) rfl rfl (by simp [sortRule])
        (by simp [sortRule, encEq, eqT, jd, encN, sortT, encL]) (by simp [sortRule]) ?_
      intro q mq j iq
      simp [sortRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact derivG_given _
      · exact level_derivG ⟨wl, wl', eq⟩
  | @constDF c ci ls ls' Γ hci wls wls' lls eqs =>
      intro ns nodup len
      have las : (ls.map encL).length = ci.uvars := by simpa using lls
      have lbs : (ls'.map encL).length = ci.uvars := by simpa [← eqs.length_eq] using lls
      obtain ⟨σ0, σa, σb⟩ := substOf_levels (g := encCtx ns Γ) (as := ls.map encL) (bs := ls'.map encL)
      rw [las] at σb
      have args : LevelArgs (substOf (encCtx ns Γ :: (ls.map encL ++ ls'.map encL))) 1 ls :=
        levelArgs_of_map (fun i hi => σa i (by simpa using hi))
      have fa := inst_formals_of las (fun i hi => σa i (by rw [las]; exact hi))
      have fb := inst_formals_of lbs (fun i hi => σb i (by rw [lbs]; exact hi))
      have ht := inst_patE args ns ci.type 0 (closed.constants c ci hci)
      rw [lls] at ht
      refine derivG_rule (r := .const c) (ru := constRule c ci)
        (a := encCtx ns Γ :: (ls.map encL ++ ls'.map encL)) (by simp [leanTable, hci])
        (by simp [constRule, las, lbs]; omega) ?_ ?_ ?_ ?_
      · intro k mk
        simp only [constRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
          List.mem_map, List.mem_range, Function.comp_def] at mk
        rcases mk with rfl | ⟨i, hi, rfl⟩
        · simp [KindHolds, givenPat, pjd, inst_pex, inst_psym, inst_pv]
        · have h1 := σa i (by rw [las]; exact hi)
          have h2 := σb i (by rw [lbs]; exact hi)
          simp only [KindHolds]
          rw [inst_levelJ_of (by rw [inst_pv]; exact h1.trans (List.getElem?_eq_getElem (by omega)))
            (by rw [inst_pv]; exact h2.trans (List.getElem?_eq_getElem (by omega)))]
          rfl
      · simp only [constRule]
        exact inst_eqJ_of (by rw [inst_pv, σ0]) (inst_constP_of fa) (inst_constP_of fb) ht
      · intro l x p m
        simp [constRule] at m
      · intro q mq j iq
        simp only [constRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
          List.mem_map, List.mem_range, Function.comp_def, Kind.consume.injEq] at mq
        rcases mq with rfl | ⟨i, hi, rfl⟩
        · simp [givenPat, pjd, inst_pex, inst_psym, inst_pv] at iq
          subst iq
          exact derivG_given _
        · have hil : i < ls.length := by omega
          have hil' : i < ls'.length := by rw [← eqs.length_eq]; exact hil
          have h1 := σa i (by rw [las]; exact hi)
          have h2 := σb i (by rw [lbs]; exact hi)
          rw [inst_levelJ_of (L := encL ls[i]) (L' := encL ls'[i])
            (by rw [inst_pv, h1]; simp [hil]) (by rw [inst_pv, h2]; simp [hil'])] at iq
          cases iq
          exact level_derivG ⟨wls _ (List.getElem_mem hil), wls' _ (List.getElem_mem hil'),
            eqs.get hil hil'⟩
  | @appDF Γ f f' A B a a' _ _ ih₁ ih₂ =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:app") (ru := appRule)
        (a := [encCtx ns Γ, encN ns 0 f, encN ns 0 f', encN ns 0 a, encN ns 0 a', encN ns 0 A,
          encN ns 1 B, encN ns 0 (B.inst a)]) rfl rfl
        (by simp [appRule, openVal_encN]) (by simp [appRule, encEq, eqT, jd, encN, appT])
        (by simp [appRule]) ?_
      intro q mq j iq
      simp [appRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih₁ ns nodup len
      · exact ih₂ ns nodup len
  | @lamDF Γ A A' u body body' B _ _ ih₁ ih₂ =>
      intro ns nodup len
      have fresh := freshName_not_mem ns
      set n := freshName ns
      have ih₂' := ih₂ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
      refine derivG_rule (r := .core "lean:lam") (ru := lamRule)
        (a := [encCtx ns Γ, encN ns 0 A, encN ns 0 A', encL u, fvar n, encN (n :: ns) 0 body,
          encN (n :: ns) 0 body', encN (n :: ns) 0 B, encN ns 1 body, encN ns 1 body', encN ns 1 B])
        rfl rfl
        (by simp [lamRule, atomKind_fvar, absent_encCtx Γ fresh, abstractVal_encN fresh])
        (by simp [lamRule, encEq, eqT, jd, encN, lamT, piT]) (by simp [lamRule]) ?_
      intro q mq j iq
      simp [lamRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih₁ ns nodup len
      · simpa [encEq, encCtx, eqT, jd, snocT] using ih₂'
  | @forallEDF Γ A A' u body body' v _ _ ih₁ ih₂ =>
      intro ns nodup len
      have fresh := freshName_not_mem ns
      set n := freshName ns
      have ih₂' := ih₂ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
      refine derivG_rule (r := .core "lean:pi") (ru := piRule)
        (a := [encCtx ns Γ, encN ns 0 A, encN ns 0 A', encL u, encL v, fvar n, encN (n :: ns) 0 body,
          encN (n :: ns) 0 body', encN ns 1 body, encN ns 1 body'])
        rfl rfl
        (by simp [piRule, atomKind_fvar, absent_encCtx Γ fresh, abstractVal_encN fresh])
        (by simp [piRule, encEq, eqT, jd, encN, piT, sortT, encL]) (by simp [piRule]) ?_
      intro q mq j iq
      simp [piRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih₁ ns nodup len
      · simpa [encEq, encCtx, eqT, jd, snocT, encN, sortT] using ih₂'
  | @defeqDF Γ A B u e₁ e₂ _ _ ih₁ ih₂ =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:conv") (ru := convRule)
        (a := [encCtx ns Γ, encN ns 0 A, encN ns 0 B, encL u, encN ns 0 e₁, encN ns 0 e₂]) rfl rfl
        (by simp [convRule]) (by simp [convRule, encEq, eqT, jd]) (by simp [convRule]) ?_
      intro q mq j iq
      simp [convRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · exact ih₁ ns nodup len
      · exact ih₂ ns nodup len
  | @beta A Γ e B e' _ _ ih₁ ih₂ =>
      intro ns nodup len
      have fresh := freshName_not_mem ns
      set n := freshName ns
      have ih₁' := ih₁ (n :: ns) (List.nodup_cons.mpr ⟨fresh, nodup⟩) (by simp [len])
      refine derivG_rule (r := .core "lean:beta") (ru := betaRule)
        (a := [encCtx ns Γ, encN ns 0 A, fvar n, encN (n :: ns) 0 e, encN (n :: ns) 0 B, encN ns 0 e',
          encN ns 1 e, encN ns 1 B, encN ns 0 (e.inst e'), encN ns 0 (B.inst e')])
        rfl rfl
        (by simp [betaRule, atomKind_fvar, absent_encCtx Γ fresh, abstractVal_encN fresh, openVal_encN])
        (by simp [betaRule, encEq, eqT, jd, encN, appT, lamT]) (by simp [betaRule]) ?_
      intro q mq j iq
      simp [betaRule] at mq
      rcases mq with rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEq, encCtx, eqT, jd, snocT] using ih₁'
      · exact ih₂ ns nodup len
  | @eta Γ e A B _ ih =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:eta") (ru := etaRule)
        (a := [encCtx ns Γ, encN ns 0 e, encN ns 0 A, encN ns 1 B]) rfl rfl
        (by simp [etaRule]) ?_ (by simp [etaRule]) ?_
      · simp [etaRule, encEq, eqT, jd, encN, lamT, appT, piT, encN_lift, encVar]
      intro q mq j iq
      simp [etaRule] at mq
      subst mq
      simp at iq
      subst iq
      exact ih ns nodup len
  | @proofIrrel Γ p h h' _ _ _ ih₁ ih₂ ih₃ =>
      intro ns nodup len
      refine derivG_rule (r := .core "lean:proof-irrel") (ru := proofIrrelRule)
        (a := [encCtx ns Γ, encN ns 0 p, encN ns 0 h, encN ns 0 h']) rfl rfl
        (by simp [proofIrrelRule]) (by simp [proofIrrelRule, encEq, eqT, jd]) (by simp [proofIrrelRule]) ?_
      intro q mq j iq
      simp [proofIrrelRule] at mq
      rcases mq with rfl | rfl | rfl <;> simp at iq <;> subst iq
      · simpa [encEq, eqT, jd, encN, sortT, encL] using ih₁ ns nodup len
      · exact ih₂ ns nodup len
      · exact ih₃ ns nodup len
  | @extra df ls Γ hdf wls lls =>
      intro ns nodup len
      have las : (ls.map encL).length = df.uvars := by simpa using lls
      obtain ⟨σ0, σa, -⟩ := substOf_levels (g := encCtx ns Γ) (as := ls.map encL) (bs := [])
      simp only [List.append_nil] at σ0 σa
      have args : LevelArgs (substOf (encCtx ns Γ :: ls.map encL)) 1 ls :=
        levelArgs_of_map (fun i hi => σa i (by simpa using hi))
      obtain ⟨cl, cr, ct⟩ := closed.defeqs df hdf
      have hl := inst_patE args ns df.lhs 0 cl
      have hr := inst_patE args ns df.rhs 0 cr
      have ht := inst_patE args ns df.type 0 ct
      rw [lls] at hl hr ht
      refine derivG_rule (r := .extra df) (ru := extraRule df)
        (a := encCtx ns Γ :: ls.map encL) (by simp [leanTable, hdf])
        (by simp [extraRule, las]) ?_ ?_ ?_ ?_
      · intro k mk
        simp only [extraRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
          List.mem_map, List.mem_range, Function.comp_def] at mk
        rcases mk with rfl | ⟨i, hi, rfl⟩
        · simp [KindHolds, givenPat, pjd, inst_pex, inst_psym, inst_pv]
        · have h1 := σa i (by rw [las]; exact hi)
          simp only [KindHolds]
          rw [inst_levelJ_of (by rw [inst_pv]; exact h1.trans (List.getElem?_eq_getElem (by omega)))
            (by rw [inst_pv]; exact h1.trans (List.getElem?_eq_getElem (by omega)))]
          rfl
      · simp only [extraRule]
        exact inst_eqJ_of (by rw [inst_pv, σ0]) hl hr ht
      · intro l x p m
        simp [extraRule] at m
      · intro q mq j iq
        simp only [extraRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
          List.mem_map, List.mem_range, Function.comp_def, Kind.consume.injEq] at mq
        rcases mq with rfl | ⟨i, hi, rfl⟩
        · simp [givenPat, pjd, inst_pex, inst_psym, inst_pv] at iq
          subst iq
          exact derivG_given _
        · have hil : i < ls.length := by omega
          have h1 := σa i (by rw [las]; exact hi)
          rw [inst_levelJ_of (L := encL ls[i]) (L' := encL ls[i])
            (by rw [inst_pv, h1]; simp [hil]) (by rw [inst_pv, h1]; simp [hil])] at iq
          cases iq
          have w := wls _ (List.getElem_mem hil)
          exact level_derivG ⟨w, w, rfl⟩

/-! ## Adequacy -/

/-- **Adequacy of the presentation**: for an environment whose terms are closed and a universe
count, in any claim frame and any distinct names, the encoding of `Γ ⊢ e ≡ e' : A` is derivable
from cited terms exactly when lean4lean derives it. -/
theorem derivable_iff_isDefEq (closed : EnvClosed env) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs (encEq ns Γ e e' A)) ↔
      env.IsDefEq U Γ e e' A :=
  ⟨fun ⟨_, given, d⟩ => sound closed given nodup len d,
    fun d => complete closed d ns nodup len⟩

/-- **Typing is the diagonal**: the encoding of `Γ ⊢ e : A` is derivable from cited terms exactly
when lean4lean types `e` at `A`. -/
theorem derivable_iff_hasType (closed : EnvClosed env) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs (encEq ns Γ e e A)) ↔
      env.HasType U Γ e A :=
  derivable_iff_isDefEq closed fr nodup len e e A

/-- **Lean's judgment is the guarded conversion of its laws**, and so is the presentation's:
derivability of the encoding is `GuardedConversion` of lean4lean's laws
(`TypedConversion.isDefEq_iff`). -/
theorem derivable_iff_guarded (closed : EnvClosed env) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs (encEq ns Γ e e' A)) ↔
      Relation.Guarded.GuardedConversion (Languages.Lean.TypedConversion.declaration env U)
        (Γ, e, A) (Γ, e', A) :=
  (derivable_iff_isDefEq closed fr nodup len e e' A).trans (Languages.Lean.TypedConversion.isDefEq_iff env U)

/-- **Ordered environments have closed terms** (lean4lean's `Ordered.closed`). -/
theorem EnvClosed.of_ordered {env : VEnv} (h : env.Ordered) : EnvClosed env := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · obtain ⟨_, h1, -⟩ := h.closed.1 hc
    exact h1
  · obtain ⟨⟨hl, ht⟩, ⟨hr, -⟩⟩ := h.closed.2 hd
    exact ⟨hl, hr, ht⟩

/-- **Well-formed environments have closed terms.** -/
theorem EnvClosed.of_wf {env : VEnv} (h : env.WF) : EnvClosed env := .of_ordered h.ordered

/-- Adequacy for a well-formed environment. -/
theorem derivable_iff_isDefEq_of_wf (hwf : env.WF) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs (encEq ns Γ e e' A)) ↔
      env.IsDefEq U Γ e e' A :=
  derivable_iff_isDefEq (.of_wf hwf) fr nodup len e e' A

theorem levels_nodup (n : ℕ) : (levels n).Nodup := by
  simpa [levels] using List.nodup_range

theorem levels_length (n : ℕ) : (levels n).length = n := by simp [levels]

/-- Adequacy in the canonical names, the de Bruijn levels. -/
theorem derivable_iff_isDefEq_levels (closed : EnvClosed env) (fr : Frame) (Γ : List VExpr)
    (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs (encJ Γ e e' A)) ↔
      env.IsDefEq U Γ e e' A :=
  derivable_iff_isDefEq closed fr (levels_nodup _) (levels_length _) e e' A

end Mettapedia.Logic.TierZero.Adequacy.LeanCore
