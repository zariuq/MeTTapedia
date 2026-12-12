module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresTerms

/-!
# Lean's logic as a tier-0 presentation: soundness

Whatever the presentation `leanPres env U fr` derives from cited terms (`given` facts) is a
lean4lean judgment: `sound` says that a derivable encoding of `Γ ⊢ e ≡ e' : A`, in any distinct
names, is lean4lean's `env.IsDefEq U Γ e e' A`, for an environment whose terms are closed
(`EnvClosed`).

The proof is an invariant of every derivable judgment (`Good`): a judgment `(lean.eq G E E' T)`
whose context `G` encodes a lean4lean context in distinct names is the encoding of a lean4lean
judgment of that context; a lookup `(lean.lookup G x T)` in such a context is the encoding of a
`Lookup`; a level judgment relates two well-formed equal levels. Each rule preserves it
(`leanRules_sound`, `const_sound`, `extra_sound`, `level_sound`). A binder rule extends the
context by a name that its premises' context does not mention, so the extended context is again
the encoding of a context in distinct names; that is where `(absent-from x G)` is needed.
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

/-! ## Reading a rule instance -/

/-- **What an instance gives**: the number of values, every premise kind holding, the conclusion,
and, for each judgment premise, a premise of the instance that is its instance. -/
theorem instance_holds {fr : Frame} {ru : Rule} {a ps : List Tm} {c : Tm}
    (h : ru.instance fr a = some (ps, c)) :
    a.length = ru.nformals ∧ (∀ k ∈ ru.kinds, KindHolds fr (substOf a) k) ∧
      ru.concl.inst (substOf a) = some c ∧
      ∀ q, Kind.consume q ∈ ru.kinds → ∃ j ∈ ps, q.inst (substOf a) = some j := by
  obtain ⟨len, hk, hc⟩ := (instance_iff fr ru a ps c).mp h
  exact ⟨len, instKinds_holds fr _ hk, hc, fun q m => instKinds_consume fr _ hk q m⟩

/-! ## Side conditions -/

theorem name_of_atomKind {x : Tm} (h : atomKindOk x (sym "name") = true) : ∃ n, x = fvar n := by
  match x, h with
  | .node (.fv n) .nil, _ => exact ⟨n, rfl⟩
  | .idx _, h => simp [atomKindOk, isSymAtom, isNumAtom, isStrAtom, isNameAtom] at h
  | .node (.sym _) _, h | .node (.num _) _, h | .node (.str _) _, h | .node .expr _, h
  | .node .bind _, h | .node (.fv _) (.cons _ _ _), h =>
      simp [atomKindOk, isSymAtom, isNumAtom, isStrAtom, isNameAtom, sym] at h

theorem atomKind_fvar (n : ℕ) : atomKindOk (fvar n) (sym "name") = true := by
  simp [atomKindOk, isNameAtom, fvar_eq, sym]

theorem abstractVal_eq {x b r : Tm} (h : abstractVal x b = some r) : r = abstractT x b := by
  unfold abstractVal at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem openVal_eq {b v r : Tm} (h : openVal b v = some r) : r = openT b v := by
  unfold openVal at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-! ## The invariant -/

/-- **Names and a context**: `G` is the encoding of `Γ` in the names `ns`, which are distinct and as
many as its entries. -/
def CtxEnc (ns : List ℕ) (Γ : List VExpr) (G : Tm) : Prop :=
  G = encCtx ns Γ ∧ ns.Nodup ∧ ns.length = Γ.length

/-- **The invariant of derivable judgments.** -/
def Good (env : VEnv) (U : ℕ) (j : Tm) : Prop :=
  (∀ G E E' T, j = eqT G E E' T → ∀ ns Γ, CtxEnc ns Γ G →
      ∃ e e' t, E = encN ns 0 e ∧ E' = encN ns 0 e' ∧ T = encN ns 0 t ∧ env.IsDefEq U Γ e e' t) ∧
  (∀ G X T, j = lookupT G X T → ∀ ns Γ, CtxEnc ns Γ G →
      ∃ i t, X = encN ns 0 (.bvar i) ∧ T = encN ns 0 t ∧ Lookup Γ i t) ∧
  (∀ L L', j = levelT L L' → ∃ l l', L = encL l ∧ L' = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l')

variable {env : VEnv} {U : ℕ}

theorem eqT_inj {G E E' T G' F F' S : Tm} (h : eqT G E E' T = eqT G' F F' S) :
    G = G' ∧ E = F ∧ E' = F' ∧ T = S := by
  simpa [eqT, jd, ex_inj] using h

theorem lookupT_inj {G X T G' Y S : Tm} (h : lookupT G X T = lookupT G' Y S) :
    G = G' ∧ X = Y ∧ T = S := by
  simpa [lookupT, jd, ex_inj] using h

theorem levelT_inj {L L' M M' : Tm} (h : levelT L L' = levelT M M') : L = M ∧ L' = M' := by
  simpa [levelT, jd, ex_inj] using h

theorem good_eq {G E E' T : Tm}
    (h : ∀ ns Γ, CtxEnc ns Γ G →
      ∃ e e' t, E = encN ns 0 e ∧ E' = encN ns 0 e' ∧ T = encN ns 0 t ∧ env.IsDefEq U Γ e e' t) :
    Good env U (eqT G E E' T) := by
  refine ⟨fun G' F F' S e => ?_, fun G' X S e => ?_, fun L L' e => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := eqT_inj e
    exact h
  · simp [eqT, lookupT, jd, ex_inj, sym_inj] at e
  · simp [eqT, levelT, jd, ex_inj, sym_inj] at e

theorem good_lookup {G X T : Tm}
    (h : ∀ ns Γ, CtxEnc ns Γ G → ∃ i t, X = encN ns 0 (.bvar i) ∧ T = encN ns 0 t ∧ Lookup Γ i t) :
    Good env U (lookupT G X T) := by
  refine ⟨fun G' F F' S e => ?_, fun G' Y S e => ?_, fun L L' e => ?_⟩
  · simp [eqT, lookupT, jd, ex_inj, sym_inj] at e
  · obtain ⟨rfl, rfl, rfl⟩ := lookupT_inj e
    exact h
  · simp [lookupT, levelT, jd, ex_inj, sym_inj] at e

theorem good_level {L L' : Tm}
    (h : ∃ l l', L = encL l ∧ L' = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l') :
    Good env U (levelT L L') := by
  refine ⟨fun G' F F' S e => ?_, fun G' Y S e => ?_, fun M M' e => ?_⟩
  · simp [eqT, levelT, jd, ex_inj, sym_inj] at e
  · simp [lookupT, levelT, jd, ex_inj, sym_inj] at e
  · obtain ⟨rfl, rfl⟩ := levelT_inj e
    exact h

theorem good_given {j : Tm} (h : IsGiven j) : Good env U j := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨fun G' F F' S e => ?_, fun G' Y S e => ?_, fun M M' e => ?_⟩ <;>
    simp [givenTm, eqT, lookupT, levelT, jd, ex_inj, sym_inj] at e

theorem Good.eq {G E E' T : Tm} (h : Good env U (eqT G E E' T)) {ns : List ℕ} {Γ : List VExpr}
    (hc : CtxEnc ns Γ G) :
    ∃ e e' t, E = encN ns 0 e ∧ E' = encN ns 0 e' ∧ T = encN ns 0 t ∧ env.IsDefEq U Γ e e' t :=
  h.1 G E E' T rfl ns Γ hc

theorem Good.lookup {G X T : Tm} (h : Good env U (lookupT G X T)) {ns : List ℕ} {Γ : List VExpr}
    (hc : CtxEnc ns Γ G) : ∃ i t, X = encN ns 0 (.bvar i) ∧ T = encN ns 0 t ∧ Lookup Γ i t :=
  h.2.1 G X T rfl ns Γ hc

theorem Good.level {L L' : Tm} (h : Good env U (levelT L L')) :
    ∃ l l', L = encL l ∧ L' = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l' :=
  h.2.2 L L' rfl

/-! ## Contexts -/

theorem ctxEnc_snoc {ns : List ℕ} {Γ : List VExpr} {g x a : Tm} (h : CtxEnc ns Γ (snocT g x a)) :
    ∃ n ns' A Γ', ns = n :: ns' ∧ Γ = A :: Γ' ∧ CtxEnc ns' Γ' g ∧ x = fvar n ∧ a = encN ns' 0 A ∧
      n ∉ ns' := by
  obtain ⟨e, nodup, len⟩ := h
  match ns, Γ, e, nodup, len with
  | n :: ns', A :: Γ', e, nodup, len =>
      simp only [encCtx, snocT, ex_inj, List.cons.injEq, true_and, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨n, ns', A, Γ', rfl, rfl, ⟨rfl, nodup.of_cons, by simpa using len⟩, rfl, rfl,
        (List.nodup_cons.mp nodup).1⟩
  | [], _, e, _, _ | _ :: _, [], e, _, _ => simp [encCtx, snocT, nilT, ex_inj, sym_inj] at e

theorem ctxEnc_extend {ns : List ℕ} {Γ : List VExpr} {g : Tm} (h : CtxEnc ns Γ g) {n : ℕ}
    (fresh : n ∉ ns) (A : VExpr) : CtxEnc (n :: ns) (A :: Γ) (snocT g (fvar n) (encN ns 0 A)) := by
  obtain ⟨rfl, nodup, len⟩ := h
  exact ⟨rfl, List.nodup_cons.mpr ⟨fresh, nodup⟩, by simp [len]⟩

/-! ## Each rule keeps the invariant -/

/-- A rule keeps the invariant: an instance whose premises satisfy it has a conclusion that does. -/
def RuleSound (env : VEnv) (U : ℕ) (ru : Rule) : Prop :=
  ∀ (fr : Frame) (a ps : List Tm) (c : Tm), ru.instance fr a = some (ps, c) →
    (∀ p ∈ ps, Good env U p) → Good env U c

attribute [local simp] Rule.kinds Premise.kind KindHolds instAll substOf inst_pex inst_pbnd inst_psym
  inst_pv inst_pnum inst_idx eqJ lookupJ levelJ pjd sortP appP lamP piP snocP zeroP succP imaxP
  givenPat

theorem var_sound : RuleSound env U varRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [varRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at len
  simp [varRule] at hc
  have p1 := cons (lookupJ (pv 0) (pv 1) (pv 2)) (by simp [varRule])
  simp at p1
  have g1 : Good env U (lookupT g x t) := ih _ p1
  subst hc
  show Good env U (eqT g x x t)
  apply good_eq
  intro ns Γ hctx
  obtain ⟨i, t0, rfl, rfl, look⟩ := g1.lookup hctx
  exact ⟨_, _, _, rfl, rfl, rfl, .bvar look⟩

theorem lookupHere_sound : RuleSound env U lookupHereRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lookupHereRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at len
  simp [lookupHereRule] at hc
  subst hc
  show Good env U (lookupT (snocT g x t) x t)
  apply good_lookup
  intro ns Γ hctx
  obtain ⟨n, ns', A, Γ', rfl, rfl, _, rfl, rfl, _⟩ := ctxEnc_snoc hctx
  refine ⟨0, A.lift, ?_, (encN_cons_lift n ns' A).symm, .zero⟩
  simp [encN, encVar]

theorem lookupThere_sound : RuleSound env U lookupThereRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lookupThereRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨y, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [lookupThereRule] at hc
  have p1 := cons (lookupJ (pv 0) (pv 1) (pv 2)) (by simp [lookupThereRule])
  simp at p1
  have g1 : Good env U (lookupT g x t) := ih _ p1
  subst hc
  show Good env U (lookupT (snocT g y b) x t)
  apply good_lookup
  intro ns Γ hctx
  obtain ⟨m, ns', B, Γ', rfl, rfl, hctx', rfl, rfl, _⟩ := ctxEnc_snoc hctx
  obtain ⟨i, t0, rfl, rfl, look⟩ := g1.lookup hctx'
  refine ⟨i + 1, t0.lift, ?_, (encN_cons_lift m ns' t0).symm, .succ look⟩
  have := encN_cons_liftN m ns' (.bvar i) 0
  simp only [VExpr.liftN, liftVar_base'] at this
  exact this.symm

theorem symm_sound : RuleSound env U symmRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [symmRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨y, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [symmRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (pv 3)) (by simp [symmRule])
  simp at p1
  have g1 : Good env U (eqT g x y t) := ih _ p1
  subst hc
  show Good env U (eqT g y x t)
  apply good_eq
  intro ns Γ hctx
  obtain ⟨e, e', t0, rfl, rfl, rfl, d⟩ := g1.eq hctx
  exact ⟨_, _, _, rfl, rfl, rfl, d.symm⟩

theorem trans_sound : RuleSound env U transRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [transRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [transRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (pv 4)) (by simp [transRule])
  have p2 := cons (eqJ (pv 0) (pv 2) (pv 3) (pv 4)) (by simp [transRule])
  simp at p1 p2
  have g1 : Good env U (eqT g x y t) := ih _ p1
  have g2 : Good env U (eqT g y z t) := ih _ p2
  subst hc
  show Good env U (eqT g x z t)
  apply good_eq
  intro ns Γ hctx
  obtain ⟨e₁, e₂, t₁, rfl, rfl, rfl, d₁⟩ := g1.eq hctx
  obtain ⟨e₂', e₃, t₂, h₂, rfl, h₃, d₂⟩ := g2.eq hctx
  have nodup := hctx.2.1
  rw [← encN_inj nodup h₂, ← encN_inj nodup h₃] at d₂
  exact ⟨_, _, _, rfl, rfl, rfl, d₁.trans d₂⟩

theorem sort_sound : RuleSound env U sortRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [sortRule] at len
  rcases a with _ | ⟨g, _ | ⟨l, _ | ⟨l', _ | ⟨_, _⟩⟩⟩⟩ <;> simp at len
  simp [sortRule] at hc
  have p1 := cons (levelJ (pv 1) (pv 2)) (by simp [sortRule])
  simp at p1
  have g1 : Good env U (levelT l l') := ih _ p1
  subst hc
  show Good env U (eqT g (sortT l) (sortT l') (sortT (ex [sym "lean:succ", l])))
  obtain ⟨l₀, l₀', rfl, rfl, w, w', eq⟩ := g1.level
  apply good_eq
  intro ns Γ hctx
  exact ⟨.sort l₀, .sort l₀', .sort (.succ l₀), rfl, rfl, rfl, .sortDF w w' eq⟩

theorem app_sound : RuleSound env U appRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [appRule] at len
  rcases a with _ | ⟨g, _ | ⟨f, _ | ⟨f', _ | ⟨x, _ | ⟨x', _ | ⟨A, _ | ⟨B, _ | ⟨r, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  simp [appRule] at holds hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (piP (pv 5) (pv 6))) (by simp [appRule])
  have p2 := cons (eqJ (pv 0) (pv 3) (pv 4) (pv 5)) (by simp [appRule])
  simp at p1 p2
  have g1 : Good env U (eqT g f f' (piT A B)) := ih _ p1
  have g2 : Good env U (eqT g x x' A) := ih _ p2
  subst hc
  show Good env U (eqT g (appT f x) (appT f' x') r)
  apply good_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨f₀, f₀', t₁, rfl, rfl, h₁, d₁⟩ := g1.eq hctx
  obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := encN_eq_piT h₁.symm
  obtain ⟨x₀, x₀', t₂, rfl, rfl, h₂, d₂⟩ := g2.eq hctx
  rw [← encN_inj nodup h₂] at d₂
  rw [openVal_eq holds, openT_encN]
  exact ⟨.app f₀ x₀, .app f₀' x₀', B₀.inst x₀, rfl, rfl, rfl, .appDF d₁ d₂⟩

theorem lam_sound : RuleSound env U lamRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lamRule] at len
  rcases a with _ | ⟨g, _ | ⟨A, _ | ⟨A', _ | ⟨u, _ | ⟨x, _ | ⟨b, _ | ⟨b', _ | ⟨B, _ | ⟨body, _ |
    ⟨body', _ | ⟨Bb, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [lamRule] at holds hc
  obtain ⟨hx, habs, hb, hb', hB⟩ := holds
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))) (by simp [lamRule])
  have p2 := cons (eqJ (snocP (pv 0) (pv 4) (pv 1)) (pv 5) (pv 6) (pv 7)) (by simp [lamRule])
  simp at p1 p2
  have g1 : Good env U (eqT g A A' (sortT u)) := ih _ p1
  have g2 : Good env U (eqT (snocT g x A) b b' B) := ih _ p2
  subst hc
  show Good env U (eqT g (lamT A body) (lamT A' body') (piT A Bb))
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply good_eq
  intro ns Γ hctx
  obtain ⟨A₀, A₀', s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encN_eq_sortT hs.symm
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  have fresh : n ∉ ns := fresh_of_absent lenΓ habs
  obtain ⟨b₀, b₀', B₀, rfl, rfl, rfl, d₂⟩ := g2.eq (ctxEnc_extend ⟨rfl, nodup, lenΓ⟩ fresh A₀)
  rw [abstractVal_eq hb, abstractVal_eq hb', abstractVal_eq hB, abstractT_encN fresh,
    abstractT_encN fresh, abstractT_encN fresh]
  exact ⟨.lam A₀ b₀, .lam A₀' b₀', .forallE A₀ B₀, rfl, rfl, rfl, .lamDF d₁ d₂⟩

theorem pi_sound : RuleSound env U piRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [piRule] at len
  rcases a with _ | ⟨g, _ | ⟨A, _ | ⟨A', _ | ⟨u, _ | ⟨v, _ | ⟨x, _ | ⟨b, _ | ⟨b', _ | ⟨body, _ |
    ⟨body', _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [piRule] at holds hc
  obtain ⟨hx, habs, hb, hb'⟩ := holds
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))) (by simp [piRule])
  have p2 := cons (eqJ (snocP (pv 0) (pv 5) (pv 1)) (pv 6) (pv 7) (sortP (pv 4))) (by simp [piRule])
  simp at p1 p2
  have g1 : Good env U (eqT g A A' (sortT u)) := ih _ p1
  have g2 : Good env U (eqT (snocT g x A) b b' (sortT v)) := ih _ p2
  subst hc
  show Good env U (eqT g (piT A body) (piT A' body') (sortT (ex [sym "lean:imax", u, v])))
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply good_eq
  intro ns Γ hctx
  obtain ⟨A₀, A₀', s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encN_eq_sortT hs.symm
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  have fresh : n ∉ ns := fresh_of_absent lenΓ habs
  obtain ⟨b₀, b₀', s₂, rfl, rfl, hs₂, d₂⟩ := g2.eq (ctxEnc_extend ⟨rfl, nodup, lenΓ⟩ fresh A₀)
  obtain ⟨v₀, rfl, rfl⟩ := encN_eq_sortT hs₂.symm
  rw [abstractVal_eq hb, abstractVal_eq hb', abstractT_encN fresh, abstractT_encN fresh]
  exact ⟨.forallE A₀ b₀, .forallE A₀' b₀', .sort (.imax u₀ v₀), rfl, rfl, rfl, .forallEDF d₁ d₂⟩

theorem conv_sound : RuleSound env U convRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [convRule] at len
  rcases a with _ | ⟨g, _ | ⟨A, _ | ⟨B, _ | ⟨u, _ | ⟨x, _ | ⟨x', _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [convRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))) (by simp [convRule])
  have p2 := cons (eqJ (pv 0) (pv 4) (pv 5) (pv 1)) (by simp [convRule])
  simp at p1 p2
  have g1 : Good env U (eqT g A B (sortT u)) := ih _ p1
  have g2 : Good env U (eqT g x x' A) := ih _ p2
  subst hc
  show Good env U (eqT g x x' B)
  apply good_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨A₀, B₀, s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encN_eq_sortT hs.symm
  obtain ⟨x₀, x₀', t, rfl, rfl, ht, d₂⟩ := g2.eq hctx
  rw [← encN_inj nodup ht] at d₂
  exact ⟨x₀, x₀', B₀, rfl, rfl, rfl, .defeqDF d₁ d₂⟩

theorem beta_sound : RuleSound env U betaRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [betaRule] at len
  rcases a with _ | ⟨g, _ | ⟨A, _ | ⟨x, _ | ⟨e, _ | ⟨B, _ | ⟨y, _ | ⟨body, _ | ⟨Bb, _ | ⟨r, _ |
    ⟨rt, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [betaRule] at holds hc
  obtain ⟨hx, habs, hbody, hBb, hr, hrt⟩ := holds
  have p1 := cons (eqJ (snocP (pv 0) (pv 2) (pv 1)) (pv 3) (pv 3) (pv 4)) (by simp [betaRule])
  have p2 := cons (eqJ (pv 0) (pv 5) (pv 5) (pv 1)) (by simp [betaRule])
  simp at p1 p2
  have g1 : Good env U (eqT (snocT g x A) e e B) := ih _ p1
  have g2 : Good env U (eqT g y y A) := ih _ p2
  subst hc
  show Good env U (eqT g (appT (lamT A body) y) r rt)
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply good_eq
  intro ns Γ hctx
  obtain ⟨y₀, y₀', A₀, rfl, hyy, rfl, d₂⟩ := g2.eq hctx
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  rw [← encN_inj nodup hyy] at d₂
  have fresh : n ∉ ns := fresh_of_absent lenΓ habs
  obtain ⟨e₀, e₀', B₀, rfl, hee, rfl, d₁⟩ := g1.eq (ctxEnc_extend ⟨rfl, nodup, lenΓ⟩ fresh A₀)
  rw [← encN_inj (List.nodup_cons.mpr ⟨fresh, nodup⟩) hee] at d₁
  rw [abstractVal_eq hbody, abstractT_encN fresh] at hr
  rw [abstractVal_eq hBb, abstractT_encN fresh] at hrt
  rw [openVal_eq hr, openVal_eq hrt, abstractVal_eq hbody, abstractT_encN fresh, openT_encN,
    openT_encN]
  exact ⟨.app (.lam A₀ e₀) y₀, e₀.inst y₀, B₀.inst y₀, rfl, rfl, rfl, .beta d₁ d₂⟩

theorem eta_sound : RuleSound env U etaRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [etaRule] at len
  rcases a with _ | ⟨g, _ | ⟨e, _ | ⟨A, _ | ⟨B, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [etaRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 1) (piP (pv 2) (pv 3))) (by simp [etaRule])
  simp at p1
  have g1 : Good env U (eqT g e e (piT A B)) := ih _ p1
  subst hc
  show Good env U (eqT g (lamT A (appT e (.idx 0))) e (piT A B))
  apply good_eq
  intro ns Γ hctx
  obtain ⟨e₀, e₀', t, rfl, he, ht, d⟩ := g1.eq hctx
  rw [← encN_inj hctx.2.1 he] at d
  obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := encN_eq_piT ht.symm
  refine ⟨.lam A₀ (.app e₀.lift (.bvar 0)), e₀, .forallE A₀ B₀, ?_, rfl, rfl, .eta d⟩
  simp [encN, encN_lift, encVar]

theorem proofIrrel_sound : RuleSound env U proofIrrelRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [proofIrrelRule] at len
  rcases a with _ | ⟨g, _ | ⟨p, _ | ⟨h, _ | ⟨h', _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [proofIrrelRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 1) (sortP zeroP)) (by simp [proofIrrelRule])
  have p2 := cons (eqJ (pv 0) (pv 2) (pv 2) (pv 1)) (by simp [proofIrrelRule])
  have p3 := cons (eqJ (pv 0) (pv 3) (pv 3) (pv 1)) (by simp [proofIrrelRule])
  simp at p1 p2 p3
  have g1 : Good env U (eqT g p p (sortT (ex [sym "lean:zero"]))) := ih _ p1
  have g2 : Good env U (eqT g h h p) := ih _ p2
  have g3 : Good env U (eqT g h' h' p) := ih _ p3
  subst hc
  show Good env U (eqT g h h' p)
  apply good_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨p₀, p₀', s, rfl, hpp, hs, d₁⟩ := g1.eq hctx
  rw [← encN_inj nodup hpp] at d₁
  obtain ⟨l, rfl, hl⟩ := encN_eq_sortT hs.symm
  have hl0 : l = .zero := encL_inj (by simpa [encL] using hl.symm)
  subst hl0
  obtain ⟨h₀, h₀', t₂, rfl, hhh, ht₂, d₂⟩ := g2.eq hctx
  rw [← encN_inj nodup hhh, ← encN_inj nodup ht₂] at d₂
  obtain ⟨k₀, k₀', t₃, rfl, hkk, ht₃, d₃⟩ := g3.eq hctx
  rw [← encN_inj nodup hkk, ← encN_inj nodup ht₃] at d₃
  exact ⟨h₀, k₀, p₀, rfl, rfl, rfl, .proofIrrel d₁ d₂ d₃⟩

/-- **Every core rule keeps the invariant.** -/
theorem leanRules_sound : ∀ x ∈ leanRules, RuleSound env U x.2 := by
  intro x m
  simp only [leanRules, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [var_sound, lookupHere_sound, lookupThere_sound, symm_sound, trans_sound, sort_sound,
    app_sound, lam_sound, pi_sound, conv_sound, beta_sound, eta_sound, proofIrrel_sound]

/-! ## The environment's rules -/

/-- Levels read off pointwise level facts. -/
theorem levels_of_pointwise : ∀ {as bs : List Tm} (_ : as.length = bs.length),
    (∀ i (hi : i < as.length) (hj : i < bs.length),
      ∃ l l', as[i] = encL l ∧ bs[i] = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l') →
    ∃ ls ls' : List VLevel, as = ls.map encL ∧ bs = ls'.map encL ∧ (∀ l ∈ ls, l.WF U) ∧
      (∀ l ∈ ls', l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ls'
  | [], [], _, _ => ⟨[], [], rfl, rfl, by simp, by simp, .nil⟩
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by simp at len
  | t :: ts, t' :: ts', len, h => by
      obtain ⟨l, l', e, e', w, w', q⟩ := h 0 (by simp) (by simp)
      obtain ⟨ls, ls', rfl, rfl, ws, ws', qs⟩ := levels_of_pointwise (by simpa using len)
        (fun i hi hj => h (i + 1) (by simpa using hi) (by simpa using hj))
      refine ⟨l :: ls, l' :: ls', by simpa using e, by simpa using e', ?_, ?_, .cons q qs⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact w
        · exact ws x m
      · intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact w'
        · exact ws' x m

/-- The values `g :: (as ++ bs)` of a declaration's rule: the context, then the levels. -/
theorem substOf_levels {g : Tm} {as bs : List Tm} :
    (substOf (g :: (as ++ bs)) 0 = some g) ∧
      (∀ i, i < as.length → substOf (g :: (as ++ bs)) (1 + i) = as[i]?) ∧
      (∀ i, i < bs.length → substOf (g :: (as ++ bs)) (1 + as.length + i) = bs[i]?) := by
  refine ⟨rfl, fun i h => ?_, fun i h => ?_⟩
  · simp only [substOf]
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left h]
  · simp only [substOf]
    rw [show 1 + as.length + i = (as.length + i) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem levelArgs_of_map {σ : Subst ℕ Tm} {ls : List VLevel}
    (h : ∀ i, i < ls.length → σ (1 + i) = (ls.map encL)[i]?) : LevelArgs σ 1 ls := by
  intro i hi
  rw [h i hi]
  simp [hi]

theorem const_sound (closed : EnvClosed env) {c : Name} {ci : VConstant}
    (hci : env.constants c = some ci) : RuleSound env U (constRule c ci) := by
  intro fr a ps cc hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  simp only [constRule] at len
  obtain ⟨g, rest, rfl⟩ : ∃ g rest, a = g :: rest := by
    cases a with
    | nil => simp at len
    | cons g rest => exact ⟨g, rest, rfl⟩
  have lenr : rest.length = 2 * ci.uvars := by simpa using len
  obtain ⟨as, bs, rfl, las, lbs⟩ :
      ∃ as bs, rest = as ++ bs ∧ as.length = ci.uvars ∧ bs.length = ci.uvars :=
    ⟨rest.take ci.uvars, rest.drop ci.uvars, (List.take_append_drop _ _).symm,
      by simp [lenr]; omega, by simp [lenr]; omega⟩
  obtain ⟨σ0, σa, σb⟩ := substOf_levels (g := g) (as := as) (bs := bs)
  rw [las] at σb
  have pointwise : ∀ i (hi : i < as.length) (hj : i < bs.length),
      ∃ l l', as[i] = encL l ∧ bs[i] = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l' := by
    intro i hi hj
    obtain ⟨j, mj, ij⟩ := cons (levelJ (pv (1 + i)) (pv (1 + ci.uvars + i))) (by
      simp only [constRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
        List.mem_map, List.mem_range, Function.comp_def]
      exact Or.inr ⟨i, by omega, rfl⟩)
    rw [inst_levelJ_of (L := as[i]) (L' := bs[i])
      (by rw [inst_pv, σa i hi, List.getElem?_eq_getElem hi])
      (by rw [inst_pv, σb i hj, List.getElem?_eq_getElem hj])] at ij
    have gj : Good env U (levelT as[i] bs[i]) := by rw [Option.some.inj ij]; exact ih j mj
    exact gj.level
  obtain ⟨ls, ls', rfl, rfl, ws, ws', qs⟩ := levels_of_pointwise (las.trans lbs.symm) pointwise
  have lls : ls.length = ci.uvars := by simpa using las
  have args : LevelArgs (substOf (g :: (ls.map encL ++ ls'.map encL))) 1 ls :=
    levelArgs_of_map (fun i hi => σa i (by simpa using hi))
  have fa := inst_formals_of las (fun i hi => σa i (by rw [las]; exact hi))
  have fb := inst_formals_of lbs (fun i hi => σb i (by rw [lbs]; exact hi))
  have ht := inst_patE args [] ci.type 0 (closed.constants c ci hci)
  rw [lls] at ht
  simp only [constRule] at hc
  rw [inst_eqJ_of (by rw [inst_pv, σ0]) (inst_constP_of fa) (inst_constP_of fb) ht] at hc
  cases hc
  show Good env U (eqT g (constT (encName c) (ls.map encL)) (constT (encName c) (ls'.map encL))
    (encN [] 0 (ci.type.instL ls)))
  apply good_eq
  intro ns Γ hctx
  have hns := inst_patE args ns ci.type 0 (closed.constants c ci hci)
  have h0 := inst_patE args [] ci.type 0 (closed.constants c ci hci)
  rw [h0] at hns
  exact ⟨.const c ls, .const c ls', ci.type.instL ls, rfl, rfl, Option.some.inj hns,
    .constDF hci ws ws' lls qs⟩

theorem extra_sound (closed : EnvClosed env) {df : VDefEq} (hdf : env.defeqs df) :
    RuleSound env U (extraRule df) := by
  intro fr a ps cc hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  simp only [extraRule] at len
  obtain ⟨g, as, rfl⟩ : ∃ g as, a = g :: as := by
    cases a with
    | nil => simp at len
    | cons g rest => exact ⟨g, rest, rfl⟩
  have las : as.length = df.uvars := by simpa using len
  obtain ⟨σ0, σa, -⟩ := substOf_levels (g := g) (as := as) (bs := [])
  simp only [List.append_nil] at σ0 σa
  have pointwise : ∀ i (hi : i < as.length) (hj : i < as.length),
      ∃ l l', as[i] = encL l ∧ as[i] = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l' := by
    intro i hi _
    obtain ⟨j, mj, ij⟩ := cons (levelJ (pv (1 + i)) (pv (1 + i))) (by
      simp only [extraRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
        List.mem_map, List.mem_range, Function.comp_def]
      exact Or.inr ⟨i, by omega, rfl⟩)
    have hv : (pv (1 + i)).inst (substOf (g :: as)) = some as[i] := by
      rw [inst_pv, σa i hi, List.getElem?_eq_getElem hi]
    rw [inst_levelJ_of hv hv] at ij
    have gj : Good env U (levelT as[i] as[i]) := by rw [Option.some.inj ij]; exact ih j mj
    exact gj.level
  obtain ⟨ls, -, rfl, -, ws, -, -⟩ := levels_of_pointwise rfl pointwise
  have lls : ls.length = df.uvars := by simpa using las
  have args : LevelArgs (substOf (g :: ls.map encL)) 1 ls :=
    levelArgs_of_map (fun i hi => σa i (by simpa using hi))
  obtain ⟨cl, cr, ct⟩ := closed.defeqs df hdf
  have hl := inst_patE args [] df.lhs 0 cl
  have hr := inst_patE args [] df.rhs 0 cr
  have ht := inst_patE args [] df.type 0 ct
  rw [lls] at hl hr ht
  simp only [extraRule] at hc
  rw [inst_eqJ_of (by rw [inst_pv, σ0]) hl hr ht] at hc
  cases hc
  show Good env U (eqT g (encN [] 0 (df.lhs.instL ls)) (encN [] 0 (df.rhs.instL ls))
    (encN [] 0 (df.type.instL ls)))
  apply good_eq
  intro ns Γ hctx
  have el := (inst_patE args ns df.lhs 0 cl).symm.trans (inst_patE args [] df.lhs 0 cl)
  have er := (inst_patE args ns df.rhs 0 cr).symm.trans (inst_patE args [] df.rhs 0 cr)
  have et := (inst_patE args ns df.type 0 ct).symm.trans (inst_patE args [] df.type 0 ct)
  exact ⟨df.lhs.instL ls, df.rhs.instL ls, df.type.instL ls, (Option.some.inj el).symm,
    (Option.some.inj er).symm, (Option.some.inj et).symm, .extra hdf ws lls⟩

theorem level_sound {l l' : VLevel} (h : l.WF U ∧ l'.WF U ∧ l ≈ l') :
    RuleSound env U (levelRule l l') := by
  intro fr a ps cc hi _
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  simp only [levelRule] at hc
  rw [inst_levelJ_of (inst_levelPat _ l) (inst_levelPat _ l')] at hc
  cases hc
  exact good_level ⟨l, l', rfl, rfl, h⟩

/-! ## Soundness -/

/-- **Every judgment the presentation derives from cited terms keeps the invariant.** -/
theorem good_of_derivable [DecidablePred env.defeqs] (closed : EnvClosed env) {fr : Frame}
    {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {j : Tm}
    (d : Derivable (leanPres env U fr) hyps j) : Good env U j := by
  refine Derivable.rec (P := leanPres env U fr) (hyps := hyps) (motive := fun j _ => Good env U j)
    (fun m => good_given (given _ m)) ?_ d
  intro r a ps c hi _ ih
  have ih' : ∀ p ∈ ps, Good env U p := fun p m => ih p m rfl
  change (match leanTable env U r with
    | some ru => ru.instance fr a
    | none => none) = some (ps, c) at hi
  cases r with
  | core s =>
      cases hl : leanRules.lookup s with
      | none => simp [leanTable, hl] at hi
      | some ru =>
          simp only [leanTable, hl] at hi
          exact leanRules_sound (s, ru) (lookup_mem hl) fr a ps c hi ih'
  | const c' =>
      cases hc : env.constants c' with
      | none => simp [leanTable, hc] at hi
      | some ci =>
          simp only [leanTable, hc, Option.map_some] at hi
          exact const_sound closed hc fr a ps c hi ih'
  | extra df =>
      by_cases hd : env.defeqs df
      · simp only [leanTable, hd, ↓reduceIte] at hi
        exact extra_sound closed hd fr a ps c hi ih'
      · simp [leanTable, hd] at hi
  | level l l' =>
      by_cases hd : l.WF U ∧ l'.WF U ∧ l ≈ l'
      · simp only [leanTable, hd] at hi
        exact level_sound hd fr a ps c hi ih'
      · simp [leanTable, hd] at hi

/-- **Soundness**: a derivable encoding of a lean4lean judgment, from cited terms and in any distinct
names, is a lean4lean judgment. -/
theorem sound [DecidablePred env.defeqs] (closed : EnvClosed env) {fr : Frame} {hyps : List Tm}
    (given : ∀ h ∈ hyps, IsGiven h) {ns : List ℕ} {Γ : List VExpr} (nodup : ns.Nodup)
    (len : ns.length = Γ.length) {e e' A : VExpr}
    (d : Derivable (leanPres env U fr) hyps (encEq ns Γ e e' A)) : env.IsDefEq U Γ e e' A := by
  have g : Good env U (eqT (encCtx ns Γ) (encN ns 0 e) (encN ns 0 e') (encN ns 0 A)) :=
    good_of_derivable closed given d
  obtain ⟨e₀, e₀', A₀, h₁, h₂, h₃, d₀⟩ := g.eq ⟨rfl, nodup, len⟩
  rw [encN_inj nodup h₁, encN_inj nodup h₂, encN_inj nodup h₃]
  exact d₀

end Mettapedia.Logic.TierZero.Adequacy.LeanCore
