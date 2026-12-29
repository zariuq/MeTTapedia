module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtTerms

/-!
# Lean's logic with its extensions as a tier-0 presentation: soundness

Whatever the presentation `extPres ext pg E eqs U safety fr` derives from cited terms is a
judgment of the specification: `soundX` says that a derivable encoding of `Γ ⊢ e ≡ e' : A`, in
any distinct names, is `TypedDefEq ext pg E eqs U safety Γ e e' A`, for an environment whose
declared types, values and equations are closed (`Spec.EnvClosed`).

The proof is an invariant of every derivable judgment (`GoodX`): an equality in a context that
encodes a context in distinct names encodes a judgment of `TypedDefEq`; a lookup or a value lookup
encodes one; the level facts are facts about levels. Every rule of the table keeps it
(`extTable_sound`): the fixed rules and `let` (`coreRulesX_soundX`), the literals
(`natLit_soundX`, `strLit_soundX`), constants, unfoldings and equations (`constX_soundX`,
`delta_soundX`, `extra_soundX`), projections (`proj_soundX`), projection reduction
(`projBeta_soundX`) and structure eta (`structEta_soundX`). A projection rule's walk decodes step by
step into a literal walk of the constructor's telescope (`walk_decode`), whose steps depend on
their binders exactly as the declared telescope does (`walk_stepDepends`).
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

section Soundness

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero

/-- A closed term's encoding does not depend on the names. -/
theorem encX_closed (ns ns' : List ℕ) : ∀ (e : Expr) (d : ℕ), e.ClosedN d → encX ns d e = encX ns' d e
  | .bvar i, d, h => by
      simp only [Expr.ClosedN] at h
      simp [encX, encVar_lt h]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, d, h => by
      simp only [Expr.ClosedN] at h
      simp [encX, encX_closed ns ns' f d h.1, encX_closed ns ns' a d h.2]
  | .lam a b, d, h => by
      simp only [Expr.ClosedN] at h
      simp [encX, encX_closed ns ns' a d h.1, encX_closed ns ns' b (d + 1) h.2]
  | .forallE a b, d, h => by
      simp only [Expr.ClosedN] at h
      simp [encX, encX_closed ns ns' a d h.1, encX_closed ns ns' b (d + 1) h.2]
  | .letE a v b, d, h => by
      simp only [Expr.ClosedN] at h
      simp [encX, encX_closed ns ns' a d h.1, encX_closed ns ns' v d h.2.1,
        encX_closed ns ns' b (d + 1) h.2.2]
  | .proj t i s, d, h => by
      simp only [Expr.ClosedN] at h
      simp [encX, encX_closed ns ns' s d h]

/-- **Names and a context**: `G` is the encoding of `Γ` in the names `ns`, which are distinct and as
many as its entries. -/
def CtxEncX (ns : List ℕ) (Γ : List LocalDecl) (G : Tm) : Prop :=
  G = encCtxX ns Γ ∧ ns.Nodup ∧ ns.length = Γ.length

/-- **The invariant of derivable judgments.** An equality in a context that encodes a context in
distinct names encodes a judgment of `TypedDefEq`; a lookup encodes a lookup; level facts are
facts about levels. -/
def GoodX (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop) (U : ℕ)
    (safety : DefinitionSafety) (j : Tm) : Prop :=
  (∀ G A A' T, j = eqT G A A' T → ∀ ns Γ, CtxEncX ns Γ G →
      ∃ e e' t, A = encX ns 0 e ∧ A' = encX ns 0 e' ∧ T = encX ns 0 t ∧
        TypedDefEq ext pg E eqs U safety Γ e e' t) ∧
  (∀ G X T, j = LeanCore.lookupT G X T → ∀ ns Γ, CtxEncX ns Γ G →
      ∃ i t, X = encX ns 0 (.bvar i) ∧ T = encX ns 0 t ∧ LocalTyLookup Γ i t) ∧
  (∀ G X V T, j = vlookupT G X V T → ∀ ns Γ, CtxEncX ns Γ G →
      ∃ i v t, X = encX ns 0 (.bvar i) ∧ V = encX ns 0 v ∧ T = encX ns 0 t ∧
        LocalValLookup Γ i v t) ∧
  (∀ L L', j = levelT L L' → ∃ l l', L = encL l ∧ L' = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l') ∧
  (∀ L, j = levelZeroT L → ∃ l, L = encL l ∧ l ≈ .zero) ∧
  (∀ L, j = neverPropT L → ∃ l, L = encL l ∧ projStructNeverProp pg l)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Equation → Prop} {U : ℕ}
  {safety : DefinitionSafety}

theorem vlookupT_inj {G X V T G' Y W S : Tm} (h : vlookupT G X V T = vlookupT G' Y W S) :
    G = G' ∧ X = Y ∧ V = W ∧ T = S := by
  simpa [vlookupT, jd, ex_inj] using h

theorem goodX_eq {G A A' T : Tm}
    (h : ∀ ns Γ, CtxEncX ns Γ G → ∃ e e' t, A = encX ns 0 e ∧ A' = encX ns 0 e' ∧ T = encX ns 0 t ∧
      TypedDefEq ext pg E eqs U safety Γ e e' t) :
    GoodX ext pg E eqs U safety (eqT G A A' T) := by
  refine ⟨fun G' F F' S e => ?_, fun _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ e => ?_,
    fun _ e => ?_, fun _ e => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := eqT_inj e
    exact h
  all_goals simp [eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
    sym_inj] at e

theorem goodX_lookup {G X T : Tm}
    (h : ∀ ns Γ, CtxEncX ns Γ G → ∃ i t, X = encX ns 0 (.bvar i) ∧ T = encX ns 0 t ∧ LocalTyLookup Γ i t) :
    GoodX ext pg E eqs U safety (LeanCore.lookupT G X T) := by
  refine ⟨fun _ _ _ _ e => ?_, fun G' Y S e => ?_, fun _ _ _ _ e => ?_, fun _ _ e => ?_,
    fun _ e => ?_, fun _ e => ?_⟩
  case refine_2 =>
    obtain ⟨rfl, rfl, rfl⟩ := lookupT_inj e
    exact h
  all_goals simp [eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
    sym_inj] at e

theorem goodX_vlookup {G X V T : Tm}
    (h : ∀ ns Γ, CtxEncX ns Γ G → ∃ i v t, X = encX ns 0 (.bvar i) ∧ V = encX ns 0 v ∧
      T = encX ns 0 t ∧ LocalValLookup Γ i v t) :
    GoodX ext pg E eqs U safety (vlookupT G X V T) := by
  refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ e => ?_, fun G' Y W S e => ?_, fun _ _ e => ?_,
    fun _ e => ?_, fun _ e => ?_⟩
  case refine_3 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := vlookupT_inj e
    exact h
  all_goals simp [eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
    sym_inj] at e

theorem goodX_level {L L' : Tm}
    (h : ∃ l l', L = encL l ∧ L' = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l') :
    GoodX ext pg E eqs U safety (levelT L L') := by
  refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun M M' e => ?_,
    fun _ e => ?_, fun _ e => ?_⟩
  case refine_4 =>
    obtain ⟨rfl, rfl⟩ := levelT_inj e
    exact h
  all_goals simp [eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
    sym_inj] at e

theorem goodX_levelZero {L : Tm} (h : ∃ l, L = encL l ∧ l ≈ .zero) :
    GoodX ext pg E eqs U safety (levelZeroT L) := by
  refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ e => ?_,
    fun M e => ?_, fun _ e => ?_⟩
  case refine_5 =>
    have : L = M := by simpa [levelZeroT, jd, ex_inj] using e
    subst this
    exact h
  all_goals simp [eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
    sym_inj] at e

theorem goodX_neverProp {L : Tm} (h : ∃ l, L = encL l ∧ projStructNeverProp pg l) :
    GoodX ext pg E eqs U safety (neverPropT L) := by
  refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ e => ?_,
    fun _ e => ?_, fun M e => ?_⟩
  case refine_6 =>
    have : L = M := by simpa [neverPropT, jd, ex_inj] using e
    subst this
    exact h
  all_goals simp [eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
    sym_inj] at e

theorem goodX_given {j : Tm} (h : IsGiven j) : GoodX ext pg E eqs U safety j := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ e => ?_,
    fun _ e => ?_, fun _ e => ?_⟩ <;>
    simp [givenTm, eqT, LeanCore.lookupT, vlookupT, levelT, levelZeroT, neverPropT, jd, ex_inj,
      sym_inj] at e

theorem GoodX.eq {G A A' T : Tm} (h : GoodX ext pg E eqs U safety (eqT G A A' T)) {ns : List ℕ}
    {Γ : List LocalDecl} (hc : CtxEncX ns Γ G) :
    ∃ e e' t, A = encX ns 0 e ∧ A' = encX ns 0 e' ∧ T = encX ns 0 t ∧
      TypedDefEq ext pg E eqs U safety Γ e e' t :=
  h.1 G A A' T rfl ns Γ hc

theorem GoodX.lookup {G X T : Tm} (h : GoodX ext pg E eqs U safety (LeanCore.lookupT G X T)) {ns : List ℕ}
    {Γ : List LocalDecl} (hc : CtxEncX ns Γ G) :
    ∃ i t, X = encX ns 0 (.bvar i) ∧ T = encX ns 0 t ∧ LocalTyLookup Γ i t :=
  h.2.1 G X T rfl ns Γ hc

theorem GoodX.vlookup {G X V T : Tm} (h : GoodX ext pg E eqs U safety (vlookupT G X V T))
    {ns : List ℕ} {Γ : List LocalDecl} (hc : CtxEncX ns Γ G) :
    ∃ i v t, X = encX ns 0 (.bvar i) ∧ V = encX ns 0 v ∧ T = encX ns 0 t ∧ LocalValLookup Γ i v t :=
  h.2.2.1 G X V T rfl ns Γ hc

theorem GoodX.level {L L' : Tm} (h : GoodX ext pg E eqs U safety (levelT L L')) :
    ∃ l l', L = encL l ∧ L' = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l' :=
  h.2.2.2.1 L L' rfl

theorem GoodX.levelZero {L : Tm} (h : GoodX ext pg E eqs U safety (levelZeroT L)) :
    ∃ l, L = encL l ∧ l ≈ .zero :=
  h.2.2.2.2.1 L rfl

theorem GoodX.neverProp {L : Tm} (h : GoodX ext pg E eqs U safety (neverPropT L)) :
    ∃ l, L = encL l ∧ projStructNeverProp pg l :=
  h.2.2.2.2.2 L rfl

/-! ## Contexts -/

theorem ctxEncX_snoc {ns : List ℕ} {Γ : List LocalDecl} {g x a : Tm} (h : CtxEncX ns Γ (snocT g x a)) :
    ∃ n ns' A Γ', ns = n :: ns' ∧ Γ = .cdecl A :: Γ' ∧ CtxEncX ns' Γ' g ∧ x = fvar n ∧
      a = encX ns' 0 A ∧ n ∉ ns' := by
  obtain ⟨e, nodup, len⟩ := h
  match ns, Γ, e, nodup, len with
  | n :: ns', .cdecl A :: Γ', e, nodup, len =>
      simp only [encCtxX, snocT, ex_inj, List.cons.injEq, true_and, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨n, ns', A, Γ', rfl, rfl, ⟨rfl, nodup.of_cons, by simpa using len⟩, rfl, rfl,
        (List.nodup_cons.mp nodup).1⟩
  | _ :: _, .ldecl _ _ :: _, e, _, _ => simp [encCtxX, snocT, snocLetT, ex_inj, sym_inj] at e
  | [], _, e, _, _ | _ :: _, [], e, _, _ => simp [encCtxX, snocT, nilT, ex_inj, sym_inj] at e

theorem ctxEncX_snocLet {ns : List ℕ} {Γ : List LocalDecl} {g x a v : Tm}
    (h : CtxEncX ns Γ (snocLetT g x a v)) :
    ∃ n ns' A V Γ', ns = n :: ns' ∧ Γ = .ldecl A V :: Γ' ∧ CtxEncX ns' Γ' g ∧ x = fvar n ∧
      a = encX ns' 0 A ∧ v = encX ns' 0 V ∧ n ∉ ns' := by
  obtain ⟨e, nodup, len⟩ := h
  match ns, Γ, e, nodup, len with
  | n :: ns', .ldecl A V :: Γ', e, nodup, len =>
      simp only [encCtxX, snocLetT, ex_inj, List.cons.injEq, true_and, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨n, ns', A, V, Γ', rfl, rfl, ⟨rfl, nodup.of_cons, by simpa using len⟩, rfl, rfl, rfl,
        (List.nodup_cons.mp nodup).1⟩
  | _ :: _, .cdecl _ :: _, e, _, _ => simp [encCtxX, snocT, snocLetT, ex_inj, sym_inj] at e
  | [], _, e, _, _ | _ :: _, [], e, _, _ => simp [encCtxX, snocLetT, nilT, ex_inj, sym_inj] at e

theorem ctxEncX_extend {ns : List ℕ} {Γ : List LocalDecl} {g : Tm} (h : CtxEncX ns Γ g) {n : ℕ}
    (fresh : n ∉ ns) (A : Expr) :
    CtxEncX (n :: ns) (.cdecl A :: Γ) (snocT g (fvar n) (encX ns 0 A)) := by
  obtain ⟨rfl, nodup, len⟩ := h
  exact ⟨rfl, List.nodup_cons.mpr ⟨fresh, nodup⟩, by simp [len]⟩

theorem ctxEncX_extendLet {ns : List ℕ} {Γ : List LocalDecl} {g : Tm} (h : CtxEncX ns Γ g) {n : ℕ}
    (fresh : n ∉ ns) (A V : Expr) :
    CtxEncX (n :: ns) (.ldecl A V :: Γ) (snocLetT g (fvar n) (encX ns 0 A) (encX ns 0 V)) := by
  obtain ⟨rfl, nodup, len⟩ := h
  exact ⟨rfl, List.nodup_cons.mpr ⟨fresh, nodup⟩, by simp [len]⟩

/-! ## Reading an instance -/

/-- A rule keeps the invariant: an instance whose premises satisfy it has a conclusion that does. -/
def RuleSoundX (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop) (U : ℕ)
    (safety : DefinitionSafety) (ru : Rule) : Prop :=
  ∀ (fr : Frame) (a ps : List Tm) (c : Tm), ru.instance fr a = some (ps, c) →
    (∀ p ∈ ps, GoodX ext pg E eqs U safety p) → GoodX ext pg E eqs U safety c

theorem substOf_lt {a : List Tm} {k : ℕ} (h : k < a.length) :
    substOf a k = some (a.getD k (.idx 0)) := by
  simp [substOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A judgment premise of an instance satisfies the invariant. -/
theorem goodX_of_judg {fr : Frame} {ru : Rule} {a ps : List Tm} {c : Tm}
    (hi : ru.instance fr a = some (ps, c)) (ih : ∀ p ∈ ps, GoodX ext pg E eqs U safety p)
    {p : Pat} (hp : Premise.judg p ∈ ru.prems) {j : Tm} (hj : p.inst (substOf a) = some j) :
    GoodX ext pg E eqs U safety j := by
  obtain ⟨-, -, -, cons⟩ := instance_holds hi
  obtain ⟨j', mj, ij⟩ := cons p (show Kind.consume p ∈ ru.prems.map Premise.kind from
    List.mem_map_of_mem (f := Premise.kind) hp)
  rw [hj] at ij
  cases ij
  exact ih _ mj

theorem holds_of_mem {fr : Frame} {ru : Rule} {a ps : List Tm} {c : Tm}
    (hi : ru.instance fr a = some (ps, c)) {p : Premise} (hp : p ∈ ru.prems) :
    KindHolds fr (substOf a) p.kind := by
  obtain ⟨-, holds, -, -⟩ := instance_holds hi
  exact holds _ (List.mem_map_of_mem (f := Premise.kind) hp)

/-- An `open` premise of an instance computes the opening of its values. -/
theorem open_of_mem {fr : Frame} {ru : Rule} {a ps : List Tm} {c : Tm}
    (hi : ru.instance fr a = some (ps, c)) {r b v : Pat} (hp : Premise.isOpen r b v ∈ ru.prems)
    {B V : Tm} (hb : b.inst (substOf a) = some B) (hv : v.inst (substOf a) = some V) :
    ∃ R, r.inst (substOf a) = some R ∧ openVal B V = some R := by
  obtain ⟨vs, rv, hvs, hr, hf⟩ := holds_of_mem hi hp
  simp only [instAll, hb, hv] at hvs
  cases hvs
  exact ⟨rv, hr, hf⟩

/-- An `absent-from` premise of an instance holds of its values. -/
theorem absent_of_mem {fr : Frame} {ru : Rule} {a ps : List Tm} {c : Tm}
    (hi : ru.instance fr a = some (ps, c)) {x b : Pat} (hp : Premise.absent x b ∈ ru.prems)
    {X B : Tm} (hx : x.inst (substOf a) = some X) (hb : b.inst (substOf a) = some B) :
    absentOk X B = true := by
  obtain ⟨vs, hvs, hf⟩ := holds_of_mem hi hp
  simp only [instAll, hx, hb] at hvs
  cases hvs
  exact hf

/-! ## The fixed rules keep the invariant -/

attribute [local simp] Rule.kinds Premise.kind KindHolds instAll substOf inst_pex inst_pbnd inst_psym
  inst_pv inst_pnum inst_idx eqJ lookupJ levelJ pjd sortP appP lamP piP snocP zeroP succP imaxP
  givenPat snocLetP letP vlookupJ

theorem var_soundX : RuleSoundX ext pg E eqs U safety varRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [varRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at len
  simp [varRule] at hc
  have p1 := cons (lookupJ (pv 0) (pv 1) (pv 2)) (by simp [varRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (LeanCore.lookupT g x t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (eqT g x x t)
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨i, t0, rfl, rfl, look⟩ := g1.lookup hctx
  exact ⟨_, _, _, rfl, rfl, rfl, .bvar look⟩

theorem lookupHere_soundX : RuleSoundX ext pg E eqs U safety lookupHereRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lookupHereRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at len
  simp [lookupHereRule] at hc
  subst hc
  show GoodX ext pg E eqs U safety (LeanCore.lookupT (snocT g x t) x t)
  apply goodX_lookup
  intro ns Γ hctx
  obtain ⟨n, ns', A, Γ', rfl, rfl, _, rfl, rfl, _⟩ := ctxEncX_snoc hctx
  refine ⟨0, A.lift, ?_, (encX_cons_lift n ns' A).symm, .zeroC⟩
  simp [encX, encVar]

/-- The successor lookup through a declaration's encoding. -/
theorem encX_bvar_succ (m : ℕ) (ns : List ℕ) (i : ℕ) :
    encX (m :: ns) 0 (.bvar (i + 1)) = encX ns 0 (.bvar i) := by
  have := encX_cons_liftN m ns (.bvar i) 0
  rw [Expr.liftN_bvar] at this
  simpa using this

theorem lookupThere_soundX : RuleSoundX ext pg E eqs U safety lookupThereRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lookupThereRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨y, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [lookupThereRule] at hc
  have p1 := cons (lookupJ (pv 0) (pv 1) (pv 2)) (by simp [lookupThereRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (LeanCore.lookupT g x t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (LeanCore.lookupT (snocT g y b) x t)
  apply goodX_lookup
  intro ns Γ hctx
  obtain ⟨m, ns', B, Γ', rfl, rfl, hctx', rfl, rfl, _⟩ := ctxEncX_snoc hctx
  obtain ⟨i, t0, rfl, rfl, look⟩ := g1.lookup hctx'
  exact ⟨i + 1, t0.lift, (encX_bvar_succ m ns' i).symm, (encX_cons_lift m ns' t0).symm, .succ look⟩

theorem symm_soundX : RuleSoundX ext pg E eqs U safety symmRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [symmRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨y, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [symmRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (pv 3)) (by simp [symmRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (eqT g x y t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (eqT g y x t)
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨e, e', t0, rfl, rfl, rfl, d⟩ := g1.eq hctx
  exact ⟨_, _, _, rfl, rfl, rfl, d.symm⟩

theorem trans_soundX : RuleSoundX ext pg E eqs U safety transRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [transRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [transRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (pv 4)) (by simp [transRule])
  have p2 := cons (eqJ (pv 0) (pv 2) (pv 3) (pv 4)) (by simp [transRule])
  simp at p1 p2
  have g1 : GoodX ext pg E eqs U safety (eqT g x y t) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT g y z t) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g x z t)
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨e₁, e₂, t₁, rfl, rfl, rfl, d₁⟩ := g1.eq hctx
  obtain ⟨e₂', e₃, t₂, h₂, rfl, h₃, d₂⟩ := g2.eq hctx
  have nodup := hctx.2.1
  rw [← encX_inj nodup h₂, ← encX_inj nodup h₃] at d₂
  exact ⟨_, _, _, rfl, rfl, rfl, d₁.trans d₂⟩

theorem sort_soundX : RuleSoundX ext pg E eqs U safety sortRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [sortRule] at len
  rcases a with _ | ⟨g, _ | ⟨l, _ | ⟨l', _ | ⟨_, _⟩⟩⟩⟩ <;> simp at len
  simp [sortRule] at hc
  have p1 := cons (levelJ (pv 1) (pv 2)) (by simp [sortRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (levelT l l') := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (sortT l) (sortT l') (sortT (ex [sym "lean:succ", l])))
  obtain ⟨l₀, l₀', rfl, rfl, w, w', eq⟩ := g1.level
  apply goodX_eq
  intro ns Γ hctx
  exact ⟨.sort l₀, .sort l₀', .sort (.succ l₀), rfl, rfl, rfl, .sortDF w w' eq⟩

theorem app_soundX : RuleSoundX ext pg E eqs U safety appRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [appRule] at len
  rcases a with _ | ⟨g, _ | ⟨f, _ | ⟨f', _ | ⟨x, _ | ⟨x', _ | ⟨A, _ | ⟨B, _ | ⟨r, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  simp [appRule] at holds hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (piP (pv 5) (pv 6))) (by simp [appRule])
  have p2 := cons (eqJ (pv 0) (pv 3) (pv 4) (pv 5)) (by simp [appRule])
  simp at p1 p2
  have g1 : GoodX ext pg E eqs U safety (eqT g f f' (piT A B)) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT g x x' A) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (appT f x) (appT f' x') r)
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨f₀, f₀', t₁, rfl, rfl, h₁, d₁⟩ := g1.eq hctx
  obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := encX_eq_piT h₁.symm
  obtain ⟨x₀, x₀', t₂, rfl, rfl, h₂, d₂⟩ := g2.eq hctx
  rw [← encX_inj nodup h₂] at d₂
  rw [openVal_eq holds, openT_encX]
  exact ⟨.app f₀ x₀, .app f₀' x₀', B₀.inst x₀, rfl, rfl, rfl, .appDF d₁ d₂⟩

theorem lam_soundX : RuleSoundX ext pg E eqs U safety lamRule := by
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
  have g1 : GoodX ext pg E eqs U safety (eqT g A A' (sortT u)) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT (snocT g x A) b b' B) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (lamT A body) (lamT A' body') (piT A Bb))
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨A₀, A₀', s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encX_eq_sortT hs.symm
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  have fresh : n ∉ ns := fresh_of_absentX lenΓ habs
  obtain ⟨b₀, b₀', B₀, rfl, rfl, rfl, d₂⟩ := g2.eq (ctxEncX_extend ⟨rfl, nodup, lenΓ⟩ fresh A₀)
  rw [abstractVal_eq hb, abstractVal_eq hb', abstractVal_eq hB, abstractT_encX fresh,
    abstractT_encX fresh, abstractT_encX fresh]
  exact ⟨.lam A₀ b₀, .lam A₀' b₀', .forallE A₀ B₀, rfl, rfl, rfl, .lamDF d₁ d₂⟩

theorem pi_soundX : RuleSoundX ext pg E eqs U safety piRule := by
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
  have g1 : GoodX ext pg E eqs U safety (eqT g A A' (sortT u)) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT (snocT g x A) b b' (sortT v)) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (piT A body) (piT A' body') (sortT (ex [sym "lean:imax", u, v])))
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨A₀, A₀', s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encX_eq_sortT hs.symm
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  have fresh : n ∉ ns := fresh_of_absentX lenΓ habs
  obtain ⟨b₀, b₀', s₂, rfl, rfl, hs₂, d₂⟩ := g2.eq (ctxEncX_extend ⟨rfl, nodup, lenΓ⟩ fresh A₀)
  obtain ⟨v₀, rfl, rfl⟩ := encX_eq_sortT hs₂.symm
  rw [abstractVal_eq hb, abstractVal_eq hb', abstractT_encX fresh, abstractT_encX fresh]
  exact ⟨.forallE A₀ b₀, .forallE A₀' b₀', .sort (.imax u₀ v₀), rfl, rfl, rfl, .forallEDF d₁ d₂⟩

theorem conv_soundX : RuleSoundX ext pg E eqs U safety convRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [convRule] at len
  rcases a with _ | ⟨g, _ | ⟨A, _ | ⟨B, _ | ⟨u, _ | ⟨x, _ | ⟨x', _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [convRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))) (by simp [convRule])
  have p2 := cons (eqJ (pv 0) (pv 4) (pv 5) (pv 1)) (by simp [convRule])
  simp at p1 p2
  have g1 : GoodX ext pg E eqs U safety (eqT g A B (sortT u)) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT g x x' A) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g x x' B)
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨A₀, B₀, s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encX_eq_sortT hs.symm
  obtain ⟨x₀, x₀', t, rfl, rfl, ht, d₂⟩ := g2.eq hctx
  rw [← encX_inj nodup ht] at d₂
  exact ⟨x₀, x₀', B₀, rfl, rfl, rfl, .defeqDF d₁ d₂⟩

theorem beta_soundX : RuleSoundX ext pg E eqs U safety betaRule := by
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
  have g1 : GoodX ext pg E eqs U safety (eqT (snocT g x A) e e B) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT g y y A) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (appT (lamT A body) y) r rt)
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨y₀, y₀', A₀, rfl, hyy, rfl, d₂⟩ := g2.eq hctx
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  rw [← encX_inj nodup hyy] at d₂
  have fresh : n ∉ ns := fresh_of_absentX lenΓ habs
  obtain ⟨e₀, e₀', B₀, rfl, hee, rfl, d₁⟩ := g1.eq (ctxEncX_extend ⟨rfl, nodup, lenΓ⟩ fresh A₀)
  rw [← encX_inj (List.nodup_cons.mpr ⟨fresh, nodup⟩) hee] at d₁
  rw [abstractVal_eq hbody, abstractT_encX fresh] at hr
  rw [abstractVal_eq hBb, abstractT_encX fresh] at hrt
  rw [openVal_eq hr, openVal_eq hrt, abstractVal_eq hbody, abstractT_encX fresh, openT_encX,
    openT_encX]
  exact ⟨.app (.lam A₀ e₀) y₀, e₀.inst y₀, B₀.inst y₀, rfl, rfl, rfl, .beta d₁ d₂⟩

theorem eta_soundX : RuleSoundX ext pg E eqs U safety etaRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [etaRule] at len
  rcases a with _ | ⟨g, _ | ⟨e, _ | ⟨A, _ | ⟨B, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [etaRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 1) (piP (pv 2) (pv 3))) (by simp [etaRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (eqT g e e (piT A B)) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (lamT A (appT e (.idx 0))) e (piT A B))
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨e₀, e₀', t, rfl, he, ht, d⟩ := g1.eq hctx
  rw [← encX_inj hctx.2.1 he] at d
  obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := encX_eq_piT ht.symm
  refine ⟨.lam A₀ (.app e₀.lift (.bvar 0)), e₀, .forallE A₀ B₀, ?_, rfl, rfl, .eta d⟩
  simp [encX, encX_lift, encVar]

theorem proofIrrel_soundX : RuleSoundX ext pg E eqs U safety proofIrrelRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [proofIrrelRule] at len
  rcases a with _ | ⟨g, _ | ⟨p, _ | ⟨h, _ | ⟨h', _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [proofIrrelRule] at hc
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 1) (sortP zeroP)) (by simp [proofIrrelRule])
  have p2 := cons (eqJ (pv 0) (pv 2) (pv 2) (pv 1)) (by simp [proofIrrelRule])
  have p3 := cons (eqJ (pv 0) (pv 3) (pv 3) (pv 1)) (by simp [proofIrrelRule])
  simp at p1 p2 p3
  have g1 : GoodX ext pg E eqs U safety (eqT g p p (sortT (ex [sym "lean:zero"]))) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT g h h p) := ih _ p2
  have g3 : GoodX ext pg E eqs U safety (eqT g h' h' p) := ih _ p3
  subst hc
  show GoodX ext pg E eqs U safety (eqT g h h' p)
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨p₀, p₀', s, rfl, hpp, hs, d₁⟩ := g1.eq hctx
  rw [← encX_inj nodup hpp] at d₁
  obtain ⟨l, rfl, hl⟩ := encX_eq_sortT hs.symm
  have hl0 : l = .zero := encL_inj (by simpa [encL] using hl.symm)
  subst hl0
  obtain ⟨h₀, h₀', t₂, rfl, hhh, ht₂, d₂⟩ := g2.eq hctx
  rw [← encX_inj nodup hhh, ← encX_inj nodup ht₂] at d₂
  obtain ⟨k₀, k₀', t₃, rfl, hkk, ht₃, d₃⟩ := g3.eq hctx
  rw [← encX_inj nodup hkk, ← encX_inj nodup ht₃] at d₃
  exact ⟨h₀, k₀, p₀, rfl, rfl, rfl, .proofIrrel d₁ d₂ d₃⟩

/-- **Every core rule keeps the invariant.** -/
theorem leanRules_soundX : ∀ x ∈ leanRules, RuleSoundX ext pg E eqs U safety x.2 := by
  intro x m
  simp only [leanRules, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [var_soundX, lookupHere_soundX, lookupThere_soundX, symm_soundX, trans_soundX, sort_soundX,
    app_soundX, lam_soundX, pi_soundX, conv_soundX, beta_soundX, eta_soundX, proofIrrel_soundX]

/-! ## The context rules and the rules of `let` -/

theorem lookupHereLet_soundX : RuleSoundX ext pg E eqs U safety lookupHereLetRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lookupHereLetRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [lookupHereLetRule] at hc
  subst hc
  show GoodX ext pg E eqs U safety (LeanCore.lookupT (snocLetT g x t w) x t)
  apply goodX_lookup
  intro ns Γ hctx
  obtain ⟨n, ns', A, V, Γ', rfl, rfl, _, rfl, rfl, rfl, _⟩ := ctxEncX_snocLet hctx
  refine ⟨0, A.lift, ?_, (encX_cons_lift n ns' A).symm, .zeroL⟩
  simp [encX, encVar]

theorem lookupThereLet_soundX : RuleSoundX ext pg E eqs U safety lookupThereLetRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [lookupThereLetRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨y, _ | ⟨b, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [lookupThereLetRule] at hc
  have p1 := cons (lookupJ (pv 0) (pv 1) (pv 2)) (by simp [lookupThereLetRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (LeanCore.lookupT g x t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (LeanCore.lookupT (snocLetT g y b w) x t)
  apply goodX_lookup
  intro ns Γ hctx
  obtain ⟨m, ns', B, W, Γ', rfl, rfl, hctx', rfl, rfl, rfl, _⟩ := ctxEncX_snocLet hctx
  obtain ⟨i, t0, rfl, rfl, look⟩ := g1.lookup hctx'
  exact ⟨i + 1, t0.lift, (encX_bvar_succ m ns' i).symm, (encX_cons_lift m ns' t0).symm, .succ look⟩

theorem ctxRulesX_soundX : ∀ x ∈ ctxRulesX, RuleSoundX ext pg E eqs U safety x.2 := by
  intro x m
  simp only [ctxRulesX, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  exacts [lookupHereLet_soundX, lookupThereLet_soundX]

theorem vlookupHere_soundX : RuleSoundX ext pg E eqs U safety vlookupHereRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [vlookupHereRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨t, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [vlookupHereRule] at hc
  subst hc
  show GoodX ext pg E eqs U safety (vlookupT (snocLetT g x t w) x w t)
  apply goodX_vlookup
  intro ns Γ hctx
  obtain ⟨n, ns', A, V, Γ', rfl, rfl, _, rfl, rfl, rfl, _⟩ := ctxEncX_snocLet hctx
  refine ⟨0, V.lift, A.lift, ?_, (encX_cons_lift n ns' V).symm, (encX_cons_lift n ns' A).symm, .zero⟩
  simp [encX, encVar]

theorem vlookupThere_soundX : RuleSoundX ext pg E eqs U safety vlookupThereRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [vlookupThereRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨w, _ | ⟨t, _ | ⟨y, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [vlookupThereRule] at hc
  have p1 := cons (vlookupJ (pv 0) (pv 1) (pv 2) (pv 3)) (by simp [vlookupThereRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (vlookupT g x w t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (vlookupT (snocT g y b) x w t)
  apply goodX_vlookup
  intro ns Γ hctx
  obtain ⟨m, ns', B, Γ', rfl, rfl, hctx', rfl, rfl, _⟩ := ctxEncX_snoc hctx
  obtain ⟨i, w0, t0, rfl, rfl, rfl, look⟩ := g1.vlookup hctx'
  exact ⟨i + 1, w0.lift, t0.lift, (encX_bvar_succ m ns' i).symm, (encX_cons_lift m ns' w0).symm,
    (encX_cons_lift m ns' t0).symm, .succ look⟩

theorem vlookupThereLet_soundX : RuleSoundX ext pg E eqs U safety vlookupThereLetRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [vlookupThereLetRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨w, _ | ⟨t, _ | ⟨y, _ | ⟨b, _ | ⟨u, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  simp [vlookupThereLetRule] at hc
  have p1 := cons (vlookupJ (pv 0) (pv 1) (pv 2) (pv 3)) (by simp [vlookupThereLetRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (vlookupT g x w t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (vlookupT (snocLetT g y b u) x w t)
  apply goodX_vlookup
  intro ns Γ hctx
  obtain ⟨m, ns', B, W, Γ', rfl, rfl, hctx', rfl, rfl, rfl, _⟩ := ctxEncX_snocLet hctx
  obtain ⟨i, w0, t0, rfl, rfl, rfl, look⟩ := g1.vlookup hctx'
  exact ⟨i + 1, w0.lift, t0.lift, (encX_bvar_succ m ns' i).symm, (encX_cons_lift m ns' w0).symm,
    (encX_cons_lift m ns' t0).symm, .succ look⟩

theorem varZeta_soundX (hext : ext = true) : RuleSoundX ext pg E eqs U safety varZetaRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [varZetaRule] at len
  rcases a with _ | ⟨g, _ | ⟨x, _ | ⟨w, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at len
  simp [varZetaRule] at hc
  have p1 := cons (vlookupJ (pv 0) (pv 1) (pv 2) (pv 3)) (by simp [varZetaRule])
  simp at p1
  have g1 : GoodX ext pg E eqs U safety (vlookupT g x w t) := ih _ p1
  subst hc
  show GoodX ext pg E eqs U safety (eqT g x w t)
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨i, w0, t0, rfl, rfl, rfl, look⟩ := g1.vlookup hctx
  exact ⟨_, _, _, rfl, rfl, rfl, .bvarZeta hext look⟩

theorem let_soundX (hext : ext = true) : RuleSoundX ext pg E eqs U safety letRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [letRule] at len
  rcases a with _ | ⟨g, _ | ⟨A, _ | ⟨A', _ | ⟨u, _ | ⟨v, _ | ⟨v', _ | ⟨x, _ | ⟨b, _ | ⟨b', _ | ⟨B, _ |
    ⟨body, _ | ⟨body', _ | ⟨Bb, _ | ⟨r, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [letRule] at holds hc
  obtain ⟨hx, habs, hb, hb', hB, hr⟩ := holds
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 2) (sortP (pv 3))) (by simp [letRule])
  have p2 := cons (eqJ (pv 0) (pv 4) (pv 5) (pv 1)) (by simp [letRule])
  have p3 := cons (eqJ (snocLetP (pv 0) (pv 6) (pv 1) (pv 4)) (pv 7) (pv 8) (pv 9)) (by simp [letRule])
  simp at p1 p2 p3
  have g1 : GoodX ext pg E eqs U safety (eqT g A A' (sortT u)) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT g v v' A) := ih _ p2
  have g3 : GoodX ext pg E eqs U safety (eqT (snocLetT g x A v) b b' B) := ih _ p3
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (letT v A body) (letT v' A' body') r)
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨A₀, A₀', s, rfl, rfl, hs, d₁⟩ := g1.eq hctx
  obtain ⟨u₀, rfl, rfl⟩ := encX_eq_sortT hs.symm
  obtain ⟨v₀, v₀', t, rfl, rfl, ht, d₂⟩ := g2.eq hctx
  rw [← encX_inj nodup ht] at d₂
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  have fresh : n ∉ ns := fresh_of_absentX lenΓ habs
  obtain ⟨b₀, b₀', B₀, rfl, rfl, rfl, d₃⟩ :=
    g3.eq (ctxEncX_extendLet ⟨rfl, nodup, lenΓ⟩ fresh A₀ v₀)
  rw [abstractVal_eq hB, abstractT_encX fresh] at hr
  rw [openVal_eq hr, abstractVal_eq hb, abstractVal_eq hb', abstractT_encX fresh, abstractT_encX fresh,
    openT_encX]
  exact ⟨.letE A₀ v₀ b₀, .letE A₀' v₀' b₀', B₀.inst v₀, rfl, rfl, rfl, .letDF hext d₁ d₂ d₃⟩

theorem zeta_soundX (hext : ext = true) : RuleSoundX ext pg E eqs U safety zetaRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, cons⟩ := instance_holds hi
  simp only [zetaRule] at len
  rcases a with _ | ⟨g, _ | ⟨v, _ | ⟨A, _ | ⟨x, _ | ⟨b, _ | ⟨B, _ | ⟨body, _ | ⟨Bb, _ | ⟨r, _ |
    ⟨rt, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp [zetaRule] at holds hc
  obtain ⟨hx, habs, hbody, hBb, hr, hrt⟩ := holds
  have p1 := cons (eqJ (pv 0) (pv 1) (pv 1) (pv 2)) (by simp [zetaRule])
  have p2 := cons (eqJ (snocLetP (pv 0) (pv 3) (pv 2) (pv 1)) (pv 4) (pv 4) (pv 5)) (by simp [zetaRule])
  simp at p1 p2
  have g1 : GoodX ext pg E eqs U safety (eqT g v v A) := ih _ p1
  have g2 : GoodX ext pg E eqs U safety (eqT (snocLetT g x A v) b b B) := ih _ p2
  subst hc
  show GoodX ext pg E eqs U safety (eqT g (letT v A body) r rt)
  obtain ⟨n, rfl⟩ := name_of_atomKind hx
  apply goodX_eq
  intro ns Γ hctx
  obtain ⟨v₀, v₀', A₀, rfl, hvv, rfl, d₁⟩ := g1.eq hctx
  obtain ⟨rfl, nodup, lenΓ⟩ := hctx
  rw [← encX_inj nodup hvv] at d₁
  have fresh : n ∉ ns := fresh_of_absentX lenΓ habs
  obtain ⟨b₀, b₀', B₀, rfl, hbb, rfl, d₂⟩ := g2.eq (ctxEncX_extendLet ⟨rfl, nodup, lenΓ⟩ fresh A₀ v₀)
  rw [← encX_inj (List.nodup_cons.mpr ⟨fresh, nodup⟩) hbb] at d₂
  rw [abstractVal_eq hbody, abstractT_encX fresh] at hr
  rw [abstractVal_eq hBb, abstractT_encX fresh] at hrt
  rw [openVal_eq hr, openVal_eq hrt, abstractVal_eq hbody, abstractT_encX fresh, openT_encX,
    openT_encX]
  exact ⟨.letE A₀ v₀ b₀, b₀.inst v₀, B₀.inst v₀, rfl, rfl, rfl, .zeta hext d₁ d₂⟩

theorem extRulesX_soundX (hext : ext = true) :
    ∀ x ∈ extRulesX, RuleSoundX ext pg E eqs U safety x.2 := by
  intro x m
  simp only [extRulesX, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [vlookupHere_soundX, vlookupThere_soundX, vlookupThereLet_soundX, varZeta_soundX hext,
    let_soundX hext, zeta_soundX hext]

/-- **Every fixed rule of the fragment keeps the invariant.** -/
theorem coreRulesX_soundX : ∀ x ∈ coreRulesX ext, RuleSoundX ext pg E eqs U safety x.2 := by
  intro x m
  simp only [coreRulesX, List.mem_append] at m
  rcases m with (m | m) | m
  · exact leanRules_soundX x m
  · exact ctxRulesX_soundX x m
  · cases ext with
    | false => simp at m
    | true => exact extRulesX_soundX rfl x m

/-! ## The generated rules keep the invariant -/

theorem level_soundX {l l' : VLevel} (h : l.WF U ∧ l'.WF U ∧ l ≈ l') :
    RuleSoundX ext pg E eqs U safety (levelRule l l') := by
  intro fr a ps cc hi _
  obtain ⟨-, -, hc, -⟩ := instance_holds hi
  simp only [levelRule] at hc
  rw [inst_levelJ_of (inst_levelPat _ l) (inst_levelPat _ l')] at hc
  cases hc
  exact goodX_level ⟨l, l', rfl, rfl, h⟩

theorem levelZero_soundX {l : VLevel} (h : l ≈ .zero) :
    RuleSoundX ext pg E eqs U safety (levelZeroRule l) := by
  intro fr a ps cc hi _
  obtain ⟨-, -, hc, -⟩ := instance_holds hi
  simp only [levelZeroRule] at hc
  rw [inst_levelZeroJ_of (inst_levelPat _ l)] at hc
  cases hc
  exact goodX_levelZero ⟨l, rfl, h⟩

theorem neverProp_soundX {l : VLevel} (h : neverPropB pg l = true) :
    RuleSoundX ext pg E eqs U safety (neverPropRule l) := by
  intro fr a ps cc hi _
  obtain ⟨-, -, hc, -⟩ := instance_holds hi
  simp only [neverPropRule] at hc
  rw [inst_neverPropJ_of (inst_levelPat _ l)] at hc
  cases hc
  exact goodX_neverProp ⟨l, rfl, (neverPropB_iff pg l).mp h⟩

theorem natLit_soundX (hext : ext = true) (hnat : E.lookup natName = some natInductInfo) (n : ℕ) :
    RuleSoundX ext pg E eqs U safety (natLitRule n) := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  simp only [natLitRule] at len
  rcases a with _ | ⟨g, _ | ⟨_, _⟩⟩ <;> simp at len
  have hC := inst_patX_closed (substOf [g]) [] (natLitToConstructor_closed n 0)
    (instL_natLitToConstructor [] n)
  have hN := inst_patX_closed (substOf [g]) [] (e := .const natName []) trivial rfl
  have hg : (pv 0 : Pat).inst (substOf [g]) = some g := rfl
  have p1 := goodX_of_judg (ext := ext) (pg := pg) (E := E) (eqs := eqs) (U := U) (safety := safety)
    hi ih (p := eqJ (pv 0) (patX 0 0 (natLitToConstructor n)) (patX 0 0 (natLitToConstructor n))
      (patX 0 0 (.const natName []))) (by simp [natLitRule]) (inst_eqJ_of hg hC hC hN)
  simp only [natLitRule] at hc
  rw [inst_eqJ_of hg (inst_litP _ _) hC hN] at hc
  cases hc
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  have hcl := encX_closed [] ns _ 0 (natLitToConstructor_closed n 0)
  obtain ⟨e₁, e₁', t₁, h₁, h₁', ht, d⟩ := p1.eq hctx
  rw [hcl] at h₁ h₁'
  rw [← encX_inj nodup h₁, ← encX_inj nodup h₁', ← encX_inj (e₁ := .const natName []) nodup ht] at d
  exact ⟨.lit (.natVal n), natLitToConstructor n, .const natName [], rfl, hcl, rfl, .natLitDF hext hnat d⟩

theorem strLit_soundX (hext : ext = true)
    (hstr : ∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci) (s : String) :
    RuleSoundX ext pg E eqs U safety (strLitRule s) := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  simp only [strLitRule] at len
  rcases a with _ | ⟨g, _ | ⟨_, _⟩⟩ <;> simp at len
  have hC := inst_patX_closed (substOf [g]) [] (strLitToConstructor_closed s 0)
    (instL_strLitToConstructor [] s)
  have hN := inst_patX_closed (substOf [g]) [] (e := .const stringName []) trivial rfl
  have hg : (pv 0 : Pat).inst (substOf [g]) = some g := rfl
  have p1 := goodX_of_judg (ext := ext) (pg := pg) (E := E) (eqs := eqs) (U := U) (safety := safety)
    hi ih (p := eqJ (pv 0) (patX 0 0 (strLitToConstructor s)) (patX 0 0 (strLitToConstructor s))
      (patX 0 0 (.const stringName []))) (by simp [strLitRule]) (inst_eqJ_of hg hC hC hN)
  simp only [strLitRule] at hc
  rw [inst_eqJ_of hg (inst_litP _ _) hC hN] at hc
  cases hc
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  have hcl := encX_closed [] ns _ 0 (strLitToConstructor_closed s 0)
  obtain ⟨e₁, e₁', t₁, h₁, h₁', ht, d⟩ := p1.eq hctx
  rw [hcl] at h₁ h₁'
  rw [← encX_inj nodup h₁, ← encX_inj nodup h₁', ← encX_inj (e₁ := .const stringName []) nodup ht] at d
  exact ⟨.lit (.strVal s), strLitToConstructor s, .const stringName [], rfl, hcl, rfl,
    .strLitDF hext hstr d⟩

theorem constX_soundX (closed : Spec.EnvClosed E eqs) {c : Name} {ci : ConstInfo}
    (hci : E.lookup c = some ci) (hal : constAllowed safety ci) (hwf : ci.type.LevelWF ci.uvars) :
    RuleSoundX ext pg E eqs U safety (constRuleX c ci.uvars ci.type) := by
  intro fr a ps cc hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  simp only [constRuleX] at len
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
      simp only [constRuleX, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
        List.mem_map, List.mem_range, Function.comp_def]
      exact Or.inr ⟨i, by omega, rfl⟩)
    rw [inst_levelJ_of (L := as[i]) (L' := bs[i])
      (by rw [inst_pv, σa i hi, List.getElem?_eq_getElem hi])
      (by rw [inst_pv, σb i hj, List.getElem?_eq_getElem hj])] at ij
    have gj : GoodX ext pg E eqs U safety (levelT as[i] bs[i]) := by
      rw [Option.some.inj ij]; exact ih j mj
    exact gj.level
  obtain ⟨ls, ls', rfl, rfl, ws, ws', qs⟩ := levels_of_pointwise (las.trans lbs.symm) pointwise
  have lls : ls.length = ci.uvars := by simpa using las
  have args : LevelArgs (substOf (g :: (ls.map encL ++ ls'.map encL))) 1 ls :=
    levelArgs_of_map (fun i hi => σa i (by simpa using hi))
  have fa := inst_formals_of las (fun i hi => σa i (by rw [las]; exact hi))
  have fb := inst_formals_of lbs (fun i hi => σb i (by rw [lbs]; exact hi))
  have ht := inst_patX args [] ci.type 0 (closed.type_closed hci)
  rw [lls] at ht
  simp only [constRuleX] at hc
  rw [inst_eqJ_of (by rw [inst_pv, σ0]) (inst_constP_of fa) (inst_constP_of fb) ht] at hc
  cases hc
  show GoodX ext pg E eqs U safety (eqT g (constT (encName c) (ls.map encL))
    (constT (encName c) (ls'.map encL)) (encX [] 0 (ci.type.instL ls)))
  apply goodX_eq
  intro ns Γ hctx
  have hns := inst_patX args ns ci.type 0 (closed.type_closed hci)
  have h0 := inst_patX args [] ci.type 0 (closed.type_closed hci)
  rw [h0] at hns
  exact ⟨.const c ls, .const c ls', ci.type.instL ls, rfl, rfl, Option.some.inj hns,
    .constDF hci hal hwf ws ws' lls qs⟩

/-- **An equation of `k` universe parameters keeps the invariant** when its instances at
well-formed levels are judgments of every context. -/
theorem eqn_soundX {k : ℕ} {lhs rhs ty : Expr} (cl : lhs.ClosedN 0) (cr : rhs.ClosedN 0)
    (ct : ty.ClosedN 0)
    (h : ∀ (Γ : List LocalDecl) (ls : List VLevel), (∀ l ∈ ls, l.WF U) → ls.length = k →
      TypedDefEq ext pg E eqs U safety Γ (lhs.instL ls) (rhs.instL ls) (ty.instL ls)) :
    RuleSoundX ext pg E eqs U safety (eqnRule k lhs rhs ty) := by
  intro fr a ps cc hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  simp only [eqnRule] at len
  obtain ⟨g, as, rfl⟩ : ∃ g as, a = g :: as := by
    cases a with
    | nil => simp at len
    | cons g rest => exact ⟨g, rest, rfl⟩
  have las : as.length = k := by simpa using len
  obtain ⟨σ0, σa, -⟩ := substOf_levels (g := g) (as := as) (bs := [])
  simp only [List.append_nil] at σ0 σa
  have pointwise : ∀ i (hi : i < as.length) (hj : i < as.length),
      ∃ l l', as[i] = encL l ∧ as[i] = encL l' ∧ l.WF U ∧ l'.WF U ∧ l ≈ l' := by
    intro i hi _
    obtain ⟨j, mj, ij⟩ := cons (levelJ (pv (1 + i)) (pv (1 + i))) (by
      simp only [eqnRule, Rule.kinds, Premise.kind, List.map_cons, List.map_map, List.mem_cons,
        List.mem_map, List.mem_range, Function.comp_def]
      exact Or.inr ⟨i, by omega, rfl⟩)
    have hv : (pv (1 + i)).inst (substOf (g :: as)) = some as[i] := by
      rw [inst_pv, σa i hi, List.getElem?_eq_getElem hi]
    rw [inst_levelJ_of hv hv] at ij
    have gj : GoodX ext pg E eqs U safety (levelT as[i] as[i]) := by
      rw [Option.some.inj ij]; exact ih j mj
    exact gj.level
  obtain ⟨ls, -, rfl, -, ws, -, -⟩ := levels_of_pointwise rfl pointwise
  have lls : ls.length = k := by simpa using las
  have args : LevelArgs (substOf (g :: ls.map encL)) 1 ls :=
    levelArgs_of_map (fun i hi => σa i (by simpa using hi))
  have hl := inst_patX args [] lhs 0 cl
  have hr := inst_patX args [] rhs 0 cr
  have ht := inst_patX args [] ty 0 ct
  rw [lls] at hl hr ht
  simp only [eqnRule] at hc
  rw [inst_eqJ_of (by rw [inst_pv, σ0]) hl hr ht] at hc
  cases hc
  show GoodX ext pg E eqs U safety (eqT g (encX [] 0 (lhs.instL ls)) (encX [] 0 (rhs.instL ls))
    (encX [] 0 (ty.instL ls)))
  apply goodX_eq
  intro ns Γ hctx
  have el := (inst_patX args ns lhs 0 cl).symm.trans (inst_patX args [] lhs 0 cl)
  have er := (inst_patX args ns rhs 0 cr).symm.trans (inst_patX args [] rhs 0 cr)
  have et := (inst_patX args ns ty 0 ct).symm.trans (inst_patX args [] ty 0 ct)
  exact ⟨lhs.instL ls, rhs.instL ls, ty.instL ls, (Option.some.inj el).symm,
    (Option.some.inj er).symm, (Option.some.inj et).symm, h Γ ls ws lls⟩

theorem delta_soundX (closed : Spec.EnvClosed E eqs) {c : Name} {ci : ConstInfo} {val : Expr}
    (hci : E.lookup c = some ci) (hal : constAllowed safety ci) (hval : ci.deltaValue? = some val)
    (hwf : ci.type.LevelWF ci.uvars) (hvwf : val.LevelWF ci.uvars) :
    RuleSoundX ext pg E eqs U safety (eqnRule ci.uvars (.const c (VLevel.params ci.uvars)) val ci.type) :=
  eqn_soundX trivial (closed.value_closed hci hval) (closed.type_closed hci) fun Γ ls ws lls => by
    have hl : (Expr.const c (VLevel.params ci.uvars)).instL ls = .const c ls := by
      simp only [Expr.instL, VLevel.inst_map_id lls]
    rw [hl]
    exact .delta hci hal hval hwf hvwf ws lls

theorem extra_soundX (closed : Spec.EnvClosed E eqs) {df : Equation} (hdf : eqs df)
    (hal : eqAllowed safety df) (hl : df.lhs.LevelWF df.uvars) (hr : df.rhs.LevelWF df.uvars)
    (ht : df.type.LevelWF df.uvars) :
    RuleSoundX ext pg E eqs U safety (eqnRule df.uvars df.lhs df.rhs df.type) :=
  let ⟨cl, cr, ct⟩ := closed.eqn_closed hdf
  eqn_soundX cl cr ct fun _ _ ws lls => .extra hdf hal hl hr ht ws lls

/-! ## Lists of values -/

theorem inst_mapM_append {σ : Subst ℕ Tm} : ∀ {ps qs : List Pat} {AS BS : List Tm},
    ps.mapM (TreePat.inst σ) = some AS → qs.mapM (TreePat.inst σ) = some BS →
      (ps ++ qs).mapM (TreePat.inst σ) = some (AS ++ BS)
  | [], qs, AS, BS, h1, h2 => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
      subst h1
      simpa using h2
  | p :: ps, qs, AS, BS, h1, h2 => by
      cases hp : p.inst σ with
      | none => simp [List.mapM_cons, hp] at h1
      | some P =>
          cases hq : ps.mapM (TreePat.inst σ) with
          | none => simp [List.mapM_cons, hp, hq] at h1
          | some AS' =>
              simp only [List.mapM_cons, hp, hq, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at h1
              subst h1
              have := inst_mapM_append (ps := ps) hq h2
              simp [List.mapM_cons, hp, this]

theorem inst_mapM_range {σ : Subst ℕ Tm} {f : ℕ → Pat} {g : ℕ → Tm} : ∀ {n : ℕ},
    (∀ j, j < n → (f j).inst σ = some (g j)) →
      ((List.range n).map f).mapM (TreePat.inst σ) = some ((List.range n).map g)
  | 0, _ => rfl
  | n + 1, h => by
      have h1 := inst_mapM_range (f := f) (g := g) (n := n) (fun j hj => h j (by omega))
      have h2 : ([n].map f).mapM (TreePat.inst σ) = some ([n].map g) := by simp [h n (by omega)]
      rw [List.range_succ, List.map_append, List.map_append]
      exact inst_mapM_append h1 h2

theorem map_range_eq_map {α : Type} {f : ℕ → Tm} {n : ℕ} {es : List α} {g : α → Tm}
    (h : (List.range n).map f = es.map g) :
    es.length = n ∧ ∀ j (hj : j < es.length), f j = g es[j] := by
  have hl : es.length = n := by simpa using (congrArg List.length h).symm
  refine ⟨hl, fun j hj => ?_⟩
  have := congrArg (·[j]?) h
  simpa [List.getElem?_map, List.getElem?_range (by omega : j < n), List.getElem?_eq_getElem hj]
    using this

theorem getD_map_range {α : Type} (f : ℕ → α) {n k : ℕ} (h : k < n) (d : α) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]

/-! ## Walking a constructor's telescope -/

theorem piT_inj {A B A' B' : Tm} (h : piT A B = piT A' B') : A = A' ∧ B = B' := by
  simpa [piT, bnd, ex_inj, Term.node.injEq, Fields.cons.injEq] using h

theorem inst_sortP_of {σ : Subst ℕ Tm} {l : Pat} {L : Tm} (h : l.inst σ = some L) :
    (sortP l).inst σ = some (sortT L) := by
  simp [h, sortT]

theorem inst_piP_of {σ : Subst ℕ Tm} {d b : Pat} {D B : Tm} (hd : d.inst σ = some D)
    (hb : b.inst σ = some B) : (piP d b).inst σ = some (piT D B) := by
  simp [hd, hb, piT]

theorem inst_sortP_zero (σ : Subst ℕ Tm) : (sortP zeroP).inst σ = some (sortT (encL .zero)) := by
  simp [sortT, encL]

theorem openVal_encX (ns : List ℕ) (b v : Expr) :
    openVal (encX ns 1 b) (encX ns 0 v) = some (encX ns 0 (b.inst v)) := by
  simp [openVal, supported_encX, openT_encX]

/-- `e'` is `e` with some of its loose bound variables at or above `k` instantiated, one at a
time. -/
inductive InstAbove (k : ℕ) (e : Expr) : Expr → Prop
  | refl : InstAbove k e e
  | inst {e' : Expr} (x : Expr) {j : ℕ} : k ≤ j → InstAbove k e e' →
      InstAbove k e (e'.inst x j)

namespace InstAbove

/-- Instantiating at or above `k` leaves the occurrences of the variables below `k`. -/
theorem hasLooseBVar {k : ℕ} {e e' : Expr} (h : InstAbove k e e') {i : ℕ} (hi : i < k) :
    e'.hasLooseBVar i = e.hasLooseBVar i := by
  induction h with
  | refl => rfl
  | inst x hj _ ih => rw [Expr.hasLooseBVar_inst_lt _ x (Nat.lt_of_lt_of_le hi hj), ih]

/-- An instance above `k + 1` is an instance above `k`. -/
theorem succ {k : ℕ} {e e' : Expr} (h : InstAbove (k + 1) e e') : InstAbove k e e' := by
  induction h with
  | refl => exact .refl
  | inst x hj _ ih => exact .inst x (by omega) ih

/-- An instance of a product is a product of instances, its body's above `k + 1`. -/
theorem forallE {k : ℕ} {A B e' : Expr} (h : InstAbove k (.forallE A B) e') :
    ∃ A' B', e' = .forallE A' B' ∧ InstAbove k A A' ∧ InstAbove (k + 1) B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | @inst e' x j hj _ ih =>
      obtain ⟨A', B', rfl, hA, hB⟩ := ih
      exact ⟨A'.inst x j, B'.inst x (j + 1), rfl, .inst x hj hA, .inst x (by omega) hB⟩

end InstAbove

/-- **A literal walk depends on its binders as the declared telescope does**: walking
`(∀ ΔC, BC)[ls]` literally, the body of each step mentions the step's binder exactly when the rest
of the declared telescope does (`stepDepends`), whatever the earlier binders are instantiated
at. -/
theorem walk_stepDepends {ΔC : List Expr} {BC : Expr} {ls : List VLevel} {m : ℕ}
    (hm : m < ΔC.length) {dF bF arg : ℕ → Expr}
    (h0 : Expr.forallE (dF 0) (bF 0) = (Expr.forallTel ΔC BC).instL ls)
    (hstep : ∀ t, t < m → (bF t).inst (arg t) = .forallE (dF (t + 1)) (bF (t + 1))) :
    ∀ t, t ≤ m → (bF t).hasLooseBVar 0 = stepDepends ΔC BC t := by
  have body : ∀ t, t ≤ m → InstAbove 0 ((Expr.forallTel (ΔC.drop t) BC).instL ls)
      (.forallE (dF t) (bF t)) →
      InstAbove 1 ((Expr.forallTel (ΔC.drop (t + 1)) BC).instL ls) (bF t) := by
    intro t ht h
    rw [List.drop_eq_getElem_cons (by omega), Expr.forallTel_cons] at h
    simp only [Expr.instL] at h
    obtain ⟨A', B', he, -, hB⟩ := InstAbove.forallE h
    obtain ⟨-, rfl⟩ := Expr.forallE.inj he
    exact hB
  have inv : ∀ t, t ≤ m →
      InstAbove 0 ((Expr.forallTel (ΔC.drop t) BC).instL ls) (.forallE (dF t) (bF t)) := by
    intro t
    induction t with
    | zero =>
        intro _
        rw [List.drop_zero, ← h0]
        exact .refl
    | succ t ih =>
        intro ht
        rw [← hstep t (by omega)]
        exact .inst (arg t) (Nat.le_refl 0) (body t (by omega) (ih (by omega))).succ
  intro t ht
  rw [(body t ht (inv t ht)).hasLooseBVar Nat.zero_lt_one, Expr.hasLooseBVar_instL]
  rfl

/-- **Decoding a walk**: values whose openings, step by step, are products, starting from the
encoding of a product, are the encodings of a literal walk. -/
theorem walk_decode {ns : List ℕ} (nodup : ns.Nodup) {m : ℕ} {Dv Bv : ℕ → Tm} {d0 b0 : Expr}
    {arg : ℕ → Expr} (hD0 : Dv 0 = encX ns 0 d0) (hB0 : Bv 0 = encX ns 1 b0)
    (hopen : ∀ t, t < m →
      openVal (Bv t) (encX ns 0 (arg t)) = some (piT (Dv (t + 1)) (Bv (t + 1)))) :
    ∃ dF bF : ℕ → Expr, dF 0 = d0 ∧ bF 0 = b0 ∧
      (∀ t, t ≤ m → Dv t = encX ns 0 (dF t) ∧ Bv t = encX ns 1 (bF t)) ∧
      ∀ t, t < m → (bF t).inst (arg t) = .forallE (dF (t + 1)) (bF (t + 1)) := by
  have ex : ∀ t, ∃ d b : Expr, t ≤ m → Dv t = encX ns 0 d ∧ Bv t = encX ns 1 b := by
    intro t
    induction t with
    | zero => exact ⟨d0, b0, fun _ => ⟨hD0, hB0⟩⟩
    | succ t ih =>
        obtain ⟨d, b, hdb⟩ := ih
        by_cases ht : t + 1 ≤ m
        · have ho := hopen t ht
          rw [(hdb (by omega)).2, openVal_encX] at ho
          obtain ⟨d', b', -, hd', hb'⟩ := encX_eq_piT (Option.some.inj ho)
          exact ⟨d', b', fun _ => ⟨hd', hb'⟩⟩
        · exact ⟨.sort .zero, .sort .zero, fun h => absurd h ht⟩
  choose dF bF hdb using ex
  refine ⟨dF, bF, encX_inj nodup ((hdb 0 (Nat.zero_le _)).1.symm.trans hD0),
    encX_inj nodup ((hdb 0 (Nat.zero_le _)).2.symm.trans hB0), hdb, fun t ht => ?_⟩
  have ho := hopen t ht
  rw [(hdb t (by omega)).2, openVal_encX, (hdb (t + 1) ht).1, (hdb (t + 1) ht).2] at ho
  have he : encX ns 0 ((bF t).inst (arg t)) = encX ns 0 (.forallE (dF (t + 1)) (bF (t + 1))) :=
    Option.some.inj ho
  exact encX_inj nodup he

/-- At step `0` a walk reads the constructor's own type at the level arguments: its first binder
and the rest of its telescope. -/
theorem walk_inst_zero {σ : Subst ℕ Tm} {ls : List VLevel} (args : LevelArgs σ 1 ls) {nL : ℕ}
    (hl : ls.length = nL) (ns : List ℕ) {ΔC : List Expr} {BC : Expr} (hne : ΔC ≠ [])
    (cl : (Expr.forallTel ΔC BC).ClosedN 0) (w : ℕ) :
    (walkDomP nL ΔC w 0).inst σ = some (encX ns 0 ((ΔC.getD 0 (.sort .zero)).instL ls)) ∧
    (walkBodyP nL ΔC BC w 0).inst σ =
      some (encX ns 1 ((Expr.forallTel (ΔC.drop 1) BC).instL ls)) ∧
    Expr.forallE ((ΔC.getD 0 (.sort .zero)).instL ls)
        ((Expr.forallTel (ΔC.drop 1) BC).instL ls) = (Expr.forallTel ΔC BC).instL ls := by
  subst hl
  obtain ⟨A, Δ, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [Expr.forallTel_cons, Expr.ClosedN] at cl
  exact ⟨inst_patX args ns A 0 cl.1, inst_patX args ns _ 1 cl.2, by simp [Expr.instL]⟩

/-! ## Projections -/

section ProjMem

variable {tn : Name} {nL nP nI : ℕ} {lT : VLevel} {ΔC : List Expr} {BC : Expr} {i : ℕ}
  {guarded : Bool} {unfolding : Option (Expr × Expr)}

theorem projRule_mem_ty :
    Premise.judg (eqJ (pv 0) (projTyP tn nL nP nI) (projTyP tn nL nP nI)
      (sortP (patL 1 nL lT))) ∈ (projRule tn nL nP nI lT ΔC BC i guarded unfolding).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ List.mem_cons_self))))

theorem projRule_mem_s :
    Premise.judg (eqJ (pv 0) (pv (projBase nL nP nI)) (pv (projBase nL nP nI + 1))
      (projTyP tn nL nP nI)) ∈ (projRule tn nL nP nI lT ΔC BC i guarded unfolding).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

theorem projRule_mem_level {j : ℕ} (hj : j < nL) :
    Premise.judg (levelJ (pv (1 + j)) (pv (1 + j))) ∈
      (projRule tn nL nP nI lT ΔC BC i guarded unfolding).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))))

theorem projRule_mem_walk {t : ℕ} (ht : t < nP + i) :
    walkPrem nL ΔC BC (projBase nL nP nI + 2) (stepArgP tn nL nP (projBase nL nP nI)) t ∈
      (projRule tn nL nP nI lT ΔC BC i guarded unfolding).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))))

theorem projRule_mem_guard {t : ℕ} (ht : t ∈ guardSteps nP i ΔC BC) :
    Premise.judg (eqJ (pv 0) (walkDomP nL ΔC (projBase nL nP nI + 2) t)
      (walkDomP nL ΔC (projBase nL nP nI + 2) t) (sortP zeroP)) ∈
      (projRule tn nL nP nI lT ΔC BC i true unfolding).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨t, ht, rfl⟩)))

theorem projRule_mem_field :
    Premise.judg (eqJ (pv 0) (walkDomP nL ΔC (projBase nL nP nI + 2) (nP + i))
      (walkDomP nL ΔC (projBase nL nP nI + 2) (nP + i))
      (sortP (pv (projFieldLvl (projBase nL nP nI) (nP + i))))) ∈
      (projRule tn nL nP nI lT ΔC BC i guarded unfolding).prems :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

theorem projRule_mem_zero :
    Premise.judg (levelZeroJ (pv (projFieldLvl (projBase nL nP nI) (nP + i)))) ∈
      (projRule tn nL nP nI lT ΔC BC i true unfolding).prems :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem projRule_mem_never :
    Premise.judg (neverPropJ (patL 1 nL lT)) ∈
      (projRule tn nL nP nI lT ΔC BC i false unfolding).prems :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem projRule_mem_unfold {T D : Expr} :
    Premise.judg (eqJ (pv 0) (patX 1 nL T) (patX 1 nL D)
      (sortP (pv (projFieldLvl (projBase nL nP nI) (nP + i) + 1)))) ∈
      (projRule tn nL nP nI lT ΔC BC i guarded (some (T, D))).prems :=
  List.mem_append_right _ List.mem_cons_self

end ProjMem

/-- **A projection rule keeps the invariant**: its premises decode into those of `projDF`, its
walk step by step into a literal walk of the constructor's telescope (`walk_decode`), whose steps
depend on their binders as the declared telescope does (`walk_stepDepends`), so the guard's
premises are those of the dependent fields. The type former is declared at a type `T` that stands
for `∀ ΓT, Sort lT`; if `T` is not written so, the rule has the premise that the two are equal. -/
theorem proj_soundX (hext : ext = true) {tn : Name} {T : Expr} {indU nP nI nN : ℕ}
    {allNms : List Name} {isRec isRefl uInd : Bool} {ctorNm : Name} {nF : ℕ} {uCtor : Bool} {i : ℕ}
    {guarded : Bool} {unfolding : Option (Expr × Expr)} {ΓT ΔC : List Expr} {lT : VLevel}
    {BC : Expr}
    (htn : E.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hctor : E.lookup ctorNm =
      some (.ctorInfo ctorNm indU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (stands : T.ArityForm indU (nP + nI) ΓT lT) (clT : T.ClosedN 0)
    (told : T.arity? (nP + nI) = none → unfolding = some (T, Expr.forallTel ΓT (.sort lT)))
    (hΔ : ΔC.length = nP + nF) (hi : i < nF)
    (hwf : (Expr.forallTel ΔC BC).LevelWF indU) (cl : (Expr.forallTel ΔC BC).ClosedN 0) :
    RuleSoundX ext pg E eqs U safety (projRule tn indU nP nI lT ΔC BC i guarded unfolding) := by
  intro fr a ps c hinst ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hinst
  simp only [projRule] at len
  have hne : ΔC ≠ [] := fun h => by simp [h] at hΔ; omega
  have hb : projBase indU nP nI = 1 + indU + nP + nI := rfl
  have hfl : projFieldLvl (projBase indU nP nI) (nP + i) =
      projBase indU nP nI + 2 + 2 * (nP + i) := rfl
  obtain ⟨v, hσ⟩ : ∃ v : ℕ → Tm, ∀ k,
      k < projFieldLvl (projBase indU nP nI) (nP + i) + 1 + unfolding.toList.length →
      (pv k : Pat).inst (substOf a) = some (v k) :=
    ⟨fun k => a.getD k (.idx 0), fun k hk => substOf_lt (by omega)⟩
  have good : ∀ {p : Pat},
      Premise.judg p ∈ (projRule tn indU nP nI lT ΔC BC i guarded unfolding).prems →
      ∀ {j : Tm}, p.inst (substOf a) = some j → GoodX ext pg E eqs U safety j :=
    fun hp _ hj => goodX_of_judg hinst ih hp hj
  have h0 := hσ 0 (by omega)
  -- the levels
  have hlev : ∀ j, j < indU → GoodX ext pg E eqs U safety (levelT (v (1 + j)) (v (1 + j))) :=
    fun j hj => good (projRule_mem_level hj)
      (inst_levelJ_of (hσ (1 + j) (by omega)) (hσ (1 + j) (by omega)))
  obtain ⟨ls, -, hls, -, ws, -, -⟩ := levels_of_pointwise (U := U)
    (as := (List.range indU).map (fun j => v (1 + j)))
    (bs := (List.range indU).map (fun j => v (1 + j))) rfl (fun j hj _ => by
      have hj' : j < indU := by simpa using hj
      simpa using (hlev j hj').level)
  obtain ⟨lls, hlsj⟩ := map_range_eq_map hls
  have args : LevelArgs (substOf a) 1 ls := fun j hj => by
    rw [← hlsj j hj]
    exact hσ (1 + j) (by omega)
  have hLS : (formalsP 1 indU).mapM (TreePat.inst (substOf a)) =
      some ((List.range indU).map (fun j => v (1 + j))) :=
    inst_mapM_range (fun j hj => hσ (1 + j) (by omega))
  have hARGS : (formalsP (1 + indU) (nP + nI)).mapM (TreePat.inst (substOf a)) =
      some ((List.range (nP + nI)).map (fun j => v (1 + indU + j))) :=
    inst_mapM_range (fun j hj => hσ (1 + indU + j) (by omega))
  have hTy : (projTyP tn indU nP nI).inst (substOf a) =
      some (appsT (constT (encName tn) ((List.range indU).map (fun j => v (1 + j))))
        ((List.range (nP + nI)).map (fun j => v (1 + indU + j)))) :=
    inst_appsP (inst_constP_of hLS) hARGS
  have hsort : (patL 1 indU lT).inst (substOf a) = some (encL (lT.inst ls)) := by
    have := inst_patL args lT
    rwa [lls] at this
  have hs1 := hσ (projBase indU nP nI) (by omega)
  have hs2 := hσ (projBase indU nP nI + 1) (by omega)
  have hFL := hσ (projFieldLvl (projBase indU nP nI) (nP + i)) (by omega)
  -- the guard, which does not depend on the context
  have hguard : (guarded = true → ∃ l, v (projFieldLvl (projBase indU nP nI) (nP + i)) = encL l ∧
      l ≈ .zero) ∧ (guarded = false → projStructNeverProp pg (lT.inst ls)) := by
    cases guarded
    · refine ⟨fun h => (nomatch h), fun _ => ?_⟩
      obtain ⟨l, hl, hn⟩ := (good projRule_mem_never (inst_neverPropJ_of hsort)).neverProp
      rwa [encL_inj hl]
    · exact ⟨fun _ => (good projRule_mem_zero (inst_levelZeroJ_of hFL)).levelZero,
        fun h => (nomatch h)⟩
  -- the walk's patterns
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℕ → Tm, ∀ t, t ≤ nP + i →
      (walkDomP indU ΔC (projBase indU nP nI + 2) t).inst (substOf a) = some (Dv t) := by
    refine ⟨fun t => match t with
      | 0 => encX [] 0 ((ΔC.getD 0 (.sort .zero)).instL ls)
      | t + 1 => v (projBase indU nP nI + 2 + 2 * t), fun t ht => ?_⟩
    cases t with
    | zero => exact (walk_inst_zero args lls [] hne cl _).1
    | succ t => exact hσ _ (by omega)
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℕ → Tm, ∀ t, t ≤ nP + i →
      (walkBodyP indU ΔC BC (projBase indU nP nI + 2) t).inst (substOf a) = some (Bv t) := by
    refine ⟨fun t => match t with
      | 0 => encX [] 1 ((Expr.forallTel (ΔC.drop 1) BC).instL ls)
      | t + 1 => v (projBase indU nP nI + 2 + 2 * t + 1), fun t ht => ?_⟩
    cases t with
    | zero => exact (walk_inst_zero args lls [] hne cl _).2.1
    | succ t => exact hσ _ (by omega)
  -- the conclusion
  simp only [projRule] at hc
  rw [inst_eqJ_of h0 (inst_projP_of i (inst_nameP _ tn) hs1)
    (inst_projP_of i (inst_nameP _ tn) hs2) (hDv (nP + i) le_rfl)] at hc
  cases hc
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  -- the structure's type and the two structures
  obtain ⟨eT, eT', sT, hT1, hT2, hS, dT⟩ :=
    (good projRule_mem_ty (inst_eqJ_of h0 hTy hTy (inst_sortP_of hsort))).eq hctx
  rw [← encX_inj nodup (hT1.symm.trans hT2)] at dT
  obtain ⟨sl, rfl, hsl⟩ := encX_eq_sortT hS.symm
  obtain rfl : lT.inst ls = sl := encL_inj hsl
  obtain ⟨c₀, ls', es, rfl, hcn, hls', hes⟩ := encX_eq_constSpine hT1.symm
  have ec : tn = c₀ := encName_inj hcn
  subst ec
  have els : ls' = ls := encL_list_inj ((ex_inj.mp hls').symm.trans hls)
  subst ls'
  obtain ⟨hesl, hesj⟩ := map_range_eq_map hes
  obtain ⟨s₁, s₂, tS, hs₁, hs₂, htS, dS⟩ :=
    (good projRule_mem_s (inst_eqJ_of h0 hs1 hs2 hTy)).eq hctx
  rw [encX_inj nodup (htS.symm.trans hT1)] at dS
  -- the arguments of the steps
  obtain ⟨argE, hargE⟩ : ∃ f : ℕ → Expr, ∀ t, f t = (es.take nP ++
      (List.range i).map (fun j => Expr.proj tn j s₁)).getD t (.sort .zero) := ⟨_, fun _ => rfl⟩
  have hArg : ∀ t, t < nP + i →
      (stepArgP tn indU nP (projBase indU nP nI) t).inst (substOf a) =
        some (encX ns 0 (argE t)) := by
    intro t ht
    rw [hargE]
    by_cases htp : t < nP
    · simp only [stepArgP, htp, ↓reduceIte]
      rw [hσ (1 + indU + t) (by omega), hesj t (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt htp,
        List.getElem?_eq_getElem (by omega)]
      rfl
    · simp only [stepArgP, htp, ↓reduceIte]
      rw [inst_projP_of _ (inst_nameP _ tn) hs1, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp; omega)]
      have hlen : (es.take nP).length = nP := by simp; omega
      rw [hlen, List.getElem?_map, List.getElem?_range (by omega), hs₁]
      rfl
  -- the walk
  have hopen : ∀ t, t < nP + i →
      openVal (Bv t) (encX ns 0 (argE t)) = some (piT (Dv (t + 1)) (Bv (t + 1))) := by
    intro t ht
    obtain ⟨R, hR, ho⟩ := open_of_mem hinst (projRule_mem_walk ht) (hBv t (by omega))
      (hArg t ht)
    rw [inst_piP_of (hDv (t + 1) ht) (hBv (t + 1) ht)] at hR
    cases hR
    exact ho
  obtain ⟨hD0, hB0, h0eq⟩ := walk_inst_zero args lls ns hne cl (projBase indU nP nI + 2)
  rw [hDv 0 (Nat.zero_le _)] at hD0
  rw [hBv 0 (Nat.zero_le _)] at hB0
  obtain ⟨dF, bF, hdF0, hbF0, hdb, hstep⟩ :=
    walk_decode nodup (Option.some.inj hD0) (Option.some.inj hB0) hopen
  have hdep := walk_stepDepends (by omega : nP + i < ΔC.length) (ls := ls)
    (by rw [hdF0, hbF0]; exact h0eq) hstep
  -- the guard's premises on the earlier fields
  have hdom : guarded = true → ∀ t, t ∈ guardSteps nP i ΔC BC →
      TypedDefEq ext pg E eqs U safety Γ (dF t) (dF t) (.sort .zero) := by
    intro hg t ht
    have htN : t < nP + i := List.mem_range.mp (List.mem_filter.mp ht).1
    subst hg
    obtain ⟨d, d', s, hd, hd', hs, dd⟩ := (good (projRule_mem_guard ht)
      (inst_eqJ_of h0 (hDv t (by omega)) (hDv t (by omega)) (inst_sortP_zero _))).eq hctx
    rw [(hdb t (by omega)).1] at hd hd'
    have hz : s = .sort .zero := (encX_inj nodup (d := 0) (e₁ := .sort .zero) hs).symm
    rw [← encX_inj nodup hd, ← encX_inj nodup hd', hz] at dd
    exact dd
  -- the field's type and sort
  obtain ⟨f₁, f₁', s₃, hf1, hf1', hs₃, dField⟩ :=
    (good projRule_mem_field (inst_eqJ_of h0 (hDv (nP + i) le_rfl) (hDv (nP + i) le_rfl)
      (inst_sortP_of hFL))).eq hctx
  rw [(hdb (nP + i) le_rfl).1] at hf1 hf1'
  rw [← encX_inj nodup hf1, ← encX_inj nodup hf1'] at dField
  obtain ⟨fieldLvl, rfl, hflv⟩ := encX_eq_sortT hs₃.symm
  have hgz : guarded = true → fieldLvl ≈ .zero := fun hg => by
    obtain ⟨l, hl, hz⟩ := hguard.1 hg
    rw [hflv] at hl
    rwa [encL_inj hl]
  -- the declared type of the type former
  obtain ⟨vT, hunf⟩ : ∃ vT, T.arity? (nP + nI) = none →
      TypedDefEq ext pg E eqs U safety Γ (T.instL ls)
        ((Expr.forallTel ΓT (.sort lT)).instL ls) (.sort vT) := by
    by_cases hidden : T.arity? (nP + nI) = none
    · obtain rfl := told hidden
      have clD : (Expr.forallTel ΓT (.sort lT)).ClosedN 0 := by
        rcases stands.form with written | ⟨-, c, -⟩
        · exact written ▸ clT
        · exact c
      have iT := inst_patX args ns T 0 clT
      have iD := inst_patX args ns _ 0 clD
      rw [lls] at iT iD
      have hU := hσ (projFieldLvl (projBase indU nP nI) (nP + i) + 1) (by simp)
      obtain ⟨t, t', s, ht, ht', hsort', d⟩ :=
        (good projRule_mem_unfold (inst_eqJ_of h0 iT iD (inst_sortP_of hU))).eq hctx
      obtain ⟨vT, rfl, -⟩ := encX_eq_sortT hsort'.symm
      rw [← encX_inj nodup ht, ← encX_inj nodup ht'] at d
      exact ⟨vT, fun _ => d⟩
    · exact ⟨.zero, fun h => absurd h hidden⟩
  -- the judgment
  have hparams : (es.take nP).length = nP := by simp; omega
  have hindices : (es.drop nP).length = nI := by simp; omega
  rw [← List.take_append_drop nP es] at dT dS
  refine ⟨.proj tn i s₁, .proj tn i s₂, dF (nP + i), by rw [hs₁]; rfl, by rw [hs₂]; rfl,
    (hdb (nP + i) le_rfl).1, ?_⟩
  refine .projDF (rTys := (List.range (nP + i + 1)).map (fun t => .forallE (dF t) (bF t)))
    (stepDoms := (List.range (nP + i)).map dF) (stepBodies := (List.range (nP + i)).map bF)
    (finalBody := bF (nP + i))
    hext htn hctor stands hunf hΔ hi hparams hindices lls lls ws hwf dT dS (by simp) (by simp)
    (by simp)
    ?_ (fun k => ?_) (fun k => ?_) (fun k hk hnp hloose => ?_) ?_ dField ?_
  · rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, hdF0, hbF0, h0eq]
  · rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, getD_map_range _ k.2,
      getD_map_range _ k.2]
  · rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, getD_map_range _ k.2,
      ← hargE, hstep k k.2]
  · rw [getD_map_range _ k.2] at hloose ⊢
    rw [hdep k (by omega)] at hloose
    cases guarded
    · exact absurd (hguard.2 rfl) hnp
    · refine hdom rfl k (List.mem_filter.mpr ⟨List.mem_range.mpr k.2, ?_⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, hloose⟩
  · rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
  · cases guarded
    · exact Or.inl (hguard.2 rfl)
    · exact Or.inr (hgz rfl)

/-! ## Projection reduction and structure eta -/

section ProjBetaMem

variable {tn ctorNm : Name} {nL nP nF : ℕ} {ΔC : List Expr} {BC : Expr} {i : ℕ}

theorem projBetaRule_mem_proj :
    Premise.judg (eqJ (pv 0) (projAppP tn ctorNm nL (nP + nF) i)
      (projAppP tn ctorNm nL (nP + nF) i) (pv (1 + nL + (nP + nF)))) ∈
      (projBetaRule tn ctorNm nL nP nF ΔC BC i).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))

theorem projBetaRule_mem_walk {t : ℕ} (ht : t < nP + nF - 1) :
    walkPrem nL ΔC BC (2 + nL + (nP + nF)) (fun t => pv (1 + nL + t)) t ∈
      (projBetaRule tn ctorNm nL nP nF ΔC BC i).prems :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)))

theorem projBetaRule_mem_arg {t : ℕ} (ht : t < nP + nF) :
    Premise.judg (eqJ (pv 0) (pv (1 + nL + t)) (pv (1 + nL + t))
      (walkDomP nL ΔC (2 + nL + (nP + nF)) t)) ∈
      (projBetaRule tn ctorNm nL nP nF ΔC BC i).prems :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))

theorem projBetaRule_mem_field :
    Premise.judg (eqJ (pv 0) (pv (1 + nL + (nP + i))) (pv (1 + nL + (nP + i)))
      (pv (1 + nL + (nP + nF)))) ∈ (projBetaRule tn ctorNm nL nP nF ΔC BC i).prems :=
  List.mem_append_right _ List.mem_cons_self

end ProjBetaMem

/-- **Projection reduction keeps the invariant**: the projection's typing decodes the levels and
the arguments, the walk decodes into a literal walk of the constructor's telescope over the
arguments, and each argument is typed at its domain. -/
theorem projBeta_soundX (hext : ext = true) {tn : Name} {T : Expr} {indU nP nI nN : ℕ}
    {allNms : List Name} {isRec isRefl uInd : Bool} {ctorNm : Name} {ctorU nF : ℕ}
    {uCtor : Bool} {i : ℕ} {ΔC : List Expr} {BC : Expr}
    (htn : E.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hctor : E.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔ : ΔC.length = nP + nF) (hi : i < nF)
    (cl : (Expr.forallTel ΔC BC).ClosedN 0) :
    RuleSoundX ext pg E eqs U safety (projBetaRule tn ctorNm ctorU nP nF ΔC BC i) := by
  intro fr a ps c hinst ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hinst
  simp only [projBetaRule] at len
  have hne : ΔC ≠ [] := fun h => by simp [h] at hΔ; omega
  obtain ⟨v, hσ⟩ : ∃ v : ℕ → Tm, ∀ k, k < 2 + ctorU + (nP + nF) + 2 * (nP + nF - 1) →
      (pv k : Pat).inst (substOf a) = some (v k) :=
    ⟨fun k => a.getD k (.idx 0), fun k hk => substOf_lt (by omega)⟩
  have good : ∀ {p : Pat}, Premise.judg p ∈ (projBetaRule tn ctorNm ctorU nP nF ΔC BC i).prems →
      ∀ {j : Tm}, p.inst (substOf a) = some j → GoodX ext pg E eqs U safety j :=
    fun hp _ hj => goodX_of_judg hinst ih hp hj
  have hLS : (formalsP 1 ctorU).mapM (TreePat.inst (substOf a)) =
      some ((List.range ctorU).map (fun j => v (1 + j))) :=
    inst_mapM_range (fun j hj => hσ (1 + j) (by omega))
  have hAS : (formalsP (1 + ctorU) (nP + nF)).mapM (TreePat.inst (substOf a)) =
      some ((List.range (nP + nF)).map (fun j => v (1 + ctorU + j))) :=
    inst_mapM_range (fun j hj => hσ (1 + ctorU + j) (by omega))
  have hP : (projAppP tn ctorNm ctorU (nP + nF) i).inst (substOf a) =
      some (projT (encName tn) i (appsT (constT (encName ctorNm)
        ((List.range ctorU).map (fun j => v (1 + j))))
        ((List.range (nP + nF)).map (fun j => v (1 + ctorU + j))))) :=
    inst_projP_of i (inst_nameP _ tn) (inst_appsP (inst_constP_of hLS) hAS)
  have h0 := hσ 0 (by omega)
  have hF := hσ (1 + ctorU + (nP + nF)) (by omega)
  have hA := hσ (1 + ctorU + (nP + i)) (by omega)
  have p1 := good projBetaRule_mem_proj (inst_eqJ_of h0 hP hP hF)
  have p2 := good projBetaRule_mem_field (inst_eqJ_of h0 hA hA hF)
  simp only [projBetaRule] at hc
  rw [inst_eqJ_of h0 hP hA hF] at hc
  cases hc
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨e₁, e₁', f₀, h₁, h₁', hf, d₁⟩ := p1.eq hctx
  rw [← encX_inj nodup (h₁.symm.trans h₁')] at d₁
  obtain ⟨t, s, rfl, ht, hs⟩ := encX_eq_projT h₁.symm
  obtain ⟨c, ls, es, rfl, hcn, hls, hes⟩ := encX_eq_constSpine hs.symm
  obtain ⟨lls, hlsj⟩ := map_range_eq_map (ex_inj.mp hls)
  obtain ⟨hlen, hget⟩ := map_range_eq_map hes
  have et : t = tn := (encName_inj ht).symm
  have ec : c = ctorNm := (encName_inj hcn).symm
  subst et ec
  have args : LevelArgs (substOf a) 1 ls := fun j hj => by
    rw [← hlsj j hj]
    exact hσ (1 + j) (by omega)
  obtain ⟨a₀, a₀', f₁, ha, ha', hf', d₂⟩ := p2.eq hctx
  rw [← encX_inj nodup (ha.symm.trans ha'), encX_inj nodup (hf'.symm.trans hf)] at d₂
  have hai : es[nP + i]? = some a₀ := by
    have := hget (nP + i) (by omega)
    rw [List.getElem?_eq_getElem (by omega)]
    exact congrArg some (encX_inj nodup (this.symm.trans ha))
  -- the arguments
  have hargv : ∀ t, t < nP + nF → v (1 + ctorU + t) = encX ns 0 (es.getD t (.sort .zero)) := by
    intro t ht
    rw [hget t (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  -- the walk over the first `n - 1` arguments
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℕ → Tm, ∀ t, t ≤ nP + nF - 1 →
      (walkDomP ctorU ΔC (2 + ctorU + (nP + nF)) t).inst (substOf a) = some (Dv t) := by
    refine ⟨fun t => match t with
      | 0 => encX ns 0 ((ΔC.getD 0 (.sort .zero)).instL ls)
      | t + 1 => v (2 + ctorU + (nP + nF) + 2 * t), fun t ht => ?_⟩
    cases t with
    | zero => exact (walk_inst_zero args lls ns hne cl _).1
    | succ t => exact hσ _ (by omega)
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℕ → Tm, ∀ t, t ≤ nP + nF - 1 →
      (walkBodyP ctorU ΔC BC (2 + ctorU + (nP + nF)) t).inst (substOf a) = some (Bv t) := by
    refine ⟨fun t => match t with
      | 0 => encX ns 1 ((Expr.forallTel (ΔC.drop 1) BC).instL ls)
      | t + 1 => v (2 + ctorU + (nP + nF) + 2 * t + 1), fun t ht => ?_⟩
    cases t with
    | zero => exact (walk_inst_zero args lls ns hne cl _).2.1
    | succ t => exact hσ _ (by omega)
  have hopen : ∀ t, t < nP + nF - 1 → openVal (Bv t) (encX ns 0 (es.getD t (.sort .zero))) =
      some (piT (Dv (t + 1)) (Bv (t + 1))) := by
    intro t ht
    obtain ⟨R, hR, ho⟩ := open_of_mem hinst (projBetaRule_mem_walk ht) (hBv t (by omega))
      ((hσ (1 + ctorU + t) (by omega)).trans (congrArg some (hargv t (by omega))))
    rw [inst_piP_of (hDv (t + 1) ht) (hBv (t + 1) ht)] at hR
    cases hR
    exact ho
  obtain ⟨hD0, hB0, h0eq⟩ := walk_inst_zero args lls ns hne cl (2 + ctorU + (nP + nF))
  rw [hDv 0 (Nat.zero_le _)] at hD0
  rw [hBv 0 (Nat.zero_le _)] at hB0
  obtain ⟨dF, bF, hdF0, hbF0, hdb, hstep⟩ :=
    walk_decode nodup (Option.some.inj hD0) (Option.some.inj hB0) hopen
  -- each argument at its domain
  have hargT : ∀ t, t < nP + nF → TypedDefEq ext pg E eqs U safety Γ (es.getD t (.sort .zero))
      (es.getD t (.sort .zero)) (dF t) := by
    intro t ht
    obtain ⟨x, x', y, hx, hx', hy, dx⟩ := (good (projBetaRule_mem_arg ht)
      (inst_eqJ_of h0 (hσ _ (by omega)) (hσ _ (by omega)) (hDv t (by omega)))).eq hctx
    rw [hargv t ht] at hx hx'
    rw [(hdb t (by omega)).1] at hy
    rw [← encX_inj nodup hx, ← encX_inj nodup hx', ← encX_inj nodup hy] at dx
    exact dx
  -- the judgment
  refine ⟨_, a₀, f₀, h₁, ha, hf, ?_⟩
  refine .projBeta
    (aTys := (List.range (nP + nF)).map (fun t => .forallE (dF t) (bF t)) ++
      [(bF (nP + nF - 1)).inst (es.getD (nP + nF - 1) (.sort .zero))])
    (aDoms := (List.range (nP + nF)).map dF) (aBodies := (List.range (nP + nF)).map bF)
    hext htn hctor hΔ lls hi hlen hai (by simp) (by simp) (by simp) ?_ (fun k => ?_)
    (fun k => ?_) (fun k => ?_) d₁ d₂
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, hdF0, hbF0, h0eq]
  · rw [List.getElem?_append_left (by simp), List.getElem?_map, List.getElem?_range k.2,
      Option.map_some, getD_map_range _ k.2, getD_map_range _ k.2]
  · by_cases hk : k.val + 1 < nP + nF
    · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
        List.getElem?_range hk, Option.map_some, getD_map_range _ k.2, ← hstep k (by omega)]
    · have hk' : k.val = nP + nF - 1 := by omega
      rw [List.getElem?_append_right (by simp; omega), getD_map_range _ k.2, List.length_map,
        List.length_range, show k.val + 1 - (nP + nF) = 0 by omega, hk']
      rfl
  · rw [getD_map_range _ k.2]
    exact hargT k k.2

/-- **Structure eta keeps the invariant**: the premises decode the structure's type, at the
declared number of levels, and the expansion. -/
theorem structEta_soundX (hext : ext = true) {tn : Name} {T : Expr} {indU nP nN : ℕ}
    {allNms : List Name} {isRefl uInd : Bool} {ctorNm : Name} {ctorU nF : ℕ} {uCtor : Bool}
    {ΔC : List Expr} {BC : Expr}
    (htn : E.lookup tn =
      some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd))
    (hctor : E.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔ : ΔC.length = nP + nF) :
    RuleSoundX ext pg E eqs U safety (structEtaRule tn ctorNm indU nP nF) := by
  intro fr a ps c hinst ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hinst
  simp only [structEtaRule] at len
  obtain ⟨v, hσ⟩ : ∃ v : ℕ → Tm, ∀ k, k < 2 + indU + nP →
      (pv k : Pat).inst (substOf a) = some (v k) :=
    ⟨fun k => a.getD k (.idx 0), fun k hk => substOf_lt (by omega)⟩
  have hLS : (formalsP 2 indU).mapM (TreePat.inst (substOf a)) =
      some ((List.range indU).map (fun j => v (2 + j))) :=
    inst_mapM_range (fun j hj => hσ (2 + j) (by omega))
  have hps : (formalsP (2 + indU) nP).mapM (TreePat.inst (substOf a)) =
      some ((List.range nP).map (fun j => v (2 + indU + j))) :=
    inst_mapM_range (fun j hj => hσ (2 + indU + j) (by omega))
  have hprojs : ((List.range nF).map (fun j => projP (nameP tn) j (pv 1))).mapM
      (TreePat.inst (substOf a)) =
        some ((List.range nF).map (fun j => projT (encName tn) j (v 1))) :=
    inst_mapM_range (fun j _ => inst_projP_of j (inst_nameP _ tn) (hσ 1 (by omega)))
  have hT : (etaTyP tn indU nP).inst (substOf a) =
      some (appsT (constT (encName tn) ((List.range indU).map (fun j => v (2 + j))))
        ((List.range nP).map (fun j => v (2 + indU + j)))) :=
    inst_appsP (inst_constP_of hLS) hps
  have hK : (etaCtorP tn ctorNm indU nP nF).inst (substOf a) =
      some (appsT (constT (encName ctorNm) ((List.range indU).map (fun j => v (2 + j))))
        ((List.range nP).map (fun j => v (2 + indU + j)) ++
          (List.range nF).map (fun j => projT (encName tn) j (v 1)))) :=
    inst_appsP (inst_constP_of hLS) (inst_mapM_append hps hprojs)
  have h0 := hσ 0 (by omega)
  have h1 := hσ 1 (by omega)
  have p1 := goodX_of_judg (ext := ext) (pg := pg) (E := E) (eqs := eqs) (U := U) (safety := safety)
    hinst ih (by simp [structEtaRule]) (inst_eqJ_of h0 h1 h1 hT)
  have p2 := goodX_of_judg (ext := ext) (pg := pg) (E := E) (eqs := eqs) (U := U) (safety := safety)
    hinst ih (by simp [structEtaRule]) (inst_eqJ_of h0 hK hK hT)
  simp only [structEtaRule] at hc
  rw [inst_eqJ_of h0 h1 hK hT] at hc
  cases hc
  apply goodX_eq
  intro ns Γ hctx
  have nodup := hctx.2.1
  obtain ⟨e₀, e₀', t₀, he, he', ht, d₁⟩ := p1.eq hctx
  rw [← encX_inj nodup (he.symm.trans he')] at d₁
  obtain ⟨c, ls, ps₀, rfl, hcn, hls, hps₀⟩ := encX_eq_constSpine ht.symm
  have ec : tn = c := encName_inj hcn
  subst ec
  obtain ⟨lls, -⟩ := map_range_eq_map (ex_inj.mp hls)
  obtain ⟨hlen, -⟩ := map_range_eq_map hps₀
  have hKe : appsT (constT (encName ctorNm) ((List.range indU).map (fun j => v (2 + j))))
      ((List.range nP).map (fun j => v (2 + indU + j)) ++
        (List.range nF).map (fun j => projT (encName tn) j (v 1))) =
      encX ns 0 ((Expr.const ctorNm ls).appN
        (ps₀ ++ (List.range nF).map (fun j => Expr.proj tn j e₀))) := by
    rw [encX_appN, List.map_append, List.map_map, ex_inj.mp hls, hps₀, he]
    rfl
  obtain ⟨k₀, k₀', t₁, hk, hk', ht', d₂⟩ := p2.eq hctx
  rw [hKe] at hk hk'
  rw [← encX_inj nodup hk, ← encX_inj nodup hk', encX_inj nodup (ht'.symm.trans ht)] at d₂
  exact ⟨e₀, _, _, he, hKe, ht, .structEta hext htn hctor hΔ lls hlen d₁ d₂⟩

/-! ## The table keeps the invariant -/

theorem constRuleOf_eq_some {c : Name} {ru : Rule} (h : constRuleOf safety E c = some ru) :
    ∃ ci, E.lookup c = some ci ∧ constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧
      ru = constRuleX c ci.uvars ci.type := by
  unfold constRuleOf at h
  split at h
  next ci hci =>
    split at h
    next hc =>
      cases h
      exact ⟨ci, hci, (constAllowedB_iff _ _).mp hc.1, hc.2, rfl⟩
    next => cases h
  next => cases h

theorem deltaRuleOf_eq_some {c : Name} {ru : Rule} (h : deltaRuleOf safety E c = some ru) :
    ∃ ci val, E.lookup c = some ci ∧ ci.deltaValue? = some val ∧ constAllowed safety ci ∧
      ci.type.LevelWF ci.uvars ∧ val.LevelWF ci.uvars ∧
      ru = eqnRule ci.uvars (.const c (VLevel.params ci.uvars)) val ci.type := by
  unfold deltaRuleOf at h
  split at h
  next ci hci =>
    split at h
    next val hval =>
      split at h
      next hc =>
        cases h
        exact ⟨ci, val, hci, hval, (constAllowedB_iff _ _).mp hc.1, hc.2.1, hc.2.2, rfl⟩
      next => cases h
    next => cases h
  next => cases h

theorem projRuleOf_eq_some {tn : Name} {i : ℕ} {guarded : Bool} {ru : Rule}
    (h : projRuleOf E tn i guarded = some ru) :
    ∃ r Δ l, structDecls? E tn = some r ∧ r.T.arity? (r.nP + r.nI) = some (Δ, l) ∧ i < r.nF ∧
      r.indU = r.ctorU ∧ r.ctorTy.LevelWF r.ctorU ∧
      ru = projRule tn r.indU r.nP r.nI l r.ΔC r.BC i guarded := by
  unfold projRuleOf at h
  split at h
  next r hr =>
    split at h
    next Δ l written =>
      split at h
      next hc =>
        cases h
        exact ⟨r, Δ, l, hr, written, hc.1, hc.2.1, hc.2.2, rfl⟩
      next => cases h
    next => cases h
  next => cases h

theorem projAtRuleOf_eq_some {tn : Name} {i : ℕ} {guarded : Bool} {Δ : List Expr} {l : VLevel}
    {ru : Rule} (h : projAtRuleOf E tn i guarded Δ l = some ru) :
    ∃ r, structDecls? E tn = some r ∧ r.T.ArityForm r.indU (r.nP + r.nI) Δ l ∧ i < r.nF ∧
      r.indU = r.ctorU ∧ r.ctorTy.LevelWF r.ctorU ∧
      ru = projRule tn r.indU r.nP r.nI l r.ΔC r.BC i guarded
        (some (r.T, Expr.forallTel Δ (.sort l))) := by
  unfold projAtRuleOf at h
  split at h
  next r hr =>
    split at h
    next hc =>
      cases h
      obtain ⟨hidden, length, clD, wfD, hi, hU, hwf⟩ := hc
      exact ⟨r, hr, ⟨length, .inr ⟨Option.isNone_iff_eq_none.mp hidden, clD, wfD⟩⟩, hi, hU, hwf, rfl⟩
    next => cases h
  next => cases h

theorem projBetaRuleOf_eq_some {tn : Name} {i : ℕ} {ru : Rule}
    (h : projBetaRuleOf E tn i = some ru) :
    ∃ r, structDecls? E tn = some r ∧ i < r.nF ∧
      ru = projBetaRule tn r.ctorNm r.ctorU r.nP r.nF r.ΔC r.BC i := by
  unfold projBetaRuleOf at h
  split at h
  next r hr =>
    split at h
    next hc =>
      cases h
      exact ⟨r, hr, hc, rfl⟩
    next => cases h
  next => cases h

theorem structEtaRuleOf_eq_some {tn : Name} {ru : Rule} (h : structEtaRuleOf E tn = some ru) :
    ∃ r, structDecls? E tn = some r ∧ r.nI = 0 ∧ r.isRec = false ∧
      ru = structEtaRule tn r.ctorNm r.indU r.nP r.nF := by
  unfold structEtaRuleOf at h
  split at h
  next r hr =>
    split at h
    next hc =>
      cases h
      exact ⟨r, hr, hc.1, hc.2, rfl⟩
    next => cases h
  next => cases h

/-- **Every rule of the table keeps the invariant**, for an environment whose declared types,
values and equations are closed terms. -/
theorem extTable_sound [DecidablePred eqs]
    (closed : Spec.EnvClosed E eqs) {r : RuleNameX} {ru : Rule}
    (h : extTable ext pg E eqs U safety r = some ru) : RuleSoundX ext pg E eqs U safety ru := by
  cases r with
  | core s => exact coreRulesX_soundX (s, ru) (lookup_mem h)
  | const c =>
      obtain ⟨ci, hci, hal, hwf, rfl⟩ := constRuleOf_eq_some h
      exact constX_soundX closed hci hal hwf
  | delta c =>
      obtain ⟨ci, val, hci, hval, hal, hwf, hvwf, rfl⟩ := deltaRuleOf_eq_some h
      exact delta_soundX closed hci hal hval hwf hvwf
  | extra df =>
      simp only [extTable] at h
      split at h
      next hd =>
        cases h
        exact extra_soundX closed hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      next => cases h
  | natLit n =>
      simp only [extTable] at h
      split at h
      next hn =>
        cases h
        exact natLit_soundX hn.1 ((natPreludeB_iff E).mp hn.2) n
      next => cases h
  | strLit s =>
      simp only [extTable] at h
      split at h
      next hs =>
        cases h
        exact strLit_soundX hs.1 ((stringDeclaredB_iff safety E).mp hs.2) s
      next => cases h
  | proj tn i guarded =>
      simp only [extTable] at h
      split at h
      next hext =>
        obtain ⟨r, Δ, l, hr, written, hi, hU, hwf, rfl⟩ := projRuleOf_eq_some h
        obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn, hctor, hΔ⟩ := structDecls?_sound hr
        rw [← hU] at hctor hwf
        exact proj_soundX hext htn hctor (Check.arityForm_of_arity? written)
          (closed.type_closed htn) (fun hidden => by rw [written] at hidden; cases hidden) hΔ hi hwf
          (closed.type_closed hctor)
      next => cases h
  | projAt tn i guarded Δ l =>
      simp only [extTable] at h
      split at h
      next hext =>
        obtain ⟨r, hr, stands, hi, hU, hwf, rfl⟩ := projAtRuleOf_eq_some h
        obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn, hctor, hΔ⟩ := structDecls?_sound hr
        rw [← hU] at hctor hwf
        exact proj_soundX hext htn hctor stands (closed.type_closed htn) (fun _ => rfl) hΔ hi hwf
          (closed.type_closed hctor)
      next => cases h
  | projBeta tn i =>
      simp only [extTable] at h
      split at h
      next hext =>
        obtain ⟨r, hr, hi, rfl⟩ := projBetaRuleOf_eq_some h
        obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn, hctor, hΔ⟩ := structDecls?_sound hr
        exact projBeta_soundX hext htn hctor hΔ hi (closed.type_closed hctor)
      next => cases h
  | structEta tn =>
      simp only [extTable] at h
      split at h
      next hext =>
        obtain ⟨r, hr, hI, hR, rfl⟩ := structEtaRuleOf_eq_some h
        obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn, hctor, hΔ⟩ := structDecls?_sound hr
        rw [hI, hR] at htn
        exact structEta_soundX hext htn hctor hΔ
      next => cases h
  | level l l' =>
      simp only [extTable] at h
      split at h
      next hl =>
        cases h
        exact level_soundX hl
      next => cases h
  | levelZero l =>
      simp only [extTable] at h
      split at h
      next hl =>
        cases h
        exact levelZero_soundX hl.2
      next => cases h
  | neverProp l =>
      simp only [extTable] at h
      split at h
      next hl =>
        cases h
        exact neverProp_soundX hl.2
      next => cases h

/-! ## Soundness -/

/-- **Every judgment the presentation derives from cited terms keeps the invariant.** -/
theorem good_of_derivableX [DecidablePred eqs]
    (closed : Spec.EnvClosed E eqs) {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h)
    {j : Tm} (d : Derivable (extPres ext pg E eqs U safety fr) hyps j) :
    GoodX ext pg E eqs U safety j := by
  refine Derivable.rec (P := extPres ext pg E eqs U safety fr) (hyps := hyps)
    (motive := fun j _ => GoodX ext pg E eqs U safety j) (fun m => goodX_given (given _ m)) ?_ d
  intro r a ps c hi _ ih
  have ih' : ∀ p ∈ ps, GoodX ext pg E eqs U safety p := fun p m => ih p m rfl
  change (match extTable ext pg E eqs U safety r with
    | some ru => ru.instance fr a
    | none => none) = some (ps, c) at hi
  cases hr : extTable ext pg E eqs U safety r with
  | none => simp [hr] at hi
  | some ru =>
      simp only [hr] at hi
      exact extTable_sound closed hr fr a ps c hi ih'

/-- **Soundness**: a derivable encoding of a judgment, from cited terms and in any distinct names,
is a judgment of `TypedDefEq`. -/
theorem soundX [DecidablePred eqs] (closed : Spec.EnvClosed E eqs)
    {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {ns : List ℕ}
    {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length) {e e' A : Expr}
    (d : Derivable (extPres ext pg E eqs U safety fr) hyps (encEqX ns Γ e e' A)) :
    TypedDefEq ext pg E eqs U safety Γ e e' A := by
  have g : GoodX ext pg E eqs U safety
      (eqT (encCtxX ns Γ) (encX ns 0 e) (encX ns 0 e') (encX ns 0 A)) :=
    good_of_derivableX closed given d
  obtain ⟨e₀, e₀', A₀, h₁, h₂, h₃, d₀⟩ := g.eq ⟨rfl, nodup, len⟩
  rw [encX_inj nodup h₁, encX_inj nodup h₂, encX_inj nodup h₃]
  exact d₀

end Soundness

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
