module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPresTerms

/-!
# The rho calculus as a tier-0 presentation: soundness

Whatever `rhoPres fr` derives from cited terms (`given` facts) holds of the paper's rho calculus:
`sc_sound` (structural congruence is the paper's `Congruence`), `ne_sound` (`NameEquivalence`),
`step_sound` (a step from a sealed closed process is a paper `Reduction`), `run_sound` (a run is a
sequence of reductions, up to congruence at the end).

The proof is an invariant of every derivable judgment (`Good`):

* `(rho.sc A B)`: `A` encodes a process exactly when `B` does, and two encoded processes are
  congruent and sealed at the same depths (`ProcRel`); so a derivation never relates an encoding to
  a term that encodes nothing;
* `(rho.ne X Y)`: the same for names (`NameRel`);
* `(rho.subst Q A R)`: at a sealed closed payload and a sealed body, `R` is the paper's
  substitution (`SubstRel`, from `subst_value`);
* `(rho.step P P')`, `(rho.run P P')`: from a sealed closed process, the target encodes a sealed
  closed process reached by one reduction, or by reductions up to congruence (`StepRel`, `RunRel`).

Sealing is part of the invariant because the paper's own congruence does not keep it (its
quote/dequote law spells a bound name `y` as `@*y`); the presentation's does, since its quote/dequote
law is stated on quotations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.Contracts.PaperRho

/-! ## Instantiating patterns -/

theorem inst_pflds (σ : Subst ℕ Tm) : ∀ ps : List Pat,
    TreePatFields.inst σ (pflds ps) = (ps.mapM (TreePat.inst σ)).map flds
  | [] => rfl
  | p :: ps => by
      simp only [pflds, TreePatFields.inst, inst_pflds σ ps, List.mapM_cons, Option.bind_eq_bind,
        Option.pure_def]
      cases p.inst σ <;> cases ps.mapM (TreePat.inst σ) <;> rfl

theorem inst_pex (σ : Subst ℕ Tm) (ps : List Pat) : (pex ps).inst σ = (ps.mapM (TreePat.inst σ)).map ex := by
  simp only [pex, TreePat.inst, inst_pflds, Option.map_map]
  rfl

theorem inst_pbnd (σ : Subst ℕ Tm) (a b : Pat) :
    (pbnd a b).inst σ = (a.inst σ).bind fun x => (b.inst σ).map fun y => bnd x y := by
  simp only [pbnd, TreePat.inst, TreePatFields.inst]
  cases a.inst σ <;> cases b.inst σ <;> rfl

theorem inst_pv (σ : Subst ℕ Tm) (v : ℕ) : (pv v).inst σ = σ v := rfl

theorem inst_psym (σ : Subst ℕ Tm) (s : String) : (psym s).inst σ = some (sym s) := rfl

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

/-! ## The invariant -/

/-- Structural congruence on the image of the encoding. -/
def ProcRel (A B : Tm) : Prop :=
  (IsProc A ↔ IsProc B) ∧
    ∀ p q, A = procT p → B = procT q → Congruence p q ∧ ∀ d, sealedP d p = sealedP d q

/-- Name equivalence on the image of the encoding. -/
def NameRel (X Y : Tm) : Prop :=
  (IsName X ↔ IsName Y) ∧
    ∀ x y, X = nameT x → Y = nameT y → NameEquivalence x y ∧ ∀ d, sealedN d x = sealedN d y

/-- The substitution judgment computes the paper's substitution at sealed arguments. -/
def SubstRel (Q A R : Tm) : Prop :=
  ∀ q b, Q = procT q → A = absT (procT b) → sealedP 0 q = true → sealedP 1 b = true →
    R = procT (substitute q 0 b)

/-- Reductions, then congruence: what a run reaches. -/
def Runs (p p' : Process) : Prop := ∃ p'', Relation.ReflTransGen Reduction p p'' ∧ Congruence p'' p'

/-- A step from a sealed closed process. -/
def StepRel (P P' : Tm) : Prop :=
  ∀ p, P = procT p → sealedP 0 p = true → ∃ p', P' = procT p' ∧ sealedP 0 p' = true ∧ Reduction p p'

/-- A run from a sealed closed process. -/
def RunRel (P P' : Tm) : Prop :=
  ∀ p, P = procT p → sealedP 0 p = true → ∃ p', P' = procT p' ∧ sealedP 0 p' = true ∧ Runs p p'

/-- **The invariant of derivable judgments.** -/
def Good (j : Tm) : Prop :=
  (∀ A B, j = scT A B → ProcRel A B) ∧ (∀ X Y, j = neT X Y → NameRel X Y) ∧
    (∀ Q A R, j = subT Q A R → SubstRel Q A R) ∧ (∀ P P', j = stepT P P' → StepRel P P') ∧
    (∀ P P', j = runT P P' → RunRel P P')

theorem good_sc {A B : Tm} (h : ProcRel A B) : Good (scT A B) := by
  refine ⟨fun A' B' e => ?_, fun _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ e => ?_, fun _ _ e => ?_⟩
  · simp only [scT, jd, ex_inj, List.cons.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl⟩ := e; exact h
  all_goals simp [scT, neT, subT, stepT, runT, jd, ex_inj, sym_inj] at e

theorem good_ne {X Y : Tm} (h : NameRel X Y) : Good (neT X Y) := by
  refine ⟨fun _ _ e => ?_, fun X' Y' e => ?_, fun _ _ _ e => ?_, fun _ _ e => ?_, fun _ _ e => ?_⟩
  rotate_left
  · simp only [neT, jd, ex_inj, List.cons.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl⟩ := e; exact h
  all_goals simp [scT, neT, subT, stepT, runT, jd, ex_inj, sym_inj] at e

theorem good_sub {Q A R : Tm} (h : SubstRel Q A R) : Good (subT Q A R) := by
  refine ⟨fun _ _ e => ?_, fun _ _ e => ?_, fun Q' A' R' e => ?_, fun _ _ e => ?_, fun _ _ e => ?_⟩
  rotate_left 2
  · simp only [subT, jd, ex_inj, List.cons.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e; exact h
  all_goals simp [scT, neT, subT, stepT, runT, jd, ex_inj, sym_inj] at e

theorem good_step {P P' : Tm} (h : StepRel P P') : Good (stepT P P') := by
  refine ⟨fun _ _ e => ?_, fun _ _ e => ?_, fun _ _ _ e => ?_, fun Q Q' e => ?_, fun _ _ e => ?_⟩
  rotate_left 3
  · simp only [stepT, jd, ex_inj, List.cons.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl⟩ := e; exact h
  all_goals simp [scT, neT, subT, stepT, runT, jd, ex_inj, sym_inj] at e

theorem good_run {P P' : Tm} (h : RunRel P P') : Good (runT P P') := by
  refine ⟨fun _ _ e => ?_, fun _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ e => ?_, fun Q Q' e => ?_⟩
  rotate_left 4
  · simp only [runT, jd, ex_inj, List.cons.injEq, true_and, and_true] at e
    obtain ⟨rfl, rfl⟩ := e; exact h
  all_goals simp [scT, neT, subT, stepT, runT, jd, ex_inj, sym_inj] at e

theorem good_given {j : Tm} (h : IsGiven j) : Good j := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨fun _ _ e => ?_, fun _ _ e => ?_, fun _ _ _ e => ?_, fun _ _ e => ?_, fun _ _ e => ?_⟩ <;>
    simp [givenTm, scT, neT, subT, stepT, runT, jd, ex_inj, sym_inj] at e

theorem Good.sc {A B : Tm} (h : Good (scT A B)) : ProcRel A B := h.1 A B rfl
theorem Good.ne {X Y : Tm} (h : Good (neT X Y)) : NameRel X Y := h.2.1 X Y rfl
theorem Good.sub {Q A R : Tm} (h : Good (subT Q A R)) : SubstRel Q A R := h.2.2.1 Q A R rfl
theorem Good.step {P P' : Tm} (h : Good (stepT P P')) : StepRel P P' := h.2.2.2.1 P P' rfl
theorem Good.run {P P' : Tm} (h : Good (runT P P')) : RunRel P P' := h.2.2.2.2 P P' rfl

/-! ## Each rule keeps the invariant -/

/-- A rule keeps the invariant: an instance whose premises satisfy it has a conclusion that does. -/
def RuleSound (ru : Rule) : Prop :=
  ∀ (fr : Frame) (a ps : List Tm) (c : Tm), ru.instance fr a = some (ps, c) → (∀ p ∈ ps, Good p) → Good c

attribute [local simp] Rule.kinds Premise.kind KindHolds instAll substOf inst_pex inst_pbnd inst_psym
  inst_pv scJ neJ subJ stepJ runJ pjd parP sendP recvP absP dropP quoteP nilP holeP commPairsP givenPat

theorem procRel_refl (A : Tm) : ProcRel A A :=
  ⟨Iff.rfl, fun p q hp hq => by rw [hp] at hq; cases procT_inj hq; exact ⟨.refl _, fun _ => rfl⟩⟩

theorem nameRel_refl (X : Tm) : NameRel X X :=
  ⟨Iff.rfl, fun x y hx hy => by rw [hx] at hy; cases nameT_inj hy; exact ⟨.refl _, fun _ => rfl⟩⟩

theorem ProcRel.symm {A B : Tm} (h : ProcRel A B) : ProcRel B A :=
  ⟨h.1.symm, fun p q hp hq => by
    obtain ⟨c, s⟩ := h.2 q p hq hp
    exact ⟨c.symm, fun d => (s d).symm⟩⟩

theorem NameRel.symm {X Y : Tm} (h : NameRel X Y) : NameRel Y X :=
  ⟨h.1.symm, fun x y hx hy => by
    obtain ⟨c, s⟩ := h.2 y x hy hx
    exact ⟨c.symm, fun d => (s d).symm⟩⟩

theorem ProcRel.trans {A B C : Tm} (h₁ : ProcRel A B) (h₂ : ProcRel B C) : ProcRel A C := by
  refine ⟨h₁.1.trans h₂.1, fun p r hp hr => ?_⟩
  obtain ⟨q, hq⟩ := h₁.1.mp ⟨p, hp⟩
  obtain ⟨c₁, s₁⟩ := h₁.2 p q hp hq
  obtain ⟨c₂, s₂⟩ := h₂.2 q r hq hr
  exact ⟨c₁.trans c₂, fun d => (s₁ d).trans (s₂ d)⟩

theorem NameRel.trans {X Y Z : Tm} (h₁ : NameRel X Y) (h₂ : NameRel Y Z) : NameRel X Z := by
  refine ⟨h₁.1.trans h₂.1, fun x z hx hz => ?_⟩
  obtain ⟨y, hy⟩ := h₁.1.mp ⟨x, hx⟩
  obtain ⟨c₁, s₁⟩ := h₁.2 x y hx hy
  obtain ⟨c₂, s₂⟩ := h₂.2 y z hy hz
  exact ⟨c₁.trans c₂, fun d => (s₁ d).trans (s₂ d)⟩

theorem scRefl_sound : RuleSound scReflRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp [scReflRule] at len
  simp [scReflRule] at hc
  subst hc
  exact good_sc (procRel_refl p)

theorem scSymm_sound : RuleSound scSymmRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;> simp [scSymmRule] at len
  simp [scSymmRule] at hc
  have p1 := cons (scJ (pv 0) (pv 1)) (by simp [scSymmRule])
  simp at p1
  have g1 : Good (scT p q) := ih _ p1
  subst hc
  exact good_sc g1.sc.symm

theorem scTrans_sound : RuleSound scTransRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [scTransRule] at len
  simp [scTransRule] at hc
  have p1 := cons (scJ (pv 0) (pv 1)) (by simp [scTransRule])
  have p2 := cons (scJ (pv 1) (pv 2)) (by simp [scTransRule])
  simp at p1 p2
  have g1 : Good (scT p q) := ih _ p1
  have g2 : Good (scT q r) := ih _ p2
  subst hc
  exact good_sc (g1.sc.trans g2.sc)

theorem scUnit_sound : RuleSound scUnitRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨_, _⟩⟩ <;> simp [scUnitRule] at len
  simp [scUnitRule] at hc
  subst hc
  show Good (scT (parT P nilT) P)
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · rw [isProc_parT]; exact ⟨fun h => h.1, fun h => ⟨h, isProc_nilT⟩⟩
  · obtain ⟨a, b, rfl, rfl, hb⟩ := procT_eq_parT.mp hp.symm
    cases procT_inj hq
    cases procT_eq_nilT.mp hb.symm
    exact ⟨.unit _, fun d => by simp [sealedP]⟩

theorem scSwap_sound : RuleSound scSwapRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨Q, _ | ⟨_, _⟩⟩⟩ <;> simp [scSwapRule] at len
  simp [scSwapRule] at hc
  subst hc
  show Good (scT (parT P Q) (parT Q P))
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · rw [isProc_parT, isProc_parT]; exact And.comm
  · obtain ⟨a, b, rfl, rfl, rfl⟩ := procT_eq_parT.mp hp.symm
    obtain ⟨b', a', rfl, hb, ha⟩ := procT_eq_parT.mp hq.symm
    cases procT_inj hb; cases procT_inj ha
    exact ⟨.swap a b, fun d => by simp [sealedP, Bool.and_comm]⟩

theorem scAssoc_sound : RuleSound scAssocRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨Q, _ | ⟨R, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [scAssocRule] at len
  simp [scAssocRule] at hc
  subst hc
  show Good (scT (parT (parT P Q) R) (parT P (parT Q R)))
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · simp only [isProc_parT, and_assoc]
  · obtain ⟨ab, c', rfl, hab, rfl⟩ := procT_eq_parT.mp hp.symm
    obtain ⟨a', b', rfl, rfl, rfl⟩ := procT_eq_parT.mp hab.symm
    obtain ⟨a'', bc, rfl, ha, hbc⟩ := procT_eq_parT.mp hq.symm
    obtain ⟨b'', c'', rfl, hb, hc'⟩ := procT_eq_parT.mp hbc.symm
    cases procT_inj ha; cases procT_inj hb; cases procT_inj hc'
    exact ⟨.assoc a' b' c', fun d => by simp [sealedP, Bool.and_assoc]⟩

theorem scPar_sound : RuleSound scParRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨P', _ | ⟨Q, _ | ⟨Q', _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp [scParRule] at len
  simp [scParRule] at hc
  have p1 := cons (scJ (pv 0) (pv 1)) (by simp [scParRule])
  have p2 := cons (scJ (pv 2) (pv 3)) (by simp [scParRule])
  simp at p1 p2
  have g1 := (ih _ p1 : Good (scT P P')).sc
  have g2 := (ih _ p2 : Good (scT Q Q')).sc
  subst hc
  show Good (scT (parT P Q) (parT P' Q'))
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · rw [isProc_parT, isProc_parT, g1.1, g2.1]
  · obtain ⟨a, b, rfl, rfl, rfl⟩ := procT_eq_parT.mp hp.symm
    obtain ⟨a', b', rfl, ha, hb⟩ := procT_eq_parT.mp hq.symm
    obtain ⟨c₁, s₁⟩ := g1.2 a a' rfl ha
    obtain ⟨c₂, s₂⟩ := g2.2 b b' rfl hb
    exact ⟨.par c₁ c₂, fun d => by simp [sealedP, s₁ d, s₂ d]⟩

theorem scSend_sound : RuleSound scSendRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨X, _ | ⟨Y, _ | ⟨P, _ | ⟨Q, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp [scSendRule] at len
  simp [scSendRule] at hc
  have p1 := cons (neJ (pv 0) (pv 1)) (by simp [scSendRule])
  have p2 := cons (scJ (pv 2) (pv 3)) (by simp [scSendRule])
  simp at p1 p2
  have g1 := (ih _ p1 : Good (neT X Y)).ne
  have g2 := (ih _ p2 : Good (scT P Q)).sc
  subst hc
  show Good (scT (sendT X P) (sendT Y Q))
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · rw [isProc_sendT, isProc_sendT, g1.1, g2.1]
  · obtain ⟨x, a, rfl, rfl, rfl⟩ := procT_eq_sendT.mp hp.symm
    obtain ⟨y, b, rfl, hy, hb⟩ := procT_eq_sendT.mp hq.symm
    obtain ⟨c₁, s₁⟩ := g1.2 x y rfl hy
    obtain ⟨c₂, s₂⟩ := g2.2 a b rfl hb
    exact ⟨.send c₁ c₂, fun d => by simp [sealedP, s₁ d, s₂ d]⟩

theorem scRecv_sound : RuleSound scRecvRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨X, _ | ⟨Y, _ | ⟨P, _ | ⟨Q, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp [scRecvRule] at len
  simp [scRecvRule] at hc
  have p1 := cons (neJ (pv 0) (pv 1)) (by simp [scRecvRule])
  have p2 := cons (scJ (pv 2) (pv 3)) (by simp [scRecvRule])
  simp at p1 p2
  have g1 := (ih _ p1 : Good (neT X Y)).ne
  have g2 := (ih _ p2 : Good (scT P Q)).sc
  subst hc
  show Good (scT (recvT X P) (recvT Y Q))
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · rw [isProc_recvT, isProc_recvT, g1.1, g2.1]
  · obtain ⟨x, a, rfl, rfl, rfl⟩ := procT_eq_recvT.mp hp.symm
    obtain ⟨y, b, rfl, hy, hb⟩ := procT_eq_recvT.mp hq.symm
    obtain ⟨c₁, s₁⟩ := g1.2 x y rfl hy
    obtain ⟨c₂, s₂⟩ := g2.2 a b rfl hb
    exact ⟨.receive c₁ c₂, fun d => by simp [sealedP, s₁ d, s₂ (d + 1)]⟩

theorem scDrop_sound : RuleSound scDropRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨X, _ | ⟨Y, _ | ⟨_, _⟩⟩⟩ <;> simp [scDropRule] at len
  simp [scDropRule] at hc
  have p1 := cons (neJ (pv 0) (pv 1)) (by simp [scDropRule])
  simp at p1
  have g1 := (ih _ p1 : Good (neT X Y)).ne
  subst hc
  show Good (scT (dropT X) (dropT Y))
  refine good_sc ⟨?_, fun p q hp hq => ?_⟩
  · rw [isProc_dropT, isProc_dropT, g1.1]
  · obtain ⟨x, rfl, rfl⟩ := procT_eq_dropT.mp hp.symm
    obtain ⟨y, rfl, hy⟩ := procT_eq_dropT.mp hq.symm
    obtain ⟨c₁, s₁⟩ := g1.2 x y rfl hy
    exact ⟨.drop c₁, fun d => by simp [sealedP, s₁ d]⟩

theorem neRefl_sound : RuleSound neReflRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨X, _ | ⟨_, _⟩⟩ <;> simp [neReflRule] at len
  simp [neReflRule] at hc
  subst hc
  exact good_ne (nameRel_refl X)

theorem neSymm_sound : RuleSound neSymmRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨X, _ | ⟨Y, _ | ⟨_, _⟩⟩⟩ <;> simp [neSymmRule] at len
  simp [neSymmRule] at hc
  have p1 := cons (neJ (pv 0) (pv 1)) (by simp [neSymmRule])
  simp at p1
  have g1 : Good (neT X Y) := ih _ p1
  subst hc
  exact good_ne g1.ne.symm

theorem neTrans_sound : RuleSound neTransRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨X, _ | ⟨Y, _ | ⟨Z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [neTransRule] at len
  simp [neTransRule] at hc
  have p1 := cons (neJ (pv 0) (pv 1)) (by simp [neTransRule])
  have p2 := cons (neJ (pv 1) (pv 2)) (by simp [neTransRule])
  simp at p1 p2
  have g1 : Good (neT X Y) := ih _ p1
  have g2 : Good (neT Y Z) := ih _ p2
  subst hc
  exact good_ne (g1.ne.trans g2.ne)

theorem neQuoteDrop_sound : RuleSound neQuoteDropRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨_, _⟩⟩ <;> simp [neQuoteDropRule] at len
  simp [neQuoteDropRule] at hc
  subst hc
  show Good (neT (quoteT (dropT (quoteT P))) (quoteT P))
  refine good_ne ⟨?_, fun x y hx hy => ?_⟩
  · rw [isName_quoteT, isProc_dropT, isName_quoteT]
  · obtain ⟨c, rfl, hc⟩ := nameT_eq_quoteT.mp hx.symm
    obtain ⟨z, rfl, hz⟩ := procT_eq_dropT.mp hc.symm
    obtain ⟨c', rfl, hc'⟩ := nameT_eq_quoteT.mp hz.symm
    obtain ⟨c'', rfl, hc''⟩ := nameT_eq_quoteT.mp hy.symm
    cases procT_inj (hc'.symm.trans hc'')
    exact ⟨.quote_drop (.quote c'), fun d => by simp [sealedN, sealedP]⟩

theorem neQuote_sound : RuleSound neQuoteRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨Q, _ | ⟨_, _⟩⟩⟩ <;> simp [neQuoteRule] at len
  simp [neQuoteRule] at hc
  have p1 := cons (scJ (pv 0) (pv 1)) (by simp [neQuoteRule])
  simp at p1
  have g1 := (ih _ p1 : Good (scT P Q)).sc
  subst hc
  show Good (neT (quoteT P) (quoteT Q))
  refine good_ne ⟨?_, fun x y hx hy => ?_⟩
  · rw [isName_quoteT, isName_quoteT, g1.1]
  · obtain ⟨a, rfl, rfl⟩ := nameT_eq_quoteT.mp hx.symm
    obtain ⟨b, rfl, hb⟩ := nameT_eq_quoteT.mp hy.symm
    obtain ⟨c₁, s₁⟩ := g1.2 a b rfl hb
    exact ⟨.quote c₁, fun d => by simp [sealedN, s₁ 0]⟩

theorem inst_commPairsP {σ : Subst ℕ Tm} {q : Pat} {Q : Tm} (h : q.inst σ = some Q) :
    (commPairsP q).inst σ = some (commPairsT Q) := by
  simp [commPairsT, h, dropT, holeT, quoteT]

theorem subst_sound : RuleSound substRule := by
  intro fr a ps c hi ih
  obtain ⟨len, holds, hc, -⟩ := instance_holds hi
  rcases a with _ | ⟨Q, _ | ⟨B, _ | ⟨B₁, _ | ⟨R, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp [substRule] at len
  simp [substRule] at holds hc
  obtain ⟨-, hf, hg⟩ := holds
  subst hc
  show Good (subT Q (absT B) R)
  refine good_sub fun q b hq hb sq sb => ?_
  have hB : B = procT b := by simpa [absT, bnd_inj] using hb
  subst hq hB
  exact subst_value sq sb hf hg

theorem comm_sound : RuleSound commRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨X, _ | ⟨Q, _ | ⟨Y, _ | ⟨B, _ | ⟨Rest, _ | ⟨R, _ | ⟨P', _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [commRule] at len
  simp [commRule] at hc
  have p1 := cons (scJ (pv 0) (parP (parP (sendP (pv 1) (pv 2)) (recvP (pv 3) (pv 4))) (pv 5)))
    (by simp [commRule])
  have p2 := cons (neJ (pv 1) (pv 3)) (by simp [commRule])
  have p3 := cons (subJ (pv 2) (absP (pv 4)) (pv 6)) (by simp [commRule])
  have p4 := cons (scJ (parP (pv 6) (pv 5)) (pv 7)) (by simp [commRule])
  simp at p1 p2 p3 p4
  have g1 := (ih _ p1 : Good (scT P (parT (parT (sendT X Q) (recvT Y B)) Rest))).sc
  have g2 := (ih _ p2 : Good (neT X Y)).ne
  have g3 := (ih _ p3 : Good (subT Q (absT B) R)).sub
  have g4 := (ih _ p4 : Good (scT (parT R Rest) P')).sc
  subst hc
  show Good (stepT P P')
  refine good_step fun p hp sp => ?_
  obtain ⟨red, hred⟩ := g1.1.mp ⟨p, hp⟩
  obtain ⟨c₁, s₁⟩ := g1.2 p red hp hred
  obtain ⟨sr, r₀, rfl, hsr, rfl⟩ := procT_eq_parT.mp hred.symm
  obtain ⟨snd, rcv, rfl, hsnd, hrcv⟩ := procT_eq_parT.mp hsr.symm
  obtain ⟨x, q, rfl, rfl, rfl⟩ := procT_eq_sendT.mp hsnd.symm
  obtain ⟨y, b, rfl, rfl, rfl⟩ := procT_eq_recvT.mp hrcv.symm
  have sealedRedex : sealedP 0 (.par (.par (.send x q) (.receive y b)) r₀) = true := by
    rw [← s₁ 0]; exact sp
  simp only [sealedP, Bool.and_eq_true] at sealedRedex
  obtain ⟨⟨⟨sx, sq⟩, sy, sb⟩, sr₀⟩ := sealedRedex
  obtain ⟨ne, -⟩ := g2.2 x y rfl rfl
  have hR : R = procT (substitute q 0 b) := g3 q b rfl rfl sq sb
  subst hR
  obtain ⟨p', hp'⟩ := g4.1.mp ⟨.par (substitute q 0 b) r₀, rfl⟩
  obtain ⟨c₂, s₂⟩ := g4.2 (.par (substitute q 0 b) r₀) p' rfl hp'
  refine ⟨p', hp', ?_, ?_⟩
  · rw [← s₂ 0]
    simp [sealedP, substitute_sealed sq 0 b sb, sr₀]
  · exact .equiv c₁
      (.par r₀ (.comm (sealedN_scoped sx) (sealedN_scoped sy) (sealedP_scoped sq) (sealedP_scoped sb) ne
        (substitute_fits q 0 b)))
      c₂

theorem runRefl_sound : RuleSound runReflRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨Q, _ | ⟨_, _⟩⟩⟩ <;> simp [runReflRule] at len
  simp [runReflRule] at hc
  have p1 := cons (scJ (pv 0) (pv 1)) (by simp [runReflRule])
  simp at p1
  have g1 := (ih _ p1 : Good (scT P Q)).sc
  subst hc
  refine good_run fun p hp sp => ?_
  obtain ⟨q, hq⟩ := g1.1.mp ⟨p, hp⟩
  obtain ⟨c₁, s₁⟩ := g1.2 p q hp hq
  exact ⟨q, hq, by rw [← s₁ 0]; exact sp, p, .refl, c₁⟩

theorem runStep_sound : RuleSound runStepRule := by
  intro fr a ps c hi ih
  obtain ⟨len, -, hc, cons⟩ := instance_holds hi
  rcases a with _ | ⟨P, _ | ⟨Q, _ | ⟨R, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [runStepRule] at len
  simp [runStepRule] at hc
  have p1 := cons (stepJ (pv 0) (pv 1)) (by simp [runStepRule])
  have p2 := cons (runJ (pv 1) (pv 2)) (by simp [runStepRule])
  simp at p1 p2
  have g1 := (ih _ p1 : Good (stepT P Q)).step
  have g2 := (ih _ p2 : Good (runT Q R)).run
  subst hc
  refine good_run fun p hp sp => ?_
  obtain ⟨q, hq, sq, red⟩ := g1 p hp sp
  obtain ⟨r, hr, sr, r', steps, cong⟩ := g2 q hq sq
  exact ⟨r, hr, sr, r', .head red steps, cong⟩

/-- **Every rule keeps the invariant.** -/
theorem rhoRules_sound : ∀ x ∈ rhoRules, RuleSound x.2 := by
  intro x m
  simp only [rhoRules, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  exacts [scRefl_sound, scSymm_sound, scTrans_sound, scUnit_sound, scSwap_sound, scAssoc_sound,
    scPar_sound, scSend_sound, scRecv_sound, scDrop_sound, neRefl_sound, neSymm_sound, neTrans_sound,
    neQuoteDrop_sound, neQuote_sound, subst_sound, comm_sound, runRefl_sound, runStep_sound]

/-- **Every judgment derivable from cited terms keeps the invariant.** -/
theorem good_of_derivable {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {j : Tm}
    (d : Derivable (rhoPres fr) hyps j) : Good j := by
  refine Derivable.rec (P := rhoPres fr) (hyps := hyps) (motive := fun j _ => Good j)
    (fun m => good_given (given _ m)) ?_ d
  intro r a ps c hi _ ih
  have ih' : ∀ p ∈ ps, Good p := fun p m => ih p m rfl
  change (match rhoTable r with
    | some ru => ru.instance fr a
    | none => none) = some (ps, c) at hi
  cases hl : rhoTable r with
  | none => simp [hl] at hi
  | some ru =>
      simp only [hl] at hi
      exact rhoRules_sound (r, ru) (lookup_mem hl) fr a ps c hi ih'

/-! ## Soundness -/

/-- **Structural congruence is sound**: a derivable congruence of two encoded processes is the
paper's. -/
theorem sc_sound {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {p q : Process}
    (d : Derivable (rhoPres fr) hyps (scT (procT p) (procT q))) : Congruence p q :=
  ((good_of_derivable given d).sc.2 p q rfl rfl).1

/-- **Name equivalence is sound.** -/
theorem ne_sound {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {x y : Name}
    (d : Derivable (rhoPres fr) hyps (neT (nameT x) (nameT y))) : NameEquivalence x y :=
  ((good_of_derivable given d).ne.2 x y rfl rfl).1

/-- **A step is sound**: from a sealed closed process it is a paper reduction to a sealed closed
process. -/
theorem step_sound {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {p q : Process}
    (sp : sealedP 0 p = true) (d : Derivable (rhoPres fr) hyps (stepT (procT p) (procT q))) :
    Reduction p q ∧ sealedP 0 q = true := by
  obtain ⟨q', hq, sq, red⟩ := (good_of_derivable given d).step p rfl sp
  cases procT_inj hq
  exact ⟨red, sq⟩

/-- **A run is sound**: reductions, then congruence. -/
theorem run_sound {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) {p q : Process}
    (sp : sealedP 0 p = true) (d : Derivable (rhoPres fr) hyps (runT (procT p) (procT q))) :
    Runs p q ∧ sealedP 0 q = true := by
  obtain ⟨q', hq, sq, runs⟩ := (good_of_derivable given d).run p rfl sp
  cases procT_inj hq
  exact ⟨runs, sq⟩

end Mettapedia.Logic.TierZero.Adequacy.Rho
