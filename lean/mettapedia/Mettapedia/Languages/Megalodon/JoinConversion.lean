module

public import Mettapedia.Languages.Megalodon.WeakHeadExpansion
public import Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic
public import Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness

/-!
# Conversion by the kernel's computation rules

The computation part of the Megalodon kernel text has one-step rules (a head step, eta, type eta, and
a step inside any term field), reduction (zero or more steps) and conversion (both sides reduce to one
term). Read on the terms of the kernel model they are `TmStep`, `TmReduces` and `TmJoin`.

* `tmStep_reduct`, `tmReduces_reduct`: a step or a reduction of a bind-closed term converts in
  `BetaEtaDeltaConv`, keeps the term bind-closed, and frees no term variable.
* `tmReduces_of_tmDeltaTT`, `tmReduces_of_tmNf`: complete definition unfolding and normalization are
  reductions.
* `tmJoin_iff_convLazy`: on well-formed propositions, conversion by the rules is `ConvLazy`.
* **Subject reduction for one step** (`headStep_preserves_plainInfer`, `tmStep_preserves_plainInfer`,
  `tmStep_preserves_genProp`): a step of a bind-closed term keeps its type, and keeps a proposition
  a proposition.
* `join_conv`: a join of bind-closed terms is a conversion of their erasures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.JoinConversion

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness (tmFv_inst_bound)
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.KernelExactAdmission (DefAcyclic)

/-- **One step of the kernel's computation rules**: a head step, eta, type eta, or a step inside a
term field. -/
inductive TmStep (tt : TermTrie) : Tm → Tm → Prop
  | head {m n : Tm} : HeadStep tt m n → TmStep tt m n
  | eta {a : Tp} {f : Tm} : TmStep tt (.lam a (.app (tmShift 0 1 f) (.db .z))) f
  | teta {f : Tm} : TmStep tt (.typeLam (.typeApp (tmTShift 0 1 f) (.var .z))) f
  | appFn {f g x : Tm} : TmStep tt f g → TmStep tt (.app f x) (.app g x)
  | appArg {f x y : Tm} : TmStep tt x y → TmStep tt (.app f x) (.app f y)
  | lam {a : Tp} {b c : Tm} : TmStep tt b c → TmStep tt (.lam a b) (.lam a c)
  | impL {p q r : Tm} : TmStep tt p r → TmStep tt (.imp p q) (.imp r q)
  | impR {p q r : Tm} : TmStep tt q r → TmStep tt (.imp p q) (.imp p r)
  | all {a : Tp} {b c : Tm} : TmStep tt b c → TmStep tt (.all a b) (.all a c)
  | typeApp {f g : Tm} {a : Tp} : TmStep tt f g → TmStep tt (.typeApp f a) (.typeApp g a)
  | typeLam {b c : Tm} : TmStep tt b c → TmStep tt (.typeLam b) (.typeLam c)
  | typeAll {b c : Tm} : TmStep tt b c → TmStep tt (.typeAll b) (.typeAll c)

/-- **Reduction**: zero or more steps. -/
abbrev TmReduces (tt : TermTrie) : Tm → Tm → Prop := Relation.ReflTransGen (TmStep tt)

/-- **Conversion by the rules**: both sides reduce to one term. -/
def TmJoin (tt : TermTrie) (a b : Tm) : Prop := ∃ c, TmReduces tt a c ∧ TmReduces tt b c

variable {tt : TermTrie}

/-! ## Steps convert -/

/-- **A head step of a bind-closed term is a conversion step** to a bind-closed term with no more free
term variables. -/
theorem headStep_reduct (closed : ClosedProtDefs tt) {m n : Tm} (step : HeadStep tt m n) :
    tmBindClosed m = true →
      tmBindClosed n = true ∧ tmFv n ≤ tmFv m ∧
        BetaEtaDeltaConv (defsOfTermTrie tt) (erase m) (erase n) := by
  induction step with
  | @beta a b x t inst =>
      intro bc
      rw [tmInst_iff] at inst
      subst inst
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      refine ⟨tmBindClosed_inst bc.2 bc.1, ?_, ?_⟩
      · have bound := tmFv_inst_bound (d := 0) (n := max (tmFv b - 1) (tmFv x)) (u := x) (m := b)
          (le_max_right _ _) (by have := le_max_left (tmFv b - 1) (tmFv x); omega)
        simpa [tmFv] using bound
      · simp only [erase]
        rw [show (UNat.z).toNat = 0 from rfl, erase_inst_of_bindClosed bc.1]
        exact BetaEtaDeltaConv.beta _ _
  | @tbeta b t a inst =>
      intro bc
      rw [tmTInst_iff] at inst
      subst inst
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at bc
      refine ⟨by simpa using bc.2, by simp [tmFv, tmFv_tinst], ?_⟩
      simp only [erase, erase_tinst]
      exact BetaEtaDeltaConv.tbeta _ _
  | @delta n rk a b get =>
      intro _
      have hget : ttGetFn tt n = .defn a b := ttGetFn_of_ttGetRankedFn (ttGetRanked_iff.mp get).symm
      obtain ⟨hfv, -, hprot⟩ := closed n a b hget
      refine ⟨tmBindClosed_of_prot hprot, by simp [tmFv, hfv], ?_⟩
      simp only [erase]
      exact BetaEtaDeltaConv.unfold (by simp [defsOfTermTrie, hget])
  | @app f f' x _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.1
      refine ⟨by simp [tmBindClosed, bc', bc.2], ?_, ?_⟩
      · simp only [tmFv]
        exact max_le_max fv' le_rfl
      · simp only [erase]
        exact BetaEtaDeltaConv.appL conv
  | @typeApp f f' a _ ih =>
      intro bc
      obtain ⟨bc', fv', conv⟩ := ih bc
      refine ⟨bc', fv', ?_⟩
      simp only [erase]
      exact BetaEtaDeltaConv.typeApp conv

/-- **A step of a bind-closed term is a conversion step** to a bind-closed term with no more free term
variables. -/
theorem tmStep_reduct (closed : ClosedProtDefs tt) {m n : Tm} (step : TmStep tt m n) :
    tmBindClosed m = true →
      tmBindClosed n = true ∧ tmFv n ≤ tmFv m ∧
        BetaEtaDeltaConv (defsOfTermTrie tt) (erase m) (erase n) := by
  induction step with
  | head st => exact headStep_reduct closed st
  | @eta a f =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      refine ⟨tmBindClosed_of_shift bc.1, ?_, ?_⟩
      · have shift := tmFv_shift_eq 0 1 f
        simp only [tmFv, show (UNat.z).toNat = 0 from rfl]
        split at shift <;> omega
      · simp only [erase, erase_shift, show (UNat.z).toNat = 0 from rfl]
        exact BetaEtaDeltaConv.eta _
  | @teta f =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true, tmBindClosed_tshift] at bc
      refine ⟨bc.2, by simp [tmFv, tmFv_tshift], ?_⟩
      simp only [erase, erase_tshift]
      exact BetaEtaDeltaConv.teta _
  | @appFn f g x _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.1
      refine ⟨by simp [tmBindClosed, bc', bc.2], ?_, ?_⟩
      · simp only [tmFv]
        exact max_le_max fv' le_rfl
      · simp only [erase]
        exact BetaEtaDeltaConv.appL conv
  | @appArg f x y _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.2
      refine ⟨by simp [tmBindClosed, bc.1, bc'], ?_, ?_⟩
      · simp only [tmFv]
        exact max_le_max le_rfl fv'
      · simp only [erase]
        exact BetaEtaDeltaConv.appR conv
  | @lam a b c _ ih =>
      intro bc
      obtain ⟨bc', fv', conv⟩ := ih bc
      refine ⟨bc', ?_, ?_⟩
      · simp only [tmFv]
        omega
      · simp only [erase]
        exact BetaEtaDeltaConv.lam conv
  | @impL p q r _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.1
      refine ⟨by simp [tmBindClosed, bc', bc.2], ?_, ?_⟩
      · simp only [tmFv]
        exact max_le_max fv' le_rfl
      · simp only [erase]
        exact BetaEtaDeltaConv.impL conv
  | @impR p q r _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.2
      refine ⟨by simp [tmBindClosed, bc.1, bc'], ?_, ?_⟩
      · simp only [tmFv]
        exact max_le_max le_rfl fv'
      · simp only [erase]
        exact BetaEtaDeltaConv.impR conv
  | @all a b c _ ih =>
      intro bc
      obtain ⟨bc', fv', conv⟩ := ih bc
      refine ⟨bc', ?_, ?_⟩
      · simp only [tmFv]
        omega
      · simp only [erase]
        exact BetaEtaDeltaConv.all conv
  | @typeApp f g a _ ih =>
      intro bc
      obtain ⟨bc', fv', conv⟩ := ih bc
      refine ⟨bc', fv', ?_⟩
      simp only [erase]
      exact BetaEtaDeltaConv.typeApp conv
  | @typeLam b c _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.2
      refine ⟨?_, by simpa [tmFv] using fv', ?_⟩
      · simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]
        exact ⟨by omega, bc'⟩
      · simp only [erase]
        exact BetaEtaDeltaConv.typeLam conv
  | @typeAll b c _ ih =>
      intro bc
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at bc
      obtain ⟨bc', fv', conv⟩ := ih bc.2
      refine ⟨?_, by simpa [tmFv] using fv', ?_⟩
      · simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]
        exact ⟨by omega, bc'⟩
      · simp only [erase]
        exact BetaEtaDeltaConv.typeAll conv

/-- **A reduction of a bind-closed term converts.** -/
theorem tmReduces_reduct (closed : ClosedProtDefs tt) {m n : Tm} (red : TmReduces tt m n)
    (bc : tmBindClosed m = true) :
    tmBindClosed n = true ∧ tmFv n ≤ tmFv m ∧
      BetaEtaDeltaConv (defsOfTermTrie tt) (erase m) (erase n) := by
  induction red with
  | refl => exact ⟨bc, le_refl _, .refl⟩
  | tail _ st ih =>
      obtain ⟨bc1, fv1, c1⟩ := ih
      obtain ⟨bc2, fv2, c2⟩ := tmStep_reduct closed st bc1
      exact ⟨bc2, le_trans fv2 fv1, .trans c1 c2⟩

/-! ## Reduction inside term fields -/

/-- A context that carries steps carries reductions. -/
theorem reduces_map {F : Tm → Tm} (hF : ∀ {u v : Tm}, TmStep tt u v → TmStep tt (F u) (F v))
    {u v : Tm} (h : TmReduces tt u v) : TmReduces tt (F u) (F v) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact .tail ih (hF st)

theorem reduces_app {f f' x x' : Tm} (hf : TmReduces tt f f') (hx : TmReduces tt x x') :
    TmReduces tt (.app f x) (.app f' x') :=
  (reduces_map (F := fun t => Tm.app t x) (fun s => .appFn s) hf).trans
    (reduces_map (F := fun t => Tm.app f' t) (fun s => .appArg s) hx)

theorem reduces_lam {a : Tp} {b b' : Tm} (hb : TmReduces tt b b') :
    TmReduces tt (.lam a b) (.lam a b') :=
  reduces_map (F := fun t => Tm.lam a t) (fun s => .lam s) hb

theorem reduces_imp {p p' q q' : Tm} (hp : TmReduces tt p p') (hq : TmReduces tt q q') :
    TmReduces tt (.imp p q) (.imp p' q') :=
  (reduces_map (F := fun t => Tm.imp t q) (fun s => .impL s) hp).trans
    (reduces_map (F := fun t => Tm.imp p' t) (fun s => .impR s) hq)

theorem reduces_all {a : Tp} {b b' : Tm} (hb : TmReduces tt b b') :
    TmReduces tt (.all a b) (.all a b') :=
  reduces_map (F := fun t => Tm.all a t) (fun s => .all s) hb

theorem reduces_typeApp {f f' : Tm} {a : Tp} (hf : TmReduces tt f f') :
    TmReduces tt (.typeApp f a) (.typeApp f' a) :=
  reduces_map (F := fun t => Tm.typeApp t a) (fun s => .typeApp s) hf

theorem reduces_typeLam {b b' : Tm} (hb : TmReduces tt b b') :
    TmReduces tt (.typeLam b) (.typeLam b') :=
  reduces_map (F := fun t => Tm.typeLam t) (fun s => .typeLam s) hb

theorem reduces_typeAll {b b' : Tm} (hb : TmReduces tt b b') :
    TmReduces tt (.typeAll b) (.typeAll b') :=
  reduces_map (F := fun t => Tm.typeAll t) (fun s => .typeAll s) hb

/-! ## Unfolding and normalization are reductions -/

mutual
/-- **Complete definition unfolding is a reduction.** -/
theorem tmReduces_of_tmDeltaTT : ∀ {m d : Tm}, TmDeltaTT tt m d → TmReduces tt m d
  | _, _, .db => .refl
  | _, _, .named get named => tmReduces_of_deltaTTNamed get named
  | _, _, .prim => .refl
  | _, _, .app hf hx => reduces_app (tmReduces_of_tmDeltaTT hf) (tmReduces_of_tmDeltaTT hx)
  | _, _, .lam hb => reduces_lam (tmReduces_of_tmDeltaTT hb)
  | _, _, .imp hp hq => reduces_imp (tmReduces_of_tmDeltaTT hp) (tmReduces_of_tmDeltaTT hq)
  | _, _, .all hb => reduces_all (tmReduces_of_tmDeltaTT hb)
  | _, _, .typeApp hf => reduces_typeApp (tmReduces_of_tmDeltaTT hf)
  | _, _, .typeLam hb => reduces_typeLam (tmReduces_of_tmDeltaTT hb)
  | _, _, .typeAll hb => reduces_typeAll (tmReduces_of_tmDeltaTT hb)

theorem tmReduces_of_deltaTTNamed : ∀ {n : Name} {e : TermEntry} {r : Tm},
    TtGet tt n e → DeltaTTNamed tt n e r → TmReduces tt (.named n) r
  | _, _, _, get, .unfold hb =>
      .head (.head (headStep_named (ttGet_iff.mp get).symm)) (tmReduces_of_tmDeltaTT hb)
  | _, _, _, _, .param => .refl
  | _, _, _, _, .absent => .refl
end

mutual
/-- **Normalization is a reduction.** -/
theorem tmReduces_of_tmNf : ∀ {m r : Tm}, TmNf m r → TmReduces tt m r
  | _, _, .db => .refl
  | _, _, .named => .refl
  | _, _, .prim => .refl
  | _, _, .app hf hx happ =>
      (reduces_app (tmReduces_of_tmNf hf) (tmReduces_of_tmNf hx)).trans (tmReduces_of_nfApp happ)
  | _, _, .lam hb hlam => (reduces_lam (tmReduces_of_tmNf hb)).trans (tmReduces_of_nfLam hlam)
  | _, _, .imp hp hq => reduces_imp (tmReduces_of_tmNf hp) (tmReduces_of_tmNf hq)
  | _, _, .all hb => reduces_all (tmReduces_of_tmNf hb)
  | _, _, .typeApp hf htapp =>
      (reduces_typeApp (tmReduces_of_tmNf hf)).trans (tmReduces_of_nfTApp htapp)
  | _, _, .typeLam hb htlam =>
      (reduces_typeLam (tmReduces_of_tmNf hb)).trans (tmReduces_of_nfTLam htlam)
  | _, _, .typeAll hb => reduces_typeAll (tmReduces_of_tmNf hb)

theorem tmReduces_of_nfApp : ∀ {f x r : Tm}, NfApp f x r → TmReduces tt (.app f x) r
  | _, _, _, .beta inst hnf => .head (.head (.beta inst)) (tmReduces_of_tmNf hnf)
  | _, _, _, .db => .refl
  | _, _, _, .named => .refl
  | _, _, _, .prim => .refl
  | _, _, _, .app => .refl
  | _, _, _, .imp => .refl
  | _, _, _, .all => .refl
  | _, _, _, .typeApp => .refl
  | _, _, _, .typeLam => .refl
  | _, _, _, .typeAll => .refl

theorem tmReduces_of_nfLam : ∀ {a : Tp} {b r : Tm}, NfLam a b r → TmReduces tt (.lam a b) r
  | _, _, _, .app heta => tmReduces_of_nfEta heta
  | _, _, _, .db => .refl
  | _, _, _, .named => .refl
  | _, _, _, .prim => .refl
  | _, _, _, .lam => .refl
  | _, _, _, .imp => .refl
  | _, _, _, .all => .refl
  | _, _, _, .typeApp => .refl
  | _, _, _, .typeLam => .refl
  | _, _, _, .typeAll => .refl

theorem tmReduces_of_nfEta : ∀ {a : Tp} {f x r : Tm}, NfEta a f x r →
    TmReduces tt (.lam a (.app f x)) r
  | _, _, _, _, .eta _ down => by
      have shifted := tmDown_sound down
      rw [← shifted]
      exact .single .eta
  | _, _, _, _, .etaFree _ => .refl
  | _, _, _, _, .noDb => .refl
  | _, _, _, _, .noNamed => .refl
  | _, _, _, _, .noPrim => .refl
  | _, _, _, _, .noApp => .refl
  | _, _, _, _, .noLam => .refl
  | _, _, _, _, .noImp => .refl
  | _, _, _, _, .noAll => .refl
  | _, _, _, _, .noTApp => .refl
  | _, _, _, _, .noTLam => .refl
  | _, _, _, _, .noTAll => .refl

theorem tmReduces_of_nfTApp : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTApp f a r →
    TmReduces tt (.typeApp f a) r
  | _, _, _, .tbeta inst hnf => .head (.head (.tbeta inst)) (tmReduces_of_tmNf hnf)
  | _, _, _, .db => .refl
  | _, _, _, .named => .refl
  | _, _, _, .prim => .refl
  | _, _, _, .app => .refl
  | _, _, _, .lam => .refl
  | _, _, _, .imp => .refl
  | _, _, _, .all => .refl
  | _, _, _, .typeApp => .refl
  | _, _, _, .typeAll => .refl

theorem tmReduces_of_nfTLam : ∀ {b r : Tm}, NfTLam b r → TmReduces tt (.typeLam b) r
  | _, _, .typeApp heta => tmReduces_of_nfTEta heta
  | _, _, .db => .refl
  | _, _, .named => .refl
  | _, _, .prim => .refl
  | _, _, .app => .refl
  | _, _, .lam => .refl
  | _, _, .imp => .refl
  | _, _, .all => .refl
  | _, _, .typeLam => .refl
  | _, _, .typeAll => .refl

theorem tmReduces_of_nfTEta : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTEta f a r →
    TmReduces tt (.typeLam (.typeApp f a)) r
  | _, _, _, .teta _ down => by
      have shifted := tmTDown_sound down
      rw [← shifted]
      exact .single .teta
  | _, _, _, .tetaFree _ => .refl
  | _, _, _, .noVar => .refl
  | _, _, _, .noProp => .refl
  | _, _, _, .noBase => .refl
  | _, _, _, .noArr => .refl
  | _, _, _, .noAll => .refl
end

/-- **Normalization in the definition trie is a reduction.** -/
theorem tmReduces_of_tmNormTT {m r : Tm} (norm : TmNormTT tt m r) : TmReduces tt m r := by
  cases norm with
  | mk delta nf => exact (tmReduces_of_tmDeltaTT delta).trans (tmReduces_of_tmNf nf)

/-! ## Conversion by the rules is `ConvLazy` on propositions -/

/-- **On well-formed propositions, conversion by the kernel's rules is `ConvLazy`.** -/
theorem tmJoin_iff_convLazy {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm} (bca : tmBindClosed a = true)
    (bcb : tmBindClosed b = true) (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    TmJoin env.tt a b ↔ ConvLazy env.tt a b .t := by
  constructor
  · rintro ⟨c, ac, bc⟩
    obtain ⟨-, -, conv1⟩ := tmReduces_reduct henv.closedProtDefs ac bca
    obtain ⟨-, -, conv2⟩ := tmReduces_reduct henv.closedProtDefs bc bcb
    exact (ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic henv hacyc bca bcb
      propA propB).mpr (.trans conv1 (.symm conv2))
  · intro conv
    obtain ⟨x, normA, normB⟩ := (ConvLazyDefAcyclic.convLazy_iff_normEq_genProp_defAcyclic henv hacyc
      hctx bca bcb propA propB).mp conv
    exact ⟨x, tmReduces_of_tmNormTT normA, tmReduces_of_tmNormTT normB⟩

/-! ## Subject reduction for one step -/

/-- **A head step keeps the type** of a bind-closed term. -/
theorem headStep_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) {m n : Tm}
    (step : HeadStep env.tt m n) :
    ∀ {ts : TpList} {ty : Tp}, tmBindClosed m = true → TmPlainInfer env ts m ty →
      TmPlainInfer env ts n ty := by
  induction step with
  | @beta a b x t inst =>
      intro ts ty bc typed
      cases typed with
      | app hif hix =>
          cases hif with
          | lam _ hib =>
              simp only [tmBindClosed, Bool.and_eq_true] at bc
              rw [tmInst_iff] at inst
              subst inst
              exact tmPlainInfer_inst0 hix bc.1 hib
  | @tbeta b t a inst =>
      intro ts ty _ typed
      cases typed with
      | typeApp hp hif =>
          cases hif with
          | typeLam hib =>
              rw [tmTInst_iff] at inst
              subst inst
              have instantiated := tmPlainInfer_tinst henv (d := 0) hp hib
              rw [tpsShift1Fn, tpsTInst_tshift_cancel] at instantiated
              exact instantiated
  | @delta n rk a b get =>
      intro ts ty _ typed
      cases typed with
      | named hg hi =>
          have hget : ttGetFn env.tt n = .defn a b :=
            ttGetFn_of_ttGetRankedFn (ttGetRanked_iff.mp get).symm
          rw [hget] at hg
          subst hg
          cases hi with
          | defn =>
              have ⟨_, _, _, _, _, hinf⟩ := henv.defs_ok n a b hget
              exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf)
  | app _ ih =>
      intro ts ty bc typed
      cases typed with
      | app hif hix =>
          simp only [tmBindClosed, Bool.and_eq_true] at bc
          exact .app (ih bc.1 hif) hix
  | typeApp _ ih =>
      intro ts ty bc typed
      cases typed with
      | typeApp hp hif => exact .typeApp hp (ih bc hif)

/-- **A step keeps the type** of a bind-closed term: subject reduction for one step of the kernel's
computation rules. -/
theorem tmStep_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) {m n : Tm}
    (step : TmStep env.tt m n) :
    ∀ {ts : TpList} {ty : Tp}, tmBindClosed m = true → TmPlainInfer env ts m ty →
      TmPlainInfer env ts n ty := by
  induction step with
  | head h => exact headStep_preserves_plainInfer henv h
  | @eta a f =>
      intro ts ty _ typed
      cases typed with
      | lam _ hib =>
          cases hib with
          | app hif hix =>
              cases hix with
              | db hnth =>
                  simp only [UNat.toNat_z, tpsNthFn, Option.some.injEq] at hnth
                  subst hnth
                  exact tmPlainInfer_shift_inv_pre (pre := .nil) (mid := .cons a .nil) (rest := ts) hif
  | @teta f =>
      intro ts ty _ typed
      cases typed with
      | typeLam him =>
          cases him with
          | typeApp _ hif =>
              rw [tpsShift1Fn] at hif
              obtain ⟨ty0, hty0, hir⟩ := tmPlainInfer_tshift_inv henv hif
              cases ty0 with
              | all b0 =>
                  simp only [tpShift, Tp.all.injEq] at hty0
                  rw [hty0, tpInst_var0_tpShift1_gen 0 b0]
                  exact hir
              | var _ => simp only [tpShift] at hty0; split at hty0 <;> cases hty0
              | _ => simp [tpShift] at hty0
  | appFn _ ih =>
      intro ts ty bc typed
      cases typed with
      | app hif hix =>
          simp only [tmBindClosed, Bool.and_eq_true] at bc
          exact .app (ih bc.1 hif) hix
  | appArg _ ih =>
      intro ts ty bc typed
      cases typed with
      | app hif hix =>
          simp only [tmBindClosed, Bool.and_eq_true] at bc
          exact .app hif (ih bc.2 hix)
  | lam _ ih =>
      intro ts ty bc typed
      cases typed with
      | lam hp hib => exact .lam hp (ih bc hib)
  | impL _ ih =>
      intro ts ty bc typed
      cases typed with
      | imp hip hiq =>
          simp only [tmBindClosed, Bool.and_eq_true] at bc
          exact .imp (ih bc.1 hip) hiq
  | impR _ ih =>
      intro ts ty bc typed
      cases typed with
      | imp hip hiq =>
          simp only [tmBindClosed, Bool.and_eq_true] at bc
          exact .imp hip (ih bc.2 hiq)
  | all _ ih =>
      intro ts ty bc typed
      cases typed with
      | all hp hib => exact .all hp (ih bc hib)
  | typeApp _ ih =>
      intro ts ty bc typed
      cases typed with
      | typeApp hp hif => exact .typeApp hp (ih bc hif)
  | typeLam _ ih =>
      intro ts ty bc typed
      cases typed with
      | typeLam hib =>
          simp only [tmBindClosed, Bool.and_eq_true] at bc
          exact .typeLam (ih bc.2 hib)
  | typeAll _ _ =>
      intro ts ty _ typed
      cases typed

/-- **A step keeps a proposition a proposition.** -/
theorem tmStep_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env) {ts : TpList} {m : Tm}
    (prop : TmGenProp env ts m) :
    ∀ {n : Tm}, tmBindClosed m = true → TmStep env.tt m n → TmGenProp env ts n := by
  induction prop with
  | ofInfer hi =>
      intro n bc step
      exact .ofInfer (tmStep_preserves_plainInfer henv step bc hi)
  | typeAll _ ih =>
      intro n bc step
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      cases step with
      | head h => cases h
      | typeAll inner => exact .typeAll (ih bc.2 inner)
  | imp hp hq ihp ihq =>
      intro n bc step
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      cases step with
      | head h => cases h
      | impL inner => exact .imp (ihp bc.1 inner) hq
      | impR inner => exact .imp hp (ihq bc.2 inner)
  | all ha _ ih =>
      intro n bc step
      cases step with
      | head h => cases h
      | all inner => exact .all ha (ih bc inner)

/-- A join of bind-closed terms is a conversion of their erasures. -/
theorem join_conv {env : TermEnv} (henv : WellTypedEnv env) {a b : Tm} (bca : tmBindClosed a = true)
    (bcb : tmBindClosed b = true) (join : TmJoin env.tt a b) :
    BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  obtain ⟨c, ac, bc⟩ := join
  obtain ⟨-, -, conv1⟩ := tmReduces_reduct henv.closedProtDefs ac bca
  obtain ⟨-, -, conv2⟩ := tmReduces_reduct henv.closedProtDefs bc bcb
  exact .trans conv1 (.symm conv2)

/-! ## Axiom audit -/

#print axioms headStep_reduct
#print axioms tmStep_reduct
#print axioms tmReduces_of_tmDeltaTT
#print axioms tmReduces_of_tmNf
#print axioms tmJoin_iff_convLazy
#print axioms tmStep_preserves_plainInfer
#print axioms tmStep_preserves_genProp
#print axioms join_conv

end Mettapedia.Languages.Megalodon.JoinConversion
