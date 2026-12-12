module

public import Mettapedia.TypeTheory.TelescopeJudgment

/-!
# Adequacy for telescope judgments: morphisms of telescope signatures

A morphism of telescope signatures over the same contexts (`TMorphism`) is a morphism of their
parametric signatures (`PMorphism`: an encoding of judgments natural in morphisms of contexts, rule
schemas and instances to rule schemas and instances, target slots read as source slots binding the
same variables, encoded premises, instance moves commuting with encoding) whose target slots
assume the encoded hypotheses of the source slots they read (`TMorphism.assumes_eq`). Naturality
of the encoding makes it commute with the inclusions of every weakening
(`TMorphism.weakenHyps_map`), so a morphism fixes no weakening.

* **The induced map of judgment signatures** (`TMorphism.toMap`, for each weakening): `Γ ; Φ ⊢ j`
  goes to `Γ ; enc Φ ⊢ enc j`; a hypothesis is used as the same position of the encoded hypotheses
  (`TMorphism.map_hyp`), and a schema instance as the parametric morphism sends it. Derivations are
  encoded by its translation (`TMorphism.map`).
* **Naturality**: encoding commutes with moving along a morphism of contexts with a map of
  positions (`TMorphism.map_ren`), with variable substitution (`TMorphism.map_subst`), both
  heterogeneous equalities since the indices agree only propositionally, with renaming of
  hypotheses (`TMorphism.map_rename`, the renaming moved along the encoding) and with cut
  (`TMorphism.map_cut`, the substituted derivations encoded by `TMorphism.mapSub`).
* **The exact conditions of adequacy** (`TMorphism.adequate_iff`): the map of judgment signatures
  is adequate in the sense of `SignatureMap.Adequate` if and only if the parametric morphism is
  adequate and the encoding of judgments is injective in every context (`TMorphism.Adequate`).
  Injectivity is what hypothesis use needs: for every `Φ`, a position of `enc Φ` with judgment
  `enc j` comes from a position of `Φ` with judgment `j` exactly when `enc` is injective. With the
  parametric morphism adequate and `enc` arbitrary, the encoding of derivations is still injective
  (`TMorphism.map_injective`).
* **Telescope adequacy** (`TMorphism.equiv`, from `SignatureMap.equiv`): an adequate morphism
  gives, in every telescope context, an equivalence between the derivations of `Γ ; Φ ⊢ j` and
  those of `Γ ; enc Φ ⊢ enc j`. With the naturality theorems this is the compositional bijection of
  Harper, Honsell and Plotkin for dependent hypotheses. Decoding commutes with renaming
  (`TMorphism.equiv_symm_rename`) and with cut by any target substitution between encoded contexts
  (`TMorphism.equiv_symm_cut`). The identity is adequate (`TMorphism.id_adequate`).

Controls (`Controls`), over the terms, substitutions and weakening of `TelescopeJudgment.Controls`:
* Positive: natural deduction encoded in a framework whose judgments are `truth A` (LF's
  `true : o → type`), with one constant per rule and implication elimination taking its minor
  premise first (`framework`, `intoFramework`), is adequate (`intoFramework_adequate`). In the
  telescope context `x₀ ; P(x₀)` the bijection sends `constAll` to its framework derivation and
  back (`equiv_constAll`, `equiv_symm_constAllFramework`), and encoding commutes with the cut of
  `cut_constAll` (`map_cut_constAll`).
* Negative, not adequate: the inclusion of universal introduction alone into natural deduction
  (`allIntoDeduction`) is not onto and does not reflect provability, since `∀x. P(x) → P(x)` is
  derivable only in natural deduction (`allIntoDeduction_not_surjective`,
  `allIntoDeduction_not_adequate`).
* Negative, adequate only for provability: collapsing two judgments related by conversion rules
  into one judgment with a repetition rule (`collapse`) has an adequate parametric part
  (`collapse_parametric`) and preserves and reflects provability in every telescope context
  (`collapse_provability`); its encoding of derivations is injective (`collapse_injective`) and not
  onto, since the hypothesis use at `false ⊢ true` has no preimage (`collapse_not_surjective`).
  Injectivity of the encoding of judgments cannot be dropped (`collapse_not_adequate`).

Not covered: hypotheses that bind variables or assume hypotheses (the higher-order hypotheses of
LF); morphisms between signatures over different contexts, or sending a hypothesis anywhere other
than its own encoded position; composition of morphisms; adequacy of an encoding of the object
terms themselves (in the positive control formulas are framework terms unchanged); and an inverse
form of `TMorphism.map_subst`, whose indices differ only propositionally.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.TelescopeJudgment

open JudgmentDerivation ParametricJudgment

universe u

/-! ## Positions and their indices -/

namespace Var

variable {α β γ : Type u}

theorem idx_lt : ∀ {L : List α} {a : α} (x : Var L a), x.idx < L.length
  | _, _, .here => Nat.succ_pos _
  | _, _, .there x => Nat.succ_lt_succ (idx_lt x)

/-- Every position of an image list is the image of a position. -/
theorem map_induction {g : α → β} {L : List α} {motive : (b : β) → Var (L.map g) b → Prop}
    (image : ∀ {a} (x : Var L a), motive (g a) (x.map g)) {b : β} (y : Var (L.map g) b) :
    motive b y := by
  induction L with
  | nil => exact nomatch y
  | cons a L ih =>
      cases y with
      | here => exact image .here
      | there y =>
          exact ih (motive := fun b y => motive b (.there y)) (fun x => image (.there x)) y

/-- Positions with the same index in agreeing lists name agreeing judgments. -/
theorem heq_of_idx_heq {L : List α} {L' : List β} (same : α = β) (lists : HEq L L') {a : α}
    {b : β} (x : Var L a) (y : Var L' b) (h : x.idx = y.idx) : HEq a b ∧ HEq x y := by
  subst same
  obtain rfl := eq_of_heq lists
  obtain ⟨rfl, hxy⟩ := eq_of_idx x y h
  exact ⟨HEq.rfl, hxy⟩

/-- The index function of a map of positions. -/
def idxMap {F : α → γ} : {L : List α} → {L' : List γ} → (∀ {a}, Var L a → Var L' (F a)) →
    ℕ → ℕ
  | [], _, _, k => k
  | _ :: _, _, ρ, 0 => (ρ .here).idx
  | _ :: _, _, ρ, k + 1 => idxMap (fun y => ρ (.there y)) k

theorem idx_idxMap {F : α → γ} :
    ∀ {L : List α} {L' : List γ} (ρ : ∀ {a}, Var L a → Var L' (F a)) {a : α} (x : Var L a),
      (ρ x).idx = idxMap ρ x.idx
  | _ :: _, _, _, _, .here => rfl
  | _ :: _, _, ρ, _, .there x => idx_idxMap (fun y => ρ (.there y)) x

/-- Moving positions along a map of judgments is injective: positions keep their index. -/
theorem map_injective (g : α → β) {L : List α} {a : α} :
    Function.Injective (fun x : Var L a => x.map g) :=
  fun x y h => ext (by simpa using congrArg idx h)

/-- An injective map of judgments is bijective on the positions of each judgment. -/
theorem map_bijective {g : α → β} (hg : Function.Injective g) {L : List α} {a : α} :
    Function.Bijective (fun x : Var L a => x.map g) := by
  refine ⟨map_injective g, fun y => ?_⟩
  suffices ∀ {b} (y : Var (L.map g) b), b = g a → ∃ x : Var L a, HEq (x.map g) y by
    obtain ⟨x, hx⟩ := this y rfl
    exact ⟨x, eq_of_heq hx⟩
  intro b y
  induction y using map_induction with
  | image x =>
      intro h
      obtain rfl := hg h
      exact ⟨x, HEq.rfl⟩

end Var

/-- An index function moved behind `m` positions kept in front. -/
def liftIdx (m : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ := if k < m then k else n (k - m) + m

theorem liftIdx_of_lt {m : ℕ} (n : ℕ → ℕ) {k : ℕ} (h : k < m) : liftIdx m n k = k :=
  ite_eq_left h

theorem liftIdx_add (m : ℕ) (n : ℕ → ℕ) (k : ℕ) : liftIdx m n (k + m) = n k + m := by
  rw [liftIdx, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem Ren.idx_lift {α : Type u} (As : List α) {L L' : List α} (ρ : Ren L L') (n : ℕ → ℕ)
    (h : ∀ {a} (x : Var L a), (ρ x).idx = n x.idx) :
    ∀ {a : α} (y : Var (As ++ L) a), (Ren.lift As ρ y).idx = liftIdx As.length n y.idx := by
  intro a y
  induction y using Var.append_induction with
  | left y =>
      simp only [Ren.lift, Var.appendCases_inl, Var.idx_inl]
      exact (liftIdx_of_lt n (Var.idx_lt y)).symm
  | right y =>
      simp only [Ren.lift, Var.appendCases_inr, Var.idx_inr]
      rw [h, liftIdx_add]

/-- Heterogeneously equal lists have the same length. -/
theorem length_heq {α β : Type u} (same : α = β) {L : List α} {L' : List β} (h : HEq L L') :
    L.length = L'.length := by
  subst same
  rw [eq_of_heq h]

section

variable {C : Contexts.{u}}

theorem Sequent.mk_eq {Kd : Judgments C} {Γ Γ' : C.Ctx} (h : Γ = Γ') {Hs : List (Kd.J Γ)}
    {Hs' : List (Kd.J Γ')} (hHs : HEq Hs Hs') {c : Kd.J Γ} {c' : Kd.J Γ'} (hc : HEq c c') :
    (⟨Γ, Hs, c⟩ : Sequent Kd) = ⟨Γ', Hs', c'⟩ := by
  subst h
  obtain rfl := eq_of_heq hHs
  obtain rfl := eq_of_heq hc
  rfl

theorem append_weaken_heq {Kd : Judgments C}
    (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) {Γ : C.Ctx}
    {bs bs' : List C.Binder} (hb : bs = bs') {A : List (Kd.J (C.extAll Γ bs))}
    {A' : List (Kd.J (C.extAll Γ bs'))} (hA : HEq A A') (Hs : List (Kd.J Γ)) :
    HEq (A ++ weakenHyps wk bs Hs) (A' ++ weakenHyps wk bs' Hs) := by
  subst hb
  obtain rfl := eq_of_heq hA
  rfl

theorem weaken_heq {Kd : Judgments C} (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b))
    {Γ : C.Ctx} {bs bs' : List C.Binder} (hb : bs = bs') (Hs : List (Kd.J Γ)) :
    HEq (weakenHyps wk bs Hs) (weakenHyps wk bs' Hs) := by
  subst hb
  rfl

namespace TSignature

variable {Kd : Judgments C} {τ : TSignature C Kd}

theorem idx_liftRen (W : Weakening C) {o : τ.Op} {Γ Δ : C.Ctx} {c : Kd.J Γ} (f : C.Hom Γ Δ)
    (i : τ.Inst o c) (s : τ.Slot o) {Hs : List (Kd.J Γ)} {Hs' : List (Kd.J Δ)}
    (ρ : RenOver f Hs Hs') (n : ℕ → ℕ) (h : ∀ {j} (x : Var Hs j), (ρ x).idx = n x.idx) :
    ∀ {j : Kd.J (C.extAll Γ (τ.binds o s))}
      (y : Var (τ.assumes i s ++ weakenHyps W.wk (τ.binds o s) Hs) j),
      (τ.liftRen W f i s ρ y).idx = liftIdx (τ.assumes i s).length n y.idx := by
  intro j y
  induction y using Var.append_induction with
  | left y =>
      simp only [liftRen, Var.appendCases_inl, Var.idx_inl, Var.idx_transport, Var.idx_map]
      exact (liftIdx_of_lt n (Var.idx_lt y)).symm
  | right y =>
      simp only [liftRen, Var.appendCases_inr, Var.idx_inr]
      rw [RenOver.idx_weaken W _ ρ n h y, τ.assumes_act, List.length_map, liftIdx_add]

theorem ren_heq (W : Weakening C) {p p' : Sequent Kd} (hp : p = p')
    {d : Derivation (τ.signature W.wk) p} {d' : Derivation (τ.signature W.wk) p'} (hd : HEq d d')
    {Δ Δ' : C.Ctx} (hΔ : Δ = Δ') {f : C.Hom p.vars Δ} {f' : C.Hom p'.vars Δ'} (hf : HEq f f')
    {Hs : List (Kd.J Δ)} {Hs' : List (Kd.J Δ')} (hHs : HEq Hs Hs') (ρ : RenOver f p.hyps Hs)
    (ρ' : RenOver f' p'.hyps Hs') (n : ℕ → ℕ)
    (hρ : ∀ {k} (x : Var p.hyps k), (ρ x).idx = n x.idx)
    (hρ' : ∀ {k} (x : Var p'.hyps k), (ρ' x).idx = n x.idx) :
    HEq (τ.ren W d f ρ) (τ.ren W d' f' ρ') := by
  subst hp hΔ
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hHs
  exact heq_of_eq (ren_congr W d f fun x => Var.ext ((hρ x).trans (hρ' x).symm))

theorem rename_heq {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)} {p p' : Sequent Kd}
    (hp : p = p') {d : Derivation (τ.signature wk) p} {d' : Derivation (τ.signature wk) p'}
    (hd : HEq d d') {Hs : List (Kd.J p.vars)} {Hs' : List (Kd.J p'.vars)} (hHs : HEq Hs Hs')
    (ρ : Ren p.hyps Hs) (ρ' : Ren p'.hyps Hs') (n : ℕ → ℕ)
    (hρ : ∀ {k} (x : Var p.hyps k), (ρ x).idx = n x.idx)
    (hρ' : ∀ {k} (x : Var p'.hyps k), (ρ' x).idx = n x.idx) :
    HEq (τ.rename d ρ) (τ.rename d' ρ') := by
  subst hp
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hHs
  exact heq_of_eq (rename_congr d fun x => Var.ext ((hρ x).trans (hρ' x).symm))

theorem cut_heq (W : Weakening C) {p p' : Sequent Kd} (hp : p = p')
    {d : Derivation (τ.signature W.wk) p} {d' : Derivation (τ.signature W.wk) p'} (hd : HEq d d')
    {Hs : List (Kd.J p.vars)} {Hs' : List (Kd.J p'.vars)} (hHs : HEq Hs Hs')
    (θ : τ.Sub W p.vars p.hyps Hs) (θ' : τ.Sub W p'.vars p'.hyps Hs')
    (agree : ∀ {k} (x : Var p.hyps k) {k'} (x' : Var p'.hyps k'), x.idx = x'.idx →
      HEq (θ x) (θ' x')) :
    HEq (τ.cut W d θ) (τ.cut W d' θ') := by
  subst hp
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hHs
  exact heq_of_eq (cut_congr W d fun x => eq_of_heq (agree x x rfl))

theorem subst_heq (W : Weakening C) {p p' : Sequent Kd} (hp : p = p')
    {d : Derivation (τ.signature W.wk) p} {d' : Derivation (τ.signature W.wk) p'} (hd : HEq d d')
    {Δ : C.Ctx} {f : C.Hom p.vars Δ} {f' : C.Hom p'.vars Δ} (hf : HEq f f') :
    HEq (τ.subst W d f) (τ.subst W d' f') := by
  subst hp
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hf
  rfl

end TSignature

/-! ## Morphisms of telescope signatures -/

/-- **A morphism of telescope signatures** over the same contexts: a morphism of their parametric
signatures (`PMorphism`) whose target slots assume the encoded hypotheses of the source slots they
read. -/
structure TMorphism {Jd Kd : Judgments C} (σ : TSignature C Jd) (τ : TSignature C Kd) extends
    PMorphism σ.toPSignature τ.toPSignature where
  assumes_eq : ∀ {o : σ.Op} {Γ : C.Ctx} {j : Jd.J Γ} (i : σ.Inst o j) (s : τ.Slot (op o)),
    HEq (τ.assumes (inst i) s) ((σ.assumes i (slot o s)).map enc)

namespace TMorphism

variable {Jd Kd : Judgments C} {σ : TSignature C Jd} {τ : TSignature C Kd} (φ : TMorphism σ τ)

theorem map_enc_act {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) (Hs : List (Jd.J Γ)) :
    (Hs.map (Jd.act f)).map φ.enc = (Hs.map φ.enc).map (Kd.act f) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun j _ => φ.enc_act f j

theorem weakenHyps_map (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    ∀ {Γ : C.Ctx} (bs : List C.Binder) (Hs : List (Jd.J Γ)),
      (weakenHyps wk bs Hs).map φ.enc = weakenHyps wk bs (Hs.map φ.enc)
  | _, [], _ => rfl
  | Γ, b :: bs, Hs =>
      (weakenHyps_map wk bs _).trans (congrArg (weakenHyps wk bs) (φ.map_enc_act (wk Γ b) Hs))

theorem length_assumes {o : σ.Op} {Γ : C.Ctx} {j : Jd.J Γ} (i : σ.Inst o j)
    (s : τ.Slot (φ.op o)) : (τ.assumes (φ.inst i) s).length = (σ.assumes i (φ.slot o s)).length :=
  (length_heq (congrArg (fun bs => Kd.J (C.extAll Γ bs)) (φ.binds_eq o s))
    (φ.assumes_eq i s)).trans (List.length_map _)

/-- The encoded hypotheses of a source slot are those of the target slot reading it. -/
theorem slot_hyps (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) {Γ : C.Ctx}
    {o : σ.Op} {j : Jd.J Γ} (i : σ.Inst o j) (t : τ.Slot (φ.op o)) (Hs : List (Jd.J Γ)) :
    HEq ((σ.assumes i (φ.slot o t) ++ weakenHyps wk (σ.binds o (φ.slot o t)) Hs).map φ.enc)
      (τ.assumes (φ.inst i) t ++ weakenHyps wk (τ.binds (φ.op o) t) (Hs.map φ.enc)) := by
  rw [List.map_append, φ.weakenHyps_map]
  exact append_weaken_heq wk (φ.binds_eq o t).symm (φ.assumes_eq i t).symm _

/-- **The morphism as a map of judgment signatures**: `Γ ; Φ ⊢ j` goes to `Γ ; enc Φ ⊢ enc j`, a
hypothesis to the same position of the encoded hypotheses, and an instance of a schema as the
parametric morphism sends it. -/
def toMap (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    SignatureMap (σ.signature wk) (τ.signature wk) where
  judgment p := ⟨p.vars, p.hyps.map φ.enc, φ.enc p.concl⟩
  rule {p} r := Sum.map (fun x : Var p.hyps p.concl => x.map φ.enc)
    (fun r : Σ o : σ.Op, σ.Inst o p.concl =>
      (⟨φ.op r.1, φ.inst r.2⟩ : Σ o : τ.Op, τ.Inst o (φ.enc p.concl))) r
  position {_} r t := match r, t with
    | .inl _, e => nomatch e
    | .inr r, t => φ.slot r.1 t
  hypothesis {p} r t := by
    rcases r with x | ⟨o, i⟩
    · exact nomatch t
    · exact Sequent.mk_eq (congrArg (C.extAll p.vars) (φ.binds_eq o t).symm)
        (φ.slot_hyps wk i t p.hyps) (φ.premise_eq i t).symm

/-- **Encoding derivations along the morphism.** -/
def map {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)} {p : Sequent Jd}
    (d : Derivation (σ.signature wk) p) :
    Derivation (τ.signature wk) ⟨p.vars, p.hyps.map φ.enc, φ.enc p.concl⟩ :=
  (φ.toMap wk).translate d

/-- A hypothesis is used as the same position of the encoded hypotheses. -/
@[simp] theorem map_hyp {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)}
    {p : Sequent Jd} (x : Var p.hyps p.concl) :
    φ.map (σ.hyp (wk := wk) x) = τ.hyp (x.map φ.enc) :=
  TSignature.node_inl (σ := τ) _ _

theorem map_cast {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)} {Γ : C.Ctx}
    {Hs : List (Jd.J Γ)} {a b : Jd.J Γ} (same : a = b)
    (d : Derivation (σ.signature wk) ⟨Γ, Hs, a⟩) :
    HEq (φ.map (cast (congrArg (fun c => Derivation (σ.signature wk) ⟨Γ, Hs, c⟩) same) d))
      (φ.map d) := by
  subst same
  rfl

/-! ### Naturality: variable substitution -/

/-- A map of positions along a morphism of contexts, encoded. -/
def renOver {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs : List (Jd.J Γ)} {Hs' : List (Jd.J Δ)}
    (ρ : RenOver f Hs Hs') : RenOver f (Hs.map φ.enc) (Hs'.map φ.enc) :=
  Var.mapAlong (F := Jd.act f) (F' := Kd.act f) φ.enc φ.enc (fun j => (φ.enc_act f j).symm) ρ

theorem idx_renOver {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs : List (Jd.J Γ)} {Hs' : List (Jd.J Δ)}
    (ρ : RenOver f Hs Hs') (n : ℕ → ℕ) (h : ∀ {j} (x : Var Hs j), (ρ x).idx = n x.idx) :
    ∀ {k : Kd.J Γ} (y : Var (Hs.map φ.enc) k), (φ.renOver f ρ y).idx = n y.idx :=
  Var.idx_mapAlong _ _ _ ρ n h

/-- **Encoding commutes with moving along a morphism of contexts**, the map of positions
encoded. -/
theorem map_ren (W : Weakening C) {p : (σ.signature W.wk).Judgment}
    (d : Derivation (σ.signature W.wk) p) :
    ∀ {Δ : C.Ctx} (f : C.Hom p.vars Δ) {Hs' : List (Jd.J Δ)} (ρ : RenOver f p.hyps Hs'),
      HEq (φ.map (σ.ren W d f ρ)) (τ.ren W (φ.map d) f (φ.renOver f ρ)) := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, Hs, c⟩ := p
      rcases r with x | ⟨o, i⟩
      · intro Δ f Hs' ρ
        rw [TSignature.node_inl x premises, TSignature.ren_hyp, map_hyp, map_hyp,
          TSignature.ren_hyp]
        exact TSignature.hyp_heq (congrArg (Sequent.mk Δ (Hs'.map φ.enc)) (φ.enc_act f c))
          (Var.heq_of_idx rfl ((Var.idx_map _ _).trans
            (Var.idx_mapAlong_map _ _ _ ρ x).symm))
      · intro Δ f Hs' ρ
        refine PSignature.node_heq (S := τ.signature W.wk)
          (congrArg (Sequent.mk Δ (Hs'.map φ.enc)) (φ.enc_act f c))
          (TSignature.rule_heq (φ.enc_act f c) (φ.op o) (φ.inst_act f i)) ?_
        intro t t' same
        obtain rfl := eq_of_heq same
        have hHs := (φ.slot_hyps W.wk (σ.instAct f i) t Hs').trans (heq_of_eq (congrArg (· ++ _)
          (TSignature.assumes_eq (φ.enc_act f c) (φ.inst_act f i) t)))
        refine (cast_heq _ _).trans ?_
        refine HEq.trans ?_ (cast_heq _ _).symm
        refine (φ.map_cast (σ.premise_act f i (φ.slot o t)).symm _).trans ?_
        refine (ih (φ.slot o t) _ _).trans ?_
        exact TSignature.ren_heq W ((φ.toMap W.wk).hypothesis (.inr ⟨o, i⟩) t) (cast_heq _ _).symm
          (congrArg (C.extAll Δ) (φ.binds_eq o t).symm) (C.liftAll_heq (φ.binds_eq o t).symm f)
          hHs _ _ (liftIdx (σ.assumes i (φ.slot o t)).length (Var.idxMap ρ))
          (φ.idx_renOver _ _ _ (TSignature.idx_liftRen W f i (φ.slot o t) ρ (Var.idxMap ρ)
            (Var.idx_idxMap ρ)))
          (fun y => (TSignature.idx_liftRen W f (φ.inst i) t _ (Var.idxMap ρ)
            (φ.idx_renOver f ρ (Var.idxMap ρ) (Var.idx_idxMap ρ)) y).trans
            (congrArg (fun m => liftIdx m (Var.idxMap ρ) y.idx) (φ.length_assumes i t)))

/-- **Encoding commutes with variable substitution.** -/
theorem map_subst (W : Weakening C) {p : (σ.signature W.wk).Judgment}
    (d : Derivation (σ.signature W.wk) p) {Δ : C.Ctx} (f : C.Hom p.vars Δ) :
    HEq (φ.map (σ.subst W d f)) (τ.subst W (φ.map d) f) :=
  (φ.map_ren W d f _).trans (TSignature.ren_heq W rfl HEq.rfl rfl HEq.rfl
    (heq_of_eq (φ.map_enc_act f p.hyps)) _ _ (fun k => k)
    (φ.idx_renOver f _ (fun k => k) fun x => Var.idx_map _ x) (fun x => Var.idx_map _ x))

/-! ### Naturality: renaming of hypotheses -/

/-- **Encoding commutes with renaming of hypotheses**, the renaming moved along the encoding. -/
theorem map_rename {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)}
    {p : (σ.signature wk).Judgment} (d : Derivation (σ.signature wk) p) :
    ∀ {Hs' : List (Jd.J p.vars)} (ρ : Ren p.hyps Hs'),
      φ.map (σ.rename d ρ) = τ.rename (φ.map d) (Ren.map φ.enc ρ) := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, Hs, c⟩ := p
      rcases r with x | ⟨o, i⟩
      · intro Hs' ρ
        rw [TSignature.node_inl x premises, TSignature.rename_hyp, map_hyp, map_hyp,
          TSignature.rename_hyp]
        exact congrArg τ.hyp (Var.ext ((Var.idx_map _ _).trans
          (Var.idx_mapAlong_map _ _ _ ρ x).symm))
      · intro Hs' ρ
        refine congrArg (Derivation.node _) (funext fun t => eq_of_heq ?_)
        refine (cast_heq _ _).trans ?_
        refine (heq_of_eq (ih (φ.slot o t) (Ren.lift (σ.assumes i (φ.slot o t))
          (Ren.weaken wk (σ.binds o (φ.slot o t)) ρ)))).trans ?_
        exact TSignature.rename_heq ((φ.toMap wk).hypothesis (.inr ⟨o, i⟩) t) (cast_heq _ _).symm
          (φ.slot_hyps wk i t Hs') _ _ (liftIdx (σ.assumes i (φ.slot o t)).length (Var.idxMap ρ))
          (Var.idx_mapAlong (F := fun a => a) (F' := fun b => b) φ.enc φ.enc (fun _ => rfl) _ _
            (Ren.idx_lift (σ.assumes i (φ.slot o t)) _ (Var.idxMap ρ)
              (Ren.idx_weaken wk (σ.binds o (φ.slot o t)) ρ (Var.idxMap ρ)
                (Var.idx_idxMap (F := fun a => a) ρ))))
          (fun y => (Ren.idx_lift _ _ (Var.idxMap ρ) (Ren.idx_weaken wk _ _ (Var.idxMap ρ)
              (Var.idx_mapAlong (F := fun a => a) (F' := fun b => b) φ.enc φ.enc (fun _ => rfl) ρ
                (Var.idxMap ρ) (Var.idx_idxMap (F := fun a => a) ρ))) y).trans
            (congrArg (fun m => liftIdx m (Var.idxMap ρ) y.idx) (φ.length_assumes i t)))

/-! ### Naturality: cut -/

/-- A substitution of derivations for hypotheses, encoded. -/
def mapSub (W : Weakening C) {Γ : C.Ctx} {Hs' : List (Jd.J Γ)} :
    {Hs : List (Jd.J Γ)} → σ.Sub W Γ Hs Hs' → τ.Sub W Γ (Hs.map φ.enc) (Hs'.map φ.enc)
  | [], _, _, x => nomatch x
  | _ :: _, θ, _, .here => φ.map (θ .here)
  | _ :: _, θ, _, .there x => mapSub W (fun y => θ (.there y)) x

@[simp] theorem mapSub_map (W : Weakening C) {Γ : C.Ctx} {Hs' : List (Jd.J Γ)} :
    ∀ {Hs : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') {j : Jd.J Γ} (x : Var Hs j),
      φ.mapSub W θ (x.map φ.enc) = φ.map (θ x)
  | _, _, _, .here => rfl
  | _, θ, _, .there x => mapSub_map W (fun y => θ (.there y)) x

theorem mapSub_agree (W : Weakening C) {Γ : C.Ctx} {Hs Hs' : List (Jd.J Γ)}
    (θ : σ.Sub W Γ Hs Hs') {j : Jd.J Γ} (x : Var Hs j) {k : Kd.J Γ} (x' : Var (Hs.map φ.enc) k)
    (h : x.idx = x'.idx) : HEq (φ.map (θ x)) (φ.mapSub W θ x') := by
  induction x' using Var.map_induction with
  | image y =>
      rw [mapSub_map]
      obtain ⟨rfl, hxy⟩ := Var.eq_of_idx x y (h.trans (Var.idx_map _ y))
      obtain rfl := eq_of_heq hxy
      rfl

theorem sub_map_agree (W : Weakening C) {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs Hs' : List (Jd.J Γ)}
    {M M' : List (Kd.J Γ)} (hM : M = Hs.map φ.enc) (hM' : M' = Hs'.map φ.enc)
    (θ : σ.Sub W Γ Hs Hs') (θ' : τ.Sub W Γ M M')
    (agree : ∀ {j} (x : Var Hs j) {k} (x' : Var M k), x.idx = x'.idx →
      HEq (φ.map (θ x)) (θ' x'))
    {j : Jd.J Δ} (x : Var (Hs.map (Jd.act f)) j) {k : Kd.J Δ} (x' : Var (M.map (Kd.act f)) k)
    (h : x.idx = x'.idx) :
    HEq (φ.map (TSignature.Sub.map W f θ x)) (TSignature.Sub.map W f θ' x') := by
  subst hM hM'
  induction x using Var.map_induction with
  | image y =>
      induction x' using Var.map_induction with
      | image y' =>
          rw [TSignature.Sub.map_map, TSignature.Sub.map_map]
          have hy : y.idx = y'.idx := by simpa using h
          obtain ⟨hj, -⟩ := Var.eq_of_idx (y.map φ.enc) y' ((Var.idx_map _ _).trans hy)
          exact (φ.map_subst W (θ y) f).trans
            (TSignature.subst_heq W (congrArg (Sequent.mk Γ (Hs'.map φ.enc)) hj)
              (agree y y' hy) HEq.rfl)

theorem sub_weaken_agree (W : Weakening C) :
    ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' : List (Jd.J Γ)} {M M' : List (Kd.J Γ)},
      M = Hs.map φ.enc → M' = Hs'.map φ.enc → ∀ (θ : σ.Sub W Γ Hs Hs') (θ' : τ.Sub W Γ M M'),
      (∀ {j} (x : Var Hs j) {k} (x' : Var M k), x.idx = x'.idx → HEq (φ.map (θ x)) (θ' x')) →
      ∀ {j} (z : Var (weakenHyps W.wk bs Hs) j) {k} (z' : Var (weakenHyps W.wk bs M) k),
        z.idx = z'.idx →
        HEq (φ.map (TSignature.Sub.weaken W bs θ z)) (TSignature.Sub.weaken W bs θ' z')
  | _, [], _, _, _, _, _, _, _, _, agree, _, z, _, z', h => agree z z' h
  | Γ, b :: bs, _, _, _, _, hM, hM', θ, θ', agree, _, z, _, z', h =>
      sub_weaken_agree W bs (by rw [hM, φ.map_enc_act]) (by rw [hM', φ.map_enc_act]) _ _
        (fun {_} x {_} x' hx => φ.sub_map_agree W (W.wk Γ b) hM hM' θ θ' agree x x' hx) z z' h

theorem sub_weaken_agree_mapSub (W : Weakening C) {Γ : C.Ctx} {bs bs' : List C.Binder}
    (hb : bs = bs') {Hs Hs' : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') {j : Jd.J (C.extAll Γ bs)}
    (z : Var (weakenHyps W.wk bs Hs) j) {k : Kd.J (C.extAll Γ bs')}
    (z' : Var (weakenHyps W.wk bs' (Hs.map φ.enc)) k) (h : z.idx = z'.idx) :
    HEq (φ.map (TSignature.Sub.weaken W bs θ z))
      (TSignature.Sub.weaken W bs' (φ.mapSub W θ) z') := by
  subst hb
  exact φ.sub_weaken_agree W bs rfl rfl θ (φ.mapSub W θ)
    (fun {_} x {_} x' hx => φ.mapSub_agree W θ x x' hx) z z' h

/-- Under a slot, the encoded lifted substitution agrees with the target's lifted encoded
substitution, position by position. -/
theorem lift_sub_agree (W : Weakening C) {Γ : C.Ctx} {o : σ.Op} {c : Jd.J Γ} (i : σ.Inst o c)
    (t : τ.Slot (φ.op o)) {Hs Hs' : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') {k : Kd.J _}
    (y : Var ((σ.assumes i (φ.slot o t) ++
      weakenHyps W.wk (σ.binds o (φ.slot o t)) Hs).map φ.enc) k) {k' : Kd.J _}
    (y' : Var (τ.assumes (φ.inst i) t ++ weakenHyps W.wk (τ.binds (φ.op o) t) (Hs.map φ.enc)) k')
    (h : y.idx = y'.idx) :
    HEq (φ.mapSub W (TSignature.Sub.lift W (σ.assumes i (φ.slot o t))
        (TSignature.Sub.weaken W (σ.binds o (φ.slot o t)) θ)) y)
      (TSignature.Sub.lift W (τ.assumes (φ.inst i) t)
        (TSignature.Sub.weaken W (τ.binds (φ.op o) t) (φ.mapSub W θ)) y') := by
  have hb := (φ.binds_eq o t).symm
  have hty : Kd.J (C.extAll Γ (σ.binds o (φ.slot o t))) =
      Kd.J (C.extAll Γ (τ.binds (φ.op o) t)) := congrArg (fun bs => Kd.J (C.extAll Γ bs)) hb
  have hlen := φ.length_assumes i t
  induction y using Var.map_induction with
  | image y =>
      rw [mapSub_map]
      induction y using Var.append_induction with
      | left a =>
          induction y' using Var.append_induction with
          | left a' =>
              simp only [TSignature.Sub.lift, Var.appendCases_inl]
              rw [map_hyp]
              have hidx : ((Var.inl (W := weakenHyps W.wk (σ.binds o (φ.slot o t)) Hs') a).map
                  φ.enc).idx = (Var.inl (W := weakenHyps W.wk (τ.binds (φ.op o) t)
                    (Hs'.map φ.enc)) a').idx := by
                simpa using h
              obtain ⟨hk, hpos⟩ := Var.heq_of_idx_heq hty (φ.slot_hyps W.wk i t Hs') _ _ hidx
              exact TSignature.hyp_heq (Sequent.mk_eq (congrArg (C.extAll Γ) hb)
                (φ.slot_hyps W.wk i t Hs') hk) hpos
          | right z' =>
              have := Var.idx_lt a
              simp only [Var.idx_map, Var.idx_inl, Var.idx_inr] at h
              omega
      | right z =>
          induction y' using Var.append_induction with
          | left a' =>
              have := Var.idx_lt a'
              simp only [Var.idx_map, Var.idx_inl, Var.idx_inr] at h
              omega
          | right z' =>
              simp only [TSignature.Sub.lift, Var.appendCases_inr]
              rw [φ.map_rename]
              have hz : z.idx = z'.idx := by
                simp only [Var.idx_map, Var.idx_inr] at h
                omega
              obtain ⟨hk, -⟩ := Var.heq_of_idx_heq hty (φ.slot_hyps W.wk i t Hs) _ _
                (show ((Var.inr (As := σ.assumes i (φ.slot o t)) z).map φ.enc).idx =
                  (Var.inr (As := τ.assumes (φ.inst i) t) z').idx by simpa using h)
              refine TSignature.rename_heq (Sequent.mk_eq (congrArg (C.extAll Γ) hb)
                ((heq_of_eq (φ.weakenHyps_map W.wk _ Hs')).trans (weaken_heq W.wk hb _)) hk)
                (φ.sub_weaken_agree_mapSub W hb θ z z' hz)
                (φ.slot_hyps W.wk i t Hs') _ _ (· + (σ.assumes i (φ.slot o t)).length) ?_ ?_
              · exact Var.idx_mapAlong (F := fun a => a) (F' := fun b => b) φ.enc φ.enc
                  (fun _ => rfl) _ (· + (σ.assumes i (φ.slot o t)).length)
                  fun x => Var.idx_inr x
              · intro k x
                rw [Var.idx_inr, hlen]

/-- **Encoding commutes with cut**, the substituted derivations encoded. -/
theorem map_cut (W : Weakening C) {p : (σ.signature W.wk).Judgment}
    (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' : List (Jd.J p.vars)} (θ : σ.Sub W p.vars p.hyps Hs'),
      φ.map (σ.cut W d θ) = τ.cut W (φ.map d) (φ.mapSub W θ) := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, Hs, c⟩ := p
      rcases r with x | ⟨o, i⟩
      · intro Hs' θ
        rw [TSignature.node_inl x premises, TSignature.cut_hyp, map_hyp, TSignature.cut_hyp,
          mapSub_map]
      · intro Hs' θ
        refine congrArg (Derivation.node _) (funext fun t => eq_of_heq ?_)
        refine (cast_heq _ _).trans ?_
        refine (heq_of_eq (ih (φ.slot o t) (TSignature.Sub.lift W (σ.assumes i (φ.slot o t))
          (TSignature.Sub.weaken W (σ.binds o (φ.slot o t)) θ)))).trans ?_
        exact TSignature.cut_heq W ((φ.toMap W.wk).hypothesis (.inr ⟨o, i⟩) t)
          (cast_heq _ _).symm (φ.slot_hyps W.wk i t Hs') _ _
          fun {_} y {_} y' h => φ.lift_sub_agree W i t θ y y' h

/-! ### Adequacy -/

/-- The conditions of an **adequate** telescope morphism: the encoding of judgments is injective in
every context, and the parametric morphism is adequate (bijective on rule instances and on the
slots of every instantiated schema). -/
structure Adequate : Prop where
  enc_injective : ∀ Γ : C.Ctx, Function.Injective (φ.enc (Γ := Γ))
  parametric : φ.toPMorphism.Adequate

/-- **The exact conditions of adequacy.** The map of judgment signatures is adequate precisely
when the parametric morphism is adequate and the encoding of judgments is injective: a hypothesis
of `Γ ; Φ ⊢ j` is a position of `Φ` with judgment `j`, and its encoding a position of `enc Φ` with
judgment `enc j`, which comes from a position of `Φ` with judgment `j` for every `Φ` exactly when
`enc` is injective. -/
theorem adequate_iff (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    (φ.toMap wk).Adequate ↔ φ.Adequate := by
  constructor
  · intro A
    refine ⟨fun Γ a b hab => ?_, ⟨fun p => ?_, fun {p} r => ?_⟩⟩
    · obtain ⟨r, hr⟩ := (A.rules ⟨Γ, [a], b⟩).2 (.inl (Var.transport rfl hab .here))
      rcases r with x | r
      · exact (Var.eq_of_singleton x).symm
      · simp [toMap] at hr
    · exact (Sum.map_bijective.1 (A.rules ⟨p.1, [], p.2⟩)).2
    · exact A.positions (j := ⟨p.1, [], p.2⟩) (.inr r)
  · intro ad
    refine ⟨fun p => Sum.map_bijective.2 ⟨Var.map_bijective (ad.enc_injective p.vars),
      ad.parametric.rules ⟨p.vars, p.concl⟩⟩, fun {p} r => ?_⟩
    rcases r with x | r
    · exact ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
    · exact ad.parametric.positions (j := ⟨p.vars, p.concl⟩) r

/-- Hypothesis use never breaks injectivity: a morphism whose parametric part is adequate encodes
derivations injectively, whether or not its encoding of judgments is injective. -/
theorem map_injective (parametric : φ.toPMorphism.Adequate)
    {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)} {p : Sequent Jd} :
    Function.Injective (φ.map (wk := wk) (p := p)) :=
  (φ.toMap wk).translate_injective
    (fun p => Sum.map_injective.2 ⟨Var.map_injective φ.enc, (parametric.rules ⟨p.vars, p.concl⟩).1⟩)
    fun {p} r => match r with
      | .inl _ => fun e => nomatch e
      | .inr r => (parametric.positions (j := ⟨p.vars, p.concl⟩) r).2

/-- **Telescope adequacy**: an adequate morphism gives, in every telescope context `Γ ; Φ`, an
equivalence between the derivations of `Γ ; Φ ⊢ j` and the derivations of `Γ ; enc Φ ⊢ enc j`.
With `map_ren`, `map_subst`, `map_rename` and `map_cut` it commutes with moving along morphisms of
contexts, variable substitution, renaming of hypotheses and cut: the compositional bijection of
Harper, Honsell and Plotkin for dependent hypotheses. -/
noncomputable def equiv (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b))
    (adequate : φ.Adequate) {Γ : C.Ctx} (Φ : List (Jd.J Γ)) (j : Jd.J Γ) :
    Derivation (σ.signature wk) ⟨Γ, Φ, j⟩ ≃ Derivation (τ.signature wk) ⟨Γ, Φ.map φ.enc, φ.enc j⟩ :=
  (φ.toMap wk).equiv ((φ.adequate_iff wk).2 adequate)

theorem equiv_apply (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b))
    (adequate : φ.Adequate) {Γ : C.Ctx} {Φ : List (Jd.J Γ)} {j : Jd.J Γ}
    (d : Derivation (σ.signature wk) ⟨Γ, Φ, j⟩) : φ.equiv wk adequate Φ j d = φ.map d :=
  rfl

/-- **Decoding commutes with renaming of hypotheses.** -/
theorem equiv_symm_rename (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b))
    (adequate : φ.Adequate) {Γ : C.Ctx} {Φ Ψ : List (Jd.J Γ)} {j : Jd.J Γ}
    (D : Derivation (τ.signature wk) ⟨Γ, Φ.map φ.enc, φ.enc j⟩) (ρ : Ren Φ Ψ) :
    (φ.equiv wk adequate Ψ j).symm (τ.rename D (Ren.map φ.enc ρ)) =
      σ.rename ((φ.equiv wk adequate Φ j).symm D) ρ := by
  rw [Equiv.symm_apply_eq, equiv_apply, map_rename, ← φ.equiv_apply wk adequate,
    Equiv.apply_symm_apply]

/-- A target substitution that agrees with an encoded one on the encoded positions is it. -/
theorem mapSub_eq (W : Weakening C) {Γ : C.Ctx} {Hs Hs' : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs')
    (θ' : τ.Sub W Γ (Hs.map φ.enc) (Hs'.map φ.enc))
    (h : ∀ {j} (x : Var Hs j), θ' (x.map φ.enc) = φ.map (θ x)) {k : Kd.J Γ}
    (y : Var (Hs.map φ.enc) k) : φ.mapSub W θ y = θ' y := by
  induction y using Var.map_induction with
  | image x => rw [mapSub_map, h]

/-- **Decoding commutes with cut**: every target substitution between encoded contexts is the
encoding of the decoded one. -/
theorem equiv_symm_cut (W : Weakening C) (adequate : φ.Adequate) {Γ : C.Ctx}
    {Φ Ψ : List (Jd.J Γ)} {j : Jd.J Γ}
    (D : Derivation (τ.signature W.wk) ⟨Γ, Φ.map φ.enc, φ.enc j⟩)
    (θ' : τ.Sub W Γ (Φ.map φ.enc) (Ψ.map φ.enc)) :
    (φ.equiv W.wk adequate Ψ j).symm (τ.cut W D θ') =
      σ.cut W ((φ.equiv W.wk adequate Φ j).symm D)
        (fun x => (φ.equiv W.wk adequate Ψ _).symm (θ' (x.map φ.enc))) := by
  rw [Equiv.symm_apply_eq, equiv_apply, map_cut, ← φ.equiv_apply W.wk adequate,
    Equiv.apply_symm_apply]
  exact TSignature.cut_congr W D fun y => (φ.mapSub_eq W _ θ' (fun x => by
    rw [← φ.equiv_apply W.wk adequate, Equiv.apply_symm_apply]) y).symm

end TMorphism

/-- The identity morphism of a telescope signature. -/
def TMorphism.id {Jd : Judgments C} (σ : TSignature C Jd) : TMorphism σ σ where
  toPMorphism := PMorphism.id σ.toPSignature
  assumes_eq _ _ := heq_of_eq (List.map_id'' (fun _ => rfl) _).symm

/-- **The identity is adequate.** -/
theorem TMorphism.id_adequate {Jd : Judgments C} (σ : TSignature C Jd) :
    (TMorphism.id σ).Adequate :=
  ⟨fun _ _ _ h => h, PMorphism.id_adequate σ.toPSignature⟩

end

/-! ## Controls -/

namespace Controls

open ParametricJudgment.Controls (Term substitutions)

/-! ### Positive control: natural deduction in a logical framework -/

/-- The framework's judgment `truth A` (LF's `true : o → type`). -/
structure Truth (n : ℕ) : Type where
  truth ::
  prop : Formula n

/-- Framework judgments in context, acted on by substitution of terms. -/
abbrev truths : Judgments substitutions where
  J n := Truth n
  act σ T := ⟨T.prop.subst σ⟩
  act_id T := congrArg Truth.truth (Formula.subst_var T.prop)
  act_comp σ τ T := congrArg Truth.truth (Formula.subst_subst σ τ T.prop)

/-- The framework takes the minor premise of implication elimination first. -/
def minorFirst : (o : NDRule) → deduction.Slot o → deduction.Slot o
  | .allIntro, s => s
  | .allElim, s => s
  | .impIntro, s => s
  | .impElim, s => !s

theorem minorFirst_minorFirst :
    ∀ (o : NDRule) (s : deduction.Slot o), minorFirst o (minorFirst o s) = s
  | .allIntro, _ => rfl
  | .allElim, _ => rfl
  | .impIntro, _ => rfl
  | .impElim, s => Bool.not_not s

/-- **Natural deduction as a framework signature**: one constant per rule, at judgments
`truth A`; implication elimination takes its minor premise first. -/
def framework : TSignature substitutions truths where
  Op := NDRule
  Slot := deduction.Slot
  binds o s := deduction.binds o (minorFirst o s)
  Inst o {_} T := deduction.Inst o T.prop
  premise {o} {_} {_} i s := ⟨deduction.premise i (minorFirst o s)⟩
  instAct {_} {_} {_} σ {_} i := deduction.instAct σ i
  premise_act {o} _ _ σ _ i s := congrArg Truth.truth (deduction.premise_act σ i (minorFirst o s))
  instAct_id {_} {_} {_} i := deduction.instAct_id i
  instAct_comp {_} {_} {_} {_} σ τ {_} i := deduction.instAct_comp σ τ i
  assumes {o} {_} {_} i s := (deduction.assumes i (minorFirst o s)).map Truth.truth
  assumes_act {o} _ _ σ _ i s :=
    (congrArg (List.map Truth.truth) (deduction.assumes_act σ i (minorFirst o s))).trans
      (List.map_map.trans (List.map_map (g := truths.act (substitutions.liftAll
        (deduction.binds o (minorFirst o s)) σ)) (f := Truth.truth)).symm)

/-- **The encoding of natural deduction in the framework**: `A` as `truth A`, each rule as its
constant, the framework's premises read as the rule's. -/
def intoFramework : TMorphism deduction framework where
  enc {_} A := ⟨A⟩
  enc_act {_} {_} _ _ := rfl
  op o := o
  inst {_} {_} {_} i := i
  slot o s := minorFirst o s
  binds_eq _ _ := rfl
  premise_eq {_} {_} {_} _ _ := HEq.rfl
  inst_act {_} {_} {_} _ {_} _ := HEq.rfl
  assumes_eq {_} {_} {_} _ _ := HEq.rfl

/-- **The encoding of natural deduction in the framework is adequate.** -/
theorem intoFramework_adequate : intoFramework.Adequate where
  enc_injective _ _ _ h := congrArg Truth.prop h
  parametric := ⟨fun _ => Function.bijective_id,
    fun r => Function.Involutive.bijective (minorFirst_minorFirst r.1)⟩

/-- `constAll` in the framework: from `truth P(x₀)`, `truth ∀y. P(y) → P(x₀)`. -/
def constAllFramework : Derivation (framework.signature weakening.wk)
    ⟨1, [⟨P (.var 0)⟩], ⟨.all (.imp (P (.var 0)) (P (.var 1)))⟩⟩ :=
  .node (.inr ⟨NDRule.allIntro, ⟨.imp (P (.var 0)) (P (.var 1)), rfl⟩⟩) fun _ =>
    (.node (.inr ⟨NDRule.impIntro, ⟨(P (.var 0), P (.var 1)), rfl⟩⟩) fun _ =>
      framework.hyp (.there .here) :
        Derivation (framework.signature weakening.wk)
          ⟨2, [⟨P (.var 1)⟩], ⟨.imp (P (.var 0)) (P (.var 1))⟩⟩)

/-- The encoding of `constAll`, rule by rule, its hypothesis use kept. -/
theorem map_constAll : intoFramework.map constAll = constAllFramework := by
  refine congrArg (Derivation.node _) (funext fun _ => ?_)
  refine congrArg (Derivation.node _) (funext fun _ => ?_)
  exact intoFramework.map_hyp _

/-- **The bijection in a nonempty telescope context** `x₀ ; P(x₀)`: it sends `constAll` to its
framework derivation, and its inverse sends that back. -/
theorem equiv_constAll : intoFramework.equiv weakening.wk intoFramework_adequate [P (.var 0)]
    (.all (.imp (P (.var 0)) (P (.var 1)))) constAll = constAllFramework :=
  map_constAll

theorem equiv_symm_constAllFramework :
    (intoFramework.equiv weakening.wk intoFramework_adequate [P (.var 0)]
      (.all (.imp (P (.var 0)) (P (.var 1))))).symm constAllFramework = constAll :=
  (Equiv.symm_apply_eq _).2 map_constAll.symm

/-- Naturality on this example: the encoding of the cut of `instanceAll` into `constAll` is the cut
of the encoded `instanceAll` into the framework derivation. -/
theorem map_cut_constAll : intoFramework.map (deduction.cut weakening constAll useInstance) =
    framework.cut weakening constAllFramework (intoFramework.mapSub weakening useInstance) := by
  rw [intoFramework.map_cut, map_constAll]
  rfl

/-! ### Negative control: the inclusion into a logic with more rules -/

/-- **Universal introduction alone, included in natural deduction.** -/
def allIntoDeduction : TMorphism allOnly deduction where
  enc {_} A := A
  enc_act {_} {_} _ _ := rfl
  op _ := .allIntro
  inst {_} {_} {_} i := i
  slot _ s := s
  binds_eq _ _ := rfl
  premise_eq {_} {_} {_} _ _ := HEq.rfl
  inst_act {_} {_} {_} _ {_} _ := HEq.rfl
  assumes_eq {_} {_} {_} _ _ := HEq.rfl

/-- Universal introduction alone derives no implication without hypotheses. -/
theorem allOnly_no_imp {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)} {n : ℕ} {A B D : Formula n}
    (h : D = .imp A B) : Derivation (allOnly.signature wk) ⟨n, [], D⟩ → False
  | .node (.inl x) _ => nomatch x
  | .node (.inr ⟨_, _, h'⟩) _ => nomatch h.symm.trans h'

/-- Universal introduction alone does not derive `∀x. P(x) → P(x)`. -/
theorem allOnly_no_identityAll {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)} :
    ¬ Nonempty (Derivation (allOnly.signature wk)
      ⟨0, [], .all (.imp (P (.var 0)) (P (.var 0)))⟩) :=
  fun ⟨d⟩ => match d with
  | .node (.inl x) _ => nomatch x
  | .node (.inr ⟨_, _, hB⟩) premises => allOnly_no_imp (Formula.all.inj hB).symm (premises ())

/-- **The inclusion is not onto, and does not reflect provability**: natural deduction derives
`∀x. P(x) → P(x)` (`identityAll`), which has no preimage. -/
theorem allIntoDeduction_not_surjective :
    ¬ Function.Surjective (allIntoDeduction.map (wk := weakening.wk)
      (p := ⟨0, [], .all (.imp (P (.var 0)) (P (.var 0)))⟩)) :=
  fun onto => allOnly_no_identityAll ((onto identityAll).elim fun d _ => ⟨d⟩)

theorem allIntoDeduction_not_adequate : ¬ allIntoDeduction.Adequate := fun h =>
  allIntoDeduction_not_surjective (allIntoDeduction.equiv weakening.wk h [] _).surjective

/-! ### Negative control: an encoding adequate only for provability -/

/-- Two judgments that mention no variables. -/
abbrev twoJudgments : Judgments substitutions where
  J _ := Bool
  act _ b := b
  act_id _ := rfl
  act_comp _ _ _ := rfl

/-- One judgment that mentions no variables. -/
abbrev oneJudgment : Judgments substitutions where
  J _ := Unit
  act _ u := u
  act_id _ := rfl
  act_comp _ _ _ := rfl

/-- **Conversion**: the rule `b` concludes the judgment `b` from the other judgment `!b`. -/
def conversion : TSignature substitutions twoJudgments where
  Op := Bool
  Slot _ := Unit
  binds _ _ := []
  Inst o {_} j := PLift (j = o)
  premise {o} {_} {_} _ _ := !o
  instAct {_} {_} {_} _ {_} i := i
  premise_act {_} {_} {_} _ {_} _ _ := rfl
  instAct_id {_} {_} {_} _ := HEq.rfl
  instAct_comp {_} {_} {_} {_} _ _ {_} _ := HEq.rfl
  assumes {_} {_} {_} _ _ := []
  assumes_act {_} {_} {_} _ {_} _ _ := rfl

/-- **Repetition**: one rule concludes the one judgment from itself. -/
def repetition : TSignature substitutions oneJudgment where
  Op := Unit
  Slot _ := Unit
  binds _ _ := []
  Inst _ {_} _ := Unit
  premise {_} {_} {_} _ _ := ()
  instAct {_} {_} {_} _ {_} i := i
  premise_act {_} {_} {_} _ {_} _ _ := rfl
  instAct_id {_} {_} {_} _ := HEq.rfl
  instAct_comp {_} {_} {_} {_} _ _ {_} _ := HEq.rfl
  assumes {_} {_} {_} _ _ := []
  assumes_act {_} {_} {_} _ {_} _ _ := rfl

/-- **Collapsing the two judgments into one**: each conversion rule becomes repetition. -/
def collapse : TMorphism conversion repetition where
  enc {_} _ := ()
  enc_act {_} {_} _ _ := rfl
  op _ := ()
  inst {_} {_} {_} _ := ()
  slot _ s := s
  binds_eq _ _ := rfl
  premise_eq {_} {_} {_} _ _ := HEq.rfl
  inst_act {_} {_} {_} _ {_} _ := HEq.rfl
  assumes_eq {_} {_} {_} _ _ := HEq.rfl

/-- The parametric part of collapse is adequate: at each judgment exactly one conversion rule
concludes it, and exactly one repetition rule concludes its encoding. -/
theorem collapse_parametric : collapse.toPMorphism.Adequate where
  rules p := ⟨fun ⟨_, ⟨h₁⟩⟩ ⟨_, ⟨h₂⟩⟩ _ => by subst h₁; subst h₂; rfl,
    fun _ => ⟨⟨p.2, ⟨rfl⟩⟩, rfl⟩⟩
  positions _ := Function.bijective_id

/-- The encoding of judgments identifies `false` and `true`. -/
theorem collapse_not_injective : ¬ Function.Injective (collapse.enc (Γ := (0 : ℕ))) :=
  fun h => Bool.false_ne_true (@h false true rfl)

/-- **Collapse is not adequate**, its parametric part being adequate: injectivity of the encoding
of judgments cannot be dropped from `TMorphism.Adequate`. -/
theorem collapse_not_adequate : ¬ collapse.Adequate :=
  fun h => collapse_not_injective (h.enc_injective 0)

theorem collapse_toMap_not_adequate (wk : (n : ℕ) → Unit → Fin n → Term (n + 1)) :
    ¬ (collapse.toMap wk).Adequate :=
  fun h => collapse_not_adequate ((collapse.adequate_iff wk).1 h)

/-- **The extra hypothesis use**: `() ⊢ ()` by its hypothesis has no preimage at `false ⊢ true`,
which has no hypothesis of judgment `true`. -/
theorem collapse_not_surjective {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)} :
    ¬ Function.Surjective (collapse.map (wk := wk) (p := ⟨0, [false], true⟩)) := by
  intro onto
  obtain ⟨d, hd⟩ := onto (repetition.hyp .here)
  match d, hd with
  | .node (.inl x) _, _ => exact nomatch Var.eq_of_singleton x
  | .node (.inr _) _, hd =>
      have h := (Derivation.node.inj hd).1
      simp [TMorphism.toMap] at h

/-- The encoding of derivations is injective. -/
theorem collapse_injective {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)}
    {p : Sequent twoJudgments} : Function.Injective (collapse.map (wk := wk) (p := p)) :=
  collapse.map_injective collapse_parametric

/-- In repetition a derivation needs a hypothesis. -/
theorem repetition_hyps {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)}
    {p : (repetition.signature wk).Judgment} (d : Derivation (repetition.signature wk) p) :
    p.hyps ≠ [] := by
  induction d with
  | node r _ ih =>
      rcases r with x | r
      · intro h
        rw [h] at x
        exact nomatch x
      · exact ih ()

/-- In conversion every judgment follows from any first hypothesis. -/
def convert {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)} {n : ℕ} (Φ : List Bool) :
    (a j : Bool) → Derivation (conversion.signature wk) ⟨n, a :: Φ, j⟩
  | false, false => conversion.hyp .here
  | true, true => conversion.hyp .here
  | false, true => .node (.inr ⟨true, ⟨rfl⟩⟩) fun _ => conversion.hyp .here
  | true, false => .node (.inr ⟨false, ⟨rfl⟩⟩) fun _ => conversion.hyp .here

/-- **Collapse preserves and reflects provability** in every telescope context, while its encoding
of derivations is not onto (`collapse_not_surjective`): adequate only for provability. -/
theorem collapse_provability {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)} {n : ℕ}
    (Φ : List Bool) (j : Bool) :
    Nonempty (Derivation (conversion.signature wk) ⟨n, Φ, j⟩) ↔
      Nonempty (Derivation (repetition.signature wk) ⟨n, Φ.map collapse.enc, collapse.enc j⟩) := by
  refine ⟨fun ⟨d⟩ => ⟨collapse.map d⟩, fun ⟨D⟩ => ?_⟩
  cases Φ with
  | nil => exact absurd rfl (repetition_hyps D)
  | cons a Φ => exact ⟨convert Φ a j⟩

end Controls

end Mettapedia.TypeTheory.TelescopeJudgment
