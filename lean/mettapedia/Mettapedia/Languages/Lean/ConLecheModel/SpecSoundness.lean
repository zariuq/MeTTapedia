module

public import Mettapedia.Languages.Lean.ConLecheModel.SpecSemantics
public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Soundness of Lean's typed specification in the set semantics

A judgment `Γ ⊢ e₁ ≡ e₂ : A` of the specification **holds** in a model `M` at universe values
`ns` (`SModel.Holds`) when, at every valuation satisfying `Γ`, both sides and the type are well
denoted, the type denotes a type, and both sides denote the same member of it. A model **models**
an environment (`SModel.Models`) when every constant the judgment may type is a member of its
type, every unfolding it may use denotes the constant's value, and every equation's sides denote
equal members of its type, everything well denoted, at all universe values of the right length.

* One lemma per rule (`holds_bvar` … `holds_strLitDF`): the conclusion holds where the premises
  do. They cover every rule of `Spec.TypedDefEq` but the three projection rules (`projDF`,
  `projBeta`, `structEta`), which need laws for the model's reading of fields.
* `TypedDefEq.holds_core`: every judgment of the core (`ext = false`) holds in every model of a
  closed environment.
* `TypedDefEq.no_false_core`: no closed term has the type `∀ p : Prop, p` in the core over an
  environment that has a model.

The interpretation is direct: no translation to another type theory intervenes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

universe u

namespace SModel

variable {V : Type u} [SetTheory V] (M : SModel V)

/-- `M` **models** the environment `E` and the equations `eqs` for declarations checked at
`safety`: every constant allowed there is a member of its type, every unfolding allowed there
denotes the constant's value, and every equation allowed there has sides denoting equal members of
its type, all well denoted and the types types, at every universe values of the right length. -/
structure Models (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) : Prop where
  const : ∀ {c : Lean.Name} {ci : ConstInfo}, E.lookup c = some ci → constAllowed safety ci →
    ∀ ns : List Nat, ns.length = ci.uvars →
      M.WD ns [] ci.type ∧ IsTy (M.evalS ns [] ci.type) ∧ M.const c ns ∈ˢ M.evalS ns [] ci.type
  delta : ∀ {c : Lean.Name} {ci : ConstInfo} {val : Expr}, E.lookup c = some ci →
    constAllowed safety ci → ci.deltaValue? = some val →
    ∀ ns : List Nat, ns.length = ci.uvars → M.WD ns [] val ∧ M.const c ns = M.evalS ns [] val
  eqn : ∀ {df : Equation}, eqs df → eqAllowed safety df →
    ∀ ns : List Nat, ns.length = df.uvars →
      M.WD ns [] df.lhs ∧ M.WD ns [] df.rhs ∧ M.WD ns [] df.type ∧
        IsTy (M.evalS ns [] df.type) ∧ M.evalS ns [] df.lhs = M.evalS ns [] df.rhs ∧
          M.evalS ns [] df.lhs ∈ˢ M.evalS ns [] df.type

/-- **The judgment `Γ ⊢ e₁ ≡ e₂ : A` holds** in `M` at the universe values `ns`: at every
valuation satisfying `Γ`, both sides and the type are well denoted, the type denotes a type, and
both sides denote the same member of it. -/
def Holds (ns : List Nat) (Γ : List LocalDecl) (e₁ e₂ A : Expr) : Prop :=
  ∀ ρ, M.SatS ns Γ ρ → M.WD ns ρ e₁ ∧ M.WD ns ρ e₂ ∧ M.WD ns ρ A ∧ IsTy (M.evalS ns ρ A) ∧
    M.evalS ns ρ e₁ = M.evalS ns ρ e₂ ∧ M.evalS ns ρ e₁ ∈ˢ M.evalS ns ρ A

variable {M} {ns : List Nat} {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}

/-! ## 1. Levels -/

private theorem map_eval_eq_of_forall₂ {ls ls' : List VLevel}
    (h : List.Forall₂ (· ≈ ·) ls ls') :
    ls.map (VLevel.eval ns) = ls'.map (VLevel.eval ns) := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [VLevel.equiv_def.mp hab ns, ih]

/-- `Lean.Nat.imax` by cases, read off the level laws `imax_zero` and
`IsNeverZero.imax_eq_max` at parameter levels. -/
private theorem nat_imax_eq_ite (u v : Nat) :
    Lean.Nat.imax u v = if v = 0 then 0 else Nat.max u v := by
  cases v with
  | zero =>
    have h := VLevel.equiv_def.mp (VLevel.imax_zero (a := .param 0)) [u]
    simpa [VLevel.eval] using h
  | succ w =>
    have hnz : VLevel.IsNeverZero (.succ (.param 1)) := fun ls => by simp [VLevel.eval]
    have h := VLevel.equiv_def.mp (VLevel.IsNeverZero.imax_eq_max (a := .param 0) hnz) [u, w]
    simpa [VLevel.eval] using h

/-! ## 2. The rules of the core -/

theorem holds_bvar {Γ : List LocalDecl} {i : Nat} {A : Expr} (hl : LocalTyLookup Γ i A) :
    M.Holds ns Γ (.bvar i) (.bvar i) A := fun _ hs =>
  let ⟨hA, hT, hx⟩ := SatS.tyLookup M hs hl
  ⟨True.intro, True.intro, hA, hT, rfl, hx⟩

theorem holds_symm {Γ : List LocalDecl} {e₁ e₂ A : Expr} (h : M.Holds ns Γ e₁ e₂ A) :
    M.Holds ns Γ e₂ e₁ A := fun ρ hs => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h ρ hs
  exact ⟨h2, h1, h3, h4, h5.symm, by rw [← h5]; exact h6⟩

theorem holds_trans {Γ : List LocalDecl} {e₁ e₂ e₃ A : Expr} (h₁₂ : M.Holds ns Γ e₁ e₂ A)
    (h₂₃ : M.Holds ns Γ e₂ e₃ A) : M.Holds ns Γ e₁ e₃ A := fun ρ hs => by
  obtain ⟨h1, _, h3, h4, h5, h6⟩ := h₁₂ ρ hs
  obtain ⟨_, h2', _, _, h5', _⟩ := h₂₃ ρ hs
  exact ⟨h1, h2', h3, h4, h5.trans h5', h6⟩

theorem holds_sortDF {Γ : List LocalDecl} {l l' : VLevel} (h : l ≈ l') :
    M.Holds ns Γ (.sort l) (.sort l') (.sort (.succ l)) := fun _ _ =>
  ⟨True.intro, True.intro, True.intro, IsTy_univ _,
    by simp only [evalS]; rw [VLevel.equiv_def.mp h ns],
    by simp only [evalS, VLevel.eval]; exact univ_mem_univ _⟩

theorem holds_constDF (hM : M.Models E eqs safety) (hE : EnvClosed E eqs) {Γ : List LocalDecl}
    {c : Lean.Name} {ci : ConstInfo} {ls ls' : List VLevel} (hc : E.lookup c = some ci)
    (hall : constAllowed safety ci) (hlen : ls.length = ci.uvars)
    (hfa : List.Forall₂ (· ≈ ·) ls ls') :
    M.Holds ns Γ (.const c ls) (.const c ls') (ci.type.instL ls) := fun ρ _ => by
  obtain ⟨hwd, hty, hmem⟩ :=
    hM.const hc hall (ls.map (VLevel.eval ns)) (by rw [List.length_map]; exact hlen)
  have hcl := hE.type_closed hc
  refine ⟨True.intro, True.intro, (M.WD_instL ns ls _ ρ).2 ((M.WD_closed _ ρ hcl).2 hwd), ?_, ?_,
    ?_⟩
  · rw [M.evalS_instL, M.evalS_closed _ ρ hcl]; exact hty
  · show M.const c (ls.map _) = M.const c (ls'.map _)
    rw [map_eval_eq_of_forall₂ hfa]
  · show M.const c (ls.map _) ∈ˢ _
    rw [M.evalS_instL, M.evalS_closed _ ρ hcl]; exact hmem

theorem holds_appDF {Γ : List LocalDecl} {f f' a a' A B : Expr}
    (hf : M.Holds ns Γ f f' (.forallE A B)) (ha : M.Holds ns Γ a a' A) :
    M.Holds ns Γ (.app f a) (.app f' a') (B.inst a) := fun ρ hs => by
  obtain ⟨hf1, hf2, hAB, _, hfe, hfm⟩ := hf ρ hs
  obtain ⟨ha1, ha2, _, _, hae, ham⟩ := ha ρ hs
  have hBa := hAB.2 _ ham
  refine ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, M.WD_inst_zero ns ρ ha1 hBa.1, ?_, ?_, ?_⟩
  · rw [M.evalS_inst_zero]; exact hBa.2
  · show app (M.evalS ns ρ f) (M.evalS ns ρ a) = app (M.evalS ns ρ f') (M.evalS ns ρ a')
    rw [hfe, hae]
  · show app (M.evalS ns ρ f) (M.evalS ns ρ a) ∈ˢ _
    rw [M.evalS_inst_zero]
    exact app_mem_piV hfm ham

theorem holds_lamDF {Γ : List LocalDecl} {A A' : Expr} {u : VLevel} {b b' B : Expr}
    (hA : M.Holds ns Γ A A' (.sort u)) (hb : M.Holds ns (.cdecl A :: Γ) b b' B) :
    M.Holds ns Γ (.lam A b) (.lam A' b') (.forallE A B) := fun ρ hs => by
  obtain ⟨hA1, hA2, _, _, hAe, hAm⟩ := hA ρ hs
  have hsx : ∀ x, x ∈ˢ M.evalS ns ρ A → M.SatS ns (.cdecl A :: Γ) (x :: ρ) := fun x hx =>
    .cdecl hs hA1 (IsTy_of_mem_univ hAm) hx
  refine ⟨⟨hA1, fun x hx => (hb _ (hsx x hx)).1⟩, ⟨hA2, fun x hx => ?_⟩,
    ⟨hA1, fun x hx => ⟨(hb _ (hsx x hx)).2.2.1, (hb _ (hsx x hx)).2.2.2.1⟩⟩, IsTy_piV, ?_, ?_⟩
  · have hx' : x ∈ˢ M.evalS ns ρ A := by rw [hAe]; exact hx
    exact (hb _ (hsx x hx')).2.1
  · show lamV (M.evalS ns ρ A) _ = lamV (M.evalS ns ρ A') _
    rw [← hAe]
    exact lamV_congr fun x hx => (hb _ (hsx x hx)).2.2.2.2.1
  · show lamV (M.evalS ns ρ A) _ ∈ˢ piV (M.evalS ns ρ A) _
    exact lamV_mem (fun x hx => (hb _ (hsx x hx)).2.2.2.2.2) (fun x hx => (hb _ (hsx x hx)).2.2.2.1)

theorem holds_forallEDF {Γ : List LocalDecl} {A A' : Expr} {u : VLevel} {B B' : Expr}
    {v : VLevel} (hA : M.Holds ns Γ A A' (.sort u))
    (hB : M.Holds ns (.cdecl A :: Γ) B B' (.sort v)) :
    M.Holds ns Γ (.forallE A B) (.forallE A' B') (.sort (.imax u v)) := fun ρ hs => by
  obtain ⟨hA1, hA2, _, _, hAe, hAm⟩ := hA ρ hs
  have hsx : ∀ x, x ∈ˢ M.evalS ns ρ A → M.SatS ns (.cdecl A :: Γ) (x :: ρ) := fun x hx =>
    .cdecl hs hA1 (IsTy_of_mem_univ hAm) hx
  refine ⟨⟨hA1, fun x hx => ⟨(hB _ (hsx x hx)).1, IsTy_of_mem_univ (hB _ (hsx x hx)).2.2.2.2.2⟩⟩,
    ⟨hA2, fun x hx => ?_⟩, True.intro, IsTy_univ _, ?_, ?_⟩
  · have hx' : x ∈ˢ M.evalS ns ρ A := by rw [hAe]; exact hx
    obtain ⟨_, h2, _, _, h5, h6⟩ := hB _ (hsx x hx')
    refine ⟨h2, ?_⟩
    rw [← h5]; exact IsTy_of_mem_univ h6
  · show piV (M.evalS ns ρ A) _ = piV (M.evalS ns ρ A') _
    rw [← hAe]
    exact piV_congr fun x hx => (hB _ (hsx x hx)).2.2.2.2.1
  · show piV (M.evalS ns ρ A) _ ∈ˢ univ _
    have hpi := piV_mem_univ hAm (fun x hx => (hB _ (hsx x hx)).2.2.2.2.2)
    simpa [VLevel.eval, nat_imax_eq_ite] using hpi

theorem holds_defeqDF {Γ : List LocalDecl} {A B : Expr} {u : VLevel} {e₁ e₂ : Expr}
    (hAB : M.Holds ns Γ A B (.sort u)) (he : M.Holds ns Γ e₁ e₂ A) : M.Holds ns Γ e₁ e₂ B :=
  fun ρ hs => by
  obtain ⟨_, hB, _, _, hABe, hAm⟩ := hAB ρ hs
  obtain ⟨h1, h2, _, _, h5, h6⟩ := he ρ hs
  refine ⟨h1, h2, hB, ?_, h5, ?_⟩
  · rw [← hABe]; exact IsTy_of_mem_univ hAm
  · rw [← hABe]; exact h6

theorem holds_beta {Γ : List LocalDecl} {A e e' B : Expr}
    (he : M.Holds ns (.cdecl A :: Γ) e e B) (he' : M.Holds ns Γ e' e' A) :
    M.Holds ns Γ (.app (.lam A e) e') (e.inst e') (B.inst e') := fun ρ hs => by
  obtain ⟨ha1, _, hA, hAT, _, ham⟩ := he' ρ hs
  have hsx : ∀ x, x ∈ˢ M.evalS ns ρ A → M.SatS ns (.cdecl A :: Γ) (x :: ρ) := fun x hx =>
    .cdecl hs hA hAT hx
  obtain ⟨hb1, _, hB, hBT, _, hbm⟩ := he _ (hsx _ ham)
  refine ⟨⟨⟨hA, fun x hx => (he _ (hsx x hx)).1⟩, ha1⟩, M.WD_inst_zero ns ρ ha1 hb1,
    M.WD_inst_zero ns ρ ha1 hB, ?_, ?_, ?_⟩
  · rw [M.evalS_inst_zero]; exact hBT
  · show app (lamV (M.evalS ns ρ A) _) (M.evalS ns ρ e') = _
    rw [app_lamV ham, M.evalS_inst_zero]
  · show app (lamV (M.evalS ns ρ A) _) (M.evalS ns ρ e') ∈ˢ _
    rw [app_lamV ham, M.evalS_inst_zero]; exact hbm

theorem holds_eta {Γ : List LocalDecl} {A B e : Expr} (he : M.Holds ns Γ e e (.forallE A B)) :
    M.Holds ns Γ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B) := fun ρ hs => by
  obtain ⟨h1, _, hAB, hT, _, hm⟩ := he ρ hs
  have heta : M.evalS ns ρ (.lam A (.app e.lift (.bvar 0))) = M.evalS ns ρ e := by
    have hc : lamV (M.evalS ns ρ A)
          (fun x => app (M.evalS ns (x :: ρ) e.lift) ((x :: ρ).getD 0 SetTheory.empty)) =
        lamV (M.evalS ns ρ A) (fun x => app (M.evalS ns ρ e) x) :=
      lamV_congr fun x _ => by
        rw [M.evalS_lift]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    exact hc.trans (lamV_eta hm fun x hx => (hAB.2 x hx).2)
  refine ⟨⟨hAB.1, fun x _ => ⟨(M.WD_lift ns x ρ e).2 h1, True.intro⟩⟩, h1, hAB, hT, heta, ?_⟩
  rw [heta]; exact hm

theorem holds_proofIrrel {Γ : List LocalDecl} {p h h' : Expr}
    (hp : M.Holds ns Γ p p (.sort .zero)) (hh : M.Holds ns Γ h h p) (hh' : M.Holds ns Γ h' h' p) :
    M.Holds ns Γ h h' p := fun ρ hs => by
  obtain ⟨_, _, _, _, _, hp0⟩ := hp ρ hs
  obtain ⟨h1, _, h3, h4, _, h6⟩ := hh ρ hs
  obtain ⟨h1', _, _, _, _, h6'⟩ := hh' ρ hs
  have hz : M.evalS ns ρ p ∈ˢ (univZero : V) := by
    simpa [evalS, VLevel.eval, univ_zero] using hp0
  exact ⟨h1, h1', h3, h4, (eq_pt_of_mem_univZero hz h6).trans (eq_pt_of_mem_univZero hz h6').symm,
    h6⟩

theorem holds_delta (hM : M.Models E eqs safety) (hE : EnvClosed E eqs) {Γ : List LocalDecl}
    {c : Lean.Name} {ci : ConstInfo} {val : Expr} {ls : List VLevel} (hc : E.lookup c = some ci)
    (hall : constAllowed safety ci) (hv : ci.deltaValue? = some val)
    (hlen : ls.length = ci.uvars) :
    M.Holds ns Γ (.const c ls) (val.instL ls) (ci.type.instL ls) := fun ρ _ => by
  have hlen' : (ls.map (VLevel.eval ns)).length = ci.uvars := by rw [List.length_map]; exact hlen
  obtain ⟨hwd, hty, hmem⟩ := hM.const hc hall _ hlen'
  obtain ⟨hvwd, hveq⟩ := hM.delta hc hall hv _ hlen'
  have hcl := hE.type_closed hc
  have hvcl := hE.value_closed hc hv
  refine ⟨True.intro, (M.WD_instL ns ls _ ρ).2 ((M.WD_closed _ ρ hvcl).2 hvwd),
    (M.WD_instL ns ls _ ρ).2 ((M.WD_closed _ ρ hcl).2 hwd), ?_, ?_, ?_⟩
  · rw [M.evalS_instL, M.evalS_closed _ ρ hcl]; exact hty
  · show M.const c (ls.map _) = _
    rw [M.evalS_instL, M.evalS_closed _ ρ hvcl]; exact hveq
  · show M.const c (ls.map _) ∈ˢ _
    rw [M.evalS_instL, M.evalS_closed _ ρ hcl]; exact hmem

theorem holds_extra (hM : M.Models E eqs safety) (hE : EnvClosed E eqs) {Γ : List LocalDecl}
    {df : Equation} {ls : List VLevel} (hd : eqs df) (hall : eqAllowed safety df)
    (hlen : ls.length = df.uvars) :
    M.Holds ns Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) := fun ρ _ => by
  obtain ⟨hl, hr, ht, hT, he, hm⟩ :=
    hM.eqn hd hall (ls.map (VLevel.eval ns)) (by rw [List.length_map]; exact hlen)
  obtain ⟨cl, cr, ct⟩ := hE.eqn_closed hd
  refine ⟨(M.WD_instL ns ls _ ρ).2 ((M.WD_closed _ ρ cl).2 hl),
    (M.WD_instL ns ls _ ρ).2 ((M.WD_closed _ ρ cr).2 hr),
    (M.WD_instL ns ls _ ρ).2 ((M.WD_closed _ ρ ct).2 ht), ?_, ?_, ?_⟩
  · rw [M.evalS_instL, M.evalS_closed _ ρ ct]; exact hT
  · simp only [M.evalS_instL]
    rw [M.evalS_closed _ ρ cl, M.evalS_closed _ ρ cr]; exact he
  · simp only [M.evalS_instL]
    rw [M.evalS_closed _ ρ cl, M.evalS_closed _ ρ ct]; exact hm

/-! ## 3. The rules of `let` and literals -/

theorem holds_bvarZeta {Γ : List LocalDecl} {i : Nat} {val ty : Expr}
    (hl : LocalValLookup Γ i val ty) : M.Holds ns Γ (.bvar i) val ty := fun ρ hs => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := SatS.valLookup M hs hl
  refine ⟨True.intro, h1, h2, h3, h4, ?_⟩
  show ρ.getD i SetTheory.empty ∈ˢ _
  rw [h4]; exact h5

theorem holds_letDF {Γ : List LocalDecl} {A A' : Expr} {u : VLevel} {v v' b b' B : Expr}
    (hA : M.Holds ns Γ A A' (.sort u)) (hv : M.Holds ns Γ v v' A)
    (hb : M.Holds ns (.ldecl A v :: Γ) b b' B) :
    M.Holds ns Γ (.letE A v b) (.letE A' v' b') (B.inst v) := fun ρ hs => by
  obtain ⟨hA1, hA2, _, _, _, hAm⟩ := hA ρ hs
  obtain ⟨hv1, hv2, _, _, hve, hvm⟩ := hv ρ hs
  have hs' : M.SatS ns (.ldecl A v :: Γ) (M.evalS ns ρ v :: ρ) :=
    .ldecl hs hA1 (IsTy_of_mem_univ hAm) hv1 hvm
  obtain ⟨hb1, hb2, hB, hBT, hbe, hbm⟩ := hb _ hs'
  refine ⟨⟨hA1, hv1, hb1⟩, ⟨hA2, hv2, ?_⟩, M.WD_inst_zero ns ρ hv1 hB, ?_, ?_, ?_⟩
  · show M.WD ns (M.evalS ns ρ v' :: ρ) b'
    rw [← hve]; exact hb2
  · rw [M.evalS_inst_zero]; exact hBT
  · show M.evalS ns (M.evalS ns ρ v :: ρ) b = M.evalS ns (M.evalS ns ρ v' :: ρ) b'
    rw [← hve]; exact hbe
  · show M.evalS ns (M.evalS ns ρ v :: ρ) b ∈ˢ _
    rw [M.evalS_inst_zero]; exact hbm

theorem holds_zeta {Γ : List LocalDecl} {A v b B : Expr} (hv : M.Holds ns Γ v v A)
    (hb : M.Holds ns (.ldecl A v :: Γ) b b B) :
    M.Holds ns Γ (.letE A v b) (b.inst v) (B.inst v) := fun ρ hs => by
  obtain ⟨hv1, _, hA, hAT, _, hvm⟩ := hv ρ hs
  have hs' : M.SatS ns (.ldecl A v :: Γ) (M.evalS ns ρ v :: ρ) := .ldecl hs hA hAT hv1 hvm
  obtain ⟨hb1, _, hB, hBT, _, hbm⟩ := hb _ hs'
  refine ⟨⟨hA, hv1, hb1⟩, M.WD_inst_zero ns ρ hv1 hb1, M.WD_inst_zero ns ρ hv1 hB, ?_, ?_, ?_⟩
  · rw [M.evalS_inst_zero]; exact hBT
  · show M.evalS ns (M.evalS ns ρ v :: ρ) b = _
    rw [M.evalS_inst_zero]
  · show M.evalS ns (M.evalS ns ρ v :: ρ) b ∈ˢ _
    rw [M.evalS_inst_zero]; exact hbm

theorem holds_natLitDF {Γ : List LocalDecl} {n : Nat}
    (h : M.Holds ns Γ (natLitToConstructor n) (natLitToConstructor n) (.const natName [])) :
    M.Holds ns Γ (.lit (.natVal n)) (natLitToConstructor n) (.const natName []) := fun ρ hs => by
  obtain ⟨_, h2, h3, h4, _, h6⟩ := h ρ hs
  have he : M.evalS ns ρ (.lit (.natVal n)) = M.evalS ns ρ (natLitToConstructor n) :=
    (M.evalS_natLitToConstructor ns ρ n).symm
  refine ⟨True.intro, h2, h3, h4, he, ?_⟩
  rw [he]; exact h6

theorem holds_strLitDF {Γ : List LocalDecl} {s : String}
    (h : M.Holds ns Γ (strLitToConstructor s) (strLitToConstructor s) (.const stringName [])) :
    M.Holds ns Γ (.lit (.strVal s)) (strLitToConstructor s) (.const stringName []) :=
  fun ρ hs => by
  obtain ⟨_, h2, h3, h4, _, h6⟩ := h ρ hs
  have he : M.evalS ns ρ (.lit (.strVal s)) = M.evalS ns ρ (strLitToConstructor s) :=
    (M.evalS_strLitToConstructor ns ρ s).symm
  refine ⟨True.intro, h2, h3, h4, he, ?_⟩
  rw [he]; exact h6

/-! ## 4. The core judgment -/

/-- **Soundness of the core judgment**: every judgment of the specification with the extensions
off holds in every model of a closed environment, at all universe values. -/
theorem holds_core (hM : M.Models E eqs safety) (hE : EnvClosed E eqs) (ns : List Nat)
    {pg : ProjGuardPolicy} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq false pg E eqs U safety Γ e₁ e₂ A) : M.Holds ns Γ e₁ e₂ A := by
  induction H with
  | bvar hl => exact holds_bvar hl
  | symm _ ih => exact holds_symm ih
  | trans _ _ ih1 ih2 => exact holds_trans ih1 ih2
  | sortDF _ _ h => exact holds_sortDF h
  | constDF hc hall _ _ _ hlen hfa => exact holds_constDF hM hE hc hall hlen hfa
  | appDF _ _ ihf iha => exact holds_appDF ihf iha
  | lamDF _ _ ihA ihb => exact holds_lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact holds_forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact holds_defeqDF ihAB ihe
  | beta _ _ ihe ihe' => exact holds_beta ihe ihe'
  | eta _ ihe => exact holds_eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact holds_proofIrrel ihp ih1 ih2
  | delta hc hall hv _ _ _ hlen => exact holds_delta hM hE hc hall hv hlen
  | extra hd hall _ _ _ _ hlen => exact holds_extra hM hE hd hall hlen
  | bvarZeta h | letDF h | zeta h | natLitDF h | strLitDF h | projDF h | projBeta h
  | structEta h => cases h

/-- `∀ p : Prop, p` denotes the empty set: the false proposition `∅` is in `Prop`. -/
theorem evalS_falseExpr (ns : List Nat) (ρ : List V) :
    M.evalS ns ρ falseExpr = SetTheory.empty := by
  simp only [falseExpr, evalS, VLevel.eval, univ_zero, List.getD, List.getElem?_cons_zero,
    Option.getD_some]
  rw [piV_eq_zero (fun p hp => hp), piR_zero]
  exact truthVal_eq_empty fun hall => by
    have hem : (SetTheory.empty : V) ∈ˢ (univZero : V) := by
      simpa [univ_zero] using empty_mem_univ (V := V) 0
    obtain ⟨y, hy⟩ := hall SetTheory.empty hem
    exact not_mem_empty y hy

/-- **Consistency of the core**: over a closed environment with a model, no closed term has the
type `∀ p : Prop, p`. -/
theorem no_false_core (hM : M.Models E eqs safety) (hE : EnvClosed E eqs)
    {pg : ProjGuardPolicy} {U : Nat} {e : Expr} :
    ¬ TypedDefEq false pg E eqs U safety [] e e falseExpr := fun H => by
  have hmem := (holds_core hM hE [] H [] .nil).2.2.2.2.2
  rw [evalS_falseExpr] at hmem
  exact not_mem_empty _ hmem

end SModel

end Mettapedia.Languages.Lean.ConLecheModel
