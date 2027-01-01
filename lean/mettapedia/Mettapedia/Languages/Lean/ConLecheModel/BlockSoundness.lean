module

public import Mettapedia.Languages.Lean.ConLecheModel.FieldLaw
public import Mettapedia.Languages.Lean.ConLecheModel.SpecSoundness
public import ConLeche.SetModel.PiTeleSort

/-!
# The blocks of an environment in every model of it

A block of inductive types is admitted with a well-formedness judgment over the core
(`Block.WF`): its parameters, type formers, fields, constructor results and auxiliary
constructors are typed in the environment it extends. Every judgment of the core holds in every
model of a closed environment (`SModel.holds_core`), so a model of an environment that holds a
block reads the block as its well-formedness says.

* **Telescopes read by `evalS`** (`evalS_forallTel`, `fitsS_teleS_append`,
  `fitsS_teleS_instTel`, `fitsS_teleS_liftTel`): a product over a telescope is the function space
  over the telescope's reading, and a telescope's fits split along an appended telescope and
  commute with substitution and lifting.
* **What a type stands for is determined along a fit** (`piTele_univ_inj`, `StandsFor.unique`): two
  telescopes over sorts with one value, one of which has a fit, have one length and end in one
  universe. Without a fit nothing is determined: over an empty domain a function space is the unit,
  whatever its fibres.
* **The block's judgments hold** (`satS_of_telWF`, `teleTy_of_telWF`, `fitsS_of_telDefEq`,
  `fieldsWF_fits`, `fitsS_of_argsWF`): a fit of a well-formed telescope satisfies it as a context;
  a fit of one of two equal telescopes is a fit of the other; a fit of a constructor's field types
  is a fit of its declared field domains; typed arguments fit their telescope.
* **A declared type former's type stands for the block's telescope** at its level
  (`former_standsFor`), whether it is written so or a definition hides it, and a member of the
  family gives the application clauses of its parameters and indices (`former_spineOk`), which fit
  the block's telescope (`params_fit_of_mem`).
* **Where the level of a block has the value `0`, its fields are propositions**
  (`ctor_fields_prop`), unless the block is declared in `Prop`: a field's level is at most the
  block's.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel forallTel_cons bvarsFrom liftTel instTel)
open Lean4Lean (VLevel)

universe u

variable {V : Type u} [ConLeche.SetTheory V]

/-! ## 1. Telescopes read by `evalS` -/

/-- **A product over a telescope is the function space over its reading.** -/
theorem evalS_forallTel (M : SModel V) (ns : List Nat) (B : Expr) :
    ∀ (Δ : List Expr) (ρ : List V),
      M.evalS ns ρ (forallTel Δ B) = piTele (teleS M ns Δ ρ) fun as => M.evalS ns (as.reverse ++ ρ) B
  | [], _ => rfl
  | A :: Δ, ρ => by
    rw [forallTel_cons]
    show piV (M.evalS ns ρ A) (fun x => M.evalS ns (x :: ρ) (forallTel Δ B)) =
      piTele (.cons (M.evalS ns ρ A) fun x => teleS M ns Δ (x :: ρ)) _
    rw [piTele_cons]
    exact piV_congr fun x _ => by
      rw [evalS_forallTel M ns B Δ (x :: ρ)]
      congr 1
      funext as
      simp [List.reverse_cons, List.append_assoc]

/-- **A fit of an appended telescope** is a fit of the first part and, after it, of the second. -/
theorem fitsS_teleS_append (M : SModel V) (ns : List Nat) :
    ∀ (Δ₁ Δ₂ : List Expr) (ρ as bs : List V), as.length = Δ₁.length →
      (FitsS (teleS M ns (Δ₁ ++ Δ₂) ρ) (as ++ bs) ↔
        FitsS (teleS M ns Δ₁ ρ) as ∧ FitsS (teleS M ns Δ₂ (as.reverse ++ ρ)) bs)
  | [], _, _, [], _, _ => by simp [teleS]
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | A :: Δ₁, Δ₂, ρ, a :: as, bs, h => by
    show (a ∈ˢ M.evalS ns ρ A ∧ FitsS (teleS M ns (Δ₁ ++ Δ₂) (a :: ρ)) (as ++ bs)) ↔
      (a ∈ˢ M.evalS ns ρ A ∧ FitsS (teleS M ns Δ₁ (a :: ρ)) as) ∧ _
    rw [fitsS_teleS_append M ns Δ₁ Δ₂ (a :: ρ) as bs (by simpa using h), List.reverse_cons,
      List.append_assoc, List.singleton_append, and_assoc]

/-- **A fit commutes with substitution**: a fit of a telescope with a term substituted for an
outer variable is a fit of the telescope where that variable reads the term. -/
theorem fitsS_teleS_instTel (M : SModel V) (ns : List Nat) (a : Expr) (ρ₂ : List V) :
    ∀ (Δ : List Expr) (ρ₁ as : List V),
      FitsS (teleS M ns (instTel a ρ₁.length Δ) (ρ₁ ++ ρ₂)) as ↔
        FitsS (teleS M ns Δ (ρ₁ ++ M.evalS ns ρ₂ a :: ρ₂)) as
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => Iff.rfl
  | A :: Δ, ρ₁, x :: as => by
    show (x ∈ˢ M.evalS ns (ρ₁ ++ ρ₂) (A.inst a ρ₁.length) ∧
        FitsS (teleS M ns (instTel a (ρ₁.length + 1) Δ) (x :: (ρ₁ ++ ρ₂))) as) ↔
      (x ∈ˢ M.evalS ns (ρ₁ ++ M.evalS ns ρ₂ a :: ρ₂) A ∧
        FitsS (teleS M ns Δ (x :: (ρ₁ ++ M.evalS ns ρ₂ a :: ρ₂))) as)
    rw [M.evalS_inst ns ρ₂ a A ρ₁]
    exact and_congr Iff.rfl (fitsS_teleS_instTel M ns a ρ₂ Δ (x :: ρ₁) as)

/-- **A fit commutes with lifting**: a fit of a telescope lifted past `δ` is a fit of the
telescope without `δ`. -/
theorem fitsS_teleS_liftTel (M : SModel V) (ns : List Nat) (δ ρ₂ : List V) :
    ∀ (Δ : List Expr) (ρ₁ as : List V),
      FitsS (teleS M ns (liftTel δ.length ρ₁.length Δ) (ρ₁ ++ δ ++ ρ₂)) as ↔
        FitsS (teleS M ns Δ (ρ₁ ++ ρ₂)) as
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => Iff.rfl
  | A :: Δ, ρ₁, x :: as => by
    show (x ∈ˢ M.evalS ns (ρ₁ ++ δ ++ ρ₂) (A.liftN δ.length ρ₁.length) ∧
        FitsS (teleS M ns (liftTel δ.length (ρ₁.length + 1) Δ) (x :: (ρ₁ ++ δ ++ ρ₂))) as) ↔
      (x ∈ˢ M.evalS ns (ρ₁ ++ ρ₂) A ∧ FitsS (teleS M ns Δ (x :: (ρ₁ ++ ρ₂))) as)
    rw [M.evalS_liftN ns δ ρ₂ A ρ₁]
    exact and_congr Iff.rfl (fitsS_teleS_liftTel M ns δ ρ₂ Δ (x :: ρ₁) as)

theorem evalS_appN (M : SModel V) (ns : List Nat) (ρ : List V) :
    ∀ (f : Spec.Expr) (as : List Spec.Expr),
      M.evalS ns ρ (Spec.Expr.appN f as) = appList (M.evalS ns ρ f) (as.map (M.evalS ns ρ))
  | _, [] => rfl
  | f, a :: as => evalS_appN M ns ρ (.app f a) as

theorem bvarsFrom_evalS (M : SModel V) (ns : List Nat) (ρ₁ : List V) :
    ∀ (ts ρ₂ : List V),
      (Spec.Expr.bvarsFrom ρ₁.length ts.length).map (M.evalS ns (ρ₁ ++ ts.reverse ++ ρ₂)) = ts
  | [], _ => rfl
  | x :: ts, ρ₂ => by
    simp only [List.length_cons, Spec.Expr.bvarsFrom, List.map_cons]
    congr 1
    · show (ρ₁ ++ (x :: ts).reverse ++ ρ₂).getD (ρ₁.length + ts.length) empty = x
      rw [List.reverse_cons, List.getD_eq_getElem?_getD]
      simp
    · rw [show ρ₁ ++ (x :: ts).reverse ++ ρ₂ = ρ₁ ++ ts.reverse ++ (x :: ρ₂) by simp]
      exact bvarsFrom_evalS M ns ρ₁ ts (x :: ρ₂)

theorem params_eval {U : Nat} {ns : List Nat} (hn : ns.length = U) :
    (VLevel.params U).map (VLevel.eval ns) = ns := by
  subst hn
  apply List.ext_getElem (by simp [VLevel.params])
  intro i h1 h2
  simp [VLevel.params, VLevel.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- A constant at the parameters' level values, applied to the bound variables `bvarsFrom k n`
read at `ks ++ ts.reverse ++ ρ` with `ks.length = k`, is the constant applied to `ts`. -/
theorem evalS_appN_bvars (M : SModel V) {ns : List Nat} {U : Nat} (hn : ns.length = U)
    (c : Lean.Name) (ks ts ρ : List V) (rest : List Spec.Expr) :
    M.evalS ns (ks ++ ts.reverse ++ ρ) (Spec.Expr.appN (.const c (VLevel.params U))
      (Spec.Expr.bvarsFrom ks.length ts.length ++ rest)) =
      appList (M.const c ns) (ts ++ rest.map (M.evalS ns (ks ++ ts.reverse ++ ρ))) := by
  rw [evalS_appN, List.map_append, bvarsFrom_evalS]
  simp only [SModel.evalS, params_eval hn]

/-! ### A telescope over a universe, along a fit -/

/-- **A universe is no function space**: it holds the empty set, which is a function over the empty
domain only, and the one-element set, which is no function over it. -/
theorem piV_ne_univ (A : V) (B : V → V) (n : Nat) : piV A B ≠ univ n := by
  intro h
  have hset : piV A B = piSet A B :=
    piV_eq_piSet_of (h ▸ strict_univ n) (h ▸ univ_nonempty n)
  rw [hset] at h
  have h0 : (empty : V) ∈ˢ piSet A B := h ▸ empty_mem_univ n
  have h1 : (unitSet : V) ∈ˢ piSet A B := h ▸ unitSet_mem_univ n
  obtain ⟨x, hx, -⟩ := mem_sigmaPairs.mp ((mem_piSet.mp h1).1 _ pt_mem_unitSet)
  obtain ⟨y, hy, -⟩ := (mem_piSet.mp h0).2 x hx
  exact not_mem_empty _ hy

/-- **Telescopes over universes with one value have one length and end in one universe**, where one
of them has a fit. -/
theorem piTele_univ_inj {w w' : Nat} : ∀ {n m : Nat} {T : TeleS V n} {T' : TeleS V m} {as : List V},
    piTele T (fun _ => (univ w : V)) = piTele T' (fun _ => (univ w' : V)) → FitsS T' as →
      n = m ∧ w = w'
  | 0, 0, .nil, .nil, _, h, _ => ⟨rfl, univ_injective h⟩
  | 0, _ + 1, .nil, .cons _ _, _, h, _ => absurd h.symm (piV_ne_univ _ _ w)
  | _ + 1, 0, .cons _ _, .nil, _, h, _ => absurd h (piV_ne_univ _ _ w')
  | _ + 1, _ + 1, .cons _ _, .cons _ _, [], _, hfit => hfit.elim
  | _ + 1, _ + 1, .cons A T, .cons A' T', a :: as, h, hfit => by
    have hs := (towerPath_of_fits w' (T := .cons A' T') hfit).strict
    rw [piTele_cons, piTele_cons] at h
    rw [piTele_cons] at hs
    have hB : ∀ x, x ∈ˢ A' → ∃ y, y ∈ˢ piTele (T' x) fun _ => (univ w' : V) :=
      fun x _ => (towerEnds_piTele_univ w' (T' x)).nonempty
    have hne := piV_nonempty hB
    have h₁ := piV_eq_piSet_of hs hne
    have h₂ := piV_eq_piSet_of (h ▸ hs) (h ▸ hne)
    have hset : piSet A' (fun x => piTele (T' x) fun _ => (univ w' : V)) =
        piSet A (fun x => piTele (T x) fun _ => (univ w : V)) := by
      rw [← h₁, ← h₂, h]
    obtain ⟨-, hBa⟩ := piSet_inj hset hB (FitsS_cons.mp hfit).1
    obtain ⟨hn, hw⟩ := piTele_univ_inj hBa.symm (FitsS_cons.mp hfit).2
    exact ⟨congrArg (· + 1) hn, hw⟩

/-- **What a type stands for is determined along a fit**: the number of the binders, and the value
of the level. -/
theorem StandsFor.unique {M : SModel V} {ns : List Nat} {T : Expr} {Γ Γ' : List Expr} {l l' : VLevel}
    (h : StandsFor M ns T Γ l) (h' : StandsFor M ns T Γ' l') {as : List V}
    (fit : FitsS (teleS M ns Γ' []) as) : Γ.length = Γ'.length ∧ l.eval ns = l'.eval ns := by
  have same : M.evalS ns [] (forallTel Γ (.sort l)) = M.evalS ns [] (forallTel Γ' (.sort l')) :=
    h.symm.trans h'
  rw [evalS_forallTel, evalS_forallTel] at same
  exact piTele_univ_inj same fit

/-! ## 2. Models of smaller environments -/

/-- **A model of an environment models every environment it extends**, with fewer equations. -/
theorem SModel.Models.mono {M : SModel V} {E E' : Env} {eqs eqs' : Equation → Prop}
    {safety : Lean.DefinitionSafety} (h : M.Models E' eqs' safety) (hle : E.LE E')
    (heqs : ∀ {df}, eqs df → eqs' df) : M.Models E eqs safety where
  const hl := h.const (hle.lookup hl)
  delta hl := h.delta (hle.lookup hl)
  eqn hdf := h.eqn (heqs hdf)

/-! ## 3. The block's judgments hold -/

section Sound

variable {M : SModel V} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}

/-- A judgment of the core, in the context `Γ` of a block's judgment, holds. -/
theorem holds_of_typedJ (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} {Γ : List Expr} {e e' A : Expr} (h : typedJ false pg E eqs .safe U Γ e e' A) :
    M.Holds ns (Γ.map .cdecl) e e' A :=
  SModel.holds_core hM hE ns h

/-- A type of the core, at a valuation satisfying its context, is well denoted and a type. -/
theorem isType_sound (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} {Γ : List Expr} {A : Expr} {ρ : List V}
    (h : Block.Judgment.IsType (typedJ false pg E eqs .safe) U Γ A)
    (hρ : M.SatS ns (Γ.map .cdecl) ρ) : M.WD ns ρ A ∧ IsTy (M.evalS ns ρ A) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨hwd, -, -, -, -, hmem⟩ := holds_of_typedJ hM hE ns hu ρ hρ
  exact ⟨hwd, IsTy_of_mem_univ hmem⟩

/-- **A fit of a well-formed telescope satisfies it as a context.** -/
theorem satS_of_telWF (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} :
    ∀ {Γ Δ : List Expr} {ρ as : List V},
      Block.Judgment.TelWF (typedJ false pg E eqs .safe) U Γ Δ →
      M.SatS ns (Γ.map .cdecl) ρ → FitsS (teleS M ns Δ ρ) as →
      M.SatS ns ((Δ.reverse ++ Γ).map .cdecl) (as.reverse ++ ρ)
  | _, [], _, [], _, hρ, _ => hρ
  | _, [], _, _ :: _, _, _, h => h.elim
  | _, _ :: _, _, [], _, _, h => h.elim
  | Γ, A :: Δ, ρ, a :: as, ⟨hA, hΔ⟩, hρ, ⟨ha, has⟩ => by
    obtain ⟨hwd, hty⟩ := isType_sound hM hE ns hA hρ
    have h := satS_of_telWF hM hE ns hΔ (SModel.SatS.cdecl hρ hwd hty ha) has
    simpa [List.reverse_cons, List.append_assoc] using h

/-- **A well-formed telescope reads as a telescope of types** at a valuation satisfying its
context. -/
theorem teleTy_of_telWF (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} :
    ∀ {Γ Δ : List Expr} {ρ : List V},
      Block.Judgment.TelWF (typedJ false pg E eqs .safe) U Γ Δ →
      M.SatS ns (Γ.map .cdecl) ρ → TeleTy (teleS M ns Δ ρ)
  | _, [], _, _, _ => trivial
  | Γ, A :: Δ, ρ, ⟨hA, hΔ⟩, hρ => by
    obtain ⟨hwd, hty⟩ := isType_sound hM hE ns hA hρ
    exact TeleTy_cons.mpr ⟨hty, fun a ha =>
      teleTy_of_telWF hM hE ns hΔ (SModel.SatS.cdecl hρ hwd hty ha)⟩

/-- A well-formed appended telescope is the first part, well formed, then the second. -/
theorem telWF_append {J : Block.Judgment} {U : Nat} :
    ∀ {Γ Δ₁ Δ₂ : List Expr}, Block.Judgment.TelWF J U Γ Δ₁ →
      Block.Judgment.TelWF J U (Δ₁.reverse ++ Γ) Δ₂ → Block.Judgment.TelWF J U Γ (Δ₁ ++ Δ₂)
  | _, [], _, _, h₂ => by simpa using h₂
  | Γ, A :: Δ₁, Δ₂, ⟨hA, h₁⟩, h₂ =>
    ⟨hA, telWF_append h₁ (by simpa [List.reverse_cons, List.append_assoc] using h₂)⟩

/-- **A fit of one of two equal telescopes is a fit of the other**, the telescopes compared in the
context extended by the second's binders. -/
theorem fitsS_of_telDefEq (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} :
    ∀ {Γ Δ Δ' : List Expr} {ρ as : List V},
      Block.Judgment.TelDefEq (typedJ false pg E eqs .safe) U Γ Δ Δ' →
      M.SatS ns (Γ.map .cdecl) ρ → FitsS (teleS M ns Δ' ρ) as → FitsS (teleS M ns Δ ρ) as
  | _, [], [], _, [], _, _, _ => trivial
  | _, [], [], _, _ :: _, _, _, h => h.elim
  | _, _ :: _, _ :: _, _, [], _, _, h => h.elim
  | _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _ :: _, [], _, _, h, _, _ => h.elim
  | Γ, A :: Δ, A' :: Δ', ρ, a :: as, ⟨⟨u, hAA⟩, hΔ⟩, hρ, ⟨ha, has⟩ => by
    obtain ⟨-, hwd', -, -, heq, hmem⟩ := holds_of_typedJ hM hE ns hAA ρ hρ
    have hty' : IsTy (M.evalS ns ρ A') := IsTy_of_mem_univ (heq ▸ hmem)
    refine ⟨heq ▸ ha, ?_⟩
    exact fitsS_of_telDefEq hM hE ns hΔ (SModel.SatS.cdecl hρ hwd' hty' ha) has

/-- The converse of `fitsS_of_telDefEq`. -/
theorem fitsS_of_telDefEq_left (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} :
    ∀ {Γ Δ Δ' : List Expr} {ρ as : List V},
      Block.Judgment.TelDefEq (typedJ false pg E eqs .safe) U Γ Δ Δ' →
      M.SatS ns (Γ.map .cdecl) ρ → FitsS (teleS M ns Δ ρ) as → FitsS (teleS M ns Δ' ρ) as
  | _, [], [], _, [], _, _, _ => trivial
  | _, [], [], _, _ :: _, _, _, h => h.elim
  | _, _ :: _, _ :: _, _, [], _, _, h => h.elim
  | _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _ :: _, [], _, _, h, _, _ => h.elim
  | Γ, A :: Δ, A' :: Δ', ρ, a :: as, ⟨⟨u, hAA⟩, hΔ⟩, hρ, ⟨ha, has⟩ => by
    obtain ⟨-, hwd', -, -, heq, hmem⟩ := holds_of_typedJ hM hE ns hAA ρ hρ
    have hty' : IsTy (M.evalS ns ρ A') := IsTy_of_mem_univ (heq ▸ hmem)
    have ha' : a ∈ˢ M.evalS ns ρ A' := heq ▸ ha
    exact ⟨ha', fitsS_of_telDefEq_left hM hE ns hΔ (SModel.SatS.cdecl hρ hwd' hty' ha') has⟩

/-- **A fit of a constructor's field types is a fit of its declared field domains**, and it
satisfies the context the field types make. -/
theorem fieldsWF_fits (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {decl : InductDecl} :
    ∀ {Γ : List Expr} {fs : List Field} {ρ as : List V},
      Block.FieldsWF (typedJ false pg E eqs .safe) decl Γ fs →
      M.SatS ns (Γ.map .cdecl) ρ → FitsS (teleS M ns (fs.map (·.type)) ρ) as →
      FitsS (teleS M ns (fs.map (·.dom)) ρ) as ∧
        M.SatS ns (((fs.map (·.type)).reverse ++ Γ).map .cdecl) (as.reverse ++ ρ)
  | _, [], _, [], _, hρ, _ => ⟨trivial, hρ⟩
  | _, [], _, _ :: _, _, _, h => h.elim
  | _, _ :: _, _, [], _, _, h => h.elim
  | Γ, f :: fs, ρ, a :: as, ⟨hf, hfs⟩, hρ, ⟨ha, has⟩ => by
    obtain ⟨hwd, -, -, -, heq, hmem⟩ := holds_of_typedJ hM hE ns hf.2.1 ρ hρ
    have hty : IsTy (M.evalS ns ρ f.type) := IsTy_of_mem_univ hmem
    have hρ' := SModel.SatS.cdecl hρ hwd hty ha
    obtain ⟨hdom, hsat⟩ := fieldsWF_fits hM hE ns hfs hρ' has
    refine ⟨⟨heq ▸ ha, hdom⟩, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hsat

/-- **A field's domain is a proposition where the level of the block has the value `0`**, along a fit
of the domains before it, unless the block is declared in `Prop`: the field's level is at most the
block's. -/
theorem fieldsWF_prop (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {decl : InductDecl} (hne : ¬ decl.resultLevel ≈ VLevel.zero)
    (h0 : decl.resultLevel.eval ns = 0) :
    ∀ {Γ : List Expr} {fs : List Field} {ρ as : List V} {i : Nat},
      Block.FieldsWF (typedJ false pg E eqs .safe) decl Γ fs →
      M.SatS ns (Γ.map .cdecl) ρ → i < fs.length →
      FitsS (teleS M ns ((fs.map (·.dom)).take i) ρ) as →
      M.evalS ns (as.reverse ++ ρ) ((fs.map (·.dom)).getD i (.sort .zero)) ∈ˢ (univ 0 : V)
  | _, [], _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _, _ :: _, _, _ :: _, 0, _, _, _, h => h.elim
  | _, _ :: _, _, [], _ + 1, _, _, _, h => h.elim
  | Γ, f :: fs, ρ, [], 0, ⟨hf, _⟩, hρ, _, _ => by
    obtain ⟨-, -, -, -, heq, hmem⟩ := holds_of_typedJ hM hE ns hf.2.1 ρ hρ
    have hl : f.level.eval ns = 0 :=
      Nat.le_zero.mp (h0 ▸ (hf.2.2.1.resolve_left hne) ns)
    have hmem' : M.evalS ns ρ f.type ∈ˢ (univ (f.level.eval ns) : V) := hmem
    rw [hl, heq] at hmem'
    exact hmem'
  | Γ, f :: fs, ρ, a :: as, i + 1, ⟨hf, hfs⟩, hρ, hi, ⟨ha, has⟩ => by
    obtain ⟨hwd, -, -, -, heq, hmem⟩ := holds_of_typedJ hM hE ns hf.2.1 ρ hρ
    have hty : IsTy (M.evalS ns ρ f.type) := IsTy_of_mem_univ hmem
    have ha' : a ∈ˢ M.evalS ns ρ f.type := heq ▸ ha
    have h := fieldsWF_prop hM hE ns hne h0 (i := i) hfs (SModel.SatS.cdecl hρ hwd hty ha')
      (by simpa using hi) has
    simpa [List.reverse_cons, List.append_assoc] using h

/-- **Typed arguments fit their telescope**, read at a valuation satisfying their context. -/
theorem fitsS_of_argsWF (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (ns : List Nat)
    {U : Nat} {Γ : List Expr} {ρ : List V} (hρ : M.SatS ns (Γ.map .cdecl) ρ) :
    ∀ {as Δ : List Expr}, Block.Judgment.ArgsWF (typedJ false pg E eqs .safe) U Γ as Δ →
      FitsS (teleS M ns Δ ρ) (as.map (M.evalS ns ρ))
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: as, A :: Δ, ⟨ha, has⟩ => by
    obtain ⟨-, -, -, -, -, hmem⟩ := holds_of_typedJ hM hE ns ha ρ hρ
    refine ⟨hmem, ?_⟩
    have h := fitsS_of_argsWF hM hE ns hρ has
    exact (fitsS_teleS_instTel M ns a ρ Δ [] _).mp h

end Sound

/-! ## 4. Spines and declared type formers -/

/-- **A spine whose application has a member applies step by step**: at a telescope of types, a
member of the function space applied along a spine no longer than the telescope, whose result has
a member, meets every application clause. At each step the function is the point, which applies
to anything, or a graph over the domain; off the domain its application is empty, and so is every
application of it. -/
theorem spineOk_of_mem_appList : ∀ {n : Nat} (T : TeleS V n) {B : List V → V} {f x : V}
    {as : List V}, f ∈ˢ piTele T B → TeleTy T → as.length ≤ n → x ∈ˢ appList f as →
      SpineOk f as
  | _, _, _, _, _, [], _, _, _, _ => trivial
  | _, .nil, _, _, _, _ :: _, _, _, hl, _ => absurd hl (by simp)
  | _, .cons A T, B, f, x, a :: as, hf, hTT, hl, hx => by
    obtain ⟨hA, hT⟩ := TeleTy_cons.mp hTT
    rw [piTele_cons] at hf
    by_cases hfp : f = pt
    · subst hfp
      have hpt : ∀ bs : List V, SpineOk (pt : V) bs := by
        intro bs
        induction bs with
        | nil => trivial
        | cons b bs ih => exact ⟨appliesTo_pt b, by rw [app_pt]; exact ih⟩
      exact hpt _
    · by_cases ha : a ∈ˢ A
      · exact ⟨appliesTo_of_mem_piV hf hA ha,
          spineOk_of_mem_appList (T a) (B := fun as => B (a :: as)) (app_mem_piV hf ha)
            (hT a ha) (by simpa using hl) (by rwa [appList_cons] at hx)⟩
      · exfalso
        have hpS := mem_piSet_of_mem_piV hf hfp
        have hoff : app f a = empty := app_eq_empty_of_not_mem hfp fun y hy => by
          obtain ⟨z, hz, y', -, hp⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hpS).1 _ hy)
          obtain ⟨rfl, -⟩ := kpair_inj hp
          exact ha hz
        rw [appList_cons, hoff, appList_empty] at hx
        exact not_mem_empty _ hx

theorem mem_takeWhile_true {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => nomatch h
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · next ha =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact mem_takeWhile_true h
    · exact nomatch h

/-- A declared type former has no container. -/
theorem container_of_declared {D : Spec.InductDecl} {t : Spec.InductiveType}
    (ht : t ∈ D.types.take D.norig) : t.container = none := by
  have hpre : D.types.takeWhile (·.container.isNone) = D.types.take D.norig :=
    List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)
  rw [← hpre] at ht
  simpa using mem_takeWhile_true ht

theorem telDefEq_length {J : Spec.Block.Judgment} {U : Nat} :
    ∀ {Γ Δ Δ' : List Spec.Expr}, Spec.Block.Judgment.TelDefEq J U Γ Δ Δ' → Δ.length = Δ'.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, h⟩ => by simp [telDefEq_length h]
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

/-- A type former of a block without a container is a declared one. -/
theorem lt_norig_of_container {d : InductDecl} (h0 : ∀ t ∈ d.types.drop d.norig, t.container.isSome)
    {j : Nat} {t : InductiveType} (ht : d.types[j]? = some t) (hc : t.container = none) :
    j < d.norig := by
  by_cases hj : j < d.norig
  · exact hj
  · exfalso
    have hmem : t ∈ d.types.drop d.norig := by
      rw [List.mem_iff_getElem?]
      exact ⟨j - d.norig, by
        rw [List.getElem?_drop, show d.norig + (j - d.norig) = j by omega]; exact ht⟩
    have := h0 t hmem
    rw [hc] at this
    cases this

/-- A declared constructor applied to the parameters and the fields, read at them. -/
theorem evalS_ctorApp_declared (M : SModel V) {d : InductDecl} {j : Nat} {c : Constructor}
    (hcont : d.containerOf j = none) {ns : List Nat} (hns : ns.length = d.uvars) {ps fs : List V}
    (hps : ps.length = d.nparams) {k : Nat} (hk : fs.length = k) :
    M.evalS ns (fs.reverse ++ ps.reverse) (d.ctorApp j c k (bvarsFrom 0 k)) =
      appList (M.const c.name ns) (ps ++ fs) := by
  subst hk
  simp only [InductDecl.ctorApp, hcont]
  rw [evalS_appN, List.map_append]
  have h1 := bvarsFrom_evalS M ns fs.reverse ps []
  have h2 := bvarsFrom_evalS M ns [] fs ps.reverse
  rw [List.length_reverse, List.append_nil] at h1
  rw [List.length_nil, List.nil_append] at h2
  rw [← hps, h1, h2]
  simp only [SModel.evalS, params_eval hns]

/-- A declared type former applied to the parameters and indices, read at them. -/
theorem evalS_typeApp_declared (M : SModel V) {d : InductDecl} {j : Nat}
    (hcont : d.containerOf j = none) {ns : List Nat} (hns : ns.length = d.uvars) {ps : List V}
    (hps : ps.length = d.nparams) (zs : List V) (rest : List Spec.Expr) :
    M.evalS ns (zs.reverse ++ ps.reverse) (d.typeApp j zs.length rest) =
      appList (M.const (d.typeName j) ns) (ps ++ rest.map (M.evalS ns (zs.reverse ++ ps.reverse))) := by
  simp only [InductDecl.typeApp, hcont]
  rw [evalS_appN, List.map_append]
  have h1 := bvarsFrom_evalS M ns zs.reverse ps []
  rw [List.length_reverse, List.append_nil] at h1
  rw [← hps, h1]
  simp only [SModel.evalS, params_eval hns]

/-! ## 5. lean4lean's blocks have no `let` and no projection -/

theorem noLetProj_ofV : ∀ e : Lean4Lean.VExpr, noLetProj (Spec.ofV e) = true
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a | .lam f a | .forallE f a => by
    simp [Spec.ofV, noLetProj, noLetProj_ofV f, noLetProj_ofV a]

theorem blockNoLetProj_ofV (v : Lean4Lean.VInductDecl) : blockNoLetProj (InductDecl.ofV v) = true := by
  have hall : ∀ es : List Lean4Lean.VExpr, (es.map Spec.ofV).all noLetProj = true := fun es => by
    simp [List.all_map, Function.comp_def, noLetProj_ofV]
  have hf : ∀ f : Lean4Lean.VField, fieldNoLetProj (Field.ofV f) = true := fun f => by
    obtain ⟨dom, type, level, kind⟩ := f
    cases kind <;> simp [fieldNoLetProj, Field.ofV, FieldKind.ofV, noLetProj_ofV, hall]
  have hc : ∀ c : Lean4Lean.VConstructor, ctorNoLetProj (Constructor.ofV c) = true := fun c => by
    simp [ctorNoLetProj, Constructor.ofV, hall, List.all_map, Function.comp_def, hf]
  have ht : ∀ t : Lean4Lean.VInductiveType, typeNoLetProj (InductiveType.ofV t) = true :=
    fun t => by
      obtain ⟨name, type, indices, level, ctors, container⟩ := t
      cases container <;>
        simp [typeNoLetProj, InductiveType.ofV, Container.ofV, noLetProj_ofV, hall,
          List.all_map, Function.comp_def, hc]
  simp [blockNoLetProj, InductDecl.ofV, hall, List.all_map, Function.comp_def, ht]

/-! ## 6. A block in every model of its environment

A model of the environment a block extends (`E`), of that environment with the block's type
formers (`ET`), each closed, and of an environment holding the block's records (`E'`) reads the
block as its well-formedness says. -/

section Block

variable {M : SModel V} {pg : ProjGuardPolicy} {E ET E' : Env} {eqs eqs' : Equation → Prop}
  {inEnv : InductDecl → Prop} {d : InductDecl}

/-- **A declared type former's type stands for the block's telescope**, the parameters and then its
indices, at its level: its well-formedness, read in the model. The type may be written so, or a
definition may hide it. -/
theorem former_standsFor
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs)
    {j : Nat} (hj : j < d.norig) {t : InductiveType} (ht : d.types[j]? = some t) (ns : List Nat) :
    StandsFor M ns t.type (d.params ++ t.indices) t.level := by
  have htm : t ∈ d.types.take d.norig :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact ht)
  obtain ⟨-, -, -, hwfT, -⟩ := hwf
  obtain ⟨-, -, -, hT⟩ := hwfT t (List.mem_of_getElem? ht)
  rw [container_of_declared htm] at hT
  obtain ⟨v, hv⟩ := hT
  obtain ⟨-, -, -, -, heq, -⟩ := holds_of_typedJ hM hE ns hv [] .nil
  exact heq

/-- A declared type former is a member of the product over the block's telescope, a telescope of
types. -/
theorem former_mem
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (hM' : M.Models E' eqs' .safe)
    (hrec : ∀ ci ∈ Block.blockInfos d false, E'.lookup ci.name = some ci)
    {j : Nat} (hj : j < d.norig) {t : InductiveType} (ht : d.types[j]? = some t)
    {ns : List Nat} (hns : ns.length = d.uvars) :
    M.const t.name ns ∈ˢ piTele (teleS M ns (d.params ++ t.indices) [])
        (fun as => M.evalS ns (as.reverse ++ []) (.sort t.level)) ∧
      TeleTy (teleS M ns (d.params ++ t.indices) []) := by
  have htm : t ∈ d.types.take d.norig :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact ht)
  have heq := former_standsFor hwf hM hE hj ht ns
  obtain ⟨-, -, hwfP, hwfT, -⟩ := hwf
  obtain ⟨-, -, hwfI, -⟩ := hwfT t (List.mem_of_getElem? ht)
  -- the record of the type former, a member of its declared type
  have hci : Block.typeInfo d false t ∈ Block.blockInfos d false := by
    simp only [Block.blockInfos, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨t, htm, rfl⟩)
  obtain ⟨-, -, hmem⟩ := hM'.const (hrec _ hci)
    (by simpa using Block.blockInfos_allowed d false _ hci) ns hns
  refine ⟨?_, teleTy_of_telWF hM hE ns (telWF_append hwfP (by simpa using hwfI)) .nil⟩
  rw [← evalS_forallTel, ← show M.evalS ns [] t.type = _ from heq]
  exact hmem

/-- **A member of a declared type former gives the application clauses** of the parameters and
indices it is at (`spineOk_of_mem_appList`). -/
theorem former_spineOk
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (hM' : M.Models E' eqs' .safe)
    (hrec : ∀ ci ∈ Block.blockInfos d false, E'.lookup ci.name = some ci)
    {j : Nat} (hj : j < d.norig) {t : InductiveType} (ht : d.types[j]? = some t)
    {ns : List Nat} (hns : ns.length = d.uvars) {ps is : List V} {x : V}
    (hps : ps.length = d.nparams) (his : is.length = t.indices.length)
    (hx : x ∈ˢ appList (M.const t.name ns) (ps ++ is)) :
    SpineOk (M.const t.name ns) (ps ++ is) := by
  obtain ⟨hmem, hTT⟩ := former_mem hwf hM hE hM' hrec hj ht hns
  exact spineOk_of_mem_appList _ hmem hTT
    (Nat.le_of_eq (by simp [hps, his, InductDecl.nparams])) hx

/-- **A member of a declared type former is at parameters and indices that fit the block's
telescopes**: the type former's declared type stands for the product over the parameters and its
indices (`former_mem`), and a member of the application gives the application clauses
(`former_spineOk`). -/
theorem params_fit_of_mem
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs) (hM' : M.Models E' eqs' .safe)
    (hrec : ∀ ci ∈ Block.blockInfos d false, E'.lookup ci.name = some ci)
    {j : Nat} (hj : j < d.norig) {t : InductiveType} (ht : d.types[j]? = some t)
    {ns : List Nat} (hns : ns.length = d.uvars) {ps is : List V} {x : V}
    (hps : ps.length = d.nparams) (his : is.length = t.indices.length)
    (hne : appList (M.const t.name ns) (ps ++ is) ≠ pt)
    (hx : x ∈ˢ appList (M.const t.name ns) (ps ++ is)) :
    FitsS (teleS M ns d.params []) ps ∧ FitsS (teleS M ns t.indices ps.reverse) is := by
  have hsp := former_spineOk hwf hM hE hM' hrec hj ht hns hps his hx
  have hfit := fitsS_of_spineOk (former_mem hwf hM hE hM' hrec hj ht hns).1 hsp hne
    (by simp [hps, his, InductDecl.nparams])
  rw [fitsS_teleS_append M ns _ _ [] ps is (by simpa [InductDecl.nparams] using hps),
    List.append_nil] at hfit
  exact hfit

/-- **A fit of the block's telescope is a fit of a declared constructor's telescope**: its
parameter binders equal the block's, and its field domains equal its field types (its
well-formedness, read in the model). -/
theorem ctor_fit_declared
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs)
    (hMT : M.Models ET eqs .safe) (hET : EnvClosed ET eqs)
    {j : Nat} {c : Constructor} (hdc : (j, c) ∈ d.ctors) (hcont : d.containerOf j = none)
    {ns : List Nat} {ps fs : List V} (hps : FitsS (teleS M ns d.params []) ps)
    (hfs : FitsS (teleS M ns (c.fields.map (·.type)) ps.reverse) fs) :
    FitsS (teleS M ns (c.params ++ c.fields.map (·.dom)) []) (ps ++ fs) := by
  obtain ⟨-, -, hwfP, -, hwfC⟩ := hwf
  obtain ⟨hfwf, -, -, hrest⟩ := hwfC (j, c) hdc
  have hrest' : Block.Judgment.TelDefEq (typedJ false pg ET eqs .safe) d.uvars [] c.params
      d.params ∧ Block.Judgment.IsType (typedJ false pg ET eqs .safe) d.uvars [] (d.ctorType j c) := by
    simpa [hcont] using hrest
  have hsatP : M.SatS ns (d.params.reverse.map .cdecl) ps.reverse := by
    simpa using satS_of_telWF hM hE ns hwfP .nil hps
  have hpsC := fitsS_of_telDefEq hMT hET ns hrest'.1 .nil hps
  obtain ⟨hfsD, -⟩ := fieldsWF_fits hMT hET ns hfwf hsatP hfs
  have hl : ps.length = c.params.length := by
    rw [FitsS.length hps, ← telDefEq_length hrest'.1]
  exact (fitsS_teleS_append M ns _ _ [] ps fs (by simpa using hl)).mpr
    ⟨hpsC, by simpa using hfsD⟩

/-- **The fields of a declared constructor are propositions where the level of the block has the
value `0`**, along a fit of the binders before them in the constructor's declared type, unless the
block is declared in `Prop` (`fieldsWF_prop`). -/
theorem ctor_fields_prop
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs)
    (hMT : M.Models ET eqs .safe) (hET : EnvClosed ET eqs)
    {j : Nat} {c : Constructor} (hdc : (j, c) ∈ d.ctors) (hcont : d.containerOf j = none)
    {ns : List Nat} (hne : ¬ d.resultLevel ≈ VLevel.zero) (h0 : d.resultLevel.eval ns = 0)
    {i : Nat} (hi : i < c.fields.length) {zs : List V}
    (hfit : FitsS (teleS M ns ((c.params ++ c.fields.map (·.dom)).take (d.nparams + i)) []) zs) :
    M.evalS ns zs.reverse
      ((c.params ++ c.fields.map (·.dom)).getD (d.nparams + i) (.sort .zero)) ∈ˢ (univ 0 : V) := by
  obtain ⟨-, -, hwfP, -, hwfC⟩ := hwf
  obtain ⟨hfwf, -, -, hrest⟩ := hwfC (j, c) hdc
  have hrest' : Block.Judgment.TelDefEq (typedJ false pg ET eqs .safe) d.uvars [] c.params
      d.params ∧ Block.Judgment.IsType (typedJ false pg ET eqs .safe) d.uvars [] (d.ctorType j c) := by
    simpa [hcont] using hrest
  have hcp : d.nparams = c.params.length := (telDefEq_length hrest'.1).symm
  rw [hcp] at hfit ⊢
  rw [show (c.params ++ c.fields.map (·.dom)).take (c.params.length + i) =
    c.params ++ (c.fields.map (·.dom)).take i by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]] at hfit
  -- the fit splits into the parameters and the fields before the `i`-th
  have hlen : c.params.length ≤ zs.length := by rw [FitsS.length hfit]; simp
  obtain ⟨ps, as, rfl, hps⟩ : ∃ ps as, zs = ps ++ as ∧ ps.length = c.params.length :=
    ⟨zs.take c.params.length, zs.drop c.params.length, (List.take_append_drop _ _).symm,
      List.length_take_of_le hlen⟩
  obtain ⟨hpsC, hfs⟩ := (fitsS_teleS_append M ns _ _ [] ps as hps).mp hfit
  have hsat : M.SatS ns (d.params.reverse.map .cdecl) ps.reverse := by
    simpa using satS_of_telWF hM hE ns hwfP .nil
      (fitsS_of_telDefEq_left hMT hET ns hrest'.1 .nil hpsC)
  have h := fieldsWF_prop hMT hET ns hne h0 hfwf hsat hi (by simpa using hfs)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD, List.reverse_append]
  exact h

/-- **A block in a model of its environment has its interface there** (`SpecBlockInModel`): its
recursors are members of their types (their records), and its constructors applied along fits of
the block's telescopes are members of their type formers at indices fitting theirs (a declared
constructor by its record and its well-formedness, an auxiliary one by its well-formedness, its
result indices by their typing). -/
theorem specBlockInModel_of_wf
    (hwf : Block.WF (typedJ false pg E eqs .safe) inEnv (typedJ false pg ET eqs .safe) d)
    (hM : M.Models E eqs .safe) (hE : EnvClosed E eqs)
    (hMT : M.Models ET eqs .safe) (hET : EnvClosed ET eqs) (hM' : M.Models E' eqs' .safe)
    (hrec : ∀ ci ∈ Block.blockInfos d false, E'.lookup ci.name = some ci)
    {ns : List Nat} (hns : ns.length = d.uvars) : SpecBlockInModel M ns d where
  rec_mem j hj := by
    have hci : Block.recInfo d false j ∈ Block.blockInfos d false := by
      simp only [Block.blockInfos, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j, hj, rfl⟩
    have hlen : (recLevelsS d ns).length = d.recUvars := by
      unfold recLevelsS InductDecl.recUvars
      split <;> simp [hns]
    exact (hM'.const (hrec _ hci)
      (by simpa using Block.blockInfos_allowed d false _ hci) _ hlen).2.2
  ctor_fits {j c} hdc ps fs hps hfs := by
    have hwf' := hwf
    obtain ⟨-, h0, hwfP, -, hwfC⟩ := hwf'
    obtain ⟨hfwf, hret, -, hrest⟩ := hwfC (j, c) hdc
    have hsatP : M.SatS ns (d.params.reverse.map .cdecl) ps.reverse := by
      simpa using satS_of_telWF hM hE ns hwfP .nil hps
    obtain ⟨hfsD, hsatF⟩ := fieldsWF_fits hMT hET ns hfwf hsatP hfs
    have hnf : fs.length = c.fields.length := by rw [FitsS.length hfs]; simp
    refine ⟨?_, ?_⟩
    · -- the result indices, typed against the type former's indices
      have h := fitsS_of_argsWF hMT hET ns hsatF hret
      rw [show c.fields.length = fs.reverse.length by simp [hnf]] at h
      have := (fitsS_teleS_liftTel M ns fs.reverse ps.reverse (d.indicesOf j) [] _).mp
        (by simpa using h)
      simpa using this
    · obtain ⟨t, ht, hct⟩ := InductDecl.mem_ctors.mp hdc
      cases hcont : d.containerOf j with
      | none =>
        -- a declared constructor: its record, along the fit of its declared telescope
        have htc : t.container = none := by
          simpa [InductDecl.containerOf, ht] using hcont
        have hj : j < d.norig := lt_norig_of_container h0 ht htc
        have hci : Block.ctorInfo d false j c ∈ Block.blockInfos d false := by
          simp only [Block.blockInfos, List.mem_append, List.mem_map, List.mem_filter]
          exact .inl (.inr ⟨(j, c), ⟨hdc, by simpa using hj⟩, rfl⟩)
        obtain ⟨-, -, hmem⟩ := hM'.const (hrec _ hci)
          (by simpa using Block.blockInfos_allowed d false _ hci) ns hns
        have hmem' : M.const c.name ns ∈ˢ M.evalS ns []
            (forallTel (c.params ++ c.fields.map (·.dom))
              (Spec.Expr.appN (.const (d.typeName j) (VLevel.params d.uvars))
                (bvarsFrom c.fields.length d.nparams ++ c.ret))) := hmem
        rw [evalS_forallTel] at hmem'
        have hfit := ctor_fit_declared hwf hM hE hMT hET hdc hcont hps hfs
        have happ := appList_mem _ hmem' hfit
        have hval : M.evalS ns (fs.reverse ++ ps.reverse)
            (d.ctorApp j c c.fields.length (bvarsFrom 0 c.fields.length)) =
            appList (M.const c.name ns) (ps ++ fs) :=
          evalS_ctorApp_declared M hcont hns
            (by rw [FitsS.length hps]; simp [InductDecl.nparams]) hnf
        have hty : M.evalS ns (fs.reverse ++ ps.reverse) (d.typeApp j c.fields.length c.ret) =
            M.evalS ns ((ps ++ fs).reverse ++ [])
              (Spec.Expr.appN (.const (d.typeName j) (VLevel.params d.uvars))
                (bvarsFrom c.fields.length d.nparams ++ c.ret)) := by
          simp only [InductDecl.typeApp, hcont, List.reverse_append, List.append_nil]
        rw [hval, hty]
        exact happ
      | some C =>
        -- an auxiliary constructor: its container's constructor at the parameters, typed by the
        -- block's well-formedness
        have hrest' : Block.Judgment.HasType (typedJ false pg ET eqs .safe) d.uvars d.params.reverse
            (d.ctorApp j c 0 []) (forallTel (c.fields.map (·.type))
              (d.typeApp j c.fields.length c.ret)) := by
          simpa [hcont] using hrest
        obtain ⟨-, -, -, -, -, hmem⟩ := holds_of_typedJ hMT hET ns hrest' ps.reverse hsatP
        rw [evalS_forallTel] at hmem
        have happ := appList_mem _ hmem hfs
        have hval : M.evalS ns (fs.reverse ++ ps.reverse)
            (d.ctorApp j c c.fields.length (bvarsFrom 0 c.fields.length)) =
            appList (M.evalS ns ps.reverse (d.ctorApp j c 0 [])) fs := by
          simp only [InductDecl.ctorApp, hcont]
          rw [evalS_appN, evalS_appN, List.map_append, List.append_nil, appList_append]
          congr 1
          · congr 1
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun e _ => ?_
            simp only [Function.comp_apply, Spec.Expr.liftN_zero]
            have := M.evalS_liftN ns fs.reverse ps.reverse e []
            simpa [hnf] using this
          · have h2 := bvarsFrom_evalS M ns [] fs ps.reverse
            simpa [hnf] using h2
        rw [hval]
        simpa using happ

end Block

end Mettapedia.Languages.Lean.ConLecheModel
