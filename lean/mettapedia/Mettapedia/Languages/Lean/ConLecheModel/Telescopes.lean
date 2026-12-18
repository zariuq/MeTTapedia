module

public import Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness
public import ConLeche.SetModel.PiTele

/-!
# lean4lean's telescopes read in a set model

A telescope of lean4lean binders (`VExpr.forallTel`, `VExpr.lamTel`), read in a model `M` at the
values `ρ`, is a value telescope of con-leche's set model (`ConLeche.SetTheory.Tower.TeleS`): the
first binder's type at `ρ`, then the rest at `ρ` extended by a value of it (`tele`). A product
over the telescope is `piTele` of it and an abstraction is `lamTele` (`eval_forallTel`,
`eval_lamTel`), so con-leche's facts about them apply: elimination along a fit (`appList_mem`),
β (`appList_lamTele`), congruence on fits.

A fit of the telescope satisfies the context it extends (`ctxSat_of_fitsS`), and arguments typed
against a telescope fit it (`ArgsWF.fitsS`); arguments definitionally equal against it denote the
same values (`ArgsDefEq.eval_eq`). The telescope operations of lean4lean read as expected:
lifting (`fitsS_liftTel`), substitution (`fitsS_instTel`), independent telescopes
(`fitsS_indepTel`), universe instantiation (`fitsS_instL`) and concatenation (`fitsS_append`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-- **The value telescope of the binders `Δ`**, read in `M` at the level values `ns` and the
values `ρ` (innermost first). -/
noncomputable def tele (M : VModel V) (ns : List Nat) : (Δ : List VExpr) → List V → TeleS V Δ.length
  | [], _ => .nil
  | A :: Δ, ρ => .cons (M.eval ns ρ A) fun x => tele M ns Δ (x :: ρ)

variable (M : VModel V) (ns : List Nat)

theorem fitsS_tele_nil {ρ : List V} : FitsS (tele M ns [] ρ) [] := trivial

theorem fitsS_tele_cons {A : VExpr} {Δ : List VExpr} {ρ : List V} {x : V} {xs : List V} :
    FitsS (tele M ns (A :: Δ) ρ) (x :: xs) ↔ x ∈ˢ M.eval ns ρ A ∧ FitsS (tele M ns Δ (x :: ρ)) xs :=
  Iff.rfl

theorem fitsS_tele_length {Δ : List VExpr} {ρ as : List V} (h : FitsS (tele M ns Δ ρ) as) :
    as.length = Δ.length := FitsS.length h

/-- **A product over a telescope is `piTele` of its value telescope.** -/
theorem eval_forallTel : ∀ (Δ : List VExpr) (B : VExpr) (ρ : List V),
    M.eval ns ρ (VExpr.forallTel Δ B) =
      piTele (tele M ns Δ ρ) fun as => M.eval ns (as.reverse ++ ρ) B
  | [], _, _ => rfl
  | A :: Δ, B, ρ => by
    simp only [VExpr.forallTel_cons, VModel.eval, tele, piTele_cons]
    congr 1; funext x
    rw [eval_forallTel Δ B (x :: ρ)]
    congr 1; funext as
    simp

/-- **An abstraction over a telescope is `lamTele` of its value telescope.** -/
theorem eval_lamTel : ∀ (Δ : List VExpr) (b : VExpr) (ρ : List V),
    M.eval ns ρ (VExpr.lamTel Δ b) =
      lamTele (tele M ns Δ ρ) fun as => M.eval ns (as.reverse ++ ρ) b
  | [], _, _ => rfl
  | A :: Δ, b, ρ => by
    simp only [VExpr.lamTel_cons, VModel.eval, tele, lamTele_cons]
    congr 1; funext x
    rw [eval_lamTel Δ b (x :: ρ)]
    congr 1; funext as
    simp

/-- An application spine denotes the application of its head's value to its arguments'. -/
theorem eval_appN (ρ : List V) : ∀ (f : VExpr) (as : List VExpr),
    M.eval ns ρ (VExpr.appN f as) = appList (M.eval ns ρ f) (as.map (M.eval ns ρ))
  | _, [] => rfl
  | f, a :: as => by
    simp only [VExpr.appN, List.map_cons, appList_cons]
    rw [eval_appN ρ (.app f a) as]
    rfl

/-- **A fit of a telescope satisfies the context it extends.** -/
theorem ctxSat_of_fitsS {Γ : List VExpr} {ρ : List V} (hs : M.CtxSat ns Γ ρ) :
    ∀ {Δ : List VExpr} {as : List V}, FitsS (tele M ns Δ ρ) as →
      M.CtxSat ns (Δ.reverse ++ Γ) (as.reverse ++ ρ)
  | [], [], _ => hs
  | A :: Δ, x :: xs, h => by
    have h' := ctxSat_of_fitsS (hs.cons h.1) h.2
    simpa using h'

/-- **Concatenated telescopes fit concatenated values.** -/
theorem fitsS_append : ∀ {Δ₁ : List VExpr} (Δ₂ : List VExpr) {ρ as : List V} (bs : List V),
    FitsS (tele M ns Δ₁ ρ) as → FitsS (tele M ns Δ₂ (as.reverse ++ ρ)) bs →
      FitsS (tele M ns (Δ₁ ++ Δ₂) ρ) (as ++ bs)
  | [], _, _, [], _, _, h => by simpa using h
  | _ :: _, Δ₂, ρ, x :: xs, bs, h1, h2 =>
    ⟨h1.1, fitsS_append Δ₂ (ρ := x :: ρ) bs h1.2 (by simpa using h2)⟩

theorem fitsS_append_left : ∀ {Δ₁ : List VExpr} (Δ₂ : List VExpr) {ρ as bs : List V},
    as.length = Δ₁.length → FitsS (tele M ns (Δ₁ ++ Δ₂) ρ) (as ++ bs) →
      FitsS (tele M ns Δ₁ ρ) as ∧ FitsS (tele M ns Δ₂ (as.reverse ++ ρ)) bs
  | [], _, _, [], _, _, h => ⟨trivial, by simpa using h⟩
  | _ :: _, Δ₂, ρ, x :: xs, bs, hl, h => by
    obtain ⟨h1, h2⟩ := fitsS_append_left Δ₂ (ρ := x :: ρ) (as := xs) (bs := bs)
      (by simpa using hl) h.2
    exact ⟨⟨h.1, h1⟩, by simpa using h2⟩

/-! ## The telescope operations -/

/-- **A lifted telescope reads as the original one**, past the values it was lifted over. -/
theorem fitsS_liftTel (δ : List V) : ∀ (Δ : List VExpr) (k : Nat) (ρ₁ ρ₂ as : List V),
    ρ₁.length = k →
      (FitsS (tele M ns (VExpr.liftTel δ.length k Δ) (ρ₁ ++ δ ++ ρ₂)) as ↔
        FitsS (tele M ns Δ (ρ₁ ++ ρ₂)) as)
  | [], _, _, _, [], _ => Iff.rfl
  | [], _, _, _, _ :: _, _ => Iff.rfl
  | _ :: _, _, _, _, [], _ => Iff.rfl
  | A :: Δ, k, ρ₁, ρ₂, x :: xs, hk => by
    show x ∈ˢ M.eval ns (ρ₁ ++ δ ++ ρ₂) (A.liftN δ.length k) ∧
        FitsS (tele M ns (VExpr.liftTel δ.length (k + 1) Δ) (x :: (ρ₁ ++ δ ++ ρ₂))) xs ↔
      x ∈ˢ M.eval ns (ρ₁ ++ ρ₂) A ∧ FitsS (tele M ns Δ (x :: (ρ₁ ++ ρ₂))) xs
    subst hk
    rw [VModel.eval_liftN M ns δ ρ₂ A ρ₁]
    exact and_congr_right fun _ => fitsS_liftTel δ Δ (ρ₁.length + 1) (x :: ρ₁) ρ₂ xs rfl

/-- **An independent telescope fits values each in its own type**, read at the base. -/
theorem fitsS_indepTel : ∀ (Ms : List VExpr) (k : Nat) (ρ₁ ρ as : List V), ρ₁.length = k →
    (FitsS (tele M ns (VExpr.indepTel k Ms) (ρ₁ ++ ρ)) as ↔
      List.Forall₂ (fun A a => a ∈ˢ M.eval ns ρ A) Ms as)
  | [], _, _, _, [], _ => ⟨fun _ => .nil, fun _ => trivial⟩
  | [], _, _, _, _ :: _, _ => ⟨fun h => h.elim, fun h => by cases h⟩
  | _ :: _, _, _, _, [], _ => ⟨fun h => h.elim, fun h => by cases h⟩
  | A :: Ms, k, ρ₁, ρ, x :: xs, hk => by
    show x ∈ˢ M.eval ns (ρ₁ ++ ρ) (A.liftN k) ∧
        FitsS (tele M ns (VExpr.indepTel (k + 1) Ms) (x :: (ρ₁ ++ ρ))) xs ↔ _
    subst hk
    have hA : M.eval ns (ρ₁ ++ ρ) (A.liftN ρ₁.length) = M.eval ns ρ A := by
      have := VModel.eval_liftN M ns ρ₁ ρ A []
      simpa using this
    rw [hA, List.forall₂_cons]
    exact and_congr_right fun _ => fitsS_indepTel Ms (ρ₁.length + 1) (x :: ρ₁) ρ xs rfl

/-- **A telescope with an argument substituted reads as the telescope at its value.** -/
theorem fitsS_instTel (a : VExpr) : ∀ (Δ : List VExpr) (k : Nat) (ρ₁ ρ as : List V),
    ρ₁.length = k →
      (FitsS (tele M ns (VExpr.instTel a k Δ) (ρ₁ ++ ρ)) as ↔
        FitsS (tele M ns Δ (ρ₁ ++ M.eval ns ρ a :: ρ)) as)
  | [], _, _, _, [], _ => Iff.rfl
  | [], _, _, _, _ :: _, _ => Iff.rfl
  | _ :: _, _, _, _, [], _ => Iff.rfl
  | A :: Δ, k, ρ₁, ρ, x :: xs, hk => by
    show x ∈ˢ M.eval ns (ρ₁ ++ ρ) (A.inst a k) ∧
        FitsS (tele M ns (VExpr.instTel a (k + 1) Δ) (x :: (ρ₁ ++ ρ))) xs ↔
      x ∈ˢ M.eval ns (ρ₁ ++ M.eval ns ρ a :: ρ) A ∧
        FitsS (tele M ns Δ (x :: (ρ₁ ++ M.eval ns ρ a :: ρ))) xs
    subst hk
    rw [VModel.eval_inst M ns ρ a A ρ₁]
    exact and_congr_right fun _ => fitsS_instTel a Δ (ρ₁.length + 1) (x :: ρ₁) ρ xs rfl

/-- **A telescope at instantiated universes reads at the instantiated level values.** -/
theorem fitsS_instL (ls : List VLevel) : ∀ (Δ : List VExpr) (ρ as : List V),
    FitsS (tele M ns (Δ.map (·.instL ls)) ρ) as ↔
      FitsS (tele M (ls.map (VLevel.eval ns)) Δ ρ) as
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => Iff.rfl
  | A :: Δ, ρ, x :: xs => by
    show x ∈ˢ M.eval ns ρ (A.instL ls) ∧ FitsS (tele M ns (Δ.map (·.instL ls)) (x :: ρ)) xs ↔
      x ∈ˢ M.eval (ls.map (VLevel.eval ns)) ρ A ∧
        FitsS (tele M (ls.map (VLevel.eval ns)) Δ (x :: ρ)) xs
    rw [VModel.eval_instL M ns ls A ρ]
    exact and_congr_right fun _ => fitsS_instL ls Δ (x :: ρ) xs

/-! ## Typing read in the model -/

variable {M ns}

/-- **Arguments typed against a telescope fit it**, in a model of an ordered environment at a
satisfied context. -/
theorem ArgsWF.fitsS {env : VEnv} (ho : env.Ordered) (hm : M.Models env) {U : Nat}
    {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {ρ : List V} (hs : M.CtxSat ns Γ ρ) :
    ∀ {as Δ : List VExpr}, env.ArgsWF U Γ as Δ → FitsS (tele M ns Δ ρ) (as.map (M.eval ns ρ))
  | [], [], _ => trivial
  | a :: as, A :: Δ, ⟨ha, hrest⟩ => by
    refine ⟨(VModel.IsDefEq.sound_of_ordered ho hm hΓ ha hs).2, ?_⟩
    have h := ArgsWF.fitsS ho hm hΓ hs hrest
    exact (fitsS_instTel M ns a Δ 0 [] ρ (as.map (M.eval ns ρ)) rfl).mp h

/-- **Arguments definitionally equal against a telescope denote the same values.** -/
theorem ArgsDefEq.eval_eq {env : VEnv} (ho : env.Ordered) (hm : M.Models env) {U : Nat}
    {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {ρ : List V} (hs : M.CtxSat ns Γ ρ) :
    ∀ {as bs Δ : List VExpr}, env.ArgsDefEq U Γ as bs Δ →
      as.map (M.eval ns ρ) = bs.map (M.eval ns ρ)
  | [], [], [], _ => rfl
  | a :: _, b :: _, _ :: _, ⟨hab, hrest⟩ => by
    simp only [List.map_cons]
    rw [(VModel.IsDefEq.sound_of_ordered ho hm hΓ hab hs).1, ArgsDefEq.eval_eq ho hm hΓ hs hrest]

/-- A well-formed telescope extends a context of types to a context of types. -/
theorem TelWF.onCtx {env : VEnv} {U : Nat} : ∀ {Γ Δ : List VExpr}, env.TelWF U Γ Δ →
    OnCtx Γ (env.IsType U) → OnCtx (Δ.reverse ++ Γ) (env.IsType U)
  | _, [], _, h => h
  | _, _ :: _, ⟨hA, hΔ⟩, h => by
    simpa using TelWF.onCtx hΔ ⟨h, hA⟩

end Mettapedia.Languages.Lean.ConLecheModel
