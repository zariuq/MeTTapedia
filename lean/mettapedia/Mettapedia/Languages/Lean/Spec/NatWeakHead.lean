module

public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.RevisionProducts

/-!
# Weak-head reduction, simultaneous substitution, and `Nat` theory structure

Pure `Spec` infrastructure for the natural-number theory
`natTheory := HistoryControls.admitted HistoryControls.largeNat`:
- exact characterization of its 4 visible constants (`Nat`, `Nat.zero`, `Nat.succ`,
  `Nat.rec`) and 2 recursor equations (`natRecZeroEq`, `natRecSuccEq`), with no
  `delta`, `strLit`, `proj`, or `structEta` rules;
- deterministic 8-rule weak-head reduction `NatWHRed` and its reflexive-transitive
  closure `NatWHRedS`;
- simultaneous De Bruijn substitution `Subst` on `Spec.Expr` and typed substitution
  for `Revision.Derives` over `natTheory`;
- heterogeneous-sort conversion paths `TypePath` with context conversion
  `TypePath.change_cdecl`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatWeakHead

open Revision (Theory Derives History)
open Revision.HistoryControls (largeNat admitted)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Exact characterization of `natTheory` -/

abbrev natTheory : Theory := admitted largeNat

abbrev natRecInfo : ConstInfo := Block.recInfo natDecl false 0

def natRecZeroEq : Equation :=
  { uvars := 1
    lhs :=
      ((Expr.const natName []).forallE (Expr.sort (VLevel.param 0))).lam
        (((Expr.bvar 0).app (Expr.const natZeroName [])).lam
          (((Expr.const natName []).forallE
                (((Expr.bvar 2).app (Expr.bvar 0)).forallE
                  ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 1))))).lam
            (((((Expr.const (Lean4Lean.recName natName) [VLevel.param 0]).app (Expr.bvar 2)).app
                  (Expr.bvar 1)).app
                (Expr.bvar 0)).app
              (Expr.const natZeroName []))))
    rhs :=
      ((Expr.const natName []).forallE (Expr.sort (VLevel.param 0))).lam
        (((Expr.bvar 0).app (Expr.const natZeroName [])).lam
          (((Expr.const natName []).forallE
                (((Expr.bvar 2).app (Expr.bvar 0)).forallE
                  ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 1))))).lam
            (Expr.bvar 1)))
    type :=
      ((Expr.const natName []).forallE (Expr.sort (VLevel.param 0))).forallE
        (((Expr.bvar 0).app (Expr.const natZeroName [])).forallE
          (((Expr.const natName []).forallE
                (((Expr.bvar 2).app (Expr.bvar 0)).forallE
                  ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 1))))).forallE
            ((Expr.bvar 2).app (Expr.const natZeroName []))))
    isUnsafe := false }

def natRecSuccEq : Equation :=
  { uvars := 1
    lhs :=
      ((Expr.const natName []).forallE (Expr.sort (VLevel.param 0))).lam
        (((Expr.bvar 0).app (Expr.const natZeroName [])).lam
          (((Expr.const natName []).forallE
                (((Expr.bvar 2).app (Expr.bvar 0)).forallE
                  ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 1))))).lam
            ((Expr.const natName []).lam
              (((((Expr.const (Lean4Lean.recName natName) [VLevel.param 0]).app (Expr.bvar 3)).app
                    (Expr.bvar 2)).app
                  (Expr.bvar 1)).app
                ((Expr.const natSuccName []).app (Expr.bvar 0))))))
    rhs :=
      ((Expr.const natName []).forallE (Expr.sort (VLevel.param 0))).lam
        (((Expr.bvar 0).app (Expr.const natZeroName [])).lam
          (((Expr.const natName []).forallE
                (((Expr.bvar 2).app (Expr.bvar 0)).forallE
                  ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 1))))).lam
            ((Expr.const natName []).lam
              (((Expr.bvar 1).app (Expr.bvar 0)).app
                (((((Expr.const (Lean4Lean.recName natName) [VLevel.param 0]).app (Expr.bvar 3)).app
                      (Expr.bvar 2)).app
                    (Expr.bvar 1)).app
                  (Expr.bvar 0))))))
    type :=
      ((Expr.const natName []).forallE (Expr.sort (VLevel.param 0))).forallE
        (((Expr.bvar 0).app (Expr.const natZeroName [])).forallE
          (((Expr.const natName []).forallE
                (((Expr.bvar 2).app (Expr.bvar 0)).forallE
                  ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 1))))).forallE
            ((Expr.const natName []).forallE
              ((Expr.bvar 3).app ((Expr.const natSuccName []).app (Expr.bvar 0))))))
    isUnsafe := false }

abbrev natRecName : Name := Lean4Lean.recName natName

theorem natTheory_history : History AxiomPolicy.standard natTheory :=
  Revision.HistoryControls.first Revision.HistoryControls.natural.1

theorem natTheory_valid : natTheory.Valid :=
  natTheory_history.valid

theorem natTheory_closed : EnvClosed natTheory.visible natTheory.equations :=
  natTheory_valid.hidden

theorem natTheory_revision : natTheory.revision = .v438 := rfl

theorem largeNat_records_eq :
    largeNat.records = [natInductInfo, natZeroInfo, natSuccInfo, natRecInfo] := rfl

theorem largeNat_computations_eq :
    largeNat.computations = [natRecZeroEq, natRecSuccEq] := rfl

theorem natTheory_visible_lookup {c : Name} {ci : ConstInfo}
    (h : natTheory.visible.lookup c = some ci) :
    (c = natName ∧ ci = natInductInfo) ∨
    (c = natZeroName ∧ ci = natZeroInfo) ∨
    (c = natSuccName ∧ ci = natSuccInfo) ∨
    (c = natRecName ∧ ci = natRecInfo) := by
  change (natTheory.env.lookup c).map ConstInfo.hideProof = some ci at h
  obtain ⟨raw, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  change (largeNat.records.foldl Env.extend Env.empty).lookup c = some raw at hit
  rcases Env.lookup_foldl_extend hit with ⟨hmem, rfl⟩ | hempty
  · rw [largeNat_records_eq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rcases List.mem_singleton.mp hmem with rfl
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · cases hempty

theorem natTheory_no_delta {c : Name} {ci : ConstInfo}
    (h : natTheory.visible.lookup c = some ci) : ci.deltaValue? = none := by
  rcases natTheory_visible_lookup h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem natTheory_index_eq (n : Name) :
    natTheory.index n =
      if nameEqB natName n then some { Revision.HistoryControls.plain with large := true } else none := by
  change (Option.map Prod.snd
    (List.find? (fun p => nameEqB p.1.name n)
      [(natDecl.types[0], { Revision.HistoryControls.plain with large := true })])).orElse (fun _ => none) = _
  simp only [List.find?]
  change (Option.map Prod.snd
    (match nameEqB natName n with
     | true => some (natDecl.types[0], { Revision.HistoryControls.plain with large := true })
     | false => none)).orElse (fun _ => none) = _
  cases nameEqB natName n <;> rfl

theorem natTheory_no_proj {n : Name} : ¬ natTheory.allow Features.projections n = true := by
  intro h
  rw [Theory.revised_allow rfl] at h
  obtain ⟨a, ha, hp⟩ := h
  rw [natTheory_index_eq] at ha
  cases hcmp : nameEqB natName n
  · simp [hcmp] at ha
  · simp [hcmp] at ha; subst ha; cases hp

theorem natTheory_no_eta {n : Name} : ¬ natTheory.allow Features.eta n = true := by
  intro h
  rw [Theory.revised_allow rfl] at h
  obtain ⟨a, ha, hp⟩ := h
  rw [natTheory_index_eq] at ha
  cases hcmp : nameEqB natName n
  · simp [hcmp] at ha
  · simp [hcmp] at ha; subst ha; cases hp

theorem natTheory_quiet : ProjectionFree.Inactive natTheory :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h => natTheory_no_proj h

theorem largeNat_active_eq :
    largeNat.active (largeNat.extend Theory.empty.index) =
      [(natName, natRecZeroEq), (natName, natRecSuccEq)] := rfl

theorem natTheory_equations_iff {df : Equation} :
    natTheory.equations df ↔ df = natRecZeroEq ∨ df = natRecSuccEq := by
  constructor
  · rintro ⟨o, hreg, _⟩
    rcases hreg with hfalse | ⟨n, rfl, hmem⟩
    · cases hfalse
    · rw [largeNat_active_eq] at hmem
      rcases List.mem_cons.mp hmem with h1 | hmem
      · exact Or.inl (Prod.mk.inj h1).2
      · exact Or.inr (Prod.mk.inj (List.mem_singleton.mp hmem)).2
  · intro h
    refine ⟨.recursor natName, Or.inr ⟨natName, rfl, ?_⟩, rfl, by decide⟩
    rw [largeNat_active_eq]
    rcases h with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem natTheory_lookup_nat : natTheory.visible.lookup natName = some natInductInfo := by
  change (largeNat.after Env.empty).hideProofs.lookup natName = some natInductInfo
  rw [Revision.Layout.Request.after, ← Check.extendN_eq]; rfl

theorem natTheory_lookup_zero : natTheory.visible.lookup natZeroName = some natZeroInfo := by
  change (largeNat.after Env.empty).hideProofs.lookup natZeroName = some natZeroInfo
  rw [Revision.Layout.Request.after, ← Check.extendN_eq]; rfl

theorem natTheory_lookup_succ : natTheory.visible.lookup natSuccName = some natSuccInfo := by
  change (largeNat.after Env.empty).hideProofs.lookup natSuccName = some natSuccInfo
  rw [Revision.Layout.Request.after, ← Check.extendN_eq]; rfl

theorem natTheory_lookup_rec : natTheory.visible.lookup natRecName = some natRecInfo := by
  change (largeNat.after Env.empty).hideProofs.lookup natRecName = some natRecInfo
  rw [Revision.Layout.Request.after, ← Check.extendN_eq]; rfl

def natRecType : Expr :=
  .forallE (.forallE (.const natName []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const natZeroName []))
      (.forallE
        (.forallE (.const natName [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
        (.forallE (.const natName [])
          (.app (.bvar 3) (.bvar 0)))))

theorem natRecInfo_type_eq : natRecInfo.type = natRecType := rfl

theorem natTheory_signature : RevisionProducts.Signature natTheory .safe where
  definition _ _ _ hit _ hval _ _ _ _ := by
    have hnone := natTheory_no_delta hit
    rw [hval] at hnone
    cases hnone
  equation _ law _ _ _ _ _ := by
    rcases natTheory_equations_iff.mp law with rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

/-! ## 2. Deterministic weak-head reduction `NatWHRed` -/

/-- Deterministic one-step weak-head reduction for `natTheory`. -/
inductive NatWHRed (Γ : List LocalDecl) : Expr → Expr → Prop where
  | bvarZeta {i val ty} :
      LocalValLookup Γ i val ty →
      NatWHRed Γ (.bvar i) val
  | zeta {A v b} :
      NatWHRed Γ (.letE A v b) (b.inst v)
  | natLit {n} :
      NatWHRed Γ (.lit (.natVal n)) (natLitToConstructor n)
  | beta {A b a} :
      NatWHRed Γ (.app (.lam A b) a) (b.inst a)
  | recZero {l m z s} :
      NatWHRed Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName [])) z
  | recSucc {l m z s k} :
      NatWHRed Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
        (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
  | recMajor {l m z s t t'} :
      NatWHRed Γ t t' →
      NatWHRed Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t)
        (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t')
  | app {f f' a} :
      NatWHRed Γ f f' →
      NatWHRed Γ (.app f a) (.app f' a)

theorem LocalValLookup.unique {Γ : List LocalDecl} {i : Nat} {v₁ v₂ A₁ A₂ : Expr}
    (h₁ : LocalValLookup Γ i v₁ A₁) (h₂ : LocalValLookup Γ i v₂ A₂) :
    v₁ = v₂ ∧ A₁ = A₂ := by
  induction h₁ generalizing v₂ A₂ with
  | zero => cases h₂; exact ⟨rfl, rfl⟩
  | succ _ ih =>
    cases h₂ with
    | succ h₂ =>
      obtain ⟨rfl, rfl⟩ := ih h₂
      exact ⟨rfl, rfl⟩

theorem NatWHRed.not_const {Γ c ls e} : ¬ NatWHRed Γ (.const c ls) e := by
  intro h; cases h

theorem NatWHRed.not_lam {Γ A b e} : ¬ NatWHRed Γ (.lam A b) e := by
  intro h; cases h

theorem NatWHRed.not_sort {Γ l e} : ¬ NatWHRed Γ (.sort l) e := by
  intro h; cases h

theorem NatWHRed.not_forallE {Γ A B e} : ¬ NatWHRed Γ (.forallE A B) e := by
  intro h; cases h

theorem NatWHRed.not_succ_app {Γ k e} : ¬ NatWHRed Γ (.app (.const natSuccName []) k) e := by
  intro h
  cases h with
  | app hf => exact NatWHRed.not_const hf

theorem NatWHRed.not_rec_partial3 {Γ l m z s e} :
    ¬ NatWHRed Γ (.app (.app (.app (.const natRecName [l]) m) z) s) e := by
  intro h
  cases h with
  | app h1 =>
    cases h1 with
    | app h2 =>
      cases h2 with
      | app h3 => exact NatWHRed.not_const h3

theorem NatWHRed.determ {Γ e e₁ e₂} (h₁ : NatWHRed Γ e e₁) (h₂ : NatWHRed Γ e e₂) :
    e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | bvarZeta hv₁ =>
    cases h₂ with
    | bvarZeta hv₂ => exact (LocalValLookup.unique hv₁ hv₂).1
  | zeta => cases h₂; rfl
  | natLit => cases h₂; rfl
  | beta =>
    cases h₂ with
    | beta => rfl
    | app hf => exact absurd hf NatWHRed.not_lam
  | recZero =>
    cases h₂ with
    | recZero => rfl
    | recMajor ht => exact absurd ht NatWHRed.not_const
    | app hf => exact absurd hf NatWHRed.not_rec_partial3
  | recSucc =>
    cases h₂ with
    | recSucc => rfl
    | recMajor ht => exact absurd ht NatWHRed.not_succ_app
    | app hf => exact absurd hf NatWHRed.not_rec_partial3
  | recMajor ht₁ ih =>
    cases h₂ with
    | recZero => exact absurd ht₁ NatWHRed.not_const
    | recSucc => exact absurd ht₁ NatWHRed.not_succ_app
    | recMajor ht₂ => exact congrArg _ (ih ht₂)
    | app hf => exact absurd hf NatWHRed.not_rec_partial3
  | app hf₁ ih =>
    cases h₂ with
    | beta => exact absurd hf₁ NatWHRed.not_lam
    | recZero => exact absurd hf₁ NatWHRed.not_rec_partial3
    | recSucc => exact absurd hf₁ NatWHRed.not_rec_partial3
    | recMajor => exact absurd hf₁ NatWHRed.not_rec_partial3
    | app hf₂ => exact congrArg (Expr.app · _) (ih hf₂)

/-- Reflexive-transitive closure of `NatWHRed`. -/
inductive NatWHRedS (Γ : List LocalDecl) : Expr → Expr → Prop where
  | rfl {e} : NatWHRedS Γ e e
  | step {e₁ e₂ e₃} : NatWHRed Γ e₁ e₂ → NatWHRedS Γ e₂ e₃ → NatWHRedS Γ e₁ e₃

theorem NatWHRedS.single {Γ e₁ e₂} (h : NatWHRed Γ e₁ e₂) : NatWHRedS Γ e₁ e₂ :=
  .step h .rfl

theorem NatWHRedS.trans {Γ e₁ e₂ e₃} (h₁ : NatWHRedS Γ e₁ e₂) (h₂ : NatWHRedS Γ e₂ e₃) :
    NatWHRedS Γ e₁ e₃ := by
  induction h₁ with
  | rfl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem NatWHRedS.tail {Γ e₁ e₂ e₃} (h₁ : NatWHRedS Γ e₁ e₂) (h₂ : NatWHRed Γ e₂ e₃) :
    NatWHRedS Γ e₁ e₃ :=
  h₁.trans (.single h₂)

theorem NatWHRedS.app {Γ f f' a} (h : NatWHRedS Γ f f') :
    NatWHRedS Γ (.app f a) (.app f' a) := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.app hs) ih

theorem NatWHRedS.recMajor {Γ l m z s t t'} (h : NatWHRedS Γ t t') :
    NatWHRedS Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t)
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t') := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.recMajor hs) ih

/-- Weak-head normal form predicate (no outgoing `NatWHRed` step). -/
def NatWHNF (Γ : List LocalDecl) (e : Expr) : Prop :=
  ∀ e', ¬ NatWHRed Γ e e'

theorem NatWHNF.sort {Γ l} : NatWHNF Γ (.sort l) := fun _ => NatWHRed.not_sort
theorem NatWHNF.forallE {Γ A B} : NatWHNF Γ (.forallE A B) := fun _ => NatWHRed.not_forallE
theorem NatWHNF.lam {Γ A b} : NatWHNF Γ (.lam A b) := fun _ => NatWHRed.not_lam
theorem NatWHNF.const {Γ c ls} : NatWHNF Γ (.const c ls) := fun _ => NatWHRed.not_const
theorem NatWHNF.succ_app {Γ k} : NatWHNF Γ (.app (.const natSuccName []) k) :=
  fun _ => NatWHRed.not_succ_app

theorem NatWHNF.whRedS {Γ e e'} (hnf : NatWHNF Γ e) (h : NatWHRedS Γ e e') : e = e' := by
  cases h with
  | rfl => rfl
  | step hs _ => exact absurd hs (hnf _)

theorem NatWHRedS.determ {Γ e e₁ e₂} (h₁ : NatWHRedS Γ e e₁) (hnf₁ : NatWHNF Γ e₁)
    (h₂ : NatWHRedS Γ e e₂) (hnf₂ : NatWHNF Γ e₂) : e₁ = e₂ := by
  induction h₁ with
  | rfl => exact hnf₁.whRedS h₂
  | step hs₁ _ ih =>
    cases h₂ with
    | rfl => exact absurd hs₁ (hnf₂ _)
    | step hs₂ h₂' =>
      cases NatWHRed.determ hs₁ hs₂
      exact ih hnf₁ h₂'

theorem natLitToConstructor_closed (n : Nat) : (natLitToConstructor n).ClosedN 0 := by
  cases n with
  | zero => trivial
  | succ _ => exact ⟨trivial, trivial⟩

theorem NatWHRed.weakN {n k : Nat} {Γ Γ' : List LocalDecl} (W : LiftCtx n k Γ Γ')
    {e₁ e₂ : Expr} (h : NatWHRed Γ e₁ e₂) :
    NatWHRed Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  induction h with
  | bvarZeta hv =>
    exact .bvarZeta (LocalValLookup.weakN W hv)
  | @zeta A v b =>
    simp only [Expr.liftN]
    rw [Expr.liftN_inst_zero b v n k]
    exact .zeta
  | @natLit m =>
    simp only [Expr.liftN]
    rw [(natLitToConstructor_closed m).liftN_eq (Nat.zero_le _)]
    exact .natLit
  | @beta A b a =>
    simp only [Expr.liftN]
    rw [Expr.liftN_inst_zero b a n k]
    exact .beta
  | recZero => exact .recZero
  | recSucc => exact .recSucc
  | recMajor _ ih => exact .recMajor ih
  | app _ ih => exact .app ih

theorem NatWHRedS.weakN {n k : Nat} {Γ Γ' : List LocalDecl} (W : LiftCtx n k Γ Γ')
    {e₁ e₂ : Expr} (h : NatWHRedS Γ e₁ e₂) :
    NatWHRedS Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (hs.weakN W) ih

theorem NatWHRedS.weak {Γ : List LocalDecl} (d : LocalDecl) {e₁ e₂ : Expr} (h : NatWHRedS Γ e₁ e₂) :
    NatWHRedS (d :: Γ) e₁.lift e₂.lift :=
  h.weakN LiftCtx.one

/-! ## 2b. Conservative parameterized weak-head reduction `QuotWHRed (quotOn : Bool)` -/

/-- Conservative weak-head reduction parameterized by `quotOn : Bool`.
When `quotOn = false`, this coincides identically with `NatWHRed` (preserving all existing
behavior even on expressions mentioning `Quot.lift`). When `quotOn = true`, it adds the
deterministic quotient computation rules `quotLiftBeta` and `quotLiftMajor`. -/
inductive QuotWHRed (quotOn : Bool) (Γ : List LocalDecl) : Expr → Expr → Prop where
  | bvarZeta {i val ty} :
      LocalValLookup Γ i val ty →
      QuotWHRed quotOn Γ (.bvar i) val
  | zeta {A v b} :
      QuotWHRed quotOn Γ (.letE A v b) (b.inst v)
  | natLit {n} :
      QuotWHRed quotOn Γ (.lit (.natVal n)) (natLitToConstructor n)
  | beta {A b a} :
      QuotWHRed quotOn Γ (.app (.lam A b) a) (b.inst a)
  | recZero {l m z s} :
      QuotWHRed quotOn Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName [])) z
  | recSucc {l m z s k} :
      QuotWHRed quotOn Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
        (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
  | recMajor {l m z s t t'} :
      QuotWHRed quotOn Γ t t' →
      QuotWHRed quotOn Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t)
        (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t')
  | quotLiftBeta (hq : quotOn = true) {u v u' α r β f h α' r' a} :
      QuotWHRed quotOn Γ
        (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h)
          (.app (.app (.app (.const quotMkName [u']) α') r') a))
        (.app f a)
  | quotLiftMajor (hq : quotOn = true) {u v α r β f h q q'} :
      QuotWHRed quotOn Γ q q' →
      QuotWHRed quotOn Γ
        (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h) q)
        (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h) q')
  | app {f f' a} :
      QuotWHRed quotOn Γ f f' →
      QuotWHRed quotOn Γ (.app f a) (.app f' a)

theorem QuotWHRed.of_natWHRed {quotOn : Bool} {Γ : List LocalDecl} {e₁ e₂ : Expr}
    (h : NatWHRed Γ e₁ e₂) : QuotWHRed quotOn Γ e₁ e₂ := by
  induction h with
  | bvarZeta hv => exact .bvarZeta hv
  | zeta => exact .zeta
  | natLit => exact .natLit
  | beta => exact .beta
  | recZero => exact .recZero
  | recSucc => exact .recSucc
  | recMajor _ ih => exact .recMajor ih
  | app _ ih => exact .app ih

/-- Exact conservativity: at `quotOn = false`, `QuotWHRed false` is identical to `NatWHRed`. -/
theorem QuotWHRed.false_iff {Γ : List LocalDecl} {e₁ e₂ : Expr} :
    QuotWHRed false Γ e₁ e₂ ↔ NatWHRed Γ e₁ e₂ := by
  constructor
  · intro h
    induction h with
    | bvarZeta hv => exact .bvarZeta hv
    | zeta => exact .zeta
    | natLit => exact .natLit
    | beta => exact .beta
    | recZero => exact .recZero
    | recSucc => exact .recSucc
    | recMajor _ ih => exact .recMajor ih
    | quotLiftBeta hq => cases hq
    | quotLiftMajor hq => cases hq
    | app _ ih => exact .app ih
  · exact QuotWHRed.of_natWHRed

/-- Syntactic absence of `Quot.lift` anywhere in an expression. -/
def noQuotLift : Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const c _ => c ≠ quotLiftName
  | .app f a => noQuotLift f ∧ noQuotLift a
  | .lam A b => noQuotLift A ∧ noQuotLift b
  | .forallE A B => noQuotLift A ∧ noQuotLift B
  | .letE A v b => noQuotLift A ∧ noQuotLift v ∧ noQuotLift b
  | .proj _ _ e => noQuotLift e

/-- Conservativity of `QuotWHRed true` over `NatWHRed` on every `Quot.lift`-free expression. -/
theorem QuotWHRed.conservative_of_noQuotLift {Γ : List LocalDecl} {e₁ e₂ : Expr}
    (hne : noQuotLift e₁) : QuotWHRed true Γ e₁ e₂ ↔ NatWHRed Γ e₁ e₂ := by
  constructor
  · intro h
    induction h with
    | bvarZeta hv => exact .bvarZeta hv
    | zeta => exact .zeta
    | natLit => exact .natLit
    | beta => exact .beta
    | recZero => exact .recZero
    | recSucc => exact .recSucc
    | recMajor _ ih => exact .recMajor (ih hne.2)
    | quotLiftBeta _ => exact absurd rfl hne.1.1.1.1.1.1
    | quotLiftMajor _ => exact absurd rfl hne.1.1.1.1.1.1
    | app _ ih => exact .app (ih hne.1)
  · exact QuotWHRed.of_natWHRed

theorem QuotWHRed.not_const {quotOn : Bool} {Γ c ls e} : ¬ QuotWHRed quotOn Γ (.const c ls) e := by
  intro h; cases h

theorem QuotWHRed.not_lam {quotOn : Bool} {Γ A b e} : ¬ QuotWHRed quotOn Γ (.lam A b) e := by
  intro h; cases h

theorem QuotWHRed.not_sort {quotOn : Bool} {Γ l e} : ¬ QuotWHRed quotOn Γ (.sort l) e := by
  intro h; cases h

theorem QuotWHRed.not_forallE {quotOn : Bool} {Γ A B e} : ¬ QuotWHRed quotOn Γ (.forallE A B) e := by
  intro h; cases h

theorem QuotWHRed.not_succ_app {quotOn : Bool} {Γ k e} :
    ¬ QuotWHRed quotOn Γ (.app (.const natSuccName []) k) e := by
  intro h; cases h with | app hf => exact QuotWHRed.not_const hf

theorem QuotWHRed.not_rec_partial3 {quotOn : Bool} {Γ l m z s e} :
    ¬ QuotWHRed quotOn Γ (.app (.app (.app (.const natRecName [l]) m) z) s) e := by
  intro h
  cases h with
  | app h1 => cases h1 with | app h2 => cases h2 with | app h3 => exact QuotWHRed.not_const h3

theorem QuotWHRed.not_quot_app1 {quotOn : Bool} {Γ ls α e} :
    ¬ QuotWHRed quotOn Γ (.app (.const quotName ls) α) e := by
  intro h; cases h with | app h1 => exact QuotWHRed.not_const h1

theorem QuotWHRed.not_quot_app2 {quotOn : Bool} {Γ ls α r e} :
    ¬ QuotWHRed quotOn Γ (.app (.app (.const quotName ls) α) r) e := by
  intro h; cases h with | app h1 => cases h1 with | app h2 => exact QuotWHRed.not_const h2

theorem QuotWHRed.not_quotMk_app1 {quotOn : Bool} {Γ ls α e} :
    ¬ QuotWHRed quotOn Γ (.app (.const quotMkName ls) α) e := by
  intro h; cases h with | app h1 => exact QuotWHRed.not_const h1

theorem QuotWHRed.not_quotMk_app2 {quotOn : Bool} {Γ ls α r e} :
    ¬ QuotWHRed quotOn Γ (.app (.app (.const quotMkName ls) α) r) e := by
  intro h; cases h with | app h1 => cases h1 with | app h2 => exact QuotWHRed.not_const h2

theorem QuotWHRed.not_quotMk_app3 {quotOn : Bool} {Γ ls α r a e} :
    ¬ QuotWHRed quotOn Γ (.app (.app (.app (.const quotMkName ls) α) r) a) e := by
  intro h
  cases h with
  | app h1 => cases h1 with | app h2 => cases h2 with | app h3 => exact QuotWHRed.not_const h3

theorem QuotWHRed.not_quotLift_partial4 {quotOn : Bool} {Γ ls α r β f e} :
    ¬ QuotWHRed quotOn Γ (.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f) e := by
  intro hred
  generalize he : Expr.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f = e0 at hred
  cases hred with
  | recZero | recSucc | recMajor =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; injection he4 with hnm _
    exact (by simp [quotLiftName, natRecName, Lean4Lean.recName, natName] : quotLiftName ≠ natRecName) hnm
  | quotLiftBeta | quotLiftMajor =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; cases he4
  | app hf =>
    injection he with he1 _; subst he1
    cases hf with
    | app h2 => cases h2 with | app h3 => cases h3 with | app h4 => exact QuotWHRed.not_const h4
  | beta | bvarZeta _ | zeta | natLit => cases he

theorem QuotWHRed.not_quotLift_partial5 {quotOn : Bool} {Γ ls α r β f h e} :
    ¬ QuotWHRed quotOn Γ (.app (.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f) h) e := by
  intro hred
  generalize he : Expr.app (.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f) h = e0 at hred
  cases hred with
  | app h1 =>
    injection he with he1 _; subst he1
    exact QuotWHRed.not_quotLift_partial4 h1
  | recZero | recSucc | recMajor =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; cases he4
  | quotLiftBeta | quotLiftMajor =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; injection he4 with he5 _; cases he5
  | beta | bvarZeta _ | zeta | natLit => cases he

/-- Malformed universe arity on `Quot.lift` (`ls.length ≠ 2`) is stuck even with 6 arguments. -/
theorem QuotWHRed.not_quotLift_bad_uvars {quotOn : Bool} {Γ ls α r β f h q e}
    (hbad : ls.length ≠ 2) :
    ¬ QuotWHRed quotOn Γ (.app (.app (.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f) h) q) e := by
  intro hred
  generalize he : Expr.app (.app (.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f) h) q = e0 at hred
  cases hred with
  | quotLiftBeta =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; injection he4 with he5 _; injection he5 with he6 _
    injection he6 with _ hls; subst hls; exact hbad rfl
  | quotLiftMajor =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; injection he4 with he5 _; injection he5 with he6 _
    injection he6 with _ hls; subst hls; exact hbad rfl
  | app hf =>
    injection he with he1 _; subst he1; exact QuotWHRed.not_quotLift_partial5 hf
  | beta => cases he
  | recZero | recSucc | recMajor =>
    injection he with he1 _; injection he1 with he2 _; injection he2 with he3 _
    injection he3 with he4 _; cases he4
  | bvarZeta _ | zeta | natLit => cases he

theorem QuotWHRed.determ {quotOn : Bool} {Γ e e₁ e₂}
    (h₁ : QuotWHRed quotOn Γ e e₁) (h₂ : QuotWHRed quotOn Γ e e₂) :
    e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | bvarZeta hv₁ =>
    cases h₂ with
    | bvarZeta hv₂ => exact (LocalValLookup.unique hv₁ hv₂).1
  | zeta => cases h₂; rfl
  | natLit => cases h₂; rfl
  | beta =>
    cases h₂ with
    | beta => rfl
    | app hf => exact absurd hf QuotWHRed.not_lam
  | recZero =>
    cases h₂ with
    | recZero => rfl
    | recMajor ht => exact absurd ht QuotWHRed.not_const
    | app hf => exact absurd hf QuotWHRed.not_rec_partial3
  | recSucc =>
    cases h₂ with
    | recSucc => rfl
    | recMajor ht => exact absurd ht QuotWHRed.not_succ_app
    | app hf => exact absurd hf QuotWHRed.not_rec_partial3
  | recMajor ht₁ ih =>
    cases h₂ with
    | recZero => exact absurd ht₁ QuotWHRed.not_const
    | recSucc => exact absurd ht₁ QuotWHRed.not_succ_app
    | recMajor ht₂ => exact congrArg _ (ih ht₂)
    | app hf => exact absurd hf QuotWHRed.not_rec_partial3
  | quotLiftBeta _ =>
    cases h₂ with
    | quotLiftBeta _ => rfl
    | quotLiftMajor _ hq => exact absurd hq QuotWHRed.not_quotMk_app3
    | app hf => exact absurd hf QuotWHRed.not_quotLift_partial5
  | quotLiftMajor _ hq₁ ih =>
    cases h₂ with
    | quotLiftBeta _ => exact absurd hq₁ QuotWHRed.not_quotMk_app3
    | quotLiftMajor _ hq₂ => exact congrArg _ (ih hq₂)
    | app hf => exact absurd hf QuotWHRed.not_quotLift_partial5
  | app hf₁ ih =>
    cases h₂ with
    | beta => exact absurd hf₁ QuotWHRed.not_lam
    | recZero => exact absurd hf₁ QuotWHRed.not_rec_partial3
    | recSucc => exact absurd hf₁ QuotWHRed.not_rec_partial3
    | recMajor => exact absurd hf₁ QuotWHRed.not_rec_partial3
    | quotLiftBeta => exact absurd hf₁ QuotWHRed.not_quotLift_partial5
    | quotLiftMajor => exact absurd hf₁ QuotWHRed.not_quotLift_partial5
    | app hf₂ => exact congrArg (Expr.app · _) (ih hf₂)

/-- Reflexive-transitive closure of `QuotWHRed quotOn`. -/
inductive QuotWHRedS (quotOn : Bool) (Γ : List LocalDecl) : Expr → Expr → Prop where
  | rfl {e} : QuotWHRedS quotOn Γ e e
  | step {e₁ e₂ e₃} : QuotWHRed quotOn Γ e₁ e₂ → QuotWHRedS quotOn Γ e₂ e₃ → QuotWHRedS quotOn Γ e₁ e₃

theorem QuotWHRedS.single {quotOn : Bool} {Γ e₁ e₂} (h : QuotWHRed quotOn Γ e₁ e₂) :
    QuotWHRedS quotOn Γ e₁ e₂ := .step h .rfl

theorem QuotWHRedS.trans {quotOn : Bool} {Γ e₁ e₂ e₃}
    (h₁ : QuotWHRedS quotOn Γ e₁ e₂) (h₂ : QuotWHRedS quotOn Γ e₂ e₃) :
    QuotWHRedS quotOn Γ e₁ e₃ := by
  induction h₁ with
  | rfl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem QuotWHRedS.tail {quotOn : Bool} {Γ e₁ e₂ e₃}
    (h₁ : QuotWHRedS quotOn Γ e₁ e₂) (h₂ : QuotWHRed quotOn Γ e₂ e₃) :
    QuotWHRedS quotOn Γ e₁ e₃ :=
  h₁.trans (.single h₂)

theorem QuotWHRedS.of_natWHRedS {quotOn : Bool} {Γ e₁ e₂} (h : NatWHRedS Γ e₁ e₂) :
    QuotWHRedS quotOn Γ e₁ e₂ := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.of_natWHRed hs) ih

theorem QuotWHRedS.false_iff {Γ e₁ e₂} :
    QuotWHRedS false Γ e₁ e₂ ↔ NatWHRedS Γ e₁ e₂ := by
  constructor
  · intro h
    induction h with
    | rfl => exact .rfl
    | step hs _ ih => exact .step (QuotWHRed.false_iff.1 hs) ih
  · exact QuotWHRedS.of_natWHRedS

theorem QuotWHRedS.app {quotOn : Bool} {Γ f f' a} (h : QuotWHRedS quotOn Γ f f') :
    QuotWHRedS quotOn Γ (.app f a) (.app f' a) := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.app hs) ih

theorem QuotWHRedS.recMajor {quotOn : Bool} {Γ l m z s t t'} (h : QuotWHRedS quotOn Γ t t') :
    QuotWHRedS quotOn Γ (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t)
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) t') := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.recMajor hs) ih

theorem QuotWHRedS.quotLiftMajor {quotOn : Bool} (hq : quotOn = true) {Γ u v α r β f h q q'}
    (hred : QuotWHRedS quotOn Γ q q') :
    QuotWHRedS quotOn Γ
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h) q)
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h) q') := by
  induction hred with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.quotLiftMajor hq hs) ih

/-- Weak-head normal form predicate for `QuotWHRed quotOn`. -/
def QuotWHNF (quotOn : Bool) (Γ : List LocalDecl) (e : Expr) : Prop :=
  ∀ e', ¬ QuotWHRed quotOn Γ e e'

theorem QuotWHNF.sort {quotOn : Bool} {Γ l} : QuotWHNF quotOn Γ (.sort l) :=
  fun _ => QuotWHRed.not_sort
theorem QuotWHNF.forallE {quotOn : Bool} {Γ A B} : QuotWHNF quotOn Γ (.forallE A B) :=
  fun _ => QuotWHRed.not_forallE
theorem QuotWHNF.lam {quotOn : Bool} {Γ A b} : QuotWHNF quotOn Γ (.lam A b) :=
  fun _ => QuotWHRed.not_lam
theorem QuotWHNF.const {quotOn : Bool} {Γ c ls} : QuotWHNF quotOn Γ (.const c ls) :=
  fun _ => QuotWHRed.not_const
theorem QuotWHNF.succ_app {quotOn : Bool} {Γ k} : QuotWHNF quotOn Γ (.app (.const natSuccName []) k) :=
  fun _ => QuotWHRed.not_succ_app
theorem QuotWHNF.quot {quotOn : Bool} {Γ ls α r} :
    QuotWHNF quotOn Γ (.app (.app (.const quotName ls) α) r) :=
  fun _ => QuotWHRed.not_quot_app2
theorem QuotWHNF.quotMk {quotOn : Bool} {Γ ls α r a} :
    QuotWHNF quotOn Γ (.app (.app (.app (.const quotMkName ls) α) r) a) :=
  fun _ => QuotWHRed.not_quotMk_app3
theorem QuotWHNF.quotLift_partial5 {quotOn : Bool} {Γ ls α r β f h} :
    QuotWHNF quotOn Γ (.app (.app (.app (.app (.app (.const quotLiftName ls) α) r) β) f) h) :=
  fun _ => QuotWHRed.not_quotLift_partial5

theorem QuotWHNF.whRedS {quotOn : Bool} {Γ e e'} (hnf : QuotWHNF quotOn Γ e)
    (h : QuotWHRedS quotOn Γ e e') : e = e' := by
  cases h with
  | rfl => rfl
  | step hs _ => exact absurd hs (hnf _)

theorem QuotWHRedS.determ {quotOn : Bool} {Γ e e₁ e₂}
    (h₁ : QuotWHRedS quotOn Γ e e₁) (hnf₁ : QuotWHNF quotOn Γ e₁)
    (h₂ : QuotWHRedS quotOn Γ e e₂) (hnf₂ : QuotWHNF quotOn Γ e₂) : e₁ = e₂ := by
  induction h₁ with
  | rfl => exact hnf₁.whRedS h₂
  | step hs₁ _ ih =>
    cases h₂ with
    | rfl => exact absurd hs₁ (hnf₂ _)
    | step hs₂ h₂' =>
      cases QuotWHRed.determ hs₁ hs₂
      exact ih hnf₁ h₂'

theorem QuotWHRedS.determ_l {quotOn : Bool} {Γ e e₁ e₂}
    (h₁ : QuotWHRedS quotOn Γ e e₁) (h₂ : QuotWHRedS quotOn Γ e e₂)
    (hnf : QuotWHNF quotOn Γ e₂) : QuotWHRedS quotOn Γ e₁ e₂ := by
  induction h₁ with
  | rfl => exact h₂
  | step hs₁ _ ih =>
    cases h₂ with
    | rfl => exact absurd hs₁ (hnf _)
    | step hs₂ h₂' =>
      cases QuotWHRed.determ hs₁ hs₂
      exact ih h₂'

/-- Syntax-vs-shape WHNF separation: no term reduces to both a `.forallE` and a `Quot` type. -/
theorem QuotWHRedS.not_forallE_and_quot {quotOn : Bool} {Γ e B F ls α r}
    (h1 : QuotWHRedS quotOn Γ e (.forallE B F))
    (h2 : QuotWHRedS quotOn Γ e (.app (.app (.const quotName ls) α) r)) : False := by
  have heq := h1.determ QuotWHNF.forallE h2 QuotWHNF.quot
  cases heq

/-- Syntax-vs-shape WHNF separation: no term reduces to both a `.sort` and a `Quot` type. -/
theorem QuotWHRedS.not_sort_and_quot {quotOn : Bool} {Γ e l ls α r}
    (h1 : QuotWHRedS quotOn Γ e (.sort l))
    (h2 : QuotWHRedS quotOn Γ e (.app (.app (.const quotName ls) α) r)) : False := by
  have heq := h1.determ QuotWHNF.sort h2 QuotWHNF.quot
  cases heq

/-- Syntax-vs-shape WHNF separation: no term reduces to both `Nat` and a `Quot` type. -/
theorem QuotWHRedS.not_nat_and_quot {quotOn : Bool} {Γ e ls α r}
    (h1 : QuotWHRedS quotOn Γ e (.const natName []))
    (h2 : QuotWHRedS quotOn Γ e (.app (.app (.const quotName ls) α) r)) : False := by
  have heq := h1.determ QuotWHNF.const h2 QuotWHNF.quot
  cases heq

theorem QuotWHRed.weakN {quotOn : Bool} {n k : Nat} {Γ Γ' : List LocalDecl} (W : LiftCtx n k Γ Γ')
    {e₁ e₂ : Expr} (h : QuotWHRed quotOn Γ e₁ e₂) :
    QuotWHRed quotOn Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  induction h with
  | bvarZeta hv => exact .bvarZeta (LocalValLookup.weakN W hv)
  | @zeta A v b =>
    simp only [Expr.liftN]
    rw [Expr.liftN_inst_zero b v n k]
    exact .zeta
  | @natLit m =>
    simp only [Expr.liftN]
    rw [(natLitToConstructor_closed m).liftN_eq (Nat.zero_le _)]
    exact .natLit
  | @beta A b a =>
    simp only [Expr.liftN]
    rw [Expr.liftN_inst_zero b a n k]
    exact .beta
  | recZero => exact .recZero
  | recSucc => exact .recSucc
  | recMajor _ ih => exact .recMajor ih
  | quotLiftBeta hq => exact .quotLiftBeta hq
  | quotLiftMajor hq _ ih => exact .quotLiftMajor hq ih
  | app _ ih => exact .app ih

theorem QuotWHRedS.weakN {quotOn : Bool} {n k : Nat} {Γ Γ' : List LocalDecl} (W : LiftCtx n k Γ Γ')
    {e₁ e₂ : Expr} (h : QuotWHRedS quotOn Γ e₁ e₂) :
    QuotWHRedS quotOn Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (hs.weakN W) ih

theorem QuotWHRedS.weak {quotOn : Bool} {Γ : List LocalDecl} (d : LocalDecl)
    {e₁ e₂ : Expr} (h : QuotWHRedS quotOn Γ e₁ e₂) :
    QuotWHRedS quotOn (d :: Γ) e₁.lift e₂.lift :=
  h.weakN LiftCtx.one

/-! ## 3. Simultaneous De Bruijn substitution `Subst` on `Spec.Expr` -/

abbrev Subst := Nat → Expr

namespace Subst

def id : Subst := Expr.bvar

def shift (n : Nat) : Subst := fun i => .bvar (i + n)

def cons (σ : Subst) (e : Expr) : Subst
  | 0 => e
  | i + 1 => σ i

def lift (σ : Subst) : Subst
  | 0 => .bvar 0
  | i + 1 => (σ i).lift

def liftN (σ : Subst) : Nat → Subst
  | 0 => σ
  | n + 1 => (σ.liftN n).lift

end Subst

def esubst (σ : Subst) : Expr → Expr
  | .bvar i => σ i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (esubst σ f) (esubst σ a)
  | .lam A b => .lam (esubst σ A) (esubst σ.lift b)
  | .forallE A B => .forallE (esubst σ A) (esubst σ.lift B)
  | .letE A v b => .letE (esubst σ A) (esubst σ v) (esubst σ.lift b)
  | .lit l => .lit l
  | .proj n i e => .proj n i (esubst σ e)

theorem Subst.lift_id : Subst.id.lift = Subst.id := by
  funext i
  cases i with
  | zero => rfl
  | succ j => simp [Subst.lift, Subst.id, Expr.lift, Expr.lift_bvar]

theorem esubst_id (e : Expr) : esubst Subst.id e = e := by
  induction e with
  | bvar | sort | const | lit => rfl
  | app _ _ ihf iha => simp [esubst, ihf, iha]
  | lam _ _ ihA ihb => simp [esubst, Subst.lift_id, ihA, ihb]
  | forallE _ _ ihA ihB => simp [esubst, Subst.lift_id, ihA, ihB]
  | letE _ _ _ ihA ihv ihb => simp [esubst, Subst.lift_id, ihA, ihv, ihb]
  | proj _ _ _ ihe => simp [esubst, ihe]

theorem esubst_congr {σ₁ σ₂ : Subst} (h : ∀ i, σ₁ i = σ₂ i) (e : Expr) :
    esubst σ₁ e = esubst σ₂ e := by
  rw [funext h]

/-- Lifting a substitution `k` times acts as identity below `k` and shifts above `k`. -/
def Subst.liftAt (σ : Subst) (k : Nat) : Subst :=
  fun i => if i < k then .bvar i else (σ (i - k)).liftN k

theorem Subst.liftAt_zero (σ : Subst) : σ.liftAt 0 = σ := by
  funext i; simp [Subst.liftAt, Expr.liftN_zero]

theorem Subst.liftAt_succ (σ : Subst) (k : Nat) : (σ.liftAt k).lift = σ.liftAt (k + 1) := by
  funext i
  cases i with
  | zero => simp [Subst.lift, Subst.liftAt]
  | succ j =>
    simp only [Subst.lift, Subst.liftAt, Nat.succ_lt_succ_iff]
    split
    · exact Expr.lift_bvar j
    · simp only [Nat.succ_sub_succ_eq_sub, Expr.lift]
      rw [Expr.liftN_liftN_merge _ k 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]

theorem liftN_eq_esubst (e : Expr) (n k : Nat) :
    e.liftN n k = esubst ((Subst.shift n).liftAt k) e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.liftN_bvar]
    simp only [esubst, Subst.liftAt, Subst.shift]
    split
    · rfl
    · rename_i h
      rw [Expr.liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]
      congr 1; omega
  | sort | const | lit => rfl
  | app _ _ ihf iha => simp [Expr.liftN, esubst, ihf, iha]
  | lam _ _ ihA ihb =>
    simp [Expr.liftN, esubst, ihA, ihb, Subst.liftAt_succ]
  | forallE _ _ ihA ihB =>
    simp [Expr.liftN, esubst, ihA, ihB, Subst.liftAt_succ]
  | letE _ _ _ ihA ihv ihb =>
    simp [Expr.liftN, esubst, ihA, ihv, ihb, Subst.liftAt_succ]
  | proj _ _ _ ihe => simp [Expr.liftN, esubst, ihe]

theorem inst_eq_esubst (e a : Expr) (k : Nat) :
    e.inst a k = esubst ((Subst.id.cons a).liftAt k) e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.inst_bvar]
    simp only [esubst, Subst.liftAt]
    split
    · rfl
    · rename_i h
      have hge : k ≤ i := Nat.not_lt.mp h
      by_cases heq : i = k
      · subst heq
        simp [Subst.cons]
      · have hgt : k < i := Nat.lt_of_le_of_ne hge (Ne.symm heq)
        have hpos : i - k = (i - k - 1) + 1 := by omega
        rw [ite_eq_right heq, hpos]
        simp only [Subst.cons, Subst.id]
        rw [Expr.liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]
        congr 1; omega
  | sort | const | lit => rfl
  | app _ _ ihf iha => simp [Expr.inst, esubst, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.inst, esubst, ihA, ihb, Subst.liftAt_succ]
  | forallE _ _ ihA ihB => simp [Expr.inst, esubst, ihA, ihB, Subst.liftAt_succ]
  | letE _ _ _ ihA ihv ihb => simp [Expr.inst, esubst, ihA, ihv, ihb, Subst.liftAt_succ]
  | proj _ _ _ ihe => simp [Expr.inst, esubst, ihe]

theorem esubst_comp_lift {σ τ : Subst} :
    Subst.lift (fun i => esubst τ (σ i)) = (fun i => esubst τ.lift (σ.lift i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Subst.lift, Expr.lift]
    rw [liftN_eq_esubst (σ j) 1 0, liftN_eq_esubst (esubst τ (σ j)) 1 0]
    generalize σ j = e
    suffices ∀ (k : Nat) (e : Expr),
        esubst (τ.liftAt (k + 1)) (esubst ((Subst.shift 1).liftAt k) e) =
        esubst ((Subst.shift 1).liftAt k) (esubst (τ.liftAt k) e) by
      have h0 := (this 0 e).symm
      simpa [Subst.liftAt_zero, ← Subst.liftAt_succ] using h0
    intro k e
    induction e generalizing k with
    | bvar m =>
      simp only [esubst, Subst.liftAt, Subst.shift]
      by_cases hm : m < k
      · simp [esubst, Subst.liftAt, hm, Nat.lt_succ_of_lt hm]
      · simp only [hm, ite_false]
        rw [Expr.liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]
        simp only [esubst, Subst.liftAt]
        have hlt : ¬ (m - k + 1 + k < k + 1) := by omega
        simp only [hlt, ite_false]
        have hsub : m - k + 1 + k - (k + 1) = m - k := by omega
        rw [hsub, ← liftN_eq_esubst _ 1 k]
        exact (Expr.liftN_liftN_merge (τ (m - k)) k 1 0 k (Nat.zero_le _) (by omega)).symm
    | sort | const | lit => rfl
    | app _ _ ihf iha => simp [esubst, ihf, iha]
    | lam _ _ ihA ihb =>
      simp only [esubst, Subst.liftAt_succ]
      rw [ihA k, ihb (k + 1)]
    | forallE _ _ ihA ihB =>
      simp only [esubst, Subst.liftAt_succ]
      rw [ihA k, ihB (k + 1)]
    | letE _ _ _ ihA ihv ihb =>
      simp only [esubst, Subst.liftAt_succ]
      rw [ihA k, ihv k, ihb (k + 1)]
    | proj _ _ _ ihe => simp [esubst, ihe]

theorem esubst_comp (e : Expr) (σ τ : Subst) :
    esubst τ (esubst σ e) = esubst (fun i => esubst τ (σ i)) e := by
  induction e generalizing σ τ with
  | bvar | sort | const | lit => rfl
  | app _ _ ihf iha => simp [esubst, ihf, iha]
  | lam _ _ ihA ihb => simp [esubst, ihA, ihb, esubst_comp_lift]
  | forallE _ _ ihA ihB => simp [esubst, ihA, ihB, esubst_comp_lift]
  | letE _ _ _ ihA ihv ihb => simp [esubst, ihA, ihv, ihb, esubst_comp_lift]
  | proj _ _ _ ihe => simp [esubst, ihe]

theorem lift_esubst (e : Expr) (σ : Subst) :
    esubst σ.lift e.lift = (esubst σ e).lift := by
  simp only [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  simp only [Subst.shift, esubst, Subst.lift, Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]

theorem lift_esubst_cons (e a : Expr) (σ : Subst) :
    esubst (σ.cons a) e.lift = esubst σ e := by
  simp only [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  simp only [Subst.shift, esubst, Subst.cons]

theorem esubst_inst (b a : Expr) (σ : Subst) :
    esubst σ (b.inst a) = (esubst σ.lift b).inst (esubst σ a) := by
  simp only [inst_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Subst.cons, Subst.lift]
    rw [lift_esubst_cons, esubst_id]
    rfl

theorem inst_lift_cons (b a : Expr) (σ : Subst) :
    (esubst σ.lift b).inst a = esubst (σ.cons a) b := by
  simp only [inst_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  cases i with
  | zero => simp only [Subst.lift, Subst.cons, esubst]
  | succ j =>
    simp only [Subst.lift, Subst.cons]
    rw [lift_esubst_cons, esubst_id]

theorem closedN_esubst_eq {e : Expr} {k : Nat} (hc : e.ClosedN k) (σ : Subst) :
    esubst (σ.liftAt k) e = e := by
  induction e generalizing k with
  | bvar i =>
    simp [Expr.ClosedN] at hc
    simp [esubst, Subst.liftAt, hc]
  | sort | const | lit => rfl
  | app _ _ ihf iha => simp [esubst, ihf hc.1, iha hc.2]
  | lam _ _ ihA ihb =>
    simp [esubst, ihA hc.1, Subst.liftAt_succ, ihb hc.2]
  | forallE _ _ ihA ihB =>
    simp [esubst, ihA hc.1, Subst.liftAt_succ, ihB hc.2]
  | letE _ _ _ ihA ihv ihb =>
    simp [esubst, ihA hc.1, ihv hc.2.1, Subst.liftAt_succ, ihb hc.2.2]
  | proj _ _ _ ihe => simp [esubst, ihe hc]

theorem closedN_esubst_zero {e : Expr} (hc : e.ClosedN 0) (σ : Subst) :
    esubst σ e = e := by
  simpa [Subst.liftAt_zero] using closedN_esubst_eq hc σ

theorem instL_esubst (e : Expr) (ls : List VLevel) (σ : Subst)
    (hσ : ∀ i, (σ i).instL ls = σ i) :
    esubst σ (e.instL ls) = (esubst σ e).instL ls := by
  induction e generalizing σ with
  | bvar i => exact (hσ i).symm
  | sort | const | lit => rfl
  | app _ _ ihf iha => simp [Expr.instL, esubst, ihf σ hσ, iha σ hσ]
  | lam _ _ ihA ihb =>
    simp only [Expr.instL, esubst]
    rw [ihA σ hσ, ihb σ.lift]
    intro i; cases i with
    | zero => rfl
    | succ j => simp [Subst.lift, Expr.lift, Expr.instL_liftN, hσ j]
  | forallE _ _ ihA ihB =>
    simp only [Expr.instL, esubst]
    rw [ihA σ hσ, ihB σ.lift]
    intro i; cases i with
    | zero => rfl
    | succ j => simp [Subst.lift, Expr.lift, Expr.instL_liftN, hσ j]
  | letE _ _ _ ihA ihv ihb =>
    simp only [Expr.instL, esubst]
    rw [ihA σ hσ, ihv σ hσ, ihb σ.lift]
    intro i; cases i with
    | zero => rfl
    | succ j => simp [Subst.lift, Expr.lift, Expr.instL_liftN, hσ j]
  | proj _ _ _ ihe => simp [Expr.instL, esubst, ihe σ hσ]

/-! ## 4. Typed simultaneous substitution for `natTheory` -/

/-! ## 4. Heterogeneous-sort paths `TypePath` and simultaneous substitution for `natTheory` -/

/-- Heterogeneous-sort conversion path in pure `Spec` (mirrors `TypeGeneration.Path`). -/
inductive TypePath (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A : Expr) :
    Expr → Prop where
  | same : TypePath t U s Γ A A
  | next {B C : Expr} {l : VLevel} :
      TypePath t U s Γ A B → Derives t U s Γ B C (.sort l) → TypePath t U s Γ A C

namespace TypePath

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {A B C x y : Expr} {l : VLevel}

theorem one (h : Derives t U s Γ A B (.sort l)) : TypePath t U s Γ A B :=
  .next .same h

theorem trans (p : TypePath t U s Γ A B) (q : TypePath t U s Γ B C) : TypePath t U s Γ A C := by
  induction q with
  | same => exact p
  | next _ step ih => exact .next ih step

theorem symm (p : TypePath t U s Γ A B) : TypePath t U s Γ B A := by
  induction p with
  | same => exact .same
  | next _ step ih => exact (TypePath.one step.symm).trans ih

theorem cast (p : TypePath t U s Γ A B) (h : Derives t U s Γ x y A) : Derives t U s Γ x y B := by
  induction p with
  | same => exact h
  | next _ step ih => exact .defeqDF step ih

theorem map (p : TypePath t U s Γ A B) (f : Expr → Expr)
    (step : ∀ ⦃X Y : Expr⦄ ⦃w : VLevel⦄, Derives t U s Γ X Y (.sort w) →
      ∃ l', Derives t U s Δ (f X) (f Y) (.sort l')) :
    TypePath t U s Δ (f A) (f B) := by
  induction p with
  | same => exact .same
  | next _ h ih =>
    obtain ⟨_, edge⟩ := step h
    exact .next ih edge

theorem weak (closed : EnvClosed t.visible t.equations) (d : LocalDecl)
    (p : TypePath t U s Γ A B) : TypePath t U s (d :: Γ) A.lift B.lift :=
  p.map Expr.lift fun _ _ w h => ⟨w, h.weak closed d⟩

theorem change_cdecl (closed : EnvClosed t.visible t.equations)
    (p : TypePath t U s Γ A B) (h : Derives t U s (.cdecl A :: Γ) x y C) :
    Derives t U s (.cdecl B :: Γ) x y C := by
  induction p with
  | same => exact h
  | next _ step ih => exact RevisionProducts.change closed step ih

theorem change_cdecl_path (closed : EnvClosed t.visible t.equations)
    (p : TypePath t U s Γ A B) (q : TypePath t U s (.cdecl A :: Γ) x y) :
    TypePath t U s (.cdecl B :: Γ) x y :=
  q.map (fun e => e) fun _ _ w h => ⟨w, p.change_cdecl closed h⟩

end TypePath

/-- Self simultaneous substitution `Γ₀ ⊢ σ : Γ`. -/
structure SubstSelf (U : Nat) (Γ₀ : List LocalDecl) (σ : Subst) (Γ : List LocalDecl) : Prop where
  bvar : ∀ {i A}, LocalTyLookup Γ i A →
    Derives natTheory U .safe Γ₀ (σ i) (σ i) (esubst σ A)
  bvarZeta : ∀ {i v A}, LocalValLookup Γ i v A →
    Derives natTheory U .safe Γ₀ (σ i) (esubst σ v) (esubst σ A)

theorem SubstSelf.id {U : Nat} {Γ : List LocalDecl} : SubstSelf U Γ Subst.id Γ where
  bvar h := by rw [esubst_id]; exact .bvar h
  bvarZeta h := by rw [esubst_id, esubst_id]; exact .bvarZeta h

theorem SubstSelf.lift_cdecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A : Expr}
    (S : SubstSelf U Γ₀ σ Γ) :
    SubstSelf U (.cdecl (esubst σ A) :: Γ₀) σ.lift (.cdecl A :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroC => rw [lift_esubst]; exact .bvar .zeroC
    | succ h' => rw [lift_esubst]; exact (S.bvar h').weak natTheory_closed _
  bvarZeta := by
    intro i v B h
    cases h with
    | succ h' =>
      rw [lift_esubst, lift_esubst]
      exact (S.bvarZeta h').weak natTheory_closed _

theorem SubstSelf.lift_ldecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A v : Expr}
    (S : SubstSelf U Γ₀ σ Γ) :
    SubstSelf U (.ldecl (esubst σ A) (esubst σ v) :: Γ₀) σ.lift (.ldecl A v :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroL => rw [lift_esubst]; exact .bvar .zeroL
    | succ h' => rw [lift_esubst]; exact (S.bvar h').weak natTheory_closed _
  bvarZeta := by
    intro i w B h
    cases h with
    | zero =>
      rw [lift_esubst, lift_esubst]
      exact .bvarZeta .zero
    | succ h' =>
      rw [lift_esubst, lift_esubst]
      exact (S.bvarZeta h').weak natTheory_closed _

theorem SubstSelf.cons_cdecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A a : Expr}
    (S : SubstSelf U Γ₀ σ Γ) (ha : Derives natTheory U .safe Γ₀ a a (esubst σ A)) :
    SubstSelf U Γ₀ (σ.cons a) (.cdecl A :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroC => rw [lift_esubst_cons]; exact ha
    | succ h' => rw [lift_esubst_cons]; exact S.bvar h'
  bvarZeta := by
    intro i w B h
    cases h with
    | succ h' => rw [lift_esubst_cons, lift_esubst_cons]; exact S.bvarZeta h'

theorem SubstSelf.cons_ldecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A v a : Expr}
    (S : SubstSelf U Γ₀ σ Γ)
    (hv : Derives natTheory U .safe Γ₀ a (esubst σ v) (esubst σ A)) :
    SubstSelf U Γ₀ (σ.cons a) (.ldecl A v :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroL => rw [lift_esubst_cons]; exact hv.trans hv.symm
    | succ h' => rw [lift_esubst_cons]; exact S.bvar h'
  bvarZeta := by
    intro i w B h
    cases h with
    | zero => rw [lift_esubst_cons, lift_esubst_cons]; exact hv
    | succ h' => rw [lift_esubst_cons, lift_esubst_cons]; exact S.bvarZeta h'

theorem Derives.subst_self {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr}
    (h : Derives natTheory U .safe Γ x y T) (S : SubstSelf U Γ₀ σ Γ) :
    Derives natTheory U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T) := by
  induction h generalizing Γ₀ σ with
  | bvar hv => exact S.bvar hv
  | symm _ ih => exact (ih S).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)
  | sortDF wf₁ wf₂ eq => exact .sortDF wf₁ wf₂ eq
  | constDF hit safe scope wfl wfr len eq =>
    rw [closedN_esubst_zero ((natTheory_closed.type_closed hit).instL _)]
    exact .constDF hit safe scope wfl wfr len eq
  | appDF _ _ ihf iha =>
    rw [esubst_inst]
    exact .appDF (ihf S) (iha S)
  | lamDF _ _ ihA ihb => exact .lamDF (ihA S) (ihb S.lift_cdecl)
  | forallEDF _ _ ihA ihB => exact .forallEDF (ihA S) (ihB S.lift_cdecl)
  | defeqDF _ _ ihT ihe => exact .defeqDF (ihT S) (ihe S)
  | beta _ _ ihb iha =>
    rw [esubst_inst, esubst_inst]
    exact .beta (ihb S.lift_cdecl) (iha S)
  | eta _ ih =>
    simp only [esubst, lift_esubst]
    exact .eta (ih S)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp S) (ih₁ S) (ih₂ S)
  | delta hit _ hval =>
    have hnone := natTheory_no_delta hit
    rw [hval] at hnone
    cases hnone
  | extra law safe wfl wfr wft wfls len =>
    obtain ⟨cl, cr, ct⟩ := natTheory_closed.eqn_closed law
    rw [closedN_esubst_zero (cl.instL _), closedN_esubst_zero (cr.instL _),
        closedN_esubst_zero (ct.instL _)]
    exact .extra law safe wfl wfr wft wfls len
  | bvarZeta hv => exact S.bvarZeta hv
  | letDF _ _ _ ihA ihv ihb =>
    rw [esubst_inst]
    exact .letDF (ihA S) (ihv S) (ihb S.lift_ldecl)
  | zeta _ _ ihv ihb =>
    rw [esubst_inst, esubst_inst]
    exact .zeta (ihv S) (ihb S.lift_ldecl)
  | natLitDF hit _ ih =>
    rw [closedN_esubst_zero (natLitToConstructor_closed _)]
    exact .natLitDF hit (by simpa [esubst, closedN_esubst_zero (natLitToConstructor_closed _)] using ih S)
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant natTheory_no_proj
  | projBeta grant => exact absurd grant natTheory_no_proj
  | structEta grant => exact absurd grant natTheory_no_eta
  | unique rev _ _ _ ihx ihy ihg =>
    have hg := ihg S.lift_cdecl.lift_cdecl
    simp only [lift_esubst] at hg
    have hl2 : ∀ (e : Expr), esubst σ.lift.lift (e.liftN 2) = (esubst σ e).liftN 2 := by
      intro e
      have h1 := lift_esubst e σ
      have h2 := lift_esubst e.lift σ.lift
      simpa [Expr.lift, Expr.liftN_liftN_merge] using h2.trans (congrArg Expr.lift h1)
    rw [hl2] at hg
    exact .unique rev (ihx S) (ihy S) hg

theorem TypePath.subst_self {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A B : Expr}
    (p : TypePath natTheory U .safe Γ A B) (S : SubstSelf U Γ₀ σ Γ) :
    TypePath natTheory U .safe Γ₀ (esubst σ A) (esubst σ B) :=
  p.map (esubst σ) fun _ _ w h => ⟨w, Derives.subst_self h S⟩

/-! ## 5. Exact applied typing and reduction derivations for `Nat` constants -/

theorem nat_const_typed {U : Nat} {Γ : List LocalDecl} :
    Derives natTheory U .safe Γ (.const natName []) (.const natName []) (.sort (.succ .zero)) := by
  have h := Derives.constDF (t := natTheory) (U := U) (safety := .safe) (Γ := Γ)
    natTheory_lookup_nat (by decide) (by trivial) (by intro _ hm; cases hm) (by intro _ hm; cases hm)
    rfl List.Forall₂.nil
  simpa [natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

theorem natZero_typed {U : Nat} {Γ : List LocalDecl} :
    Derives natTheory U .safe Γ (.const natZeroName []) (.const natZeroName []) (.const natName []) := by
  have h := Derives.constDF (t := natTheory) (U := U) (safety := .safe) (Γ := Γ)
    natTheory_lookup_zero (by decide) (by trivial) (by intro _ hm; cases hm) (by intro _ hm; cases hm)
    rfl List.Forall₂.nil
  simpa [natZeroInfo, ConstInfo.type, Expr.instL] using h

theorem natSucc_typed {U : Nat} {Γ : List LocalDecl} :
    Derives natTheory U .safe Γ (.const natSuccName []) (.const natSuccName [])
      (.forallE (.const natName []) (.const natName [])) := by
  have h := Derives.constDF (t := natTheory) (U := U) (safety := .safe) (Γ := Γ)
    natTheory_lookup_succ (by decide)
    (by simp [natSuccInfo, ConstInfo.type, Expr.LevelWF])
    (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl List.Forall₂.nil
  simpa [natSuccInfo, ConstInfo.type, Expr.instL] using h

theorem natRec_typed {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Derives natTheory U .safe Γ (.const natRecName [l]) (.const natRecName [l])
      (natRecType.instL [l]) := by
  have h := Derives.constDF (t := natTheory) (U := U) (safety := .safe) (Γ := Γ)
    natTheory_lookup_rec (by decide)
    (by rw [natRecInfo_type_eq]; simp [natRecType, Expr.LevelWF, VLevel.WF]; decide)
    (by intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm)
    (by intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm)
    rfl (List.Forall₂.cons rfl List.Forall₂.nil)
  rwa [natRecInfo_type_eq] at h

private theorem inst_liftN_succ_self (e x : Expr) (n : Nat) :
    (e.liftN (n + 1) 0).inst x n = e.liftN n 0 :=
  Expr.inst_liftN_gap e x n 0 n (Nat.zero_le _) (by omega)

private theorem lift_lift_eq (e : Expr) :
    e.lift.lift = e.liftN 2 0 :=
  Expr.liftN_liftN_merge e 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)

/-- Beta-reduction helper for a 3-argument lambda telescope. -/
private theorem beta3 {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A₁ A₂ A₃ body R a₁ a₂ a₃ : Expr}
    (hclosed : EnvClosed t.visible t.equations)
    (hA₂ : Derives t U s (.cdecl A₁ :: Γ) A₂ A₂ (.sort .zero) ∨
           ∃ u, Derives t U s (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Derives t U s (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hbody : Derives t U s (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Derives t U s Γ a₁ a₁ A₁)
    (ha₂ : Derives t U s Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Derives t U s Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂)) :
    Derives t U s Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂) a₃)
      (((body.inst a₁ 2).inst a₂ 1).inst a₃)
      (((R.inst a₁ 2).inst a₂ 1).inst a₃) := by
  obtain ⟨u₃, hA₃'⟩ := hA₃
  have hA₂' : ∃ u, Derives t U s (.cdecl A₁ :: Γ) A₂ A₂ (.sort u) := by
    rcases hA₂ with h | h
    · exact ⟨.zero, h⟩
    · exact h
  obtain ⟨u₂, hA₂''⟩ := hA₂'
  have hlam3 : Derives t U s (.cdecl A₂ :: .cdecl A₁ :: Γ) (.lam A₃ body) (.lam A₃ body) (.forallE A₃ R) :=
    Derives.lamDF hA₃' hbody
  have hlam2 : Derives t U s (.cdecl A₁ :: Γ) (.lam A₂ (.lam A₃ body)) (.lam A₂ (.lam A₃ body))
      (.forallE A₂ (.forallE A₃ R)) :=
    Derives.lamDF hA₂'' hlam3
  have hb1 : Derives t U s Γ (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁)
      (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2)))
      (.forallE (A₂.inst a₁) (.forallE (A₃.inst a₁ 1) (R.inst a₁ 2))) := by
    simpa [Expr.inst] using Derives.beta hlam2 ha₁
  have hb1_app := Derives.appDF hb1 ha₂
  have hlam3_i1 : Derives t U s (.cdecl (A₂.inst a₁) :: Γ)
      (.lam (A₃.inst a₁ 1) (body.inst a₁ 2)) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))
      (.forallE (A₃.inst a₁ 1) (R.inst a₁ 2)) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hlam3.supply hclosed (d := .cdecl A₁) ha₁ (InstCtx.succ InstCtx.zero)
  have hb2 : Derives t U s Γ
      (.app (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))) a₂)
      (.lam ((A₃.inst a₁ 1).inst a₂) ((body.inst a₁ 2).inst a₂ 1))
      (.forallE ((A₃.inst a₁ 1).inst a₂) ((R.inst a₁ 2).inst a₂ 1)) := by
    simpa [Expr.inst] using Derives.beta hlam3_i1 ha₂
  have h12 := hb1_app.trans hb2
  have h12_app := Derives.appDF h12 ha₃
  have hbody_i1 : Derives t U s (.cdecl (A₃.inst a₁ 1) :: .cdecl (A₂.inst a₁) :: Γ)
      (body.inst a₁ 2) (body.inst a₁ 2) (R.inst a₁ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody.supply hclosed (d := .cdecl A₁) ha₁ (InstCtx.succ (InstCtx.succ InstCtx.zero))
  have hbody_i12 : Derives t U s (.cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 2).inst a₂ 1) ((body.inst a₁ 2).inst a₂ 1) ((R.inst a₁ 2).inst a₂ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody_i1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (InstCtx.succ InstCtx.zero)
  have hb3 := Derives.beta hbody_i12 ha₃
  exact h12_app.trans hb3

/-- `Nat.rec.{l}` applied to `(m, z, s, Nat.zero)` reduces in `Derives` to `z` at `m Nat.zero`. -/
theorem natRecZero_derives {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s : Expr}
    (hl : l.WF U)
    (hm : Derives natTheory U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives natTheory U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives natTheory U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))))) :
    Derives natTheory U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      z (.app m (.const natZeroName [])) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let R : Expr := .app (.bvar 2) (.const natZeroName [])
  let lhsBody : Expr :=
    .app (.app (.app (.app (.const natRecName [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.const natZeroName [])
  have hA₂_form : Derives natTheory U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Derives natTheory U .safe (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 natZero_typed
  have hA₃_form : Derives natTheory U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hNat : Derives natTheory U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ)
        (.const natName []) (.const natName []) (.sort (.succ .zero)) := nat_const_typed
    have hm2 : Derives natTheory U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ .zeroC)))
    have hn0 : Derives natTheory U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Derives natTheory U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    have hm3 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ (.succ .zeroC))))
    have hn1 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ .zeroC))
    have hsn1 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1))
        (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF natSucc_typed hn1
    have hmsn1 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hNat (Derives.forallEDF hmn hmsn1)
  have hctx_m : Derives natTheory U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.bvar 2) (.bvar 2) A₁ := by
    simpa [A₁, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
        (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
  have hctx_z : Derives natTheory U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.bvar 1) (.bvar 1) R := by
    simpa [A₂, R, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
        (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ .zeroC))
  have hctx_s : Derives natTheory U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.bvar 0) (.bvar 0) A₃.lift :=
    Derives.bvar .zeroC
  have hlhsBody : Derives natTheory U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      lhsBody lhsBody R := by
    have hr := natRec_typed (U := U) (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) hl
    have hr1 := Derives.appDF hr hctx_m
    have hr2 := Derives.appDF hr1 (by
      simpa [natRecType, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_z)
    have hr3 := Derives.appDF hr2 (by
      simpa [natRecType, A₃, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_s)
    simpa [lhsBody, natRecType, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
      Derives.appDF hr3 natZero_typed
  have hex := Derives.extra (t := natTheory) (U := U) (safety := .safe) (Γ := Γ)
    (df := natRecZeroEq) (ls := [l])
    (natTheory_equations_iff.mpr (Or.inl rfl))
    (by decide)
    (by simp [natRecZeroEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecZeroEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecZeroEq, Expr.LevelWF, VLevel.WF])
    (by intro u hu; cases hu with | head => exact hl | tail _ hm' => cases hm')
    rfl
  have hex_app : Derives natTheory U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ lhsBody))) m) z) s)
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.bvar 1)))) m) z) s)
      (.app m (.const natZeroName [])) := by
    have h3 := Derives.appDF (Derives.appDF (Derives.appDF hex hm)
      (by simpa [natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz))
      (by simpa [natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
    simpa [A₁, A₂, A₃, lhsBody, natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using h3
  have hbL : Derives natTheory U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ lhsBody))) m) z) s)
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      (.app m (.const natZeroName [])) := by
    simpa [lhsBody, R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta3 natTheory_closed (Or.inr ⟨l, hA₂_form⟩) ⟨_, hA₃_form⟩ hlhsBody hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
  have hbR : Derives natTheory U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.bvar 1)))) m) z) s)
      z (.app m (.const natZeroName [])) := by
    simpa [R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta3 natTheory_closed (Or.inr ⟨l, hA₂_form⟩) ⟨_, hA₃_form⟩ hctx_z hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
  exact hbL.symm.trans (hex_app.trans hbR)

/-- Beta-reduction helper for a 4-argument lambda telescope. -/
private theorem beta4 {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A₁ A₂ A₃ A₄ body R a₁ a₂ a₃ a₄ : Expr}
    (hclosed : EnvClosed t.visible t.equations)
    (hA₂ : ∃ u, Derives t U s (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Derives t U s (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hA₄ : ∃ u, Derives t U s (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort u))
    (hbody : Derives t U s (.cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Derives t U s Γ a₁ a₁ A₁)
    (ha₂ : Derives t U s Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Derives t U s Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂))
    (ha₄ : Derives t U s Γ a₄ a₄ (((A₄.inst a₁ 2).inst a₂ 1).inst a₃)) :
    Derives t U s Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      ((((body.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
      ((((R.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
  obtain ⟨u₄, hA₄'⟩ := hA₄
  have hlam4 := Derives.lamDF hA₄' hbody
  have h3 := beta3 hclosed (Or.inr hA₂) hA₃ hlam4 ha₁ ha₂ ha₃
  have h3_app : Derives t U s Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      (.app (.lam (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)) a₄)
      ((((R.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
    simpa [Expr.inst] using Derives.appDF h3 ha₄
  have hbody1 : Derives t U s (.cdecl (A₄.inst a₁ 2) :: .cdecl (A₃.inst a₁ 1) :: .cdecl (A₂.inst a₁) :: Γ)
      (body.inst a₁ 3) (body.inst a₁ 3) (R.inst a₁ 3) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody.supply hclosed (d := .cdecl A₁) ha₁ (InstCtx.succ (InstCtx.succ (InstCtx.succ InstCtx.zero)))
  have hbody12 : Derives t U s (.cdecl ((A₄.inst a₁ 2).inst a₂ 1) :: .cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 3).inst a₂ 2) ((body.inst a₁ 3).inst a₂ 2) ((R.inst a₁ 3).inst a₂ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (InstCtx.succ (InstCtx.succ InstCtx.zero))
  have hbody123 : Derives t U s (.cdecl (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) :: Γ)
      (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)
      (((R.inst a₁ 3).inst a₂ 2).inst a₃ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody12.supply hclosed (d := .cdecl ((A₃.inst a₁ 1).inst a₂)) ha₃ (InstCtx.succ InstCtx.zero)
  exact h3_app.trans (Derives.beta hbody123 ha₄)

/-- `Nat.rec.{l}` applied to `(m, z, s, Nat.succ k)` reduces in `Derives` to
`s k (Nat.rec.{l} m z s k)` at `m (Nat.succ k)`. -/
theorem natRecSucc_derives {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s k : Expr}
    (hl : l.WF U)
    (hm : Derives natTheory U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives natTheory U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives natTheory U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hk : Derives natTheory U .safe Γ k k (.const natName [])) :
    Derives natTheory U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let A₄ : Expr := .const natName []
  let R : Expr := .app (.bvar 3) (.app (.const natSuccName []) (.bvar 0))
  let recK : Expr :=
    .app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let lhsBody : Expr :=
    .app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.const natSuccName []) (.bvar 0))
  let rhsBody : Expr := .app (.app (.bvar 1) (.bvar 0)) recK
  have hA₂_form : Derives natTheory U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Derives natTheory U .safe (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 natZero_typed
  have hA₃_form : Derives natTheory U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hNat : Derives natTheory U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ)
        (.const natName []) (.const natName []) (.sort (.succ .zero)) := nat_const_typed
    have hm2 : Derives natTheory U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ .zeroC)))
    have hn0 : Derives natTheory U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Derives natTheory U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    have hm3 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ (.succ .zeroC))))
    have hn1 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ .zeroC))
    have hsn1 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1))
        (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF natSucc_typed hn1
    have hmsn1 : Derives natTheory U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hNat (Derives.forallEDF hmn hmsn1)
  have hA₄_form : Derives natTheory U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      A₄ A₄ (.sort (.succ .zero)) := nat_const_typed
  let Γ4 : List LocalDecl := .cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ
  have hctx_m : Derives natTheory U .safe Γ4 (.bvar 3) (.bvar 3) A₁ := by
    simpa [Γ4, A₁, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := Γ4)
        (.succ (.succ (.succ .zeroC))))
  have hctx_z : Derives natTheory U .safe Γ4 (.bvar 2) (.bvar 2) (.app (.bvar 3) (.const natZeroName [])) := by
    simpa [Γ4, A₂, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := Γ4)
        (.succ (.succ .zeroC)))
  have hctx_s : Derives natTheory U .safe Γ4 (.bvar 1) (.bvar 1)
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 4) (.bvar 0))
          (.app (.bvar 5) (.app (.const natSuccName []) (.bvar 1))))) := by
    simpa [Γ4, A₃, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := Γ4)
        (.succ .zeroC))
  have hctx_n : Derives natTheory U .safe Γ4 (.bvar 0) (.bvar 0) (.const natName []) := by
    simpa [Γ4, A₄, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have hr3 : Derives natTheory U .safe Γ4
      (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.forallE (.const natName []) (.app (.bvar 4) (.bvar 0))) := by
    have hr := natRec_typed (U := U) (Γ := Γ4) hl
    have hr1 := Derives.appDF hr hctx_m
    have hr2 := Derives.appDF hr1 (by
      simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_z)
    simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
      Derives.appDF hr2 (by
        simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_s)
  have hsn : Derives natTheory U .safe Γ4
      (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0))
      (.const natName []) := by
    simpa [Expr.inst] using Derives.appDF natSucc_typed hctx_n
  have hlhsBody : Derives natTheory U .safe Γ4 lhsBody lhsBody R := by
    simpa [lhsBody, R, Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using Derives.appDF hr3 hsn
  have hrecK : Derives natTheory U .safe Γ4 recK recK (.app (.bvar 3) (.bvar 0)) := by
    simpa [recK, Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using Derives.appDF hr3 hctx_n
  have hrhsBody : Derives natTheory U .safe Γ4 rhsBody rhsBody R := by
    have hs1 : Derives natTheory U .safe Γ4 (.app (.bvar 1) (.bvar 0)) (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app (.const natSuccName []) (.bvar 1)))) := by
      simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
        Derives.appDF hctx_s hctx_n
    have hs2 := Derives.appDF hs1 hrecK
    simpa [rhsBody, R, Expr.inst, Expr.instVar, Expr.liftN_zero] using hs2
  have hex := Derives.extra (t := natTheory) (U := U) (safety := .safe) (Γ := Γ)
    (df := natRecSuccEq) (ls := [l])
    (natTheory_equations_iff.mpr (Or.inr rfl))
    (by decide)
    (by simp [natRecSuccEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecSuccEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecSuccEq, Expr.LevelWF, VLevel.WF])
    (by intro u hu; cases hu with | head => exact hl | tail _ hm' => cases hm')
    rfl
  have hex_app : Derives natTheory U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ lhsBody)))) m) z) s) k)
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ rhsBody)))) m) z) s) k)
      (.app m (.app (.const natSuccName []) k)) := by
    have h4 := Derives.appDF (Derives.appDF (Derives.appDF (Derives.appDF hex hm)
      (by simpa [natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz))
      (by simpa [natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs))
      (by simpa [natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hk)
    simpa [A₁, A₂, A₃, A₄, lhsBody, rhsBody, recK, natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using h4
  have hbL : Derives natTheory U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ lhsBody)))) m) z) s) k)
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app m (.app (.const natSuccName []) k)) := by
    simpa [lhsBody, R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta4 natTheory_closed ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ ⟨_, hA₄_form⟩ hlhsBody hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
        (by simpa [A₄, Expr.inst, Expr.instVar, Expr.liftN_zero] using hk)
  have hbR : Derives natTheory U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ rhsBody)))) m) z) s) k)
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) := by
    simpa [rhsBody, recK, R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta4 natTheory_closed ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ ⟨_, hA₄_form⟩ hrhsBody hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
        (by simpa [A₄, Expr.inst, Expr.instVar, Expr.liftN_zero] using hk)
  exact hbL.symm.trans (hex_app.trans hbR)

end Mettapedia.Languages.Lean.Spec.NatWeakHead
