module

public import Mettapedia.Languages.Lean.Spec.NatWeakHead

/-!
# Finite-shape domain and soundness for `natTheory`

Pure `Spec` Coquand–Huber finite-shape model specialized to
`natTheory := HistoryControls.admitted HistoryControls.largeNat`:
- well-formed local contexts `NatCtx`, type-formation validity `NatValidity`,
  and direct simultaneous substitution congruence `Derives.subst_eq`;
- structural `let` / literal erasure `zetaErase` and context-guided unfolding
  `stripExpr`, reducing `bvarZeta`, `zeta`, and `natLitDF` to syntactic
  identities in the shape model;
- finite shape lattice `Shape`, `ShapeFun`, `WShape`, `WShapeFun`, `TShape`
  with native `Nat` / `zero` / `succ` shapes and `NatRecOut` for `Nat.rec`;
- valuation fitting `Valuation.Fits` and soundness `LE_Interp.sound` for all
  rules of `Revision.Derives natTheory U .safe` (including `Nat.rec` iota
  equations, `letDF`, `zeta`, `bvarZeta`, `natLitDF`, `eta`, `proofIrrel`,
  and `unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatShapeLattice

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Revision (Theory Derives)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Context validity and simultaneous substitution congruence -/

/-- Pure `Spec` context well-formedness for `natTheory` (matches `Entered .introduced`). -/
inductive NatCtx (U : Nat) : List LocalDecl → Prop where
  | nil : NatCtx U []
  | cdecl {Γ A u} :
      NatCtx U Γ →
      Derives natTheory U .safe Γ A A (.sort u) →
      NatCtx U (.cdecl A :: Γ)
  | ldecl {Γ A v u} :
      NatCtx U Γ →
      Derives natTheory U .safe Γ A A (.sort u) →
      Derives natTheory U .safe Γ v v A →
      NatCtx U (.ldecl A v :: Γ)

theorem NatCtx.lookup_formed {U : Nat} {Γ : List LocalDecl} (hctx : NatCtx U Γ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    ∃ u, Derives natTheory U .safe Γ A A (.sort u) := by
  induction hctx generalizing i A with
  | nil => cases h
  | cdecl _ hA ih =>
    cases h with
    | zeroC => exact ⟨_, hA.weak natTheory_closed _⟩
    | succ h' =>
      obtain ⟨u, hu⟩ := ih h'
      exact ⟨u, hu.weak natTheory_closed _⟩
  | ldecl _ hA _ ih =>
    cases h with
    | zeroL => exact ⟨_, hA.weak natTheory_closed _⟩
    | succ h' =>
      obtain ⟨u, hu⟩ := ih h'
      exact ⟨u, hu.weak natTheory_closed _⟩

theorem LocalValLookup.toTyLookup {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) : LocalTyLookup Γ i A := by
  induction h with
  | zero => exact .zeroL
  | succ _ ih => exact .succ ih

theorem NatCtx.values {U : Nat} {Γ : List LocalDecl} (hctx : NatCtx U Γ) :
    RevisionProducts.Values natTheory .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend natTheory_closed _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend natTheory_closed _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints natTheory_closed natTheory_signature hv ih).1)

theorem NatCtx.levelScope {U : Nat} {Γ : List LocalDecl} (hctx : NatCtx U Γ) :
    ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction hctx with
  | nil => intro _ hm; cases hm
  | cdecl _ hA ih =>
    have hwf := ((hA.forget (fun _ => natTheory_closed)).levelScope ih).1
    exact List.forall_mem_cons.mpr ⟨hwf, ih⟩
  | ldecl _ _ hv ih =>
    have hwf := (hv.forget (fun _ => natTheory_closed)).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨hwf.2.2, hwf.1⟩, ih⟩

/-- Formation of `natRecType.instL [l]` in any context. -/
theorem natRecType_formed {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    ∃ u, Derives natTheory U .safe Γ (natRecType.instL [l]) (natRecType.instL [l]) (.sort u) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  have hA₁ : Derives natTheory U .safe Γ A₁ A₁ (.sort (.imax (.succ .zero) (.succ l))) :=
    Derives.forallEDF nat_const_typed (Derives.sortDF hl hl rfl)
  have hA₂ : Derives natTheory U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Derives natTheory U .safe (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 natZero_typed
  have hA₃ : Derives natTheory U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃
      (.sort (.imax (.succ .zero) (.imax l l))) := by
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
    exact Derives.forallEDF nat_const_typed (Derives.forallEDF hmn hmsn1)
  have hA₄ : Derives natTheory U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0)))
      (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0)))
      (.sort (.imax (.succ .zero) l)) := by
    have hm3 : Derives natTheory U .safe
        (.cdecl (.const natName []) :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ (.succ .zeroC))))
    have hn0 : Derives natTheory U .safe
        (.cdecl (.const natName []) :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := natTheory) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    exact Derives.forallEDF nat_const_typed (by simpa [Expr.inst] using Derives.appDF hm3 hn0)
  refine ⟨.imax (.imax (.succ .zero) (.succ l)) (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))), ?_⟩
  simpa [natRecType, A₁, A₂, A₃, Expr.instL, VLevel.inst] using
    Derives.forallEDF hA₁ (Derives.forallEDF hA₂ (Derives.forallEDF hA₃ hA₄))

/-- Type-formation validity for `Derives natTheory U .safe` in any `NatCtx`. -/
theorem natValidity {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (h : Derives natTheory U .safe Γ x y A) (hctx : NatCtx U Γ) :
    ∃ u, Derives natTheory U .safe Γ A A (.sort u) := by
  induction h with
  | bvar hv => exact hctx.lookup_formed hv
  | bvarZeta hv => exact hctx.lookup_formed (LocalValLookup.toTyLookup hv)
  | symm _ ih | eta _ ih => exact ih hctx
  | trans _ _ ih₁ _ => exact ih₁ hctx
  | sortDF wf _ _ => exact ⟨_, .sortDF wf wf rfl⟩
  | @constDF Γ c ci ls ls' hit _ _ wfl _ len _ =>
    rcases natTheory_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, .sortDF trivial trivial rfl⟩
    · exact ⟨_, nat_const_typed⟩
    · exact ⟨_, Derives.forallEDF nat_const_typed nat_const_typed⟩
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          rw [natRecInfo_type_eq]
          exact natRecType_formed (wfl l (List.Mem.head _))
  | appDF _ arg ihf _ =>
    obtain ⟨_, hPi⟩ := ihf hctx
    obtain ⟨_, _, hcod⟩ :=
      (RevisionProducts.endpoints natTheory_closed natTheory_signature hPi hctx.values).1 _ _ rfl
    exact ⟨_, hcod.inst_cdecl natTheory_closed (arg.trans arg.symm)⟩
  | lamDF dom _ _ ihb =>
    have hA := dom.trans dom.symm
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, .forallEDF hA hB⟩
  | forallEDF dom body =>
    have hwf :=
      ((Derives.forallEDF dom body).forget (fun _ => natTheory_closed)).levelScope hctx.levelScope
    exact ⟨_, .sortDF hwf.2.2 hwf.2.2 rfl⟩
  | defeqDF hAB _ => exact ⟨_, hAB.symm.trans hAB⟩
  | beta _ ha ihb iha =>
    obtain ⟨_, hA⟩ := iha hctx
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, hB.inst_cdecl natTheory_closed ha⟩
  | proofIrrel hp _ _ => exact ⟨_, hp⟩
  | delta hit _ hval =>
    have hnone := natTheory_no_delta hit
    rw [hval] at hnone
    cases hnone
  | @extra Γ df ls law _ _ _ _ wfls len =>
    rcases natTheory_equations_iff.mp law with rfl | rfl
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          have hl : l.WF U := wfls l (List.Mem.head _)
          obtain ⟨_, hRecTy⟩ := natRecType_formed (U := U) (Γ := Γ) hl
          obtain ⟨⟨w₁, hA₁⟩, _, h1⟩ :=
            (RevisionProducts.endpoints natTheory_closed natTheory_signature hRecTy hctx.values).1 _ _ rfl
          obtain ⟨⟨w₂, hA₂⟩, _, h2⟩ :=
            (RevisionProducts.endpoints natTheory_closed natTheory_signature h1
              (NatCtx.cdecl hctx hA₁).values).1 _ _ rfl
          obtain ⟨⟨w₃, hA₃⟩, _, _⟩ :=
            (RevisionProducts.endpoints natTheory_closed natTheory_signature h2
              (NatCtx.cdecl (NatCtx.cdecl hctx hA₁) hA₂).values).1 _ _ rfl
          have hR : Derives natTheory U .safe
              (.cdecl (.forallE (.const natName [])
                  (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) ::
               .cdecl (.app (.bvar 0) (.const natZeroName [])) ::
               .cdecl (.forallE (.const natName []) (.sort l)) :: Γ)
              (.app (.bvar 2) (.const natZeroName []))
              (.app (.bvar 2) (.const natZeroName [])) (.sort w₂) := by
            simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.instL, VLevel.inst] using
              (hA₂.weak natTheory_closed (.cdecl (.app (.bvar 0) (.const natZeroName [])))).weak
                natTheory_closed (.cdecl (.forallE (.const natName [])
                  (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))))
          refine ⟨.imax w₁ (.imax w₂ (.imax w₃ w₂)), ?_⟩
          simpa [natRecZeroEq, natRecType, Expr.instL, VLevel.inst] using
            Derives.forallEDF hA₁ (Derives.forallEDF hA₂ (Derives.forallEDF hA₃ hR))
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          have hl : l.WF U := wfls l (List.Mem.head _)
          obtain ⟨_, hRecTy⟩ := natRecType_formed (U := U) (Γ := Γ) hl
          obtain ⟨⟨w₁, hA₁⟩, _, h1⟩ :=
            (RevisionProducts.endpoints natTheory_closed natTheory_signature hRecTy hctx.values).1 _ _ rfl
          obtain ⟨⟨w₂, hA₂⟩, _, h2⟩ :=
            (RevisionProducts.endpoints natTheory_closed natTheory_signature h1
              (NatCtx.cdecl hctx hA₁).values).1 _ _ rfl
          obtain ⟨⟨w₃, hA₃⟩, _, _⟩ :=
            (RevisionProducts.endpoints natTheory_closed natTheory_signature h2
              (NatCtx.cdecl (NatCtx.cdecl hctx hA₁) hA₂).values).1 _ _ rfl
          have hR : Derives natTheory U .safe
              (.cdecl (.const natName []) ::
               .cdecl (.forallE (.const natName [])
                 (.forallE (.app (.bvar 2) (.bvar 0))
                   (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) ::
               .cdecl (.app (.bvar 0) (.const natZeroName [])) ::
               .cdecl (.forallE (.const natName []) (.sort l)) :: Γ)
              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 0)))
              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 0))) (.sort l) := by
            let Γ4 : List LocalDecl :=
              .cdecl (.const natName []) ::
              .cdecl (.forallE (.const natName [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) ::
              .cdecl (.app (.bvar 0) (.const natZeroName [])) ::
              .cdecl (.forallE (.const natName []) (.sort l)) :: Γ
            have hm3 : Derives natTheory U .safe Γ4
                (.bvar 3) (.bvar 3) (.forallE (.const natName []) (.sort l)) := by
              have hb := Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := Γ4)
                (.succ (.succ (.succ .zeroC)))
              simpa [Γ4, Expr.lift, Expr.liftN] using hb
            have hn0 : Derives natTheory U .safe Γ4 (.bvar 0) (.bvar 0) (.const natName []) := by
              have hb := Derives.bvar (t := natTheory) (U := U) (safety := .safe) (Γ := Γ4) .zeroC
              simpa [Γ4, Expr.lift, Expr.liftN] using hb
            have hsn : Derives natTheory U .safe Γ4
                (.app (.const natSuccName []) (.bvar 0))
                (.app (.const natSuccName []) (.bvar 0)) (.const natName []) := by
              simpa [Expr.inst] using Derives.appDF natSucc_typed hn0
            simpa [Expr.inst] using Derives.appDF hm3 hsn
          refine ⟨.imax w₁ (.imax w₂ (.imax w₃ (.imax (.succ .zero) l))), ?_⟩
          simpa [natRecSuccEq, natRecType, Expr.instL, VLevel.inst] using
            Derives.forallEDF hA₁ (Derives.forallEDF hA₂
              (Derives.forallEDF hA₃ (Derives.forallEDF nat_const_typed hR)))
  | letDF dom val _ _ _ ihb =>
    have hA := dom.trans dom.symm
    have hv := val.trans val.symm
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA hv)
    exact ⟨_, hB.inst_ldecl natTheory_closed hv⟩
  | zeta val _ ihv ihb =>
    obtain ⟨_, hA⟩ := ihv hctx
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA val)
    exact ⟨_, hB.inst_ldecl natTheory_closed val⟩
  | natLitDF => exact ⟨_, nat_const_typed⟩
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant natTheory_no_proj
  | projBeta grant => exact absurd grant natTheory_no_proj
  | structEta grant => exact absurd grant natTheory_no_eta
  | unique _ _ _ _ ihx _ _ => exact ihx hctx

/-- Single-variable instantiation congruence for types via `lamDF + appDF + beta`. -/
theorem Derives.inst_congr_type {U : Nat} {Γ : List LocalDecl} {A a a' B : Expr} {u v : VLevel}
    (hA : Derives natTheory U .safe Γ A A (.sort u))
    (ha : Derives natTheory U .safe Γ a a' A)
    (hB : Derives natTheory U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives natTheory U .safe Γ (B.inst a) (B.inst a') (.sort v) := by
  have hlam := Derives.lamDF hA hB
  have happ : Derives natTheory U .safe Γ (.app (.lam A B) a) (.app (.lam A B) a') (.sort v) := by
    simpa [Expr.inst] using Derives.appDF hlam ha
  have hb1 : Derives natTheory U .safe Γ (.app (.lam A B) a) (B.inst a) (.sort v) := by
    simpa [Expr.inst] using Derives.beta hB (ha.trans ha.symm)
  have hb2 : Derives natTheory U .safe Γ (.app (.lam A B) a') (B.inst a') (.sort v) := by
    simpa [Expr.inst] using Derives.beta hB (ha.symm.trans ha)
  exact hb1.symm.trans (happ.trans hb2)

/-- Single-variable instantiation congruence for arbitrary terms. -/
theorem Derives.inst_congr {U : Nat} {Γ : List LocalDecl} {A a a' e B : Expr} {u v : VLevel}
    (hA : Derives natTheory U .safe Γ A A (.sort u))
    (ha : Derives natTheory U .safe Γ a a' A)
    (he : Derives natTheory U .safe (.cdecl A :: Γ) e e B)
    (hB : Derives natTheory U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives natTheory U .safe Γ (e.inst a) (e.inst a') (B.inst a) := by
  have hlam := Derives.lamDF hA he
  have happ := Derives.appDF hlam ha
  have hb1 := Derives.beta he (ha.trans ha.symm)
  have hb2 := Derives.defeqDF (Derives.inst_congr_type hA ha hB).symm
    (Derives.beta he (ha.symm.trans ha))
  exact hb1.symm.trans (happ.trans hb2)

private theorem esubst_lift_fun (σ : Subst) (e : Expr) :
    esubst (fun i => (σ i).lift) e = (esubst σ e).lift := by
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]

theorem SubstSelf.weak {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} (d : LocalDecl)
    (S : SubstSelf U Γ₀ σ Γ) :
    SubstSelf U (d :: Γ₀) (fun i => (σ i).lift) Γ where
  bvar h := by
    rw [esubst_lift_fun]
    exact (S.bvar h).weak natTheory_closed d
  bvarZeta h := by
    rw [esubst_lift_fun, esubst_lift_fun]
    exact (S.bvarZeta h).weak natTheory_closed d

/-- Replacing the body of a head `.ldecl` by a convertible value preserves all derivations. -/
theorem Derives.change_ldecl_val {U : Nat} {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives natTheory U .safe Γ v v' A)
    (h : Derives natTheory U .safe (.ldecl A v :: Γ) x y T) :
    Derives natTheory U .safe (.ldecl A v' :: Γ) x y T := by
  have S : SubstSelf U (.ldecl A v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb
      rw [esubst_id]
      cases hb with
      | zeroL => exact .bvar .zeroL
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak natTheory_closed (.ldecl A v')
    bvarZeta := by
      intro i w B hv
      rw [esubst_id, esubst_id]
      cases hv with
      | zero => exact (Derives.bvarZeta .zero).trans (hvv'.symm.weak natTheory_closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak natTheory_closed (.ldecl A v')
  }
  simpa [esubst_id] using NatWeakHead.Derives.subst_self h S

/-- Simultaneous convertible substitutions `Γ₀ ⊢ σ ≡ σ' : Γ` for `natTheory`. -/
inductive SubstEq (U : Nat) : List LocalDecl → Subst → Subst → List LocalDecl → Prop where
  | id {Γ₀} :
      NatCtx U Γ₀ →
      SubstEq U Γ₀ Subst.id Subst.id Γ₀
  | weak {Γ₀ Γ σ σ'} (d : LocalDecl) :
      SubstEq U Γ₀ σ σ' Γ →
      SubstEq U (d :: Γ₀) (fun i => (σ i).lift) (fun i => (σ' i).lift) Γ
  | cons_cdecl {Γ₀ Γ σ σ' A a a' u} :
      SubstEq U Γ₀ σ σ' Γ →
      Derives natTheory U .safe Γ A A (.sort u) →
      Derives natTheory U .safe Γ₀ a a' (esubst σ A) →
      SubstEq U Γ₀ (σ.cons a) (σ'.cons a') (.cdecl A :: Γ)
  | cons_ldecl {Γ₀ Γ σ σ' A v v₁ v₂ u} :
      SubstEq U Γ₀ σ σ' Γ →
      Derives natTheory U .safe Γ A A (.sort u) →
      Derives natTheory U .safe Γ v v₁ A →
      Derives natTheory U .safe Γ v v₂ A →
      SubstEq U Γ₀ (σ.cons (esubst σ v₁)) (σ'.cons (esubst σ' v₂)) (.ldecl A v :: Γ)

/-- Simultaneous substitution congruence for `Derives natTheory U .safe`. -/
theorem SubstEq.sound {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    (W : SubstEq U Γ₀ σ σ' Γ) :
    NatCtx U Γ ∧
    SubstSelf U Γ₀ σ Γ ∧
    SubstSelf U Γ₀ σ' Γ ∧
    ∀ {e₁ e₂ T : Expr}, Derives natTheory U .safe Γ e₁ e₂ T →
      Derives natTheory U .safe Γ₀ (esubst σ e₁) (esubst σ' e₂) (esubst σ T) := by
  induction W with
  | id hctx =>
    refine ⟨hctx, SubstSelf.id, SubstSelf.id, fun h => ?_⟩
    simpa [esubst_id] using h
  | weak d _ ih =>
    obtain ⟨hctx, Sl, Sr, hsub⟩ := ih
    refine ⟨hctx, SubstSelf.weak d Sl, SubstSelf.weak d Sr, fun h => ?_⟩
    rw [esubst_lift_fun, esubst_lift_fun, esubst_lift_fun]
    exact (hsub h).weak natTheory_closed d
  | @cons_cdecl Γ₀ Γ σ σ' A a a' u _ hA ha ih =>
    obtain ⟨hctx, Sl, Sr, hsub⟩ := ih
    have hctx' : NatCtx U (.cdecl A :: Γ) := .cdecl hctx hA
    have hA_eq : Derives natTheory U .safe Γ₀ (esubst σ A) (esubst σ' A) (.sort u) := hsub hA
    have Sl' : SubstSelf U Γ₀ (σ.cons a) (.cdecl A :: Γ) := Sl.cons_cdecl (ha.trans ha.symm)
    have Sr' : SubstSelf U Γ₀ (σ'.cons a') (.cdecl A :: Γ) :=
      Sr.cons_cdecl (Derives.defeqDF hA_eq (ha.symm.trans ha))
    refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
    obtain ⟨v, hT⟩ := natValidity h hctx'
    have h1 : Derives natTheory U .safe Γ₀ (esubst (σ.cons a) e₁) (esubst (σ.cons a) e₂)
        (esubst (σ.cons a) T) := NatWeakHead.Derives.subst_self h Sl'
    have he₂_l : Derives natTheory U .safe (.cdecl (esubst σ A) :: Γ₀)
        (esubst σ.lift e₂) (esubst σ.lift e₂) (esubst σ.lift T) :=
      NatWeakHead.Derives.subst_self (h.symm.trans h) Sl.lift_cdecl
    have he₂_r : Derives natTheory U .safe (.cdecl (esubst σ' A) :: Γ₀)
        (esubst σ'.lift e₂) (esubst σ'.lift e₂) (esubst σ'.lift T) :=
      NatWeakHead.Derives.subst_self (h.symm.trans h) Sr.lift_cdecl
    have hT_l : Derives natTheory U .safe (.cdecl (esubst σ A) :: Γ₀)
        (esubst σ.lift T) (esubst σ.lift T) (.sort v) :=
      NatWeakHead.Derives.subst_self hT Sl.lift_cdecl
    have hT_r : Derives natTheory U .safe (.cdecl (esubst σ' A) :: Γ₀)
        (esubst σ'.lift T) (esubst σ'.lift T) (.sort v) :=
      NatWeakHead.Derives.subst_self hT Sr.lift_cdecl
    have h2 : Derives natTheory U .safe Γ₀ (esubst (σ.cons a) e₂) (esubst (σ.cons a') e₂)
        (esubst (σ.cons a) T) := by
      rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
      exact Derives.inst_congr (hA_eq.trans hA_eq.symm) ha he₂_l hT_l
    have hT_a_a' : Derives natTheory U .safe Γ₀
        ((esubst σ.lift T).inst a) ((esubst σ.lift T).inst a') (.sort v) :=
      Derives.inst_congr_type (hA_eq.trans hA_eq.symm) ha hT_l
    have ha'_l : Derives natTheory U .safe Γ₀ a' a' (esubst σ A) := ha.symm.trans ha
    have ha'_r : Derives natTheory U .safe Γ₀ a' a' (esubst σ' A) := Derives.defeqDF hA_eq ha'_l
    have hT_lam : Derives natTheory U .safe Γ₀
        (.lam (esubst σ A) (esubst σ.lift T)) (.lam (esubst σ' A) (esubst σ'.lift T))
        (.forallE (esubst σ A) (.sort v)) :=
      hsub (Derives.lamDF hA hT)
    have hT_a'_eq : Derives natTheory U .safe Γ₀
        ((esubst σ.lift T).inst a') ((esubst σ'.lift T).inst a') (.sort v) := by
      have happ : Derives natTheory U .safe Γ₀
          (.app (.lam (esubst σ A) (esubst σ.lift T)) a')
          (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') (.sort v) := by
        simpa [Expr.inst] using Derives.appDF hT_lam ha'_l
      have hbL : Derives natTheory U .safe Γ₀
          (.app (.lam (esubst σ A) (esubst σ.lift T)) a') ((esubst σ.lift T).inst a') (.sort v) := by
        simpa [Expr.inst] using Derives.beta hT_l ha'_l
      have hbR : Derives natTheory U .safe Γ₀
          (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') ((esubst σ'.lift T).inst a') (.sort v) := by
        simpa [Expr.inst] using Derives.beta hT_r ha'_r
      exact hbL.symm.trans (happ.trans hbR)
    have he_lam : Derives natTheory U .safe Γ₀
        (.lam (esubst σ A) (esubst σ.lift e₂)) (.lam (esubst σ' A) (esubst σ'.lift e₂))
        (.forallE (esubst σ A) (esubst σ.lift T)) :=
      hsub (Derives.lamDF hA (h.symm.trans h))
    have h3 : Derives natTheory U .safe Γ₀ (esubst (σ.cons a') e₂) (esubst (σ'.cons a') e₂)
        (esubst (σ.cons a) T) := by
      rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
      have happ := Derives.appDF he_lam ha'_l
      have hbL := Derives.beta he₂_l ha'_l
      have hbR := Derives.defeqDF hT_a'_eq.symm (Derives.beta he₂_r ha'_r)
      exact Derives.defeqDF hT_a_a'.symm (hbL.symm.trans (happ.trans hbR))
    exact h1.trans (h2.trans h3)
  | @cons_ldecl Γ₀ Γ σ σ' A v v₁ v₂ u _ hA hv₁ hv₂ ih =>
    obtain ⟨hctx, Sl, Sr, hsub⟩ := ih
    have hv : Derives natTheory U .safe Γ v v A := hv₁.trans hv₁.symm
    have hctx' : NatCtx U (.ldecl A v :: Γ) := .ldecl hctx hA hv
    have Sl' : SubstSelf U Γ₀ (σ.cons (esubst σ v₁)) (.ldecl A v :: Γ) :=
      Sl.cons_ldecl (NatWeakHead.Derives.subst_self hv₁.symm Sl)
    have Sr' : SubstSelf U Γ₀ (σ'.cons (esubst σ' v₂)) (.ldecl A v :: Γ) :=
      Sr.cons_ldecl (NatWeakHead.Derives.subst_self hv₂.symm Sr)
    refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
    obtain ⟨w, hT⟩ := natValidity h hctx'
    have hletL : Derives natTheory U .safe Γ (.letE A v e₁) (.letE A v₁ e₁) (T.inst v) :=
      Derives.letDF hA hv₁ (h.trans h.symm)
    have hletR : Derives natTheory U .safe Γ (.letE A v e₁) (.letE A v₂ e₂) (T.inst v) :=
      Derives.letDF hA hv₂ h
    have hlet_sub : Derives natTheory U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v₁) (esubst σ.lift e₁))
        (.letE (esubst σ' A) (esubst σ' v₂) (esubst σ'.lift e₂))
        (esubst σ (T.inst v)) := hsub (hletL.symm.trans hletR)
    have hT_v_v₁ : Derives natTheory U .safe Γ (T.inst v) (T.inst v₁) (.sort w) := by
      have hl : Derives natTheory U .safe Γ (.letE A v T) (.letE A v₁ T) (.sort w) := by
        simpa [Expr.inst] using Derives.letDF hA hv₁ hT
      have hz1 : Derives natTheory U .safe Γ (.letE A v T) (T.inst v) (.sort w) := by
        simpa [Expr.inst] using Derives.zeta hv hT
      have hz2 : Derives natTheory U .safe Γ (.letE A v₁ T) (T.inst v₁) (.sort w) := by
        simpa [Expr.inst] using Derives.zeta (hv₁.symm.trans hv₁) (Derives.change_ldecl_val hv₁ hT)
      exact hz1.symm.trans (hl.trans hz2)
    have hT_v_v₂ : Derives natTheory U .safe Γ₀ (esubst σ (T.inst v)) (esubst σ' (T.inst v₂)) (.sort w) := by
      have hl : Derives natTheory U .safe Γ₀
          (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
          (.letE (esubst σ' A) (esubst σ' v₂) (esubst σ'.lift T)) (.sort w) := by
        simpa [esubst, Expr.inst] using hsub (Derives.letDF hA hv₂ hT)
      have hz1 : Derives natTheory U .safe Γ₀
          (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T)) (esubst σ (T.inst v)) (.sort w) := by
        simpa [esubst, Expr.inst] using NatWeakHead.Derives.subst_self (Derives.zeta hv hT) Sl
      have hz2 : Derives natTheory U .safe Γ₀
          (.letE (esubst σ' A) (esubst σ' v₂) (esubst σ'.lift T)) (esubst σ' (T.inst v₂)) (.sort w) := by
        simpa [esubst, Expr.inst] using
          NatWeakHead.Derives.subst_self
            (Derives.zeta (hv₂.symm.trans hv₂) (Derives.change_ldecl_val hv₂ hT)) Sr
      exact hz1.symm.trans (hl.trans hz2)
    have hzL : Derives natTheory U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v₁) (esubst σ.lift e₁))
        (esubst (σ.cons (esubst σ v₁)) e₁) (esubst σ (T.inst v₁)) := by
      rw [← inst_lift_cons, esubst_inst]
      exact Derives.zeta (NatWeakHead.Derives.subst_self (hv₁.symm.trans hv₁) Sl)
        (NatWeakHead.Derives.subst_self (Derives.change_ldecl_val hv₁ (h.trans h.symm)) Sl.lift_ldecl)
    have hzR : Derives natTheory U .safe Γ₀
        (.letE (esubst σ' A) (esubst σ' v₂) (esubst σ'.lift e₂))
        (esubst (σ'.cons (esubst σ' v₂)) e₂) (esubst σ' (T.inst v₂)) := by
      rw [← inst_lift_cons, esubst_inst]
      exact Derives.zeta (NatWeakHead.Derives.subst_self (hv₂.symm.trans hv₂) Sr)
        (NatWeakHead.Derives.subst_self (Derives.change_ldecl_val hv₂ (h.symm.trans h)) Sr.lift_ldecl)
    have hzL' := Derives.defeqDF (NatWeakHead.Derives.subst_self hT_v_v₁.symm Sl) hzL
    have hzR' := Derives.defeqDF hT_v_v₂.symm hzR
    have hres := hzL'.symm.trans (hlet_sub.trans hzR')
    have hT_eq : esubst (σ.cons (esubst σ v₁)) T = esubst σ (T.inst v₁) := by
      rw [← inst_lift_cons, esubst_inst]
    rw [hT_eq]
    exact Derives.defeqDF (NatWeakHead.Derives.subst_self hT_v_v₁ Sl) hres

theorem Derives.subst_eq {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {e₁ e₂ T : Expr}
    (W : SubstEq U Γ₀ σ σ' Γ) (h : Derives natTheory U .safe Γ e₁ e₂ T) :
    Derives natTheory U .safe Γ₀ (esubst σ e₁) (esubst σ' e₂) (esubst σ T) :=
  W.sound.2.2.2 h

theorem SubstEq.lift_cdecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A : Expr} {u : VLevel}
    (W : SubstEq U Γ₀ σ σ' Γ) (hA : Derives natTheory U .safe Γ A A (.sort u)) :
    SubstEq U (.cdecl (esubst σ A) :: Γ₀) σ.lift σ'.lift (.cdecl A :: Γ) := by
  have h1 : σ.lift = Subst.cons (fun i => (σ i).lift) (.bvar 0) := by
    funext i; cases i <;> rfl
  have h2 : σ'.lift = Subst.cons (fun i => (σ' i).lift) (.bvar 0) := by
    funext i; cases i <;> rfl
  rw [h1, h2]
  refine SubstEq.cons_cdecl (W.weak (.cdecl (esubst σ A))) hA ?_
  rw [esubst_lift_fun]
  exact Derives.bvar .zeroC

/-! ## 2. Structural `let` / literal erasure `zetaErase` and context unfolding `stripExpr` -/

/-- Full Peano expansion of a natural-number literal. -/
def natToPeano : Nat → Expr
  | 0 => .const natZeroName []
  | k + 1 => .app (.const natSuccName []) (natToPeano k)

theorem natToPeano_closed (n : Nat) (k : Nat) : (natToPeano n).ClosedN k := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨trivial, ih⟩

/-- Structurally erase `letE` and `natVal` literals on `Spec.Expr`. -/
def zetaErase : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (zetaErase f) (zetaErase a)
  | .lam A b => .lam (zetaErase A) (zetaErase b)
  | .forallE A B => .forallE (zetaErase A) (zetaErase B)
  | .letE _ v b => (zetaErase b).inst (zetaErase v)
  | .lit (.natVal n) => natToPeano n
  | .lit (.strVal s) => .lit (.strVal s)
  | .proj n i e => .proj n i (zetaErase e)

theorem zetaErase_natLitToConstructor (n : Nat) :
    zetaErase (natLitToConstructor n) = natToPeano n := by
  cases n <;> rfl

theorem zetaErase_liftN (e : Expr) (n k : Nat) :
    zetaErase (e.liftN n k) = (zetaErase e).liftN n k := by
  induction e generalizing k with
  | bvar i =>
    simp [Expr.liftN, Lean4Lean.liftVar, zetaErase]
  | sort | const => rfl
  | app _ _ ihf iha => simp [Expr.liftN, zetaErase, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.liftN, zetaErase, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.liftN, zetaErase, ihA, ihB]
  | letE _ _ _ _ ihv ihb =>
    simp [Expr.liftN, zetaErase, ihv, ihb, Expr.liftN_inst_zero]
  | lit l =>
    cases l with
    | natVal m =>
      simp only [Expr.liftN, zetaErase]
      exact ((natToPeano_closed m 0).liftN_eq (Nat.zero_le _)).symm
    | strVal _ => rfl
  | proj _ _ _ ihe => simp [Expr.liftN, zetaErase, ihe]

theorem zetaErase_lift (e : Expr) : zetaErase e.lift = (zetaErase e).lift :=
  zetaErase_liftN e 1 0

theorem zetaErase_inst (e a : Expr) (k : Nat) :
    zetaErase (e.inst a k) = (zetaErase e).inst (zetaErase a) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [Expr.inst, Expr.instVar, zetaErase]
    split
    · rfl
    · split
      · exact zetaErase_liftN a k 0
      · rfl
  | sort | const => rfl
  | app _ _ ihf iha => simp [Expr.inst, zetaErase, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.inst, zetaErase, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.inst, zetaErase, ihA, ihB]
  | letE _ _ _ _ ihv ihb =>
    simp [Expr.inst, zetaErase, ihv, ihb, Expr.inst_inst_zero]
  | lit l =>
    cases l with
    | natVal m =>
      simp only [Expr.inst, zetaErase]
      exact ((natToPeano_closed m 0).inst_eq (Nat.zero_le _)).symm
    | strVal _ => rfl
  | proj _ _ _ ihe => simp [Expr.inst, zetaErase, ihe]

theorem zetaErase_instL (e : Expr) (ls : List VLevel) :
    zetaErase (e.instL ls) = (zetaErase e).instL ls := by
  induction e with
  | bvar | sort | const => rfl
  | app _ _ ihf iha => simp [Expr.instL, zetaErase, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.instL, zetaErase, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.instL, zetaErase, ihA, ihB]
  | letE _ _ _ _ ihv ihb => simp [Expr.instL, zetaErase, ihv, ihb, Expr.instL_inst]
  | lit l =>
    cases l with
    | natVal m =>
      induction m with
      | zero => rfl
      | succ _ ih => simp [Expr.instL, zetaErase, natToPeano] at ih ⊢; exact ih
    | strVal _ => rfl
  | proj _ _ _ ihe => simp [Expr.instL, zetaErase, ihe]

theorem zetaErase_esubst (e : Expr) (σ : Subst) :
    zetaErase (esubst σ e) = esubst (fun i => zetaErase (σ i)) (zetaErase e) := by
  induction e generalizing σ with
  | bvar | sort | const => rfl
  | app _ _ ihf iha => simp [esubst, zetaErase, ihf, iha]
  | lam _ _ ihA ihb =>
    simp only [esubst, zetaErase, ihA]
    congr 1
    rw [ihb]
    apply esubst_congr
    intro i; cases i with
    | zero => rfl
    | succ j => exact zetaErase_lift (σ j)
  | forallE _ _ ihA ihB =>
    simp only [esubst, zetaErase, ihA]
    congr 1
    rw [ihB]
    apply esubst_congr
    intro i; cases i with
    | zero => rfl
    | succ j => exact zetaErase_lift (σ j)
  | letE _ _ _ _ ihv ihb =>
    simp only [esubst, zetaErase, ihv, esubst_inst]
    congr 1
    rw [ihb]
    apply esubst_congr
    intro i; cases i with
    | zero => rfl
    | succ j => exact zetaErase_lift (σ j)
  | lit l =>
    cases l with
    | natVal m =>
      simp only [esubst, zetaErase]
      exact (closedN_esubst_zero (natToPeano_closed m 0) _).symm
    | strVal _ => rfl
  | proj _ _ _ ihe => simp [esubst, zetaErase, ihe]

theorem closedN_zetaErase {e : Expr} {k : Nat} (hc : e.ClosedN k) : (zetaErase e).ClosedN k := by
  induction e generalizing k with
  | bvar => exact hc
  | sort | const => trivial
  | app _ _ ihf iha => exact ⟨ihf hc.1, iha hc.2⟩
  | lam _ _ ihA ihb => exact ⟨ihA hc.1, ihb hc.2⟩
  | forallE _ _ ihA ihB => exact ⟨ihA hc.1, ihB hc.2⟩
  | letE _ _ _ _ ihv ihb =>
    simpa [zetaErase, Nat.zero_add] using Expr.ClosedN.inst (k := 0) (n := k) (ihb hc.2.2) (ihv hc.2.1)
  | lit l =>
    cases l with
    | natVal m => exact natToPeano_closed m k
    | strVal _ => trivial
  | proj _ _ _ ihe => exact ihe hc

/-- Simultaneous substitution unfolding all `.ldecl` entries in `Γ` (after `zetaErase`). -/
def stripSubst : List LocalDecl → Subst
  | [] => Subst.id
  | .cdecl _ :: Γ => (stripSubst Γ).lift
  | .ldecl _ v :: Γ => (stripSubst Γ).cons (esubst (stripSubst Γ) (zetaErase v))

/-- Unfold all `.ldecl` entries of `Γ` and erase `letE`/`natVal` in `e`. -/
def stripExpr (Γ : List LocalDecl) (e : Expr) : Expr :=
  esubst (stripSubst Γ) (zetaErase e)

@[simp] theorem stripExpr_nil (e : Expr) : stripExpr [] e = zetaErase e := by
  simp [stripExpr, stripSubst, esubst_id]

@[simp] theorem stripExpr_sort (Γ : List LocalDecl) (l : VLevel) :
    stripExpr Γ (.sort l) = .sort l := rfl

@[simp] theorem stripExpr_const (Γ : List LocalDecl) (c : Name) (ls : List VLevel) :
    stripExpr Γ (.const c ls) = .const c ls := rfl

@[simp] theorem stripExpr_app (Γ : List LocalDecl) (f a : Expr) :
    stripExpr Γ (.app f a) = .app (stripExpr Γ f) (stripExpr Γ a) := rfl

@[simp] theorem stripExpr_lam (Γ : List LocalDecl) (A b : Expr) :
    stripExpr Γ (.lam A b) = .lam (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) b) := rfl

@[simp] theorem stripExpr_forallE (Γ : List LocalDecl) (A B : Expr) :
    stripExpr Γ (.forallE A B) = .forallE (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) B) := rfl

@[simp] theorem stripExpr_letE (Γ : List LocalDecl) (A v b : Expr) :
    stripExpr Γ (.letE A v b) = stripExpr (.ldecl A v :: Γ) b := by
  simp only [stripExpr, stripSubst, zetaErase, esubst_inst, inst_lift_cons]

@[simp] theorem stripExpr_natLit (Γ : List LocalDecl) (n : Nat) :
    stripExpr Γ (.lit (.natVal n)) = natToPeano n := by
  simp only [stripExpr, zetaErase]
  exact closedN_esubst_zero (natToPeano_closed n 0) _

theorem stripExpr_natLitToConstructor (Γ : List LocalDecl) (n : Nat) :
    stripExpr Γ (natLitToConstructor n) = natToPeano n := by
  simp only [stripExpr, zetaErase_natLitToConstructor]
  exact closedN_esubst_zero (natToPeano_closed n 0) _

theorem stripExpr_inst_cdecl (Γ : List LocalDecl) (A b a : Expr) :
    stripExpr Γ (b.inst a) = (stripExpr (.cdecl A :: Γ) b).inst (stripExpr Γ a) := by
  simp only [stripExpr, stripSubst, zetaErase_inst, esubst_inst]

theorem stripExpr_inst_ldecl (Γ : List LocalDecl) (A v b : Expr) :
    stripExpr (.ldecl A v :: Γ) b = stripExpr Γ (b.inst v) := by
  simp only [stripExpr, stripSubst, zetaErase_inst, esubst_inst, inst_lift_cons]

theorem stripExpr_lift_cdecl (Γ : List LocalDecl) (A e : Expr) :
    stripExpr (.cdecl A :: Γ) e.lift = (stripExpr Γ e).lift := by
  simp only [stripExpr, stripSubst, zetaErase_lift, lift_esubst]

theorem stripExpr_lift_ldecl (Γ : List LocalDecl) (A v e : Expr) :
    stripExpr (.ldecl A v :: Γ) e.lift = stripExpr Γ e := by
  simp only [stripExpr, stripSubst, zetaErase_lift, lift_esubst_cons]

theorem stripExpr_bvar_zero_cdecl (Γ : List LocalDecl) (A : Expr) :
    stripExpr (.cdecl A :: Γ) (.bvar 0) = .bvar 0 := rfl

theorem stripExpr_bvar_zero_ldecl (Γ : List LocalDecl) (A v : Expr) :
    stripExpr (.ldecl A v :: Γ) (.bvar 0) = stripExpr Γ v := rfl

theorem stripExpr_bvar_succ_cdecl (Γ : List LocalDecl) (A : Expr) (i : Nat) :
    stripExpr (.cdecl A :: Γ) (.bvar (i + 1)) = (stripExpr Γ (.bvar i)).lift := rfl

theorem stripExpr_bvar_succ_ldecl (Γ : List LocalDecl) (A v : Expr) (i : Nat) :
    stripExpr (.ldecl A v :: Γ) (.bvar (i + 1)) = stripExpr Γ (.bvar i) := rfl

theorem stripExpr_bvarZeta {Γ : List LocalDecl} {i : Nat} {val ty : Expr}
    (h : LocalValLookup Γ i val ty) :
    stripExpr Γ (.bvar i) = stripExpr Γ val := by
  induction h with
  | zero => rw [stripExpr_bvar_zero_ldecl, stripExpr_lift_ldecl]
  | @succ d Γ' i val ty _ ih =>
    cases d with
    | cdecl A => rw [stripExpr_bvar_succ_cdecl, stripExpr_lift_cdecl, ih]
    | ldecl A v => rw [stripExpr_bvar_succ_ldecl, stripExpr_lift_ldecl, ih]

theorem stripExpr_closed {Γ : List LocalDecl} {e : Expr} (hc : e.ClosedN 0) :
    stripExpr Γ e = zetaErase e :=
  closedN_esubst_zero (closedN_zetaErase hc) _

/-! ## 3. Finite shape lattice `Shape`, `WShape`, `WShapeFun`, and `TShape` -/

/-- Level-0 finite shapes: bottom, universe sort (Prop vs Type), and `Nat`. -/
inductive Shape0 where
  | bot
  | sort (rel : Bool)
  | nat
  deriving DecidableEq

/-- Inductive step for finite shapes, adding `Nat.zero`, `Nat.succ`, Pi, and lambda graphs. -/
inductive ShapeS (α : Type) where
  | bot
  | sort (rel : Bool)
  | nat
  | zero
  | succ (k : α)
  | forallE (dom : α) (cod : List (α × α))
  | lam (body : List (α × α))
  deriving DecidableEq

/-- Stratified finite shapes at rank `n`. -/
def Shape : Nat → Type
  | 0 => Shape0
  | n + 1 => ShapeS (Shape n)

/-- Finite monotone function graph at rank `n`. -/
abbrev ShapeFun (n : Nat) := List (Shape n × Shape n)

instance Shape.decidableEq : ∀ {n}, DecidableEq (Shape n)
  | 0 => inferInstanceAs (DecidableEq Shape0)
  | n + 1 => @instDecidableEqShapeS (Shape n) Shape.decidableEq

def Shape.bot : ∀ {n}, Shape n
  | 0 => Shape0.bot
  | _ + 1 => ShapeS.bot

def Shape.sort : ∀ {n}, Bool → Shape n
  | 0, r => Shape0.sort r
  | _ + 1, r => ShapeS.sort r

def Shape.nat : ∀ {n}, Shape n
  | 0 => Shape0.nat
  | _ + 1 => ShapeS.nat

abbrev Shape.type {n : Nat} : Shape n := .sort true

def ShapeFun.bot {n : Nat} : ShapeFun n := [(.bot, .bot)]

/-- Preorder on finite function graphs. -/
def ShapeFun.le {α : Type} (le : α → α → Bool) (f g : List (α × α)) : Bool :=
  f.all fun p => g.any fun q => le q.1 p.1 && le p.2 q.2

/-- Compatibility on finite function graphs. -/
def ShapeFun.compat {α : Type} (compat : α → α → Bool) (f g : List (α × α)) : Bool :=
  f.all fun p => g.all fun q => !compat p.1 q.1 || compat p.2 q.2

/-- Decidable preorder on `Shape n`. -/
def Shape.le : ∀ {n}, Shape n → Shape n → Bool
  | 0, .bot, _ => true
  | 0, .sort r₁, .sort r₂ => r₁ == r₂
  | 0, .nat, .nat => true
  | 0, _, _ => false
  | _ + 1, .bot, _ => true
  | _ + 1, .sort r₁, .sort r₂ => r₁ == r₂
  | _ + 1, .nat, .nat => true
  | _ + 1, .zero, .zero => true
  | _ + 1, .succ k₁, .succ k₂ => Shape.le k₁ k₂
  | _ + 1, .forallE a₁ f₁, .forallE a₂ f₂ => Shape.le a₁ a₂ && ShapeFun.le Shape.le f₁ f₂
  | _ + 1, .lam f₁, .lam f₂ => ShapeFun.le Shape.le f₁ f₂
  | _ + 1, _, _ => false

/-- Decidable compatibility on `Shape n`. -/
def Shape.compat : ∀ {n}, Shape n → Shape n → Bool
  | 0, .bot, _ => true
  | 0, _, .bot => true
  | 0, .sort r₁, .sort r₂ => r₁ == r₂
  | 0, .nat, .nat => true
  | 0, _, _ => false
  | _ + 1, .bot, _ => true
  | _ + 1, _, .bot => true
  | _ + 1, .sort r₁, .sort r₂ => r₁ == r₂
  | _ + 1, .nat, .nat => true
  | _ + 1, .zero, .zero => true
  | _ + 1, .succ k₁, .succ k₂ => Shape.compat k₁ k₂
  | _ + 1, .forallE a₁ f₁, .forallE a₂ f₂ => Shape.compat a₁ a₂ && ShapeFun.compat Shape.compat f₁ f₂
  | _ + 1, .lam f₁, .lam f₂ => ShapeFun.compat Shape.compat f₁ f₂
  | _ + 1, _, _ => false

instance {n : Nat} : LE (Shape n) := ⟨fun x y => Shape.le x y = true⟩
instance {n : Nat} (x y : Shape n) : Decidable (x ≤ y) := inferInstanceAs (Decidable (Shape.le x y = true))

def Shape.Compat {n : Nat} (x y : Shape n) : Prop := Shape.compat x y = true
instance {n : Nat} (x y : Shape n) : Decidable (x.Compat y) :=
  inferInstanceAs (Decidable (Shape.compat x y = true))

def ShapeFun.LE {n : Nat} (f g : ShapeFun n) : Prop := ShapeFun.le Shape.le f g = true
instance {n : Nat} : LE (ShapeFun n) := ⟨ShapeFun.LE⟩
instance {n : Nat} (f g : ShapeFun n) : Decidable (f ≤ g) :=
  inferInstanceAs (Decidable (ShapeFun.le Shape.le f g = true))

def ShapeFun.Compat {n : Nat} (f g : ShapeFun n) : Prop := ShapeFun.compat Shape.compat f g = true
instance {n : Nat} (f g : ShapeFun n) : Decidable (f.Compat g) :=
  inferInstanceAs (Decidable (ShapeFun.compat Shape.compat f g = true))

theorem ShapeFun.LE.iff {n : Nat} {f g : ShapeFun n} :
    f ≤ g ↔ ∀ x y, (x, y) ∈ f → ∃ x' y', (x', y') ∈ g ∧ x' ≤ x ∧ y ≤ y' := by
  simp only [LE.le, ShapeFun.LE, ShapeFun.le, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, Prod.forall, Prod.exists]

theorem ShapeFun.Compat.iff {n : Nat} {f g : ShapeFun n} :
    f.Compat g ↔ ∀ x y, (x, y) ∈ f → ∀ x' y', (x', y') ∈ g → x.Compat x' → y.Compat y' := by
  simp only [ShapeFun.Compat, ShapeFun.compat, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Prod.forall]
  constructor
  · intro h x y h1 x' y' h2 hc
    rcases h x y h1 x' y' h2 with hno | hy
    · exact absurd hc (by simp [Shape.Compat, hno])
    · exact hy
  · intro h x y h1 x' y' h2
    by_cases hc : x.Compat x'
    · exact Or.inr (h x y h1 x' y' h2 hc)
    · exact Or.inl (Bool.eq_false_iff.mpr hc)

theorem Shape.bot_le {n : Nat} {x : Shape n} : Shape.bot ≤ x := by
  cases n <;> rfl

theorem Shape.le_bot {n : Nat} {x : Shape n} : x ≤ Shape.bot ↔ x = Shape.bot := by
  cases n with
  | zero =>
    cases x <;> simp [LE.le, Shape.le, Shape.bot]
    exact rfl
  | succ _ =>
    cases x <;> simp [LE.le, Shape.le, Shape.bot]
    exact rfl

theorem Shape.Compat.bot_l {n : Nat} {x : Shape n} : Shape.Compat .bot x := by
  cases n <;> rfl

theorem Shape.Compat.bot_r {n : Nat} {x : Shape n} : Shape.Compat x .bot := by
  cases n <;> cases x <;> rfl

theorem Shape.le_refl {n : Nat} (x : Shape n) : x ≤ x := by
  induction n with
  | zero => cases x <;> simp [LE.le, Shape.le]
  | succ k ih =>
    cases x with
    | bot | sort | nat | zero => simp [LE.le, Shape.le]
    | succ a => exact ih a
    | forallE a f =>
      simp only [LE.le, Shape.le, Bool.and_eq_true]
      exact ⟨ih a, ShapeFun.LE.iff.2 fun x y hm => ⟨x, y, hm, ih x, ih y⟩⟩
    | lam f =>
      exact ShapeFun.LE.iff.2 fun x y hm => ⟨x, y, hm, ih x, ih y⟩

theorem ShapeFun.le_refl {n : Nat} (f : ShapeFun n) : f ≤ f :=
  ShapeFun.LE.iff.2 fun x y hm => ⟨x, y, hm, Shape.le_refl x, Shape.le_refl y⟩

theorem Shape.le_trans {n : Nat} {x y z : Shape n} (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z := by
  induction n with
  | zero => cases x <;> cases y <;> cases z <;> simp_all [LE.le, Shape.le]
  | succ k ih =>
    cases x <;> cases y <;> cases z <;> simp [LE.le, Shape.le] at h₁ h₂ ⊢
    · exact h₁.trans h₂
    · exact ih h₁ h₂
    · refine ⟨ih h₁.1 h₂.1, ShapeFun.LE.iff.2 fun a b hm => ?_⟩
      obtain ⟨a₁, b₁, hm₁, la₁, lb₁⟩ := ShapeFun.LE.iff.1 h₁.2 a b hm
      obtain ⟨a₂, b₂, hm₂, la₂, lb₂⟩ := ShapeFun.LE.iff.1 h₂.2 a₁ b₁ hm₁
      exact ⟨a₂, b₂, hm₂, ih la₂ la₁, ih lb₁ lb₂⟩
    · refine ShapeFun.LE.iff.2 fun a b hm => ?_
      obtain ⟨a₁, b₁, hm₁, la₁, lb₁⟩ := ShapeFun.LE.iff.1 h₁ a b hm
      obtain ⟨a₂, b₂, hm₂, la₂, lb₂⟩ := ShapeFun.LE.iff.1 h₂ a₁ b₁ hm₁
      exact ⟨a₂, b₂, hm₂, ih la₂ la₁, ih lb₁ lb₂⟩

theorem ShapeFun.le_trans {n : Nat} {f g h : ShapeFun n} (h₁ : f ≤ g) (h₂ : g ≤ h) : f ≤ h :=
  ShapeFun.LE.iff.2 fun a b hm => by
    obtain ⟨a₁, b₁, hm₁, la₁, lb₁⟩ := ShapeFun.LE.iff.1 h₁ a b hm
    obtain ⟨a₂, b₂, hm₂, la₂, lb₂⟩ := ShapeFun.LE.iff.1 h₂ a₁ b₁ hm₁
    exact ⟨a₂, b₂, hm₂, Shape.le_trans la₂ la₁, Shape.le_trans lb₁ lb₂⟩

theorem Shape.Compat.symm {n : Nat} {x y : Shape n} (h : x.Compat y) : y.Compat x := by
  induction n with
  | zero => cases x <;> cases y <;> simp_all [Shape.Compat, Shape.compat]
  | succ k ih =>
    cases x <;> cases y <;> simp [Shape.Compat, Shape.compat] at h ⊢
    · exact h.symm
    · exact ih h
    · refine ⟨ih h.1, ShapeFun.Compat.iff.2 fun a b h1 a' b' h2 hc => ?_⟩
      exact ih (ShapeFun.Compat.iff.1 h.2 a' b' h2 a b h1 (ih hc))
    · refine ShapeFun.Compat.iff.2 fun a b h1 a' b' h2 hc => ?_
      exact ih (ShapeFun.Compat.iff.1 h a' b' h2 a b h1 (ih hc))

theorem ShapeFun.Compat.symm {n : Nat} {f g : ShapeFun n} (h : f.Compat g) : g.Compat f :=
  ShapeFun.Compat.iff.2 fun a b h1 a' b' h2 hc =>
    (ShapeFun.Compat.iff.1 h a' b' h2 a b h1 hc.symm).symm

theorem Shape.Compat.mono {n : Nat} {x x' y y' : Shape n}
    (hx : x ≤ x') (hy : y ≤ y') (hc : x'.Compat y') : x.Compat y := by
  induction n with
  | zero => cases x <;> cases x' <;> cases y <;> cases y' <;> simp_all [LE.le, Shape.le, Shape.Compat, Shape.compat]
  | succ k ih =>
    cases x <;> cases x' <;> cases y <;> cases y' <;> simp [LE.le, Shape.le, Shape.Compat, Shape.compat] at hx hy hc ⊢
    · exact hx.trans (hc.trans hy.symm)
    · exact ih hx hy hc
    · refine ⟨ih hx.1 hy.1 hc.1, ShapeFun.Compat.iff.2 fun a b h1 c d h2 hca => ?_⟩
      obtain ⟨a', b', h1', la, lb⟩ := ShapeFun.LE.iff.1 hx.2 a b h1
      obtain ⟨c', d', h2', lc, ld⟩ := ShapeFun.LE.iff.1 hy.2 c d h2
      exact ih lb ld (ShapeFun.Compat.iff.1 hc.2 a' b' h1' c' d' h2' (ih la lc hca))
    · refine ShapeFun.Compat.iff.2 fun a b h1 c d h2 hca => ?_
      obtain ⟨a', b', h1', la, lb⟩ := ShapeFun.LE.iff.1 hx a b h1
      obtain ⟨c', d', h2', lc, ld⟩ := ShapeFun.LE.iff.1 hy c d h2
      exact ih lb ld (ShapeFun.Compat.iff.1 hc a' b' h1' c' d' h2' (ih la lc hca))

theorem Shape.Compat.mono_l {n : Nat} {x x' y : Shape n} (hx : x ≤ x') (hc : x'.Compat y) : x.Compat y :=
  hc.mono hx (Shape.le_refl y)

theorem Shape.Compat.mono_r {n : Nat} {x y y' : Shape n} (hy : y ≤ y') (hc : x.Compat y') : x.Compat y :=
  hc.mono (Shape.le_refl x) hy

theorem ShapeFun.Compat.mono {n : Nat} {f f' g g' : ShapeFun n}
    (hf : f ≤ f') (hg : g ≤ g') (hc : f'.Compat g') : f.Compat g :=
  ShapeFun.Compat.iff.2 fun a b h1 c d h2 hca => by
    obtain ⟨a', b', h1', la, lb⟩ := ShapeFun.LE.iff.1 hf a b h1
    obtain ⟨c', d', h2', lc, ld⟩ := ShapeFun.LE.iff.1 hg c d h2
    exact (ShapeFun.Compat.iff.1 hc a' b' h1' c' d' h2' (hca.mono la lc)).mono lb ld

theorem Shape.Compat.of_le_self {n : Nat} {x y z : Shape n} (hx : x ≤ z) (hy : y ≤ z)
    (hz : z.Compat z) : x.Compat y :=
  hz.mono hx hy

/-- Lift a function graph along a rank-lifting map. -/
def ShapeFun.lift {α β : Type} (f : α → β) (g : List (α × α)) : List (β × β) :=
  g.map fun p => (f p.1, f p.2)

/-- Lift a shape from rank `n` to any rank `m` (exact when `n ≤ m`). -/
def Shape.lift : ∀ {n} (m : Nat), Shape n → Shape m
  | 0, 0, s => s
  | 0, _ + 1, .bot => ShapeS.bot
  | 0, _ + 1, .sort r => ShapeS.sort r
  | 0, _ + 1, .nat => ShapeS.nat
  | _ + 1, 0, _ => Shape0.bot
  | _ + 1, _ + 1, .bot => ShapeS.bot
  | _ + 1, _ + 1, .sort r => ShapeS.sort r
  | _ + 1, _ + 1, .nat => ShapeS.nat
  | _ + 1, _ + 1, .zero => ShapeS.zero
  | _ + 1, m + 1, .succ k => ShapeS.succ (k.lift m)
  | _ + 1, m + 1, .forallE a f => ShapeS.forallE (a.lift m) (ShapeFun.lift (Shape.lift m) f)
  | _ + 1, m + 1, .lam f => ShapeS.lam (ShapeFun.lift (Shape.lift m) f)

@[simp] theorem Shape.lift_bot {n m : Nat} : (Shape.bot (n := n)).lift m = Shape.bot := by
  cases n <;> cases m <;> rfl

@[simp] theorem Shape.lift_sort {n m : Nat} {r : Bool} (le : n ≤ m) :
    (Shape.sort (n := n) r).lift m = Shape.sort r := by
  cases n <;> cases m <;> try rfl
  exact absurd le (Nat.not_succ_le_zero _)

@[simp] theorem Shape.lift_nat {n m : Nat} (le : n ≤ m) :
    (Shape.nat (n := n)).lift m = Shape.nat := by
  cases n <;> cases m <;> try rfl
  exact absurd le (Nat.not_succ_le_zero _)

@[simp] theorem Shape.lift_self {n : Nat} (x : Shape n) : x.lift n = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases x with
    | bot | sort | nat | zero => rfl
    | succ a => exact congrArg ShapeS.succ (ih a)
    | forallE a f =>
      simp only [Shape.lift, ShapeFun.lift, ih a]
      congr 1
      induction f with
      | nil => rfl
      | cons p t iht => simp [ih p.1, ih p.2, iht]
    | lam f =>
      simp only [Shape.lift, ShapeFun.lift]
      congr 1
      induction f with
      | nil => rfl
      | cons p t iht => simp [ih p.1, ih p.2, iht]

theorem Shape.lift_lift {n m k : Nat} {x : Shape n} (h1 : n ≤ m) (h2 : m ≤ k) :
    (x.lift m).lift k = x.lift k := by
  induction n generalizing m k with
  | zero =>
    cases m with
    | zero => rfl
    | succ m' =>
      cases k with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ k' => cases x <;> rfl
  | succ n ih =>
    cases m with
    | zero => exact absurd h1 (Nat.not_succ_le_zero _)
    | succ m' =>
      cases k with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ k' =>
        have h1' : n ≤ m' := Nat.le_of_succ_le_succ h1
        have h2' : m' ≤ k' := Nat.le_of_succ_le_succ h2
        cases x with
        | bot | sort | nat | zero => rfl
        | succ a => exact congrArg ShapeS.succ (ih h1' h2')
        | forallE a f =>
          simp only [Shape.lift, ShapeFun.lift, ih h1' h2', List.map_map]
          congr 1; apply List.map_congr_left
          intro p _; simp [Function.comp, ih h1' h2']
        | lam f =>
          simp only [Shape.lift, ShapeFun.lift, List.map_map]
          congr 1; apply List.map_congr_left
          intro p _; simp [Function.comp, ih h1' h2']

theorem Shape.lift_le_lift {n m : Nat} {x y : Shape n} (le : n ≤ m) :
    x.lift m ≤ y.lift m ↔ x ≤ y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ _ => cases x <;> cases y <;> simp [Shape.lift, LE.le, Shape.le]
  | succ n ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m' =>
      have le' : n ≤ m' := Nat.le_of_succ_le_succ le
      have hfun : ∀ f g : ShapeFun n,
          ShapeFun.le Shape.le (ShapeFun.lift (Shape.lift m') f) (ShapeFun.lift (Shape.lift m') g) = true ↔
            ShapeFun.le Shape.le f g = true := by
        intro f g
        change ShapeFun.LE (ShapeFun.lift (Shape.lift m') f) (ShapeFun.lift (Shape.lift m') g) ↔ ShapeFun.LE f g
        change ShapeFun.lift (Shape.lift m') f ≤ ShapeFun.lift (Shape.lift m') g ↔ f ≤ g
        simp only [ShapeFun.LE.iff, ShapeFun.lift, List.mem_map, Prod.exists, Prod.mk.injEq]
        constructor
        · intro h a b hm
          obtain ⟨_, _, ⟨c, d, hm', rfl, rfl⟩, hc, hd⟩ := h _ _ ⟨a, b, hm, rfl, rfl⟩
          exact ⟨c, d, hm', (ih le').1 hc, (ih le').1 hd⟩
        · rintro h _ _ ⟨a, b, hm, rfl, rfl⟩
          obtain ⟨c, d, hm', hc, hd⟩ := h a b hm
          exact ⟨c.lift m', d.lift m', ⟨c, d, hm', rfl, rfl⟩, (ih le').2 hc, (ih le').2 hd⟩
      cases x with
      | bot | sort _ | nat | zero =>
        cases y <;> simp only [Shape.lift, LE.le, Shape.le]
      | succ k₁ =>
        cases y with
        | succ k₂ => exact ih le'
        | _ => exact Iff.rfl
      | forallE a₁ f₁ =>
        cases y with
        | forallE a₂ f₂ =>
          simp only [Shape.lift, LE.le, Shape.le, Bool.and_eq_true]
          exact and_congr (ih le') (hfun _ _)
        | _ => exact Iff.rfl
      | lam f₁ =>
        cases y with
        | lam f₂ => exact hfun _ _
        | _ => exact Iff.rfl

theorem ShapeFun.lift_le_lift {n m : Nat} {f g : ShapeFun n} (le : n ≤ m) :
    ShapeFun.LE (ShapeFun.lift (Shape.lift m) f) (ShapeFun.lift (Shape.lift m) g) ↔ f ≤ g := by
  change ShapeFun.lift (Shape.lift m) f ≤ ShapeFun.lift (Shape.lift m) g ↔ f ≤ g
  simp only [ShapeFun.LE.iff, ShapeFun.lift, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · intro h a b hm
    obtain ⟨_, _, ⟨c, d, hm', rfl, rfl⟩, hc, hd⟩ := h _ _ ⟨a, b, hm, rfl, rfl⟩
    exact ⟨c, d, hm', (Shape.lift_le_lift le).1 hc, (Shape.lift_le_lift le).1 hd⟩
  · rintro h _ _ ⟨a, b, hm, rfl, rfl⟩
    obtain ⟨c, d, hm', hc, hd⟩ := h a b hm
    exact ⟨c.lift m, d.lift m, ⟨c, d, hm', rfl, rfl⟩,
      (Shape.lift_le_lift le).2 hc, (Shape.lift_le_lift le).2 hd⟩

theorem Shape.Compat.lift {n m : Nat} {x y : Shape n} (le : n ≤ m) :
    (x.lift m).Compat (y.lift m) ↔ x.Compat y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ _ => cases x <;> cases y <;> simp [Shape.lift, Shape.Compat, Shape.compat]
  | succ n ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m' =>
      have le' : n ≤ m' := Nat.le_of_succ_le_succ le
      have hfun : ∀ f g : ShapeFun n,
          ShapeFun.compat Shape.compat (ShapeFun.lift (Shape.lift m') f) (ShapeFun.lift (Shape.lift m') g) = true ↔
            ShapeFun.compat Shape.compat f g = true := by
        intro f g
        change ShapeFun.Compat (ShapeFun.lift (Shape.lift m') f) (ShapeFun.lift (Shape.lift m') g) ↔
          ShapeFun.Compat f g
        simp only [ShapeFun.Compat.iff, ShapeFun.lift, List.mem_map, Prod.exists, Prod.mk.injEq]
        constructor
        · intro h a b h1 c d h2 hc
          exact (ih le').1 (h _ _ ⟨a, b, h1, rfl, rfl⟩ _ _ ⟨c, d, h2, rfl, rfl⟩ ((ih le').2 hc))
        · rintro h _ _ ⟨a, b, h1, rfl, rfl⟩ _ _ ⟨c, d, h2, rfl, rfl⟩ hc
          exact (ih le').2 (h a b h1 c d h2 ((ih le').1 hc))
      cases x with
      | bot | sort _ | nat | zero =>
        cases y <;> simp only [Shape.lift, Shape.Compat, Shape.compat]
      | succ k₁ =>
        cases y with
        | succ k₂ => exact ih le'
        | _ => exact Iff.rfl
      | forallE a₁ f₁ =>
        cases y with
        | forallE a₂ f₂ =>
          simp only [Shape.lift, Shape.Compat, Shape.compat, Bool.and_eq_true]
          exact and_congr (ih le') (hfun _ _)
        | _ => exact Iff.rfl
      | lam f₁ =>
        cases y with
        | lam f₂ => exact hfun _ _
        | _ => exact Iff.rfl

theorem ShapeFun.Compat.lift {n m : Nat} {f g : ShapeFun n} (le : n ≤ m) :
    ShapeFun.Compat (ShapeFun.lift (Shape.lift m) f) (ShapeFun.lift (Shape.lift m) g) ↔
      ShapeFun.Compat f g := by
  simp only [ShapeFun.Compat.iff, ShapeFun.lift, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · intro h a b h1 c d h2 hc
    exact (Shape.Compat.lift le).1 (h _ _ ⟨a, b, h1, rfl, rfl⟩ _ _ ⟨c, d, h2, rfl, rfl⟩ ((Shape.Compat.lift le).2 hc))
  · rintro h _ _ ⟨a, b, h1, rfl, rfl⟩ _ _ ⟨c, d, h2, rfl, rfl⟩ hc
    exact (Shape.Compat.lift le).2 (h a b h1 c d h2 ((Shape.Compat.lift le).1 hc))

theorem Shape.lift_eq_bot {n m : Nat} {x : Shape n} (le : n ≤ m) :
    x.lift m = .bot ↔ x = .bot := by
  rw [← Shape.le_bot, ← Shape.le_bot, ← Shape.lift_bot (n := n) (m := m)]
  exact Shape.lift_le_lift le

/-- Maximum input below a query in a monotone finite graph. -/
def ShapeFun.maxBelow {n : Nat} (s : ShapeFun n) : Shape n × Shape n :=
  (s.find? fun p => s.all fun q => decide (q.1 ≤ p.1)).getD (.bot, .bot)

def ShapeFun.trunc {n : Nat} (s : ShapeFun n) (a : Shape n) : ShapeFun n :=
  s.filter fun p => decide (p.1 ≤ a)

/-- Function application of a finite graph to a shape. -/
def ShapeFun.app {n : Nat} (s : ShapeFun n) (a : Shape n) : Shape n :=
  (ShapeFun.maxBelow (ShapeFun.trunc s a)).2

theorem ShapeFun.lift_trunc {n m : Nat} {f : ShapeFun n} {a : Shape n} (le : n ≤ m) :
    ShapeFun.lift (Shape.lift m) (ShapeFun.trunc f a) =
      ShapeFun.trunc (ShapeFun.lift (Shape.lift m) f) (a.lift m) := by
  simp only [ShapeFun.trunc, ShapeFun.lift, List.filter_map]
  congr 1; congr 1
  funext p
  simp [Function.comp, Shape.lift_le_lift le]

theorem ShapeFun.lift_maxBelow {n m : Nat} {f : ShapeFun n} (le : n ≤ m) :
    ((ShapeFun.maxBelow f).1.lift m, (ShapeFun.maxBelow f).2.lift m) =
      ShapeFun.maxBelow (ShapeFun.lift (Shape.lift m) f) := by
  let F : Shape n × Shape n → Shape m × Shape m := fun p => (p.1.lift m, p.2.lift m)
  change F (ShapeFun.maxBelow f) = ShapeFun.maxBelow (f.map F)
  simp only [ShapeFun.maxBelow]
  have hpred : (fun p => (f.map F).all fun q => decide (q.1 ≤ p.1)) ∘ F =
      (fun p => f.all fun q => decide (q.1 ≤ p.1)) := by
    funext p
    simp only [Function.comp, List.all_map, F]
    congr 1; funext q
    simp [Shape.lift_le_lift le]
  have hfind : (f.map F).find? (fun p => (f.map F).all fun q => decide (q.1 ≤ p.1)) =
      (f.find? (fun p => f.all fun q => decide (q.1 ≤ p.1))).map F := by
    rw [List.find?_map, hpred]
  rw [hfind]
  cases f.find? (fun p => f.all fun q => decide (q.1 ≤ p.1)) with
  | none => simp [F]
  | some p => rfl

@[simp] theorem ShapeFun.lift_app {n m : Nat} {f : ShapeFun n} {a : Shape n} (le : n ≤ m) :
    (ShapeFun.app f a).lift m = ShapeFun.app (ShapeFun.lift (Shape.lift m) f) (a.lift m) := by
  simp only [ShapeFun.app, ← ShapeFun.lift_trunc le]
  exact congrArg Prod.snd (ShapeFun.lift_maxBelow le)

/-- Pointwise join of two finite function graphs. -/
def ShapeFun.join {n : Nat} (j : Shape n → Shape n → Shape n) (f g : ShapeFun n) : ShapeFun n :=
  f.foldl (init := []) fun acc p =>
    g.foldl (init := acc) fun acc q =>
      if p.1.Compat q.1 then
        let k := j p.1 q.1
        (k, j (f.app k) (g.app k)) :: acc
      else acc

theorem ShapeFun.mem_join {n : Nat} {j : Shape n → Shape n → Shape n} {f g : ShapeFun n}
    {a : Shape n × Shape n} :
    a ∈ ShapeFun.join j f g ↔
      ∃ p ∈ f, ∃ q ∈ g, p.1.Compat q.1 ∧
        let k := j p.1 q.1; a = (k, j (f.app k) (g.app k)) := by
  have go : ∀ (f₁ : ShapeFun n) (acc : ShapeFun n),
      a ∈ f₁.foldl (fun acc p => g.foldl (fun acc q =>
        if p.1.Compat q.1 then let k := j p.1 q.1; (k, j (f.app k) (g.app k)) :: acc else acc) acc) acc ↔
      (∃ p ∈ f₁, ∃ q ∈ g, p.1.Compat q.1 ∧ let k := j p.1 q.1; a = (k, j (f.app k) (g.app k))) ∨ a ∈ acc := by
    intro f₁
    induction f₁ with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have inner : ∀ (g₁ : ShapeFun n) (acc' : ShapeFun n),
          a ∈ g₁.foldl (fun acc q =>
            if p.1.Compat q.1 then let k := j p.1 q.1; (k, j (f.app k) (g.app k)) :: acc else acc) acc' ↔
          (∃ q ∈ g₁, p.1.Compat q.1 ∧ let k := j p.1 q.1; a = (k, j (f.app k) (g.app k))) ∨ a ∈ acc' := by
        intro g₁
        induction g₁ with
        | nil => intro acc'; simp
        | cons q qs ihg =>
          intro acc'
          rw [List.foldl_cons, ihg]
          by_cases hc : p.1.Compat q.1
          · simp only [hc, ite_true, List.mem_cons]
            constructor
            · rintro (⟨q', hq', hc', ha⟩ | rfl | hacc)
              · exact Or.inl ⟨q', Or.inr hq', hc', ha⟩
              · exact Or.inl ⟨q, Or.inl rfl, hc, rfl⟩
              · exact Or.inr hacc
            · rintro (⟨q', hq', hc', ha⟩ | hacc)
              · rcases hq' with rfl | hq'
                · exact Or.inr (Or.inl ha)
                · exact Or.inl ⟨q', hq', hc', ha⟩
              · exact Or.inr (Or.inr hacc)
          · simp only [hc, ite_false]
            constructor
            · rintro (⟨q', hq', hc', ha⟩ | hacc)
              · exact Or.inl ⟨q', List.mem_cons_of_mem _ hq', hc', ha⟩
              · exact Or.inr hacc
            · rintro (⟨q', hq', hc', ha⟩ | hacc)
              · rcases List.mem_cons.mp hq' with rfl | hq'
                · exact absurd hc' hc
                · exact Or.inl ⟨q', hq', hc', ha⟩
              · exact Or.inr hacc
      rw [inner]
      constructor
      · rintro (⟨p', hp', rest'⟩ | ⟨q, hq, hc, ha⟩ | hacc)
        · exact Or.inl ⟨p', List.mem_cons_of_mem _ hp', rest'⟩
        · exact Or.inl ⟨p, List.mem_cons_self, q, hq, hc, ha⟩
        · exact Or.inr hacc
      · rintro (⟨p', hp', q, hq, hc, ha⟩ | hacc)
        · rcases List.mem_cons.mp hp' with rfl | hp'
          · exact Or.inr (Or.inl ⟨q, hq, hc, ha⟩)
          · exact Or.inl ⟨p', hp', q, hq, hc, ha⟩
        · exact Or.inr (Or.inr hacc)
  simpa [ShapeFun.join] using go f []

/-- Binary join of compatible shapes. -/
def Shape.join : ∀ {n}, Shape n → Shape n → Shape n
  | 0 => fun x y =>
    match x, y with
    | .bot, s => s
    | s, .bot => s
    | .sort r₁, .sort r₂ => if r₁ = r₂ then Shape0.sort r₁ else Shape0.bot
    | .nat, .nat => Shape0.nat
    | _, _ => Shape0.bot
  | _ + 1 => fun x y =>
    match x, y with
    | .bot, s => s
    | s, .bot => s
    | .sort r₁, .sort r₂ => if r₁ = r₂ then ShapeS.sort r₁ else ShapeS.bot
    | .nat, .nat => ShapeS.nat
    | .zero, .zero => ShapeS.zero
    | .succ k₁, .succ k₂ => ShapeS.succ (k₁.join k₂)
    | .forallE a₁ f₁, .forallE a₂ f₂ => ShapeS.forallE (a₁.join a₂) (ShapeFun.join Shape.join f₁ f₂)
    | .lam f₁, .lam f₂ => ShapeS.lam (ShapeFun.join Shape.join f₁ f₂)
    | _, _ => ShapeS.bot

@[simp] theorem Shape.bot_join {n : Nat} {x : Shape n} : Shape.bot.join x = x := by
  cases n <;> cases x <;> rfl

@[simp] theorem Shape.join_bot {n : Nat} {x : Shape n} : x.join Shape.bot = x := by
  cases n <;> cases x <;> rfl

theorem Shape.lift_join {n m : Nat} {x y : Shape n} (le : n ≤ m) :
    (x.join y).lift m = (x.lift m).join (y.lift m) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ _ =>
      cases x <;> cases y <;> try rfl
      rename_i r₁ r₂
      by_cases hr : r₁ = r₂ <;> simp [Shape.join, Shape.lift, hr] <;> rfl
  | succ n ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m' =>
      have le' : n ≤ m' := Nat.le_of_succ_le_succ le
      have hfun : ∀ (f g : ShapeFun n),
          ShapeFun.lift (Shape.lift m') (ShapeFun.join Shape.join f g) =
            ShapeFun.join Shape.join (ShapeFun.lift (Shape.lift m') f) (ShapeFun.lift (Shape.lift m') g) := by
        intro f g
        let F : Shape n × Shape n → Shape m' × Shape m' := fun p => (p.1.lift m', p.2.lift m')
        have go : ∀ (f₁ : ShapeFun n) (acc : ShapeFun n),
            (f₁.foldl (fun acc p => g.foldl (fun acc q =>
              if p.1.Compat q.1 then let k := p.1.join q.1; (k, (ShapeFun.app f k).join (ShapeFun.app g k)) :: acc else acc) acc) acc).map F =
            (f₁.map F).foldl (fun acc p => (g.map F).foldl (fun acc q =>
              if p.1.Compat q.1 then let k := p.1.join q.1;
                (k, (ShapeFun.app (f.map F) k).join (ShapeFun.app (g.map F) k)) :: acc else acc) acc) (acc.map F) := by
          intro f₁
          induction f₁ with
          | nil => intro acc; rfl
          | cons p ps ihf =>
            intro acc
            simp only [List.foldl_cons, List.map_cons, ihf]
            congr 1
            have inner : ∀ (g₁ : ShapeFun n) (acc' : ShapeFun n),
                (g₁.foldl (fun acc q =>
                  if p.1.Compat q.1 then let k := p.1.join q.1; (k, (ShapeFun.app f k).join (ShapeFun.app g k)) :: acc else acc) acc').map F =
                (g₁.map F).foldl (fun acc q =>
                  if (F p).1.Compat q.1 then let k := (F p).1.join q.1;
                    (k, (ShapeFun.app (f.map F) k).join (ShapeFun.app (g.map F) k)) :: acc else acc) (acc'.map F) := by
              intro g₁
              induction g₁ with
              | nil => intro acc'; rfl
              | cons q qs ihg =>
                intro acc'
                simp only [List.foldl_cons, List.map_cons, ihg]
                congr 1
                have hcompat : (F p).1.Compat (F q).1 ↔ p.1.Compat q.1 := Shape.Compat.lift le'
                by_cases hc : p.1.Compat q.1
                · simp only [hc, hcompat.2 hc, ite_true, List.map_cons, F]
                  congr 1
                  refine Prod.ext (ih le') ?_
                  dsimp only
                  have h1 : (ShapeFun.app f (p.1.join q.1)).lift m' =
                      ShapeFun.app (ShapeFun.lift (Shape.lift m') f) ((p.1.lift m').join (q.1.lift m')) := by
                    rw [ShapeFun.lift_app le', ih le']
                  have h2 : (ShapeFun.app g (p.1.join q.1)).lift m' =
                      ShapeFun.app (ShapeFun.lift (Shape.lift m') g) ((p.1.lift m').join (q.1.lift m')) := by
                    rw [ShapeFun.lift_app le', ih le']
                  rw [ih le', h1, h2]
                  rfl
                · simp only [hc, show ¬ (F p).1.Compat (F q).1 from mt hcompat.1 hc, ite_false]
            exact inner g acc
        exact go f []
      cases x <;> cases y <;> simp only [Shape.join, Shape.lift, ih le', hfun]
      all_goals try rfl
      rename_i r₁ r₂
      by_cases hr : r₁ = r₂ <;> simp [Shape.lift, hr] <;> rfl

/-- Well-formedness of a finite function graph (nonempty with `.bot`, closed under compatible
input joins, monotone, and all entries well-formed). -/
def ShapeFun.WF {n : Nat} (wf : Shape n → Prop) (f : ShapeFun n) : Prop :=
  ((∃ y, (.bot, y) ∈ f) ∧
    ∀ p ∈ f, ∀ q ∈ f,
      (p.1.Compat q.1 → ∃ r ∈ f, p.1.join q.1 ≤ r.1 ∧ r.1 ≤ p.1.join q.1) ∧
      (p.1 ≤ q.1 → p.2 ≤ q.2)) ∧
  ∀ p ∈ f, wf p.1 ∧ wf p.2

/-- A function graph has at least one non-bottom output (enforces η-collapsed `lam`). -/
def ShapeFun.NonZero {n : Nat} (f : ShapeFun n) : Prop :=
  ∃ p ∈ f, ¬ p.2 ≤ .bot

instance {n : Nat} (f : ShapeFun n) : Decidable (ShapeFun.NonZero f) :=
  inferInstanceAs (Decidable (∃ p ∈ f, ¬ p.2 ≤ .bot))

/-- Canonical η-collapsed lambda shape: returns `.bot` if every output is `.bot`. -/
def Shape.lam' {n : Nat} (f : ShapeFun n) : Shape (n + 1) :=
  if f.all fun p => decide (p.2 ≤ .bot) then ShapeS.bot else ShapeS.lam f

/-- Well-formedness of shapes (ensuring `Compat` reflexivity and join laws). -/
def Shape.WF : ∀ {n}, Shape n → Prop
  | 0, _ => True
  | _ + 1, .bot | _ + 1, .sort _ | _ + 1, .nat | _ + 1, .zero => True
  | _ + 1, .succ k => k.WF
  | _ + 1, .forallE a f => a.WF ∧ ShapeFun.WF Shape.WF f
  | _ + 1, .lam f => ShapeFun.WF Shape.WF f ∧ ShapeFun.NonZero f

theorem Shape.WF.bot {n : Nat} : (Shape.bot (n := n)).WF := by cases n <;> trivial
theorem Shape.WF.sort {n : Nat} {r : Bool} : (Shape.sort (n := n) r).WF := by cases n <;> trivial
theorem Shape.WF.nat {n : Nat} : (Shape.nat (n := n)).WF := by cases n <;> trivial
theorem Shape.WF.zero {n : Nat} : Shape.WF (n := n + 1) ShapeS.zero := trivial

theorem ShapeFun.WF.bot {n : Nat} : ShapeFun.WF Shape.WF (ShapeFun.bot (n := n)) := by
  refine ⟨⟨⟨.bot, List.mem_singleton_self _⟩, ?_⟩, ?_⟩
  · intro p hp q hq
    rcases List.mem_singleton.mp hp with rfl
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨fun _ => ⟨(.bot, .bot), List.mem_singleton_self _, by simp [Shape.bot_le], by simp [Shape.bot_le]⟩,
      fun _ => Shape.bot_le⟩
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact ⟨Shape.WF.bot, Shape.WF.bot⟩

theorem ShapeFun.NonZero.mono {n : Nat} {f g : ShapeFun n} (h : f ≤ g) :
    ShapeFun.NonZero f → ShapeFun.NonZero g
  | ⟨p, hp, hne⟩ =>
    let ⟨x', y', hm, _, hy⟩ := ShapeFun.LE.iff.1 h p.1 p.2 hp
    ⟨(x', y'), hm, fun hbot => hne (Shape.le_trans hy hbot)⟩

theorem ShapeFun.NonZero.lift_iff {n m : Nat} {f : ShapeFun n} (le : n ≤ m) :
    ShapeFun.NonZero (ShapeFun.lift (Shape.lift m) f) ↔ ShapeFun.NonZero f := by
  simp only [ShapeFun.NonZero, ShapeFun.lift, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨x, y, hm, rfl, rfl⟩, hne⟩
    refine ⟨x, y, hm, fun hb => hne ?_⟩
    rw [← Shape.lift_bot (n := n) (m := m)]
    exact (Shape.lift_le_lift le).2 hb
  · rintro ⟨x, y, hm, hne⟩
    refine ⟨x.lift m, y.lift m, ⟨x, y, hm, rfl, rfl⟩, fun hb => hne ?_⟩
    rw [← Shape.lift_bot (n := n) (m := m)] at hb
    exact (Shape.lift_le_lift le).1 hb

theorem Shape.WF.lift_iff {n m : Nat} {x : Shape n} (le : n ≤ m) :
    (x.lift m).WF ↔ x.WF := by
  induction n generalizing m with
  | zero => cases m <;> cases x <;> trivial
  | succ n ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m' =>
      have le' : n ≤ m' := Nat.le_of_succ_le_succ le
      have hfun : ∀ f : ShapeFun n,
          ShapeFun.WF Shape.WF (ShapeFun.lift (Shape.lift m') f) ↔ ShapeFun.WF Shape.WF f := by
        intro f
        simp only [ShapeFun.WF, ShapeFun.lift]
        constructor
        · rintro ⟨⟨⟨y', hy'⟩, hpair⟩, hall⟩
          obtain ⟨⟨x, y⟩, hm, hxy⟩ := List.mem_map.1 hy'
          obtain ⟨h1, _⟩ := Prod.mk.inj hxy
          have hx : x = .bot := (Shape.lift_eq_bot le').1 h1
          subst hx
          refine ⟨⟨⟨y, hm⟩, ?_⟩, ?_⟩
          · intro p hp q hq
            have h := hpair (p.1.lift m', p.2.lift m') (List.mem_map.2 ⟨p, hp, rfl⟩)
              (q.1.lift m', q.2.lift m') (List.mem_map.2 ⟨q, hq, rfl⟩)
            refine ⟨fun hc => ?_, fun hle => ?_⟩
            · obtain ⟨r, hr, hle1, hle2⟩ := h.1 ((Shape.Compat.lift le').2 hc)
              obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hr
              rw [← Shape.lift_join le', Shape.lift_le_lift le'] at hle1 hle2
              exact ⟨(a, b), hab, hle1, hle2⟩
            · exact (Shape.lift_le_lift le').1 (h.2 ((Shape.lift_le_lift le').2 hle))
          · intro p hp
            have h := hall (p.1.lift m', p.2.lift m') (List.mem_map.2 ⟨p, hp, rfl⟩)
            exact ⟨(ih le').1 h.1, (ih le').1 h.2⟩
        · rintro ⟨⟨⟨y, hm⟩, hpair⟩, hall⟩
          refine ⟨⟨⟨y.lift m', List.mem_map.2 ⟨(.bot, y), hm, by simp⟩⟩, ?_⟩, ?_⟩
          · intro p' hp' q' hq'
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
            have h := hpair p hp q hq
            refine ⟨fun hc => ?_, fun hle => ?_⟩
            · obtain ⟨r, hr, hle1, hle2⟩ := h.1 ((Shape.Compat.lift le').1 hc)
              refine ⟨(r.1.lift m', r.2.lift m'), List.mem_map.2 ⟨r, hr, rfl⟩, ?_, ?_⟩
              · rw [← Shape.lift_join le']; exact (Shape.lift_le_lift le').2 hle1
              · rw [← Shape.lift_join le']; exact (Shape.lift_le_lift le').2 hle2
            · exact (Shape.lift_le_lift le').2 (h.2 ((Shape.lift_le_lift le').1 hle))
          · intro p' hp'
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
            have h := hall p hp
            exact ⟨(ih le').2 h.1, (ih le').2 h.2⟩
      cases x with
      | bot | sort | nat | zero => simp [Shape.lift, Shape.WF]
      | succ k => exact ih le'
      | forallE a f => exact and_congr (ih le') (hfun f)
      | lam f => exact and_congr (hfun f) (ShapeFun.NonZero.lift_iff le')

/-- Master lattice theorem for well-formed shapes: reflexivity of `Compat`, join bounds,
least upper bound, join well-formedness, and `app_spec`. -/
theorem Shape.WF.lattice {n : Nat} :
    (∀ x : Shape n, x.WF → x.Compat x) ∧
    (∀ x y : Shape n, x.WF → y.WF → x.Compat y →
      x ≤ x.join y ∧ y ≤ x.join y ∧ (x.join y).WF ∧
      ∀ z : Shape n, z.WF → x ≤ z → y ≤ z → x.join y ≤ z) ∧
    (∀ (f : ShapeFun n), ShapeFun.WF Shape.WF f →
      ∀ a : Shape n, a.WF →
        ∃ x y, (x, y) ∈ f ∧ x ≤ a ∧ ShapeFun.app f a = y ∧
          ∀ p ∈ f, p.1 ≤ a → p.1 ≤ x ∧ p.2 ≤ y) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x _; cases x <;> simp [Shape.Compat, Shape.compat]
    · intro x y _ _ hc
      cases x with
      | bot => exact ⟨Shape.bot_le, Shape.le_refl _, trivial, fun _ _ _ hy => hy⟩
      | sort r₁ =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, trivial, fun _ _ hx _ => hx⟩
        | sort r₂ =>
          simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hc
          subst hc
          exact ⟨by simp only [Shape.join]; exact Shape.le_refl _,
            by simp only [Shape.join]; exact Shape.le_refl _,
            trivial, fun _ _ hx _ => by simpa [Shape.join] using hx⟩
        | nat => cases hc
      | nat =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, trivial, fun _ _ hx _ => hx⟩
        | sort _ => cases hc
        | nat => exact ⟨Shape.le_refl _, Shape.le_refl _, trivial, fun _ _ hx _ => hx⟩
    · intro f hf a _
      obtain ⟨⟨⟨y0, hy0⟩, hpair⟩, _⟩ := hf
      have htrunc_ne : (ShapeFun.trunc f a).length > 0 := by
        have hmem : (.bot, y0) ∈ ShapeFun.trunc f a := by
          simp [ShapeFun.trunc, hy0, Shape.bot_le]
        exact List.length_pos_of_mem hmem
      have hex_max : ∀ (l : ShapeFun 0), l ≠ [] → (∀ p ∈ l, p ∈ f ∧ p.1 ≤ a) →
          ∃ m ∈ l, ∀ p ∈ l, p.1 ≤ m.1 := by
        intro l
        induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons p rest ih =>
          intro _ hsub
          cases rest with
          | nil =>
            refine ⟨p, List.mem_cons_self, fun q hq => ?_⟩
            rcases List.mem_singleton.mp hq with rfl
            exact Shape.le_refl _
          | cons q qs =>
            obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil _ _) (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
            have hp := hsub p List.mem_cons_self
            have hm' := hsub m (List.mem_cons_of_mem _ hm)
            have hc0 : a.Compat a := by cases a <;> simp [Shape.Compat, Shape.compat]
            have hcmp : p.1.Compat m.1 := hc0.mono hp.2 hm'.2
            cases p1 : p.1 <;> cases m1 : m.1 <;> simp [p1, m1, Shape.Compat, Shape.compat] at hcmp
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · rw [p1]; exact Shape.bot_le
                · exact hmax r hr⟩
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · rw [p1]; exact Shape.bot_le
                · exact hmax r hr⟩
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · rw [p1]; exact Shape.bot_le
                · exact hmax r hr⟩
            · exact ⟨p, List.mem_cons_self, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · exact Shape.le_refl _
                · exact Shape.le_trans (hmax r hr) (by rw [m1]; exact Shape.bot_le)⟩
            · exact ⟨p, List.mem_cons_self, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · exact Shape.le_refl _
                · exact Shape.le_trans (hmax r hr) (by rw [p1, m1, hcmp]; exact Shape.le_refl _)⟩
            · exact ⟨p, List.mem_cons_self, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · exact Shape.le_refl _
                · exact Shape.le_trans (hmax r hr) (by rw [m1]; exact Shape.bot_le)⟩
            · exact ⟨p, List.mem_cons_self, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr
                · exact Shape.le_refl _
                · exact Shape.le_trans (hmax r hr) (by rw [p1, m1]; exact Shape.le_refl _)⟩
      have hne : ShapeFun.trunc f a ≠ [] := List.ne_nil_of_length_pos htrunc_ne
      obtain ⟨m, hm, hmax⟩ := hex_max (ShapeFun.trunc f a) hne (fun p hp => by
        simp only [ShapeFun.trunc, List.mem_filter, decide_eq_true_eq] at hp; exact hp)
      have hfind_some : ∃ r, (ShapeFun.trunc f a).find? (fun p => (ShapeFun.trunc f a).all fun q => decide (q.1 ≤ p.1)) = some r := by
        cases hfnd : (ShapeFun.trunc f a).find? (fun p => (ShapeFun.trunc f a).all fun q => decide (q.1 ≤ p.1)) with
        | some r => exact ⟨r, rfl⟩
        | none =>
          have hall_false := List.find?_eq_none.mp hfnd m hm
          have htrue : ((ShapeFun.trunc f a).all fun q => decide (q.1 ≤ m.1)) = true :=
            List.all_eq_true.mpr (fun q hq => decide_eq_true (hmax q hq))
          exact absurd htrue hall_false
      obtain ⟨r, hr⟩ := hfind_some
      have hr_mem : r ∈ ShapeFun.trunc f a := List.mem_of_find?_eq_some hr
      have hr_max : ∀ q ∈ ShapeFun.trunc f a, q.1 ≤ r.1 := by
        have hp := List.find?_some hr
        intro q hq
        exact of_decide_eq_true (List.all_eq_true.mp hp q hq)
      simp only [ShapeFun.trunc, List.mem_filter, decide_eq_true_eq] at hr_mem
      refine ⟨r.1, r.2, hr_mem.1, hr_mem.2, ?_, ?_⟩
      · simp [ShapeFun.app, ShapeFun.maxBelow, hr]
      · intro p hp hpa
        have hpt : p ∈ ShapeFun.trunc f a := by simp [ShapeFun.trunc, hp, hpa]
        have hle := hr_max p hpt
        exact ⟨hle, (hpair p hp r hr_mem.1).2 hle⟩
  | succ k ih =>
    obtain ⟨ih_refl, ih_join, ih_app⟩ := ih
    have app_mono_r : ∀ {f : ShapeFun k} (hf : ShapeFun.WF Shape.WF f) {a b : Shape k}
        (ha : a.WF) (hb : b.WF), a ≤ b → ShapeFun.app f a ≤ ShapeFun.app f b := by
      intro f hf a b ha hb hab
      obtain ⟨xa, ya, hma, hxa, heqa, _⟩ := ih_app f hf a ha
      obtain ⟨xb, yb, hmb, _, heqb, hmaxb⟩ := ih_app f hf b hb
      rw [heqa, heqb]
      exact (hmaxb (xa, ya) hma (Shape.le_trans hxa hab)).2
    have app_mono_l : ∀ {f g : ShapeFun k} (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g),
        f ≤ g → ∀ a : Shape k, a.WF → ShapeFun.app f a ≤ ShapeFun.app g a := by
      intro f g hf hg hfg a ha
      obtain ⟨xa, ya, hma, hxa, heqa, _⟩ := ih_app f hf a ha
      obtain ⟨x', y', hmg, hx', hy'⟩ := ShapeFun.LE.iff.1 hfg xa ya hma
      obtain ⟨xb, yb, _, _, heqb, hmaxb⟩ := ih_app g hg a ha
      rw [heqa, heqb]
      exact Shape.le_trans hy' (hmaxb (x', y') hmg (Shape.le_trans hx' hxa)).2
    have app_wf : ∀ {f : ShapeFun k} (hf : ShapeFun.WF Shape.WF f) {a : Shape k} (ha : a.WF),
        (ShapeFun.app f a).WF := by
      intro f hf a ha
      obtain ⟨x, y, hm, _, heq, _⟩ := ih_app f hf a ha
      rw [heq]; exact (hf.2 (x, y) hm).2
    have fun_refl : ∀ {f : ShapeFun k}, ShapeFun.WF Shape.WF f → ShapeFun.Compat f f := by
      intro f hf
      refine ShapeFun.Compat.iff.2 fun a b h1 c d h2 hc => ?_
      have hwf_a := (hf.2 (a, b) h1).1
      have hwf_c := (hf.2 (c, d) h2).1
      obtain ⟨r, hr, hle1, _⟩ := (hf.1.2 (a, b) h1 (c, d) h2).1 hc
      obtain ⟨ha_j, hc_j, _, _⟩ := ih_join a c hwf_a hwf_c hc
      have hb_r : b ≤ r.2 := (hf.1.2 (a, b) h1 r hr).2 (Shape.le_trans ha_j hle1)
      have hd_r : d ≤ r.2 := (hf.1.2 (c, d) h2 r hr).2 (Shape.le_trans hc_j hle1)
      exact (ih_refl r.2 (hf.2 r hr).2).mono hb_r hd_r
    have fun_app_compat : ∀ {f g : ShapeFun k} (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g),
        ShapeFun.Compat f g → ∀ a : Shape k, a.WF → (ShapeFun.app f a).Compat (ShapeFun.app g a) := by
      intro f g hf hg hc a ha
      obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := ih_app f hf a ha
      obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := ih_app g hg a ha
      rw [heq1, heq2]
      exact ShapeFun.Compat.iff.1 hc x1 y1 hm1 x2 y2 hm2 ((ih_refl a ha).mono hx1 hx2)
    have fun_join : ∀ {f g : ShapeFun k} (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g)
        (hc : ShapeFun.Compat f g),
        f ≤ ShapeFun.join Shape.join f g ∧
        g ≤ ShapeFun.join Shape.join f g ∧
        ShapeFun.WF Shape.WF (ShapeFun.join Shape.join f g) ∧
        ∀ h : ShapeFun k, ShapeFun.WF Shape.WF h → f ≤ h → g ≤ h →
          ShapeFun.join Shape.join f g ≤ h := by
      intro f g hf hg hc
      obtain ⟨⟨⟨y0f, hy0f⟩, hpf⟩, hallf⟩ := hf
      obtain ⟨⟨⟨y0g, hy0g⟩, hpg⟩, hallg⟩ := hg
      have hf' : ShapeFun.WF Shape.WF f := ⟨⟨⟨y0f, hy0f⟩, hpf⟩, hallf⟩
      have hg' : ShapeFun.WF Shape.WF g := ⟨⟨⟨y0g, hy0g⟩, hpg⟩, hallg⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ShapeFun.LE.iff.2 fun x y hm => ?_
        have hwf_x := (hallf (x, y) hm).1
        have hmem : (x.join .bot, (ShapeFun.app f (x.join .bot)).join (ShapeFun.app g (x.join .bot))) ∈
            ShapeFun.join Shape.join f g :=
          ShapeFun.mem_join.2 ⟨(x, y), hm, (.bot, y0g), hy0g, Shape.Compat.bot_r, rfl⟩
        rw [Shape.join_bot] at hmem
        obtain ⟨_, _, _, _, heq, hmax⟩ := ih_app f hf' x hwf_x
        have hy_app : y ≤ ShapeFun.app f x := by rw [heq]; exact (hmax (x, y) hm (Shape.le_refl x)).2
        have hfc : (ShapeFun.app f x).Compat (ShapeFun.app g x) := fun_app_compat hf' hg' hc x hwf_x
        obtain ⟨hjl, _, _, _⟩ := ih_join (ShapeFun.app f x) (ShapeFun.app g x) (app_wf hf' hwf_x) (app_wf hg' hwf_x) hfc
        exact ⟨x, (ShapeFun.app f x).join (ShapeFun.app g x), hmem, Shape.le_refl x, Shape.le_trans hy_app hjl⟩
      · refine ShapeFun.LE.iff.2 fun x y hm => ?_
        have hwf_x := (hallg (x, y) hm).1
        have hmem : (Shape.bot.join x, (ShapeFun.app f (Shape.bot.join x)).join (ShapeFun.app g (Shape.bot.join x))) ∈
            ShapeFun.join Shape.join f g :=
          ShapeFun.mem_join.2 ⟨(.bot, y0f), hy0f, (x, y), hm, Shape.Compat.bot_l, rfl⟩
        rw [Shape.bot_join] at hmem
        obtain ⟨_, _, _, _, heq, hmax⟩ := ih_app g hg' x hwf_x
        have hy_app : y ≤ ShapeFun.app g x := by rw [heq]; exact (hmax (x, y) hm (Shape.le_refl x)).2
        have hfc : (ShapeFun.app f x).Compat (ShapeFun.app g x) := fun_app_compat hf' hg' hc x hwf_x
        obtain ⟨_, hjr, _, _⟩ := ih_join (ShapeFun.app f x) (ShapeFun.app g x) (app_wf hf' hwf_x) (app_wf hg' hwf_x) hfc
        exact ⟨x, (ShapeFun.app f x).join (ShapeFun.app g x), hmem, Shape.le_refl x, Shape.le_trans hy_app hjr⟩
      · refine ⟨⟨⟨(ShapeFun.app f .bot).join (ShapeFun.app g .bot), ?_⟩, ?_⟩, ?_⟩
        · exact ShapeFun.mem_join.2 ⟨(.bot, y0f), hy0f, (.bot, y0g), hy0g, Shape.Compat.bot_l, by simp⟩
        · intro r1 hr1 r2 hr2
          obtain ⟨p1, hp1, q1, hq1, hc1, rfl⟩ := ShapeFun.mem_join.1 hr1
          obtain ⟨p2, hp2, q2, hq2, hc2, rfl⟩ := ShapeFun.mem_join.1 hr2
          have hp1w := (hallf p1 hp1).1
          have hq1w := (hallg q1 hq1).1
          have hp2w := (hallf p2 hp2).1
          have hq2w := (hallg q2 hq2).1
          obtain ⟨hp1_j1, hq1_j1, hj1w, hj1lub⟩ := ih_join p1.1 q1.1 hp1w hq1w hc1
          obtain ⟨hp2_j2, hq2_j2, hj2w, hj2lub⟩ := ih_join p2.1 q2.1 hp2w hq2w hc2
          refine ⟨fun hcj => ?_, fun hle => ?_⟩
          · obtain ⟨hj1_j, hj2_j, hjjw, hjjlub⟩ := ih_join (p1.1.join q1.1) (p2.1.join q2.1) hj1w hj2w hcj
            have hcp : p1.1.Compat p2.1 := hcj.mono hp1_j1 hp2_j2
            have hcq : q1.1.Compat q2.1 := hcj.mono hq1_j1 hq2_j2
            obtain ⟨pf, hpf_mem, hpf1, hpf2⟩ := (hpf p1 hp1 p2 hp2).1 hcp
            obtain ⟨qg, hqg_mem, hqg1, hqg2⟩ := (hpg q1 hq1 q2 hq2).1 hcq
            have hpfw := (hallf pf hpf_mem).1
            have hqgw := (hallg qg hqg_mem).1
            obtain ⟨hp1_p, hp2_p, hpw, hplub⟩ := ih_join p1.1 p2.1 hp1w hp2w hcp
            obtain ⟨hq1_q, hq2_q, hqw, hqlub⟩ := ih_join q1.1 q2.1 hq1w hq2w hcq
            have hpf_le : pf.1 ≤ (p1.1.join q1.1).join (p2.1.join q2.1) :=
              Shape.le_trans hpf2 (hplub _ hjjw (Shape.le_trans hp1_j1 hj1_j) (Shape.le_trans hp2_j2 hj2_j))
            have hqg_le : qg.1 ≤ (p1.1.join q1.1).join (p2.1.join q2.1) :=
              Shape.le_trans hqg2 (hqlub _ hjjw (Shape.le_trans hq1_j1 hj1_j) (Shape.le_trans hq2_j2 hj2_j))
            have hcpq : pf.1.Compat qg.1 := (ih_refl _ hjjw).mono hpf_le hqg_le
            obtain ⟨hpf_pq, hqg_pq, hpqw, hpqlub⟩ := ih_join pf.1 qg.1 hpfw hqgw hcpq
            refine ⟨(pf.1.join qg.1, (ShapeFun.app f (pf.1.join qg.1)).join (ShapeFun.app g (pf.1.join qg.1))),
              ShapeFun.mem_join.2 ⟨pf, hpf_mem, qg, hqg_mem, hcpq, rfl⟩, ?_, ?_⟩
            · exact hjjlub _ hpqw
                (hj1lub _ hpqw (Shape.le_trans hp1_p (Shape.le_trans hpf1 hpf_pq))
                               (Shape.le_trans hq1_q (Shape.le_trans hqg1 hqg_pq)))
                (hj2lub _ hpqw (Shape.le_trans hp2_p (Shape.le_trans hpf1 hpf_pq))
                               (Shape.le_trans hq2_q (Shape.le_trans hqg1 hqg_pq)))
            · exact hpqlub _ hjjw hpf_le hqg_le
          · have hfa := app_mono_r hf' hj1w hj2w hle
            have hga := app_mono_r hg' hj1w hj2w hle
            have hfc1 := fun_app_compat hf' hg' hc _ hj1w
            have hfc2 := fun_app_compat hf' hg' hc _ hj2w
            obtain ⟨_, _, _, h1lub⟩ := ih_join _ _ (app_wf hf' hj1w) (app_wf hg' hj1w) hfc1
            obtain ⟨h2l, h2r, h2w, _⟩ := ih_join _ _ (app_wf hf' hj2w) (app_wf hg' hj2w) hfc2
            exact h1lub _ h2w (Shape.le_trans hfa h2l) (Shape.le_trans hga h2r)
        · intro r hr
          obtain ⟨p, hp, q, hq, hcpq, rfl⟩ := ShapeFun.mem_join.1 hr
          obtain ⟨_, _, hkw, _⟩ := ih_join p.1 q.1 (hallf p hp).1 (hallg q hq).1 hcpq
          have hfc := fun_app_compat hf' hg' hc _ hkw
          obtain ⟨_, _, hvw, _⟩ := ih_join _ _ (app_wf hf' hkw) (app_wf hg' hkw) hfc
          exact ⟨hkw, hvw⟩
      · intro h hh hfh hgh
        refine ShapeFun.LE.iff.2 fun x y hr => ?_
        obtain ⟨p, hp, q, hq, hcpq, hpair⟩ := ShapeFun.mem_join.1 hr
        cases hpair
        obtain ⟨_, _, hkw, _⟩ := ih_join p.1 q.1 (hallf p hp).1 (hallg q hq).1 hcpq
        have hf_h := app_mono_l hf' hh hfh _ hkw
        have hg_h := app_mono_l hg' hh hgh _ hkw
        obtain ⟨xh, yh, hmh, hxh, heqh, _⟩ := ih_app h hh _ hkw
        rw [heqh] at hf_h hg_h
        have hfc := fun_app_compat hf' hg' hc _ hkw
        obtain ⟨_, _, _, hlub⟩ := ih_join _ _ (app_wf hf' hkw) (app_wf hg' hkw) hfc
        exact ⟨xh, yh, hmh, hxh, hlub yh (hh.2 (xh, yh) hmh).2 hf_h hg_h⟩
    have refl_k1 : ∀ x : Shape (k + 1), x.WF → x.Compat x := by
      intro x hx
      cases x with
      | bot | sort | nat | zero => simp [Shape.Compat, Shape.compat]
      | succ a => exact ih_refl a hx
      | forallE a f =>
        simp only [Shape.Compat, Shape.compat, Bool.and_eq_true]
        exact ⟨ih_refl a hx.1, fun_refl hx.2⟩
      | lam f => exact fun_refl hx.1
    have join_k1 : ∀ x y : Shape (k + 1), x.WF → y.WF → x.Compat y →
        x ≤ x.join y ∧ y ≤ x.join y ∧ (x.join y).WF ∧
        ∀ z : Shape (k + 1), z.WF → x ≤ z → y ≤ z → x.join y ≤ z := by
      intro x y hx hy hc
      cases x with
      | bot => exact ⟨Shape.bot_le, Shape.le_refl _, hy, fun _ _ _ h => h⟩
      | sort r₁ =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, hx, fun _ _ h _ => h⟩
        | sort r₂ =>
          simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hc
          subst hc
          exact ⟨by simp only [Shape.join]; exact Shape.le_refl _,
            by simp only [Shape.join]; exact Shape.le_refl _,
            by simp [Shape.join, Shape.WF], fun _ _ h _ => by simpa [Shape.join] using h⟩
        | _ => cases hc
      | nat =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, hx, fun _ _ h _ => h⟩
        | nat => exact ⟨Shape.le_refl _, Shape.le_refl _, trivial, fun _ _ h _ => h⟩
        | _ => cases hc
      | zero =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, hx, fun _ _ h _ => h⟩
        | zero => exact ⟨Shape.le_refl _, Shape.le_refl _, trivial, fun _ _ h _ => h⟩
        | _ => cases hc
      | succ a =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, hx, fun _ _ h _ => h⟩
        | succ b =>
          obtain ⟨hl, hr, hw, hlub⟩ := ih_join a b hx hy hc
          refine ⟨hl, hr, hw, fun z hz hxz hyz => ?_⟩
          cases z with
          | succ c => exact hlub c hz hxz hyz
          | _ => cases hxz
        | _ => cases hc
      | forallE a₁ f₁ =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, hx, fun _ _ h _ => h⟩
        | forallE a₂ f₂ =>
          simp only [Shape.Compat, Shape.compat, Bool.and_eq_true] at hc
          obtain ⟨hal, har, haw, halub⟩ := ih_join a₁ a₂ hx.1 hy.1 hc.1
          obtain ⟨hfl, hfr, hfw, hflub⟩ := fun_join hx.2 hy.2 hc.2
          refine ⟨?_, ?_, ⟨haw, hfw⟩, fun z hz hxz hyz => ?_⟩
          · simp only [Shape.join, LE.le, Shape.le, Bool.and_eq_true]; exact ⟨hal, hfl⟩
          · simp only [Shape.join, LE.le, Shape.le, Bool.and_eq_true]; exact ⟨har, hfr⟩
          cases z with
          | forallE az fz =>
            simp only [Shape.join, LE.le, Shape.le, Bool.and_eq_true] at hxz hyz ⊢
            exact ⟨halub az hz.1 hxz.1 hyz.1, hflub fz hz.2 hxz.2 hyz.2⟩
          | _ => cases hxz
        | _ => cases hc
      | lam f₁ =>
        cases y with
        | bot => exact ⟨Shape.le_refl _, Shape.bot_le, hx, fun _ _ h _ => h⟩
        | lam f₂ =>
          obtain ⟨hfl, hfr, hfw, hflub⟩ := fun_join hx.1 hy.1 hc
          refine ⟨hfl, hfr, ⟨hfw, ShapeFun.NonZero.mono hfl hx.2⟩, fun z hz hxz hyz => ?_⟩
          cases z with
          | lam fz => exact hflub fz hz.1 hxz hyz
          | _ => cases hxz
        | _ => cases hc
    refine ⟨refl_k1, join_k1, ?_⟩
    intro f hf a ha
    obtain ⟨⟨⟨y0, hy0⟩, hpair⟩, hall⟩ := hf
    have htrunc_ne : ShapeFun.trunc f a ≠ [] := by
      have hmem : (.bot, y0) ∈ ShapeFun.trunc f a := by simp [ShapeFun.trunc, hy0, Shape.bot_le]
      exact List.ne_nil_of_length_pos (List.length_pos_of_mem hmem)
    have hex_max : ∀ (l : ShapeFun (k + 1)), l ≠ [] → (∀ p ∈ l, p ∈ f ∧ p.1 ≤ a) →
        ∃ m ∈ ShapeFun.trunc f a, ∀ p ∈ l, p.1 ≤ m.1 := by
      intro l
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons p rest ih_l =>
        intro _ hsub
        have hp := hsub p List.mem_cons_self
        cases rest with
        | nil =>
          refine ⟨p, by simp [ShapeFun.trunc, hp.1, hp.2], fun q hq => ?_⟩
          rcases List.mem_singleton.mp hq with rfl
          exact Shape.le_refl _
        | cons q qs =>
          obtain ⟨m, hm, hmax⟩ := ih_l (List.cons_ne_nil _ _) (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
          simp only [ShapeFun.trunc, List.mem_filter, decide_eq_true_eq] at hm
          have hcmp : p.1.Compat m.1 := (refl_k1 a ha).mono hp.2 hm.2
          obtain ⟨r, hr, hle1, hle2⟩ := (hpair p hp.1 m hm.1).1 hcmp
          obtain ⟨hpj, hmj, _, hjlub⟩ := join_k1 p.1 m.1 (hall p hp.1).1 (hall m hm.1).1 hcmp
          have hra : r.1 ≤ a := Shape.le_trans hle2 (hjlub a ha hp.2 hm.2)
          refine ⟨r, by simp [ShapeFun.trunc, hr, hra], fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact Shape.le_trans hpj hle1
          · exact Shape.le_trans (hmax s hs) (Shape.le_trans hmj hle1)
    obtain ⟨m, hm, hmax⟩ := hex_max (ShapeFun.trunc f a) htrunc_ne (fun p hp => by
      simp only [ShapeFun.trunc, List.mem_filter, decide_eq_true_eq] at hp; exact hp)
    have hfind_some : ∃ r, (ShapeFun.trunc f a).find? (fun p => (ShapeFun.trunc f a).all fun q => decide (q.1 ≤ p.1)) = some r := by
      cases hfnd : (ShapeFun.trunc f a).find? (fun p => (ShapeFun.trunc f a).all fun q => decide (q.1 ≤ p.1)) with
      | some r => exact ⟨r, rfl⟩
      | none =>
        have hall_false := List.find?_eq_none.mp hfnd m hm
        have htrue : ((ShapeFun.trunc f a).all fun q => decide (q.1 ≤ m.1)) = true :=
          List.all_eq_true.mpr (fun q hq => decide_eq_true (hmax q hq))
        exact absurd htrue hall_false
    obtain ⟨r, hr⟩ := hfind_some
    have hr_mem : r ∈ ShapeFun.trunc f a := List.mem_of_find?_eq_some hr
    have hr_max : ∀ q ∈ ShapeFun.trunc f a, q.1 ≤ r.1 := by
      have hp := List.find?_some hr
      intro q hq
      exact of_decide_eq_true (List.all_eq_true.mp hp q hq)
    simp only [ShapeFun.trunc, List.mem_filter, decide_eq_true_eq] at hr_mem
    refine ⟨r.1, r.2, hr_mem.1, hr_mem.2, ?_, ?_⟩
    · simp [ShapeFun.app, ShapeFun.maxBelow, hr]
    · intro p hp hpa
      have hpt : p ∈ ShapeFun.trunc f a := by simp [ShapeFun.trunc, hp, hpa]
      have hle := hr_max p hpt
      exact ⟨hle, (hpair p hp r hr_mem.1).2 hle⟩

/-- Well-formed finite shapes at rank `n`. -/
abbrev WShape (n : Nat) := { s : Shape n // s.WF }

/-- Well-formed finite function graphs at rank `n`. -/
abbrev WShapeFun (n : Nat) := { f : ShapeFun n // f.WF Shape.WF }

/-- Rank-indexed existential wrapper for finite shapes. -/
abbrev TShape := Σ n, WShape n

theorem Shape.WF.compat_refl {n : Nat} {x : Shape n} (h : x.WF) : x.Compat x :=
  Shape.WF.lattice.1 x h

theorem Shape.WF.join_le_l {n : Nat} {x y : Shape n} (hx : x.WF) (hy : y.WF) (hc : x.Compat y) :
    x ≤ x.join y := (Shape.WF.lattice.2.1 x y hx hy hc).1

theorem Shape.WF.join_le_r {n : Nat} {x y : Shape n} (hx : x.WF) (hy : y.WF) (hc : x.Compat y) :
    y ≤ x.join y := (Shape.WF.lattice.2.1 x y hx hy hc).2.1

theorem Shape.WF.join_wf {n : Nat} {x y : Shape n} (hx : x.WF) (hy : y.WF) (hc : x.Compat y) :
    (x.join y).WF := (Shape.WF.lattice.2.1 x y hx hy hc).2.2.1

theorem Shape.WF.join_lub {n : Nat} {x y z : Shape n} (hx : x.WF) (hy : y.WF) (hz : z.WF)
    (hc : x.Compat y) (hxz : x ≤ z) (hyz : y ≤ z) : x.join y ≤ z :=
  (Shape.WF.lattice.2.1 x y hx hy hc).2.2.2 z hz hxz hyz

theorem ShapeFun.WF.app_spec {n : Nat} {f : ShapeFun n} (hf : ShapeFun.WF Shape.WF f)
    {a : Shape n} (ha : a.WF) :
    ∃ x y, (x, y) ∈ f ∧ x ≤ a ∧ ShapeFun.app f a = y ∧
      ∀ p ∈ f, p.1 ≤ a → p.1 ≤ x ∧ p.2 ≤ y :=
  Shape.WF.lattice.2.2 f hf a ha

theorem ShapeFun.WF.app_wf {n : Nat} {f : ShapeFun n} (hf : ShapeFun.WF Shape.WF f)
    {a : Shape n} (ha : a.WF) : (ShapeFun.app f a).WF := by
  obtain ⟨x, y, hm, _, heq, _⟩ := hf.app_spec ha
  rw [heq]; exact (hf.2 (x, y) hm).2

theorem ShapeFun.WF.app_mono_r {n : Nat} {f : ShapeFun n} (hf : ShapeFun.WF Shape.WF f)
    {a b : Shape n} (ha : a.WF) (hb : b.WF) (hab : a ≤ b) :
    ShapeFun.app f a ≤ ShapeFun.app f b := by
  obtain ⟨xa, ya, hma, hxa, heqa, _⟩ := hf.app_spec ha
  obtain ⟨_, _, _, _, heqb, hmaxb⟩ := hf.app_spec hb
  rw [heqa, heqb]
  exact (hmaxb (xa, ya) hma (Shape.le_trans hxa hab)).2

theorem ShapeFun.WF.app_mono_l {n : Nat} {f g : ShapeFun n}
    (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g) (hfg : f ≤ g)
    {a : Shape n} (ha : a.WF) : ShapeFun.app f a ≤ ShapeFun.app g a := by
  obtain ⟨xa, ya, hma, hxa, heqa, _⟩ := hf.app_spec ha
  obtain ⟨x', y', hmg, hx', hy'⟩ := ShapeFun.LE.iff.1 hfg xa ya hma
  obtain ⟨_, _, _, _, heqb, hmaxb⟩ := hg.app_spec ha
  rw [heqa, heqb]
  exact Shape.le_trans hy' (hmaxb (x', y') hmg (Shape.le_trans hx' hxa)).2

theorem ShapeFun.WF.app_of_mem {n : Nat} {f : ShapeFun n} (hf : ShapeFun.WF Shape.WF f)
    {x y : Shape n} (hm : (x, y) ∈ f) : y ≤ ShapeFun.app f x := by
  obtain ⟨_, _, _, _, heq, hmax⟩ := hf.app_spec (hf.2 (x, y) hm).1
  rw [heq]; exact (hmax (x, y) hm (Shape.le_refl x)).2

theorem ShapeFun.WF.compat_refl {n : Nat} {f : ShapeFun n} (hf : ShapeFun.WF Shape.WF f) :
    ShapeFun.Compat f f := by
  refine ShapeFun.Compat.iff.2 fun a b h1 c d h2 hc => ?_
  obtain ⟨r, hr, hle1, _⟩ := (hf.1.2 (a, b) h1 (c, d) h2).1 hc
  have hwa := (hf.2 (a, b) h1).1
  have hwc := (hf.2 (c, d) h2).1
  have hb := (hf.1.2 (a, b) h1 r hr).2 (Shape.le_trans (hwa.join_le_l hwc hc) hle1)
  have hd := (hf.1.2 (c, d) h2 r hr).2 (Shape.le_trans (hwa.join_le_r hwc hc) hle1)
  exact (hf.2 r hr).2.compat_refl.mono hb hd

theorem ShapeFun.WF.app_compat {n : Nat} {f g : ShapeFun n}
    (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g) (hc : ShapeFun.Compat f g)
    {a : Shape n} (ha : a.WF) : (ShapeFun.app f a).Compat (ShapeFun.app g a) := by
  obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := hf.app_spec ha
  obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := hg.app_spec ha
  rw [heq1, heq2]
  exact ShapeFun.Compat.iff.1 hc x1 y1 hm1 x2 y2 hm2 (ha.compat_refl.mono hx1 hx2)

theorem ShapeFun.WF.join_spec {n : Nat} {f g : ShapeFun n}
    (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g) (hc : ShapeFun.Compat f g) :
    f ≤ ShapeFun.join Shape.join f g ∧
    g ≤ ShapeFun.join Shape.join f g ∧
    ShapeFun.WF Shape.WF (ShapeFun.join Shape.join f g) ∧
    ∀ h : ShapeFun n, ShapeFun.WF Shape.WF h → f ≤ h → g ≤ h →
      ShapeFun.join Shape.join f g ≤ h := by
  have hfa : Shape.WF (n := n + 1) (ShapeS.forallE .bot f) := ⟨Shape.WF.bot, hf⟩
  have hga : Shape.WF (n := n + 1) (ShapeS.forallE .bot g) := ⟨Shape.WF.bot, hg⟩
  have hca : Shape.Compat (n := n + 1) (ShapeS.forallE .bot f) (ShapeS.forallE .bot g) := by
    simp only [Shape.Compat, Shape.compat, Bool.and_eq_true]
    exact ⟨Shape.Compat.bot_l, hc⟩
  obtain ⟨h1, h2, h3, h4⟩ := Shape.WF.lattice.2.1 _ _ hfa hga hca
  simp only [Shape.join, Shape.bot_join, LE.le, Shape.le, Bool.and_eq_true, Shape.WF] at h1 h2 h3
  refine ⟨h1.2, h2.2, h3.2, fun h hh hfh hgh => ?_⟩
  have hz := h4 (ShapeS.forallE .bot h) ⟨Shape.WF.bot, hh⟩
    (by simp only [LE.le, Shape.le, Bool.and_eq_true]; exact ⟨Shape.bot_le, hfh⟩)
    (by simp only [LE.le, Shape.le, Bool.and_eq_true]; exact ⟨Shape.bot_le, hgh⟩)
  simp only [Shape.join, Shape.bot_join, LE.le, Shape.le, Bool.and_eq_true] at hz
  exact hz.2

theorem ShapeFun.WF.app_join_le {n : Nat} {f g : ShapeFun n}
    (hf : ShapeFun.WF Shape.WF f) (hg : ShapeFun.WF Shape.WF g) (hc : ShapeFun.Compat f g)
    {a : Shape n} (ha : a.WF) :
    ShapeFun.app (ShapeFun.join Shape.join f g) a ≤ (ShapeFun.app f a).join (ShapeFun.app g a) := by
  obtain ⟨_, _, hjw, _⟩ := hf.join_spec hg hc
  obtain ⟨x, y, hm, hxa, heq, _⟩ := hjw.app_spec ha
  rw [heq]
  obtain ⟨p, hp, q, hq, hcpq, hxy⟩ := ShapeFun.mem_join.1 hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  have hkw : (p.1.join q.1).WF := (hf.2 p hp).1.join_wf (hg.2 q hq).1 hcpq
  have hf_le := hf.app_mono_r hkw ha hxa
  have hg_le := hg.app_mono_r hkw ha hxa
  have hca := hf.app_compat hg hc ha
  have hck := hf.app_compat hg hc hkw
  have hwfa := hf.app_wf ha
  have hwga := hg.app_wf ha
  exact (hf.app_wf hkw).join_lub (hg.app_wf hkw) (hwfa.join_wf hwga hca) hck
    (Shape.le_trans hf_le (hwfa.join_le_l hwga hca))
    (Shape.le_trans hg_le (hwfa.join_le_r hwga hca))

/-- Singleton step function graph mapping `a ≥ x` to `y` and others to `.bot`. -/
def ShapeFun.single {n : Nat} (x y : Shape n) : ShapeFun n :=
  if x ≤ .bot then [(.bot, y)] else [(.bot, .bot), (x, y)]

theorem ShapeFun.WF.single {n : Nat} {x y : Shape n} (hx : x.WF) (hy : y.WF) :
    ShapeFun.WF Shape.WF (ShapeFun.single x y) := by
  unfold ShapeFun.single
  split
  · refine ⟨⟨⟨y, List.mem_singleton_self _⟩, ?_⟩, ?_⟩
    · intro p hp q hq
      rcases List.mem_singleton.mp hp with rfl
      rcases List.mem_singleton.mp hq with rfl
      exact ⟨fun _ => ⟨(.bot, y), List.mem_singleton_self _, by simp [Shape.bot_le], by simp [Shape.bot_le]⟩,
        fun _ => Shape.le_refl y⟩
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨Shape.WF.bot, hy⟩
  · next hne =>
    refine ⟨⟨⟨.bot, List.mem_cons_self⟩, ?_⟩, ?_⟩
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨fun _ => ⟨(.bot, .bot), List.mem_cons_self, by simp [Shape.bot_le], by simp [Shape.bot_le]⟩,
          fun _ => Shape.bot_le⟩
      · rcases List.mem_singleton.mp hq with rfl
        exact ⟨fun _ => ⟨(x, y), List.mem_cons_of_mem _ (List.mem_singleton_self _),
            by simp [Shape.le_refl], by simp [Shape.le_refl]⟩,
          fun _ => Shape.bot_le⟩
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨fun _ => ⟨(x, y), List.mem_cons_of_mem _ (List.mem_singleton_self _),
            by simp [Shape.le_refl], by simp [Shape.le_refl]⟩,
          fun hxb => absurd hxb hne⟩
      · rcases List.mem_singleton.mp hp with rfl
        rcases List.mem_singleton.mp hq with rfl
        exact ⟨fun hc => ⟨(x, y), List.mem_cons_of_mem _ (List.mem_singleton_self _),
            hx.join_lub hx hx hc (Shape.le_refl x) (Shape.le_refl x), hx.join_le_l hx hc⟩,
          fun _ => Shape.le_refl y⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Shape.WF.bot, Shape.WF.bot⟩
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨hx, hy⟩

theorem ShapeFun.app_single {n : Nat} {x y a : Shape n} (hx : x.WF) (hy : y.WF) (ha : a.WF) :
    (x ≤ a → ShapeFun.app (ShapeFun.single x y) a = y) ∧
    (¬ x ≤ a → ShapeFun.app (ShapeFun.single x y) a = .bot) := by
  have hwf := ShapeFun.WF.single hx hy
  obtain ⟨x0, y0, hm, hx0a, heq, hmax⟩ := hwf.app_spec ha
  unfold ShapeFun.single at hm hmax heq
  split at hm
  · next hxb =>
    have hxb' : x = .bot := Shape.le_bot.1 hxb
    rcases List.mem_singleton.mp hm with h1
    cases h1
    refine ⟨fun _ => heq, fun hna => absurd (hxb' ▸ Shape.bot_le) hna⟩
  · next hne =>
    simp only [hne, ite_false] at hmax
    constructor
    · intro hxa
      rcases List.mem_cons.mp hm with h1 | hm'
      · cases h1
        have hle := (hmax (x, y) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hxa).1
        exact absurd hle hne
      · rcases List.mem_singleton.mp hm' with h1
        cases h1; exact heq
    · intro hna
      rcases List.mem_cons.mp hm with h1 | hm'
      · cases h1; exact heq
      · rcases List.mem_singleton.mp hm' with h1
        cases h1; exact absurd hx0a hna

theorem ShapeFun.WF.lift {n m : Nat} {f : ShapeFun n} (le : n ≤ m) (hf : ShapeFun.WF Shape.WF f) :
    ShapeFun.WF Shape.WF (ShapeFun.lift (Shape.lift m) f) := by
  have h : (Shape.lift (n := n + 1) (m + 1) (ShapeS.forallE Shape.bot f)).WF :=
    (Shape.WF.lift_iff (Nat.succ_le_succ le)).2 ⟨Shape.WF.bot, hf⟩
  exact h.2

/-! ### `WShape`, `WShapeFun`, and `TShape` API -/

namespace WShape

instance {n : Nat} : LE (WShape n) := ⟨fun x y => x.1 ≤ y.1⟩
instance {n : Nat} (x y : WShape n) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.1 ≤ y.1))
def Compat {n : Nat} (x y : WShape n) : Prop := x.1.Compat y.1
instance {n : Nat} (x y : WShape n) : Decidable (x.Compat y) := inferInstanceAs (Decidable (x.1.Compat y.1))

def bot {n : Nat} : WShape n := ⟨Shape.bot, Shape.WF.bot⟩
def sort {n : Nat} (r : Bool) : WShape n := ⟨Shape.sort r, Shape.WF.sort⟩
def nat {n : Nat} : WShape n := ⟨Shape.nat, Shape.WF.nat⟩
abbrev type {n : Nat} : WShape n := sort true
def zero {n : Nat} : WShape (n + 1) := ⟨ShapeS.zero, Shape.WF.zero⟩
def succ {n : Nat} (k : WShape n) : WShape (n + 1) := ⟨ShapeS.succ k.1, k.2⟩
def forallE {n : Nat} (a : WShape n) (f : WShapeFun n) : WShape (n + 1) := ⟨ShapeS.forallE a.1 f.1, ⟨a.2, f.2⟩⟩
def lam {n : Nat} (f : WShapeFun n) (hnz : ShapeFun.NonZero f.1) : WShape (n + 1) := ⟨ShapeS.lam f.1, ⟨f.2, hnz⟩⟩

def lam' {n : Nat} (f : WShapeFun n) : WShape (n + 1) :=
  if h : ShapeFun.NonZero f.1 then lam f h else bot

def lift {n : Nat} (m : Nat) (x : WShape n) (le : n ≤ m) : WShape m :=
  ⟨x.1.lift m, (Shape.WF.lift_iff le).2 x.2⟩

def join {n : Nat} (x y : WShape n) (hc : x.Compat y) : WShape n :=
  ⟨x.1.join y.1, x.2.join_wf y.2 hc⟩

def T {n : Nat} (x : WShape n) : TShape := ⟨n, x⟩

theorem le_refl {n : Nat} (x : WShape n) : x ≤ x := Shape.le_refl x.1
theorem le_trans {n : Nat} {x y z : WShape n} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := Shape.le_trans h1 h2
theorem bot_le {n : Nat} {x : WShape n} : bot ≤ x := Shape.bot_le
theorem le_bot {n : Nat} {x : WShape n} : x ≤ bot ↔ x = bot := by
  constructor
  · intro h; exact Subtype.ext (Shape.le_bot.1 h)
  · rintro rfl; exact Shape.bot_le
theorem compat_refl {n : Nat} (x : WShape n) : x.Compat x := x.2.compat_refl
theorem Compat.symm {n : Nat} {x y : WShape n} (h : x.Compat y) : y.Compat x := Shape.Compat.symm h
theorem Compat.mono {n : Nat} {x x' y y' : WShape n} (hx : x ≤ x') (hy : y ≤ y') (hc : x'.Compat y') :
    x.Compat y := Shape.Compat.mono hx hy hc
theorem join_le_l {n : Nat} {x y : WShape n} (hc : x.Compat y) : x ≤ x.join y hc := x.2.join_le_l y.2 hc
theorem join_le_r {n : Nat} {x y : WShape n} (hc : x.Compat y) : y ≤ x.join y hc := x.2.join_le_r y.2 hc
theorem join_lub {n : Nat} {x y z : WShape n} (hc : x.Compat y) (h1 : x ≤ z) (h2 : y ≤ z) :
    x.join y hc ≤ z := x.2.join_lub y.2 z.2 hc h1 h2

@[simp] theorem lift_self {n : Nat} (x : WShape n) : x.lift n (Nat.le_refl n) = x :=
  Subtype.ext (Shape.lift_self x.1)

theorem lift_lift {n m k : Nat} {x : WShape n} (h1 : n ≤ m) (h2 : m ≤ k) :
    (x.lift m h1).lift k h2 = x.lift k (Nat.le_trans h1 h2) :=
  Subtype.ext (Shape.lift_lift h1 h2)

theorem lift_le_lift {n m : Nat} {x y : WShape n} (le : n ≤ m) :
    x.lift m le ≤ y.lift m le ↔ x ≤ y := Shape.lift_le_lift le

theorem Compat.lift {n m : Nat} {x y : WShape n} (le : n ≤ m) :
    (x.lift m le).Compat (y.lift m le) ↔ x.Compat y := Shape.Compat.lift le

theorem lift_join {n m : Nat} {x y : WShape n} (le : n ≤ m) (hc : x.Compat y) :
    (x.join y hc).lift m le = (x.lift m le).join (y.lift m le) ((Compat.lift le).2 hc) :=
  Subtype.ext (Shape.lift_join le)

@[simp] theorem lift_bot {n m : Nat} (le : n ≤ m) : (bot (n := n)).lift m le = bot :=
  Subtype.ext Shape.lift_bot

@[simp] theorem lift_sort {n m : Nat} {r : Bool} (le : n ≤ m) : (sort (n := n) r).lift m le = sort r :=
  Subtype.ext (Shape.lift_sort le)

@[simp] theorem lift_nat {n m : Nat} (le : n ≤ m) : (nat (n := n)).lift m le = nat :=
  Subtype.ext (Shape.lift_nat le)

@[simp] theorem lift_zero {n m : Nat} (le : n + 1 ≤ m + 1) : (zero (n := n)).lift (m + 1) le = zero := rfl

@[simp] theorem lift_succ {n m : Nat} {k : WShape n} (le : n ≤ m) :
    (succ k).lift (m + 1) (Nat.succ_le_succ le) = succ (k.lift m le) := rfl

end WShape

namespace WShapeFun

instance {n : Nat} : LE (WShapeFun n) := ⟨fun f g => f.1 ≤ g.1⟩
def Compat {n : Nat} (f g : WShapeFun n) : Prop := ShapeFun.Compat f.1 g.1

def bot {n : Nat} : WShapeFun n := ⟨ShapeFun.bot, ShapeFun.WF.bot⟩

def single {n : Nat} (x y : WShape n) : WShapeFun n :=
  ⟨ShapeFun.single x.1 y.1, ShapeFun.WF.single x.2 y.2⟩

def app {n : Nat} (f : WShapeFun n) (a : WShape n) : WShape n :=
  ⟨ShapeFun.app f.1 a.1, f.2.app_wf a.2⟩

def lift {n : Nat} (m : Nat) (f : WShapeFun n) (le : n ≤ m) : WShapeFun m :=
  ⟨ShapeFun.lift (Shape.lift m) f.1, f.2.lift le⟩

def join {n : Nat} (f g : WShapeFun n) (hc : f.Compat g) : WShapeFun n :=
  ⟨ShapeFun.join Shape.join f.1 g.1, (f.2.join_spec g.2 hc).2.2.1⟩

theorem app_mono_r {n : Nat} (f : WShapeFun n) {a b : WShape n} (h : a ≤ b) : f.app a ≤ f.app b :=
  f.2.app_mono_r a.2 b.2 h

theorem app_mono_l {n : Nat} {f g : WShapeFun n} (h : f ≤ g) (a : WShape n) : f.app a ≤ g.app a :=
  f.2.app_mono_l g.2 h a.2

theorem app_compat {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) (a : WShape n) :
    (f.app a).Compat (g.app a) := f.2.app_compat g.2 hc a.2

theorem app_join_le {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) (a : WShape n) :
    (f.join g hc).app a ≤ (f.app a).join (g.app a) (app_compat hc a) :=
  f.2.app_join_le g.2 hc a.2

theorem lift_app {n m : Nat} (f : WShapeFun n) (a : WShape n) (le : n ≤ m) :
    (f.app a).lift m le = (f.lift m le).app (a.lift m le) :=
  Subtype.ext (ShapeFun.lift_app le)

@[simp] theorem bot_app {n : Nat} (a : WShape n) : (bot (n := n)).app a = WShape.bot := by
  have ⟨x, y, hm, _, heq, _⟩ := (bot (n := n)).2.app_spec a.2
  rcases List.mem_singleton.mp hm with h
  cases h; exact Subtype.ext heq

theorem app_single_ge {n : Nat} {x y a : WShape n} (h : x ≤ a) : (single x y).app a = y :=
  Subtype.ext ((ShapeFun.app_single x.2 y.2 a.2).1 h)

theorem app_single_not_ge {n : Nat} {x y a : WShape n} (h : ¬ x ≤ a) : (single x y).app a = WShape.bot :=
  Subtype.ext ((ShapeFun.app_single x.2 y.2 a.2).2 h)

theorem app_of_not_nonZero {n : Nat} {f : WShapeFun n} (h : ¬ ShapeFun.NonZero f.1) (a : WShape n) :
    f.app a = WShape.bot := by
  obtain ⟨x, y, hm, _, heq, _⟩ := f.2.app_spec a.2
  have hle : y ≤ Shape.bot := Classical.byContradiction fun hne => h ⟨(x, y), hm, hne⟩
  exact Subtype.ext (heq.trans (Shape.le_bot.1 hle))

end WShapeFun

namespace TShape

def bot : TShape := ⟨0, WShape.bot⟩
def sort (r : Bool) : TShape := ⟨0, WShape.sort r⟩
def nat : TShape := ⟨0, WShape.nat⟩
abbrev type : TShape := sort true
def zero : TShape := ⟨1, WShape.zero⟩
def succ (k : TShape) : TShape := ⟨k.1 + 1, WShape.succ k.2⟩

def LE (x y : TShape) : Prop :=
  x.2.lift (max x.1 y.1) (Nat.le_max_left _ _) ≤ y.2.lift (max x.1 y.1) (Nat.le_max_right _ _)

instance : _root_.LE TShape := ⟨TShape.LE⟩

def Compat (x y : TShape) : Prop :=
  (x.2.lift (max x.1 y.1) (Nat.le_max_left _ _)).Compat (y.2.lift (max x.1 y.1) (Nat.le_max_right _ _))

theorem LE.def {x y : TShape} {k : Nat} (hx : x.1 ≤ k) (hy : y.1 ≤ k) :
    x ≤ y ↔ x.2.lift k hx ≤ y.2.lift k hy := by
  have hm : max x.1 y.1 ≤ k := Nat.max_le.2 ⟨hx, hy⟩
  change x.2.lift (max x.1 y.1) _ ≤ y.2.lift (max x.1 y.1) _ ↔ _
  rw [← WShape.lift_le_lift hm, WShape.lift_lift, WShape.lift_lift]

theorem Compat.def {x y : TShape} {k : Nat} (hx : x.1 ≤ k) (hy : y.1 ≤ k) :
    x.Compat y ↔ (x.2.lift k hx).Compat (y.2.lift k hy) := by
  have hm : max x.1 y.1 ≤ k := Nat.max_le.2 ⟨hx, hy⟩
  change (x.2.lift (max x.1 y.1) _).Compat (y.2.lift (max x.1 y.1) _) ↔ _
  rw [← WShape.Compat.lift hm, WShape.lift_lift, WShape.lift_lift]

theorem le_refl (x : TShape) : x ≤ x :=
  (LE.def (Nat.le_refl x.1) (Nat.le_refl x.1)).2 (WShape.le_refl _)

theorem le_trans {x y z : TShape} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  let k := max x.1 (max y.1 z.1)
  have hx : x.1 ≤ k := Nat.le_max_left _ _
  have hy : y.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hz : z.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact (LE.def hx hz).2 (WShape.le_trans ((LE.def hx hy).1 h1) ((LE.def hy hz).1 h2))

theorem lift_eqv {n m : Nat} {x : WShape n} (le : n ≤ m) :
    x.T ≤ (x.lift m le).T ∧ (x.lift m le).T ≤ x.T := by
  constructor
  · exact (LE.def le (Nat.le_refl m)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact WShape.le_refl _)
  · exact (LE.def (Nat.le_refl m) le).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact WShape.le_refl _)

theorem bot_le (x : TShape) : bot ≤ x :=
  (LE.def (Nat.zero_le x.1) (Nat.le_refl x.1)).2
    (by dsimp only [bot]; rw [WShape.lift_bot, WShape.lift_self]; exact WShape.bot_le)

theorem le_bot {x : TShape} : x ≤ bot ↔ x.2 = WShape.bot := by
  rw [LE.def (Nat.le_refl x.1) (Nat.zero_le x.1)]
  dsimp only [bot]
  rw [WShape.lift_self, WShape.lift_bot, WShape.le_bot]

theorem compat_refl (x : TShape) : x.Compat x :=
  (Compat.def (Nat.le_refl x.1) (Nat.le_refl x.1)).2 (by rw [WShape.lift_self]; exact WShape.compat_refl _)

theorem Compat.symm {x y : TShape} (h : x.Compat y) : y.Compat x :=
  (Compat.def (Nat.le_max_right x.1 y.1) (Nat.le_max_left x.1 y.1)).2
    ((Compat.def (Nat.le_max_left x.1 y.1) (Nat.le_max_right x.1 y.1)).1 h).symm

theorem Compat.mono {x x' y y' : TShape} (hx : x ≤ x') (hy : y ≤ y') (hc : x'.Compat y') :
    x.Compat y := by
  let k := max (max x.1 x'.1) (max y.1 y'.1)
  have hxk : x.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hx'k : x'.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hyk : y.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hy'k : y'.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact (Compat.def hxk hyk).2
    (((Compat.def hx'k hy'k).1 hc).mono ((LE.def hxk hx'k).1 hx) ((LE.def hyk hy'k).1 hy))

def join (x y : TShape) (hc : x.Compat y) : TShape :=
  ⟨max x.1 y.1, (x.2.lift (max x.1 y.1) (Nat.le_max_left _ _)).join
    (y.2.lift (max x.1 y.1) (Nat.le_max_right _ _)) hc⟩

theorem join_le_l {x y : TShape} (hc : x.Compat y) : x ≤ join x y hc :=
  (LE.def (Nat.le_max_left x.1 y.1) (Nat.le_refl _)).2
    (by dsimp only [join]; rw [WShape.lift_self]; exact WShape.join_le_l hc)

theorem join_le_r {x y : TShape} (hc : x.Compat y) : y ≤ join x y hc :=
  (LE.def (Nat.le_max_right x.1 y.1) (Nat.le_refl _)).2
    (by dsimp only [join]; rw [WShape.lift_self]; exact WShape.join_le_r hc)

theorem join_lub {x y z : TShape} (hc : x.Compat y) (h1 : x ≤ z) (h2 : y ≤ z) : join x y hc ≤ z := by
  let k := max (max x.1 y.1) z.1
  have hmk : max x.1 y.1 ≤ k := Nat.le_max_left _ _
  have hzk : z.1 ≤ k := Nat.le_max_right _ _
  have hxk : x.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hmk
  have hyk : y.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hmk
  refine (LE.def hmk hzk).2 ?_
  change ((x.2.1.lift (max x.1 y.1)).join (y.2.1.lift (max x.1 y.1))).lift k ≤ z.2.1.lift k
  rw [Shape.lift_join hmk, Shape.lift_lift (Nat.le_max_left x.1 y.1) hmk,
    Shape.lift_lift (Nat.le_max_right x.1 y.1) hmk]
  exact WShape.join_lub ((Compat.def hxk hyk).1 hc) ((LE.def hxk hzk).1 h1) ((LE.def hyk hzk).1 h2)

/-- Shape application on `TShape`. -/
def app (f a : TShape) : TShape :=
  let k' := max f.1 a.1
  match f.2.lift (k' + 1) (Nat.le_succ_of_le (Nat.le_max_left _ _)) with
  | ⟨ShapeS.lam g, hg⟩ => ⟨k', WShapeFun.app ⟨g, hg.1⟩ (a.2.lift k' (Nat.le_max_right _ _))⟩
  | _ => bot

theorem app_def {f a : TShape} {k : Nat} (hf : f.1 ≤ k + 1) (ha : a.1 ≤ k) :
    match f.2.lift (k + 1) hf with
    | ⟨ShapeS.lam g, hg⟩ =>
      app f a ≤ (WShapeFun.app ⟨g, hg.1⟩ (a.2.lift k ha)).T ∧
      (WShapeFun.app ⟨g, hg.1⟩ (a.2.lift k ha)).T ≤ app f a
    | _ => app f a = bot := by
  let k' := max f.1 a.1
  have hle_or : k' ≤ k ∨ k ≤ k' := Nat.le_or_ge k' k
  have h1_def : app f a =
      match f.2.lift (k' + 1) (Nat.le_succ_of_le (Nat.le_max_left _ _)) with
      | ⟨ShapeS.lam g, hg⟩ => ⟨k', WShapeFun.app ⟨g, hg.1⟩ (a.2.lift k' (Nat.le_max_right _ _))⟩
      | _ => bot := rfl
  rw [h1_def]
  cases hfk' : f.2.lift (k' + 1) (Nat.le_succ_of_le (Nat.le_max_left _ _)) with
  | mk s ws =>
    cases hfk : f.2.lift (k + 1) hf with
    | mk s2 ws2 =>
      rcases hle_or with hle | hge
      · have heq : (f.2.lift (k' + 1) (Nat.le_succ_of_le (Nat.le_max_left _ _))).lift (k + 1)
            (Nat.succ_le_succ hle) = f.2.lift (k + 1) hf := WShape.lift_lift _ _
        rw [hfk', hfk] at heq
        cases s with
        | lam g =>
          have hlift : ShapeS.lam (ShapeFun.lift (Shape.lift k) g) = s2 := congrArg Subtype.val heq
          subst hlift
          have hlift_app : (WShapeFun.app ⟨g, ws.1⟩ (a.2.lift k' (Nat.le_max_right _ _))).lift k hle =
              WShapeFun.app ⟨ShapeFun.lift (Shape.lift k) g, ws2.1⟩ (a.2.lift k ha) := by
            apply Subtype.ext
            change (ShapeFun.app g (a.2.1.lift k')).lift k =
              ShapeFun.app (ShapeFun.lift (Shape.lift k) g) (a.2.1.lift k)
            rw [ShapeFun.lift_app hle, Shape.lift_lift (Nat.le_max_right _ _) hle]
          simpa [WShape.T, hlift_app] using
            TShape.lift_eqv (x := WShapeFun.app ⟨g, ws.1⟩ (a.2.lift k' (Nat.le_max_right _ _))) hle
        | bot =>
          have hlift : ShapeS.bot = s2 := congrArg Subtype.val heq; subst hlift; rfl
        | sort r =>
          have hlift : ShapeS.sort r = s2 := congrArg Subtype.val heq; subst hlift; rfl
        | nat =>
          have hlift : ShapeS.nat = s2 := congrArg Subtype.val heq; subst hlift; rfl
        | zero =>
          have hlift : ShapeS.zero = s2 := congrArg Subtype.val heq; subst hlift; rfl
        | succ m =>
          have hlift : ShapeS.succ (m.lift k) = s2 := congrArg Subtype.val heq; subst hlift; rfl
        | forallE d g =>
          have hlift : ShapeS.forallE (d.lift k) (ShapeFun.lift (Shape.lift k) g) = s2 :=
            congrArg Subtype.val heq; subst hlift; rfl
      · have hle' : k + 1 ≤ k' + 1 := Nat.succ_le_succ hge
        have heq : (f.2.lift (k + 1) hf).lift (k' + 1) hle' =
            f.2.lift (k' + 1) (Nat.le_succ_of_le (Nat.le_max_left _ _)) := WShape.lift_lift _ _
        rw [hfk, hfk'] at heq
        cases s2 with
        | lam g2 =>
          have hlift : ShapeS.lam (ShapeFun.lift (Shape.lift k') g2) = s := congrArg Subtype.val heq
          subst hlift
          have hlift_app : (WShapeFun.app ⟨g2, ws2.1⟩ (a.2.lift k ha)).lift k' hge =
              WShapeFun.app ⟨ShapeFun.lift (Shape.lift k') g2, ws.1⟩ (a.2.lift k' (Nat.le_max_right _ _)) := by
            apply Subtype.ext
            change (ShapeFun.app g2 (a.2.1.lift k)).lift k' =
              ShapeFun.app (ShapeFun.lift (Shape.lift k') g2) (a.2.1.lift k')
            rw [ShapeFun.lift_app hge, Shape.lift_lift ha hge]
          have h := TShape.lift_eqv (x := WShapeFun.app ⟨g2, ws2.1⟩ (a.2.lift k ha)) hge
          rw [hlift_app] at h
          exact ⟨h.2, h.1⟩
        | bot =>
          have hlift : ShapeS.bot = s := congrArg Subtype.val heq; subst hlift; rfl
        | sort r =>
          have hlift : ShapeS.sort r = s := congrArg Subtype.val heq; subst hlift; rfl
        | nat =>
          have hlift : ShapeS.nat = s := congrArg Subtype.val heq; subst hlift; rfl
        | zero =>
          have hlift : ShapeS.zero = s := congrArg Subtype.val heq; subst hlift; rfl
        | succ m =>
          have hlift : ShapeS.succ (m.lift k') = s := congrArg Subtype.val heq; subst hlift; rfl
        | forallE d g =>
          have hlift : ShapeS.forallE (d.lift k') (ShapeFun.lift (Shape.lift k') g) = s :=
            congrArg Subtype.val heq; subst hlift; rfl

theorem app_mono {f₁ f₂ a₁ a₂ : TShape} (hf : f₁ ≤ f₂) (ha : a₁ ≤ a₂) :
    app f₁ a₁ ≤ app f₂ a₂ := by
  let k := max (max f₁.1 f₂.1) (max a₁.1 a₂.1)
  have hf1 : f₁.1 ≤ k + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hf2 : f₂.1 ≤ k + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have ha1 : a₁.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have ha2 : a₂.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hfle := (LE.def hf1 hf2).1 hf
  have hale := (LE.def ha1 ha2).1 ha
  have h1 := app_def (f := f₁) (a := a₁) hf1 ha1
  have h2 := app_def (f := f₂) (a := a₂) hf2 ha2
  cases hL : f₁.2.lift (k + 1) hf1 with
  | mk s1 w1 =>
    rw [hL] at h1 hfle
    cases s1 with
    | lam g1 =>
      cases hR : f₂.2.lift (k + 1) hf2 with
      | mk s2 w2 =>
        rw [hR] at h2 hfle
        cases s2 with
        | lam g2 =>
          have hstep : WShapeFun.app ⟨g1, w1.1⟩ (a₁.2.lift k ha1) ≤
              WShapeFun.app ⟨g2, w2.1⟩ (a₂.2.lift k ha2) :=
            WShape.le_trans (WShapeFun.app_mono_l hfle _) (WShapeFun.app_mono_r _ hale)
          have hstepT : (WShapeFun.app ⟨g1, w1.1⟩ (a₁.2.lift k ha1)).T ≤
              (WShapeFun.app ⟨g2, w2.1⟩ (a₂.2.lift k ha2)).T :=
            (LE.def (Nat.le_refl k) (Nat.le_refl k)).2
              (by dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hstep)
          exact le_trans h1.1 (le_trans hstepT h2.2)
        | bot | sort _ | nat | zero | succ _ | forallE _ _ => cases hfle
    | bot | sort _ | nat | zero | succ _ | forallE _ _ =>
      rw [h1]; exact bot_le _

theorem app_bot_l (a : TShape) : app bot a = bot := by
  have h := app_def (f := bot) (a := a) (Nat.zero_le (a.1 + 1)) (Nat.le_refl a.1)
  dsimp only [bot] at h
  rw [WShape.lift_bot] at h
  exact h

theorem app_lam' {n : Nat} (g : WShapeFun n) (a : WShape n) :
    app (WShape.lam' g).T a.T ≤ (g.app a).T ∧ (g.app a).T ≤ app (WShape.lam' g).T a.T := by
  unfold WShape.lam'
  split
  · next hnz =>
    have h := app_def (f := (WShape.lam g hnz).T) (a := a.T) (Nat.le_refl (n + 1)) (Nat.le_refl n)
    simpa [WShape.T, WShape.lift_self, WShape.lam] using h
  · next hzero =>
    have hbot : g.app a = WShape.bot := WShapeFun.app_of_not_nonZero hzero a
    rw [hbot]
    have h := app_def (f := (WShape.bot (n := n + 1)).T) (a := a.T) (Nat.le_refl (n + 1)) (Nat.le_refl n)
    have happ : app (WShape.bot (n := n + 1)).T a.T = bot := by
      simpa [WShape.T, WShape.lift_self, WShape.bot, Shape.bot] using h
    rw [happ]
    exact ⟨bot_le _, le_bot.2 rfl⟩

theorem app_compat {f₁ f₂ a : TShape} (hc : f₁.Compat f₂) : (app f₁ a).Compat (app f₂ a) := by
  let k := max (max f₁.1 f₂.1) a.1
  have hf1 : f₁.1 ≤ k + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hf2 : f₂.1 ≤ k + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have ha : a.1 ≤ k := Nat.le_max_right _ _
  have hfc := (Compat.def hf1 hf2).1 hc
  have h1 := app_def (f := f₁) (a := a) hf1 ha
  have h2 := app_def (f := f₂) (a := a) hf2 ha
  cases hL : f₁.2.lift (k + 1) hf1 with
  | mk s1 w1 =>
    cases hR : f₂.2.lift (k + 1) hf2 with
    | mk s2 w2 =>
      rw [hL] at h1; rw [hR] at h2; rw [hL, hR] at hfc
      cases s1 with
      | lam g1 =>
        cases s2 with
        | lam g2 =>
          have hac : (WShapeFun.app ⟨g1, w1.1⟩ (a.2.lift k ha)).T.Compat
              (WShapeFun.app ⟨g2, w2.1⟩ (a.2.lift k ha)).T :=
            (Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]
              exact WShapeFun.app_compat (f := ⟨g1, w1.1⟩) (g := ⟨g2, w2.1⟩) hfc (a.2.lift k ha))
          exact hac.mono h1.1 h2.1
        | bot | sort _ | nat | zero | succ _ | forallE _ _ =>
          rw [h2]; exact (compat_refl _).mono (le_refl _) (bot_le _)
      | bot | sort _ | nat | zero | succ _ | forallE _ _ =>
        rw [h1]; exact (compat_refl _).mono (bot_le _) (le_refl _)

theorem app_join_le {f₁ f₂ a : TShape} (hc : f₁.Compat f₂) :
    app (join f₁ f₂ hc) a ≤ join (app f₁ a) (app f₂ a) (app_compat hc) := by
  let k := max (max f₁.1 f₂.1) a.1
  have hm : max f₁.1 f₂.1 ≤ k + 1 := Nat.le_succ_of_le (Nat.le_max_left _ _)
  have hf1 : f₁.1 ≤ k + 1 := Nat.le_trans (Nat.le_max_left _ _) hm
  have hf2 : f₂.1 ≤ k + 1 := Nat.le_trans (Nat.le_max_right _ _) hm
  have ha : a.1 ≤ k := Nat.le_max_right _ _
  have hfc := (Compat.def hf1 hf2).1 hc
  have hj := app_def (f := join f₁ f₂ hc) (a := a) hm ha
  have h1 := app_def (f := f₁) (a := a) hf1 ha
  have h2 := app_def (f := f₂) (a := a) hf2 ha
  have hj_eq : (join f₁ f₂ hc).2.lift (k + 1) hm =
      (f₁.2.lift (k + 1) hf1).join (f₂.2.lift (k + 1) hf2) hfc := by
    apply Subtype.ext
    change ((f₁.2.lift (max f₁.1 f₂.1) _).1.join (f₂.2.lift (max f₁.1 f₂.1) _).1).lift (k + 1) = _
    rw [Shape.lift_join hm]
    simp only [WShape.join, WShape.lift, Shape.lift_lift (Nat.le_max_left f₁.1 f₂.1) hm,
      Shape.lift_lift (Nat.le_max_right f₁.1 f₂.1) hm]
  rw [hj_eq] at hj
  generalize hxL : f₁.2.lift (k + 1) hf1 = xL at h1 hfc hj
  generalize hxR : f₂.2.lift (k + 1) hf2 = xR at h2 hfc hj
  rcases xL with ⟨s1, w1⟩
  rcases xR with ⟨s2, w2⟩
  cases s1 with
  | bot =>
    have hjl : WShape.join (n := k + 1) ⟨ShapeS.bot, w1⟩ ⟨s2, w2⟩ hfc = ⟨s2, w2⟩ :=
      Subtype.ext Shape.bot_join
    rw [hjl] at hj
    cases s2 with
    | lam g2 => exact le_trans hj.1 (le_trans h2.2 (join_le_r _))
    | bot | sort _ | nat | zero | succ _ | forallE _ _ => rw [hj]; exact bot_le _
  | lam g1 =>
    cases s2 with
    | bot =>
      have hjl : WShape.join (n := k + 1) ⟨ShapeS.lam g1, w1⟩ ⟨ShapeS.bot, w2⟩ hfc = ⟨ShapeS.lam g1, w1⟩ :=
        Subtype.ext Shape.join_bot
      rw [hjl] at hj
      exact le_trans hj.1 (le_trans h1.2 (join_le_l _))
    | lam g2 =>
      have hstep := WShapeFun.app_join_le (f := ⟨g1, w1.1⟩) (g := ⟨g2, w2.1⟩) hfc (a.2.lift k ha)
      have hac : (WShapeFun.app ⟨g1, w1.1⟩ (a.2.lift k ha)).T.Compat
          (WShapeFun.app ⟨g2, w2.1⟩ (a.2.lift k ha)).T :=
        (Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
          dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]
          exact WShapeFun.app_compat (f := ⟨g1, w1.1⟩) (g := ⟨g2, w2.1⟩) hfc (a.2.lift k ha))
      have hstepT : (WShapeFun.app (WShapeFun.join ⟨g1, w1.1⟩ ⟨g2, w2.1⟩ hfc) (a.2.lift k ha)).T ≤
          join (WShapeFun.app ⟨g1, w1.1⟩ (a.2.lift k ha)).T (WShapeFun.app ⟨g2, w2.1⟩ (a.2.lift k ha)).T hac := by
        refine (LE.def (Nat.le_refl k) (Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩)).2 ?_
        change ((WShapeFun.app (WShapeFun.join ⟨g1, w1.1⟩ ⟨g2, w2.1⟩ hfc) (a.2.lift k ha)).1.lift k) ≤
          ((WShapeFun.app ⟨g1, w1.1⟩ (a.2.lift k ha)).1.lift (max k k) |>.join
            ((WShapeFun.app ⟨g2, w2.1⟩ (a.2.lift k ha)).1.lift (max k k))).lift k
        rw [Shape.lift_join (Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩),
          Shape.lift_lift (Nat.le_max_left k k) (Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩),
          Shape.lift_lift (Nat.le_max_right k k) (Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩),
          Shape.lift_self, Shape.lift_self, Shape.lift_self]
        exact hstep
      have hj1 : app (join f₁ f₂ hc) a ≤
          (WShapeFun.app (WShapeFun.join ⟨g1, w1.1⟩ ⟨g2, w2.1⟩ hfc) (a.2.lift k ha)).T := hj.1
      refine le_trans hj1 (le_trans hstepT (join_lub hac ?_ ?_))
      · exact le_trans h1.2 (join_le_l _)
      · exact le_trans h2.2 (join_le_r _)
    | sort _ | nat | zero | succ _ | forallE _ _ => cases hfc
  | sort r1 =>
    cases s2 with
    | bot =>
      have hjl : WShape.join (n := k + 1) ⟨ShapeS.sort r1, w1⟩ ⟨ShapeS.bot, w2⟩ hfc = ⟨ShapeS.sort r1, w1⟩ :=
        Subtype.ext Shape.join_bot
      rw [hjl] at hj; rw [hj]; exact bot_le _
    | sort r2 =>
      simp only [WShape.Compat, Shape.Compat, Shape.compat, beq_iff_eq] at hfc
      subst hfc
      simp only [WShape.join, Shape.join] at hj
      rw [hj]; exact bot_le _
    | nat | zero | succ _ | forallE _ _ | lam _ => cases hfc
  | nat =>
    cases s2 with
    | bot =>
      have hjl : WShape.join (n := k + 1) ⟨ShapeS.nat, w1⟩ ⟨ShapeS.bot, w2⟩ hfc = ⟨ShapeS.nat, w1⟩ :=
        Subtype.ext Shape.join_bot
      rw [hjl] at hj; rw [hj]; exact bot_le _
    | nat => simp only [WShape.join, Shape.join] at hj; rw [hj]; exact bot_le _
    | sort _ | zero | succ _ | forallE _ _ | lam _ => cases hfc
  | zero =>
    cases s2 with
    | bot =>
      have hjl : WShape.join (n := k + 1) ⟨ShapeS.zero, w1⟩ ⟨ShapeS.bot, w2⟩ hfc = ⟨ShapeS.zero, w1⟩ :=
        Subtype.ext Shape.join_bot
      rw [hjl] at hj; rw [hj]; exact bot_le _
    | zero => simp only [WShape.join, Shape.join] at hj; rw [hj]; exact bot_le _
    | sort _ | nat | succ _ | forallE _ _ | lam _ => cases hfc
  | succ k1 =>
    cases s2 with
    | bot =>
      have hjl : WShape.join (n := k + 1) ⟨ShapeS.succ k1, w1⟩ ⟨ShapeS.bot, w2⟩ hfc = ⟨ShapeS.succ k1, w1⟩ :=
        Subtype.ext Shape.join_bot
      rw [hjl] at hj; rw [hj]; exact bot_le _
    | succ k2 => simp only [WShape.join, Shape.join] at hj; rw [hj]; exact bot_le _
    | sort _ | nat | zero | forallE _ _ | lam _ => cases hfc
  | forallE a1 g1 =>
    cases s2 with
    | bot =>
      have hjl : WShape.join (n := k + 1) ⟨ShapeS.forallE a1 g1, w1⟩ ⟨ShapeS.bot, w2⟩ hfc =
          ⟨ShapeS.forallE a1 g1, w1⟩ := Subtype.ext Shape.join_bot
      rw [hjl] at hj; rw [hj]; exact bot_le _
    | forallE a2 g2 => simp only [WShape.join, Shape.join] at hj; rw [hj]; exact bot_le _
    | sort _ | nat | zero | succ _ | lam _ => cases hfc

end TShape

/-! ## 4. Shape typing (`HasType`, `HasDom`, `HasTypePi`, `HasTypeLam`) and `NatRecOut` -/

/-- Decidable domain-and-codomain check on a finite function graph. -/
def Shape.hasTypeCore {n : Nat} (ht : Shape n → Shape n → Bool)
    (f : ShapeFun n) (a : Shape n) (G : Shape n → Shape n) : Bool :=
  f.all fun p =>
    (f.any fun q => decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2) && ht q.1 a) && ht p.2 (G p.1)

/-- Decidable shape typing judgment `m : a` at rank `n`. -/
def Shape.hasType : ∀ {n}, Shape n → Shape n → Bool
  | 0 => fun m a =>
    match m, a with
    | .bot, _ => true
    | .sort _, .sort r => r
    | .nat, .sort r => r
    | _, _ => false
  | _ + 1 => fun m a =>
    match m, a with
    | .bot, .bot => true
    | .bot, .sort _ => true
    | .bot, .nat => true
    | .bot, .forallE d f => Shape.hasTypeCore Shape.hasType f d (fun _ => Shape.type)
    | .sort _, .sort r => r
    | .nat, .sort r => r
    | .zero, .nat => true
    | .succ k, .nat => Shape.hasType k Shape.nat
    | .forallE d f, .sort r => Shape.hasTypeCore Shape.hasType f d (fun _ => Shape.sort r)
    | .lam g, .forallE d f =>
        Shape.hasTypeCore Shape.hasType f d (fun _ => Shape.type) &&
        Shape.hasTypeCore Shape.hasType g d (ShapeFun.app f)
    | _, _ => false

def Shape.HasType {n : Nat} (m a : Shape n) : Prop := Shape.hasType m a = true
instance {n : Nat} (m a : Shape n) : Decidable (m.HasType a) :=
  inferInstanceAs (Decidable (Shape.hasType m a = true))

def Shape.HasDom {n : Nat} (f : ShapeFun n) (a : Shape n) : Prop :=
  ∀ x y, (x, y) ∈ f → ∃ x' y', (x', y') ∈ f ∧ x' ≤ x ∧ y ≤ y' ∧ x'.HasType a

def Shape.HasTypePi {n : Nat} (f : ShapeFun n) (a : Shape n) (r : Bool) : Prop :=
  Shape.HasDom f a ∧ ∀ x y, (x, y) ∈ f → y.HasType (.sort r)

def Shape.HasTypeLam {n : Nat} (g : ShapeFun n) (a : Shape n) (f : ShapeFun n) : Prop :=
  Shape.HasTypePi f a true ∧ Shape.HasDom g a ∧ ∀ x y, (x, y) ∈ g → y.HasType (ShapeFun.app f x)

theorem Shape.hasTypeCore_iff {n : Nat} {f : ShapeFun n} {a : Shape n} {G : Shape n → Shape n} :
    Shape.hasTypeCore Shape.hasType f a G = true ↔
      Shape.HasDom f a ∧ ∀ x y, (x, y) ∈ f → y.HasType (G x) := by
  simp only [Shape.hasTypeCore, Shape.HasDom, Shape.HasType, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Prod.forall, Prod.exists, forall_and, and_assoc]

theorem Shape.HasType.bot_sort {n : Nat} {r : Bool} : (Shape.bot (n := n)).HasType (.sort r) := by
  cases n <;> rfl

theorem Shape.HasType.bot_nat {n : Nat} : (Shape.bot (n := n)).HasType .nat := by
  cases n <;> rfl

theorem Shape.HasType.sort_type {n : Nat} {r : Bool} : (Shape.sort (n := n) r).HasType .type := by
  cases n <;> rfl

theorem Shape.HasType.nat_type {n : Nat} : (Shape.nat (n := n)).HasType .type := by
  cases n <;> rfl

theorem Shape.HasType.zero_nat {n : Nat} : Shape.HasType (n := n + 1) ShapeS.zero Shape.nat := rfl

theorem Shape.HasType.succ_nat_iff {n : Nat} {k : Shape n} :
    Shape.HasType (n := n + 1) (ShapeS.succ k) Shape.nat ↔ k.HasType Shape.nat := Iff.rfl

theorem Shape.HasType.bot_forallE_iff {n : Nat} {d : Shape n} {f : ShapeFun n} :
    Shape.HasType (n := n + 1) Shape.bot (ShapeS.forallE d f) ↔ Shape.HasTypePi f d true := by
  simpa [Shape.HasType, Shape.hasType, Shape.bot, Shape.HasTypePi, Shape.type] using
    (Shape.hasTypeCore_iff (f := f) (a := d) (G := fun _ => Shape.type))

theorem Shape.HasType.forallE_sort_iff {n : Nat} {d : Shape n} {f : ShapeFun n} {r : Bool} :
    Shape.HasType (n := n + 1) (ShapeS.forallE d f) (.sort r) ↔ Shape.HasTypePi f d r := by
  simpa [Shape.HasType, Shape.hasType, Shape.sort, Shape.HasTypePi] using
    (Shape.hasTypeCore_iff (f := f) (a := d) (G := fun _ => Shape.sort r))

theorem Shape.HasType.lam_forallE_iff {n : Nat} {g f : ShapeFun n} {d : Shape n} :
    Shape.HasType (n := n + 1) (ShapeS.lam g) (ShapeS.forallE d f) ↔ Shape.HasTypeLam g d f := by
  simp only [Shape.HasType, Shape.hasType, Bool.and_eq_true, Shape.hasTypeCore_iff,
    Shape.HasTypeLam, Shape.HasTypePi, Shape.type, and_assoc]

theorem Shape.HasType.bot_iff {n : Nat} {a : Shape n} :
    Shape.HasType .bot a ↔ a.HasType .type := by
  cases n with
  | zero => cases a <;> simp [Shape.HasType, Shape.hasType, Shape.bot, Shape.type, Shape.sort]
  | succ _ =>
    cases a with
    | bot | sort _ | nat | zero | succ _ | lam _ =>
      simp [Shape.HasType, Shape.hasType, Shape.bot, Shape.type, Shape.sort]
    | forallE d f =>
      rw [Shape.HasType.bot_forallE_iff, Shape.HasType.forallE_sort_iff]

theorem Shape.HasType.toType {n : Nat} {m : Shape n} {r : Bool}
    (h : m.HasType (.sort r)) : m.HasType .type := by
  induction n with
  | zero =>
    cases m <;> cases r <;> simp [Shape.HasType, Shape.hasType, Shape.sort, Shape.type] at h ⊢
  | succ k ih =>
    cases m with
    | bot | sort _ | nat | zero | succ _ | lam _ =>
      cases r <;> simp [Shape.HasType, Shape.hasType, Shape.sort, Shape.type] at h ⊢
    | forallE d f =>
      rw [Shape.HasType.forallE_sort_iff] at h ⊢
      exact ⟨h.1, fun x y hm => ih (h.2 x y hm)⟩

theorem Shape.HasType.isType {n : Nat} {m a : Shape n} (h : m.HasType a) : a.HasType .type := by
  cases n with
  | zero =>
    cases m <;> cases a <;> simp [Shape.HasType, Shape.hasType, Shape.type, Shape.sort] at h ⊢
  | succ k =>
    cases m with
    | bot => exact Shape.HasType.bot_iff.1 h
    | sort _ | nat =>
      cases a <;> simp [Shape.HasType, Shape.hasType, Shape.type, Shape.sort] at h ⊢
    | zero | succ _ =>
      cases a <;> simp [Shape.HasType, Shape.hasType, Shape.type, Shape.sort] at h ⊢
    | forallE d f =>
      cases a <;> simp [Shape.HasType, Shape.hasType, Shape.type, Shape.sort] at h ⊢
    | lam g =>
      cases a with
      | forallE d f =>
        rw [Shape.HasType.lam_forallE_iff] at h
        exact Shape.HasType.forallE_sort_iff.2 h.1
      | _ => cases h

theorem Shape.HasType.lift_iff {n m : Nat} {x a : Shape n} (le : n ≤ m) :
    (x.lift m).HasType (a.lift m) ↔ x.HasType a := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ _ => cases x <;> cases a <;> simp [Shape.lift, Shape.HasType, Shape.hasType]
  | succ n ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m' =>
      have le' : n ≤ m' := Nat.le_of_succ_le_succ le
      have hdom : ∀ (f : ShapeFun n) (d : Shape n),
          Shape.HasDom (ShapeFun.lift (Shape.lift m') f) (d.lift m') ↔ Shape.HasDom f d := by
        intro f d
        constructor
        · intro h x y hm
          obtain ⟨x', y', hm', hle1, hle2, ht'⟩ := h (x.lift m') (y.lift m') (List.mem_map.2 ⟨(x, y), hm, rfl⟩)
          obtain ⟨⟨a', b'⟩, hm0, hxy⟩ := List.mem_map.1 hm'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          exact ⟨a', b', hm0, (Shape.lift_le_lift le').1 hle1, (Shape.lift_le_lift le').1 hle2, (ih le').1 ht'⟩
        · intro h _ _ hm
          obtain ⟨⟨x, y⟩, hm0, hxy⟩ := List.mem_map.1 hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          obtain ⟨x', y', hm', hle1, hle2, ht'⟩ := h x y hm0
          exact ⟨x'.lift m', y'.lift m', List.mem_map.2 ⟨(x', y'), hm', rfl⟩,
            (Shape.lift_le_lift le').2 hle1, (Shape.lift_le_lift le').2 hle2, (ih le').2 ht'⟩
      have hpi : ∀ (f : ShapeFun n) (d : Shape n) (r : Bool),
          Shape.HasTypePi (ShapeFun.lift (Shape.lift m') f) (d.lift m') r ↔ Shape.HasTypePi f d r := by
        intro f d r
        refine and_congr (hdom f d) ⟨fun h x y hm => ?_, fun h _ _ hm => ?_⟩
        · have hy := h (x.lift m') (y.lift m') (List.mem_map.2 ⟨(x, y), hm, rfl⟩)
          rw [← Shape.lift_sort le'] at hy
          exact (ih le').1 hy
        · obtain ⟨⟨x, y⟩, hm0, hxy⟩ := List.mem_map.1 hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          rw [← Shape.lift_sort le']
          exact (ih le').2 (h x y hm0)
      cases x with
      | bot =>
        cases a with
        | forallE d f =>
          change Shape.HasType (n := m' + 1) Shape.bot
              (ShapeS.forallE (d.lift m') (ShapeFun.lift (Shape.lift m') f)) ↔
            Shape.HasType (n := n + 1) Shape.bot (ShapeS.forallE d f)
          rw [Shape.HasType.bot_forallE_iff, Shape.HasType.bot_forallE_iff]
          exact hpi f d true
        | bot | sort _ | nat | zero | succ _ | lam _ =>
          simp [Shape.lift, Shape.HasType, Shape.hasType]
      | sort r =>
        cases a <;> simp [Shape.lift, Shape.HasType, Shape.hasType]
      | nat =>
        cases a <;> simp [Shape.lift, Shape.HasType, Shape.hasType]
      | zero =>
        cases a <;> simp [Shape.lift, Shape.HasType, Shape.hasType]
      | succ k =>
        cases a with
        | nat =>
          change (k.lift m').HasType Shape.nat ↔ k.HasType Shape.nat
          rw [← Shape.lift_nat le']
          exact ih le'
        | bot | sort _ | zero | succ _ | forallE _ _ | lam _ =>
          simp [Shape.lift, Shape.HasType, Shape.hasType]
      | forallE d f =>
        cases a with
        | sort r =>
          change Shape.HasType (n := m' + 1)
              (ShapeS.forallE (d.lift m') (ShapeFun.lift (Shape.lift m') f)) (.sort r) ↔
            Shape.HasType (n := n + 1) (ShapeS.forallE d f) (.sort r)
          rw [Shape.HasType.forallE_sort_iff, Shape.HasType.forallE_sort_iff]
          exact hpi f d r
        | bot | nat | zero | succ _ | forallE _ _ | lam _ =>
          simp [Shape.lift, Shape.HasType, Shape.hasType]
      | lam g =>
        cases a with
        | forallE d f =>
          change Shape.HasType (n := m' + 1) (ShapeS.lam (ShapeFun.lift (Shape.lift m') g))
              (ShapeS.forallE (d.lift m') (ShapeFun.lift (Shape.lift m') f)) ↔
            Shape.HasType (n := n + 1) (ShapeS.lam g) (ShapeS.forallE d f)
          rw [Shape.HasType.lam_forallE_iff, Shape.HasType.lam_forallE_iff]
          refine and_congr (hpi f d true) (and_congr (hdom g d) ⟨fun h x y hm => ?_, fun h _ _ hm => ?_⟩)
          · have hy := h (x.lift m') (y.lift m') (List.mem_map.2 ⟨(x, y), hm, rfl⟩)
            rw [← ShapeFun.lift_app le'] at hy
            exact (ih le').1 hy
          · obtain ⟨⟨x, y⟩, hm0, hxy⟩ := List.mem_map.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
            rw [← ShapeFun.lift_app le']
            exact (ih le').2 (h x y hm0)
        | bot | sort _ | nat | zero | succ _ | lam _ =>
          simp [Shape.lift, Shape.HasType, Shape.hasType]

theorem Shape.HasDom.isType {n : Nat} {f : ShapeFun n} {a : Shape n}
    (hf : ShapeFun.WF Shape.WF f) (hd : Shape.HasDom f a) : a.HasType .type := by
  obtain ⟨y, hy⟩ := hf.1.1
  obtain ⟨x', _, _, hx'b, _, ht⟩ := hd .bot y hy
  have hxb : x' = .bot := Shape.le_bot.1 hx'b
  subst hxb
  exact Shape.HasType.bot_iff.1 ht

theorem Shape.HasType.app_pi {n : Nat} {f : ShapeFun n} {a : Shape n} {r : Bool}
    (hf : ShapeFun.WF Shape.WF f) (hpi : Shape.HasTypePi f a r) {x : Shape n} (hx : x.WF) :
    (ShapeFun.app f x).HasType (.sort r) := by
  obtain ⟨x0, y0, hm, _, heq, _⟩ := hf.app_spec hx
  rw [heq]
  exact hpi.2 x0 y0 hm

theorem Shape.HasType.mono_r {n : Nat} {m a₁ a₂ : Shape n}
    (hm : m.WF) (ha₁ : a₁.WF) (ha₂ : a₂.WF)
    (hle : a₁ ≤ a₂) (ht₂ : a₂.HasType .type) (ht₁ : m.HasType a₁) : m.HasType a₂ := by
  induction n with
  | zero =>
    cases m <;> cases a₁ <;> cases a₂ <;>
      simp [LE.le, Shape.le, Shape.HasType, Shape.hasType, Shape.type, Shape.sort] at hle ht₂ ht₁ ⊢
    all_goals subst hle; exact ht₁
  | succ k ih =>
    cases m with
    | bot => exact Shape.HasType.bot_iff.2 ht₂
    | sort _ =>
      cases a₁ with
      | sort r₁ =>
        cases a₂ with
        | sort r₂ =>
          simp only [LE.le, Shape.le, beq_iff_eq] at hle; subst hle; exact ht₁
        | _ => cases hle
      | _ => cases ht₁
    | nat =>
      cases a₁ with
      | sort r₁ =>
        cases a₂ with
        | sort r₂ =>
          simp only [LE.le, Shape.le, beq_iff_eq] at hle; subst hle; exact ht₁
        | _ => cases hle
      | _ => cases ht₁
    | zero =>
      cases a₁ with
      | nat =>
        cases a₂ with
        | nat => exact ht₁
        | _ => cases hle
      | _ => cases ht₁
    | succ x =>
      cases a₁ with
      | nat =>
        cases a₂ with
        | nat => exact ht₁
        | _ => cases hle
      | _ => cases ht₁
    | forallE d f =>
      cases a₁ with
      | sort r₁ =>
        cases a₂ with
        | sort r₂ =>
          simp only [LE.le, Shape.le, beq_iff_eq] at hle; subst hle; exact ht₁
        | _ => cases hle
      | _ => cases ht₁
    | lam g =>
      cases a₁ with
      | forallE d₁ f₁ =>
        cases a₂ with
        | forallE d₂ f₂ =>
          simp only [LE.le, Shape.le, Bool.and_eq_true] at hle
          rw [Shape.HasType.lam_forallE_iff] at ht₁ ⊢
          have hpi₂ : Shape.HasTypePi f₂ d₂ true := Shape.HasType.forallE_sort_iff.1 ht₂
          have hd₂ : d₂.HasType .type := Shape.HasDom.isType ha₂.2 hpi₂.1
          refine ⟨hpi₂, ?_, ?_⟩
          · intro x y hxy
            obtain ⟨x', y', hm', hx', hy', htd₁⟩ := ht₁.2.1 x y hxy
            exact ⟨x', y', hm', hx', hy',
              ih (hm.1.2 (x', y') hm').1 ha₁.1 ha₂.1 hle.1 hd₂ htd₁⟩
          · intro x y hxy
            have hwx := (hm.1.2 (x, y) hxy).1
            have hwy := (hm.1.2 (x, y) hxy).2
            exact ih hwy (ha₁.2.app_wf hwx) (ha₂.2.app_wf hwx)
              (ha₁.2.app_mono_l ha₂.2 hle.2 hwx)
              (Shape.HasType.app_pi ha₂.2 hpi₂ hwx)
              (ht₁.2.2 x y hxy)
        | _ => cases hle
      | _ => cases ht₁

theorem Shape.HasType.app_lam {n : Nat} {g f : ShapeFun n} {d : Shape n}
    (hg : ShapeFun.WF Shape.WF g) (hf : ShapeFun.WF Shape.WF f)
    (hlam : Shape.HasTypeLam g d f) {x : Shape n} (hx : x.WF) :
    (ShapeFun.app g x).HasType (ShapeFun.app f x) := by
  obtain ⟨x0, y0, hm, hx0, heq, _⟩ := hg.app_spec hx
  rw [heq]
  have hwx0 := (hg.2 (x0, y0) hm).1
  have hwy0 := (hg.2 (x0, y0) hm).2
  exact Shape.HasType.mono_r hwy0 (hf.app_wf hwx0) (hf.app_wf hx)
    (hf.app_mono_r hwx0 hx hx0) (Shape.HasType.app_pi hf hlam.1 hx) (hlam.2.2 x0 y0 hm)

theorem Shape.HasType.proofIrrel {n : Nat} {m a : Shape n}
    (hm : m.WF) (ha : a.WF) (hp : a.HasType (.sort false)) (ht : m.HasType a) :
    m = Shape.bot := by
  induction n with
  | zero =>
    cases a with
    | bot => cases m <;> first | rfl | cases ht
    | sort _ | nat => cases hp
  | succ k ih =>
    cases a with
    | bot => cases m <;> first | rfl | cases ht
    | sort _ | nat | zero | succ _ | lam _ => cases hp
    | forallE d f =>
      have hpi : Shape.HasTypePi f d false := Shape.HasType.forallE_sort_iff.1 hp
      cases m with
      | bot => rfl
      | lam g =>
        rw [Shape.HasType.lam_forallE_iff] at ht
        obtain ⟨⟨x, y⟩, hxy, hne⟩ := hm.2
        have hwx := (hm.1.2 (x, y) hxy).1
        have hwy := (hm.1.2 (x, y) hxy).2
        have hy_bot : y = Shape.bot :=
          ih hwy (ha.2.app_wf hwx) (Shape.HasType.app_pi ha.2 hpi hwx) (ht.2.2 x y hxy)
        dsimp only at hne
        exact absurd (by rw [hy_bot]; exact Shape.bot_le) hne
      | sort _ | nat | zero | succ _ | forallE _ _ => cases ht

theorem Shape.HasType.retype {n : Nat} {m m' : Shape n} {r₁ r₂ : Bool}
    (hm : m.WF) (hm' : m'.WF) (hle : m ≤ m')
    (h1 : m.HasType (.sort r₁)) (h2 : m'.HasType (.sort r₂)) :
    m.HasType (.sort r₂) := by
  induction n with
  | zero =>
    cases m <;> cases m' <;>
      simp [LE.le, Shape.le, Shape.HasType, Shape.hasType, Shape.sort] at hle h1 h2 ⊢
    all_goals exact h2
  | succ k ih =>
    cases m with
    | bot => exact Shape.HasType.bot_sort
    | sort _ =>
      cases m' with
      | sort _ => exact h2
      | _ => cases hle
    | nat =>
      cases m' with
      | nat => exact h2
      | _ => cases hle
    | zero | succ _ | lam _ => cases h1
    | forallE d f =>
      cases m' with
      | forallE d' f' =>
        simp only [LE.le, Shape.le, Bool.and_eq_true] at hle
        rw [Shape.HasType.forallE_sort_iff] at h1 h2 ⊢
        refine ⟨h1.1, fun x y hxy => ?_⟩
        obtain ⟨x', y', hmem', _, hy'⟩ := ShapeFun.LE.iff.1 hle.2 x y hxy
        exact ih (hm.2.2 (x, y) hxy).2 (hm'.2.2 (x', y') hmem').2 hy' (h1.2 x y hxy) (h2.2 x' y' hmem')
      | _ => cases hle

theorem Shape.join_sort {n : Nat} (r : Bool) :
    (Shape.sort (n := n) r).join (Shape.sort r) = Shape.sort r := by
  cases n <;> cases r <;> rfl

theorem Shape.join_nat {n : Nat} :
    (Shape.nat (n := n)).join Shape.nat = Shape.nat := by
  cases n <;> rfl

theorem Shape.HasType.join {n : Nat} {m₁ m₂ a₁ a₂ : Shape n}
    (hm₁ : m₁.WF) (hm₂ : m₂.WF) (ha₁ : a₁.WF) (ha₂ : a₂.WF)
    (hcm : m₁.Compat m₂) (hca : a₁.Compat a₂)
    (ht₁ : m₁.HasType a₁) (ht₂ : m₂.HasType a₂) :
    (m₁.join m₂).HasType (a₁.join a₂) := by
  induction n with
  | zero =>
    rcases m₁ with _ | ⟨_ | _⟩ | _ <;> rcases m₂ with _ | ⟨_ | _⟩ | _ <;>
      rcases a₁ with _ | ⟨_ | _⟩ | _ <;> rcases a₂ with _ | ⟨_ | _⟩ | _ <;>
      simp [Shape.Compat, Shape.compat, Shape.HasType, Shape.hasType, Shape.join] at hcm hca ht₁ ht₂ ⊢
  | succ k ih =>
    have hdom_join : ∀ {f₁ f₂ : ShapeFun k} {d₁ d₂ : Shape k},
        ShapeFun.WF Shape.WF f₁ → ShapeFun.WF Shape.WF f₂ → d₁.WF → d₂.WF →
        ShapeFun.Compat f₁ f₂ → d₁.Compat d₂ →
        Shape.HasDom f₁ d₁ → Shape.HasDom f₂ d₂ →
        Shape.HasDom (ShapeFun.join Shape.join f₁ f₂) (d₁.join d₂) := by
      intro f₁ f₂ d₁ d₂ hf₁ hf₂ hd₁ hd₂ hcf hcd hdom₁ hdom₂ x y hxy
      obtain ⟨p, hp, q, hq, hcpq, heq⟩ := ShapeFun.mem_join.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hkw : (p.1.join q.1).WF := (hf₁.2 p hp).1.join_wf (hf₂.2 q hq).1 hcpq
      obtain ⟨x1, y1, hm1, hx1k, heq1, _⟩ := hf₁.app_spec hkw
      obtain ⟨x2, y2, hm2, hx2k, heq2, _⟩ := hf₂.app_spec hkw
      obtain ⟨x1', y1', hm1', hx1', hy1', htx1'⟩ := hdom₁ x1 y1 hm1
      obtain ⟨x2', y2', hm2', hx2', hy2', htx2'⟩ := hdom₂ x2 y2 hm2
      have hx1'k : x1' ≤ p.1.join q.1 := Shape.le_trans hx1' hx1k
      have hx2'k : x2' ≤ p.1.join q.1 := Shape.le_trans hx2' hx2k
      have hcx' : x1'.Compat x2' := hkw.compat_refl.mono hx1'k hx2'k
      have hwx1' := (hf₁.2 (x1', y1') hm1').1
      have hwx2' := (hf₂.2 (x2', y2') hm2').1
      have hk'w : (x1'.join x2').WF := hwx1'.join_wf hwx2' hcx'
      have hk'le : x1'.join x2' ≤ p.1.join q.1 := hwx1'.join_lub hwx2' hkw hcx' hx1'k hx2'k
      have hy1_le : ShapeFun.app f₁ (p.1.join q.1) ≤ ShapeFun.app f₁ (x1'.join x2') := by
        rw [heq1]
        exact Shape.le_trans hy1' (Shape.le_trans (hf₁.app_of_mem hm1')
          (hf₁.app_mono_r hwx1' hk'w (hwx1'.join_le_l hwx2' hcx')))
      have hy2_le : ShapeFun.app f₂ (p.1.join q.1) ≤ ShapeFun.app f₂ (x1'.join x2') := by
        rw [heq2]
        exact Shape.le_trans hy2' (Shape.le_trans (hf₂.app_of_mem hm2')
          (hf₂.app_mono_r hwx2' hk'w (hwx1'.join_le_r hwx2' hcx')))
      have hck := hf₁.app_compat hf₂ hcf hkw
      have hck' := hf₁.app_compat hf₂ hcf hk'w
      have hj_le : (ShapeFun.app f₁ (p.1.join q.1)).join (ShapeFun.app f₂ (p.1.join q.1)) ≤
          (ShapeFun.app f₁ (x1'.join x2')).join (ShapeFun.app f₂ (x1'.join x2')) :=
        (hf₁.app_wf hkw).join_lub (hf₂.app_wf hkw) ((hf₁.app_wf hk'w).join_wf (hf₂.app_wf hk'w) hck') hck
          (Shape.le_trans hy1_le ((hf₁.app_wf hk'w).join_le_l (hf₂.app_wf hk'w) hck'))
          (Shape.le_trans hy2_le ((hf₁.app_wf hk'w).join_le_r (hf₂.app_wf hk'w) hck'))
      refine ⟨x1'.join x2', (ShapeFun.app f₁ (x1'.join x2')).join (ShapeFun.app f₂ (x1'.join x2')),
        ShapeFun.mem_join.2 ⟨(x1', y1'), hm1', (x2', y2'), hm2', hcx', rfl⟩,
        hk'le, hj_le, ih hwx1' hwx2' hd₁ hd₂ hcx' hcd htx1' htx2'⟩
    have hpi_join : ∀ {f₁ f₂ : ShapeFun k} {d₁ d₂ : Shape k} {r : Bool},
        ShapeFun.WF Shape.WF f₁ → ShapeFun.WF Shape.WF f₂ → d₁.WF → d₂.WF →
        ShapeFun.Compat f₁ f₂ → d₁.Compat d₂ →
        Shape.HasTypePi f₁ d₁ r → Shape.HasTypePi f₂ d₂ r →
        Shape.HasTypePi (ShapeFun.join Shape.join f₁ f₂) (d₁.join d₂) r := by
      intro f₁ f₂ d₁ d₂ r hf₁ hf₂ hd₁ hd₂ hcf hcd hp1 hp2
      refine ⟨hdom_join hf₁ hf₂ hd₁ hd₂ hcf hcd hp1.1 hp2.1, fun x y hxy => ?_⟩
      obtain ⟨p, hp, q, hq, hcpq, heq⟩ := ShapeFun.mem_join.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hkw : (p.1.join q.1).WF := (hf₁.2 p hp).1.join_wf (hf₂.2 q hq).1 hcpq
      have hck := hf₁.app_compat hf₂ hcf hkw
      have hres := ih (hf₁.app_wf hkw) (hf₂.app_wf hkw) Shape.WF.sort Shape.WF.sort hck
        Shape.WF.sort.compat_refl (Shape.HasType.app_pi hf₁ hp1 hkw) (Shape.HasType.app_pi hf₂ hp2 hkw)
      rwa [Shape.join_sort] at hres
    have hbot_case : ∀ {a₁ a₂ : Shape (k + 1)}, a₁.WF → a₂.WF → a₁.Compat a₂ →
        a₁.HasType .type → a₂.HasType .type → (a₁.join a₂).HasType .type := by
      intro a₁ a₂ ha₁' ha₂' hca' ht1' ht2'
      cases a₁ with
      | bot => exact Shape.bot_join (n := k + 1) (x := a₂) ▸ ht2'
      | sort r₁ =>
        cases a₂ with
        | bot => exact Shape.join_bot (n := k + 1) (x := ShapeS.sort r₁) ▸ ht1'
        | sort r₂ =>
          simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hca'; subst hca'
          simpa [Shape.join] using ht1'
        | _ => cases hca'
      | nat =>
        cases a₂ with
        | bot => exact Shape.join_bot (n := k + 1) (x := ShapeS.nat) ▸ ht1'
        | nat => exact Shape.HasType.nat_type
        | _ => cases hca'
      | zero | succ _ | lam _ => cases ht1'
      | forallE d₁ f₁ =>
        cases a₂ with
        | bot => exact Shape.join_bot (n := k + 1) (x := ShapeS.forallE d₁ f₁) ▸ ht1'
        | forallE d₂ f₂ =>
          simp only [Shape.Compat, Shape.compat, Bool.and_eq_true] at hca'
          rw [Shape.HasType.forallE_sort_iff] at ht1' ht2'
          change Shape.HasType (n := k + 1) (ShapeS.forallE (d₁.join d₂) (ShapeFun.join Shape.join f₁ f₂)) .type
          exact Shape.HasType.forallE_sort_iff.2 (hpi_join ha₁'.2 ha₂'.2 ha₁'.1 ha₂'.1 hca'.2 hca'.1 ht1' ht2')
        | _ => cases hca'
    cases m₁ with
    | bot =>
      change m₂.HasType (a₁.join a₂)
      exact Shape.HasType.mono_r hm₂ ha₂ (ha₁.join_wf ha₂ hca) (ha₁.join_le_r ha₂ hca)
        (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₂
    | sort r₁ =>
      cases m₂ with
      | bot =>
        change Shape.HasType (n := k + 1) (ShapeS.sort r₁) (a₁.join a₂)
        exact Shape.HasType.mono_r hm₁ ha₁ (ha₁.join_wf ha₂ hca) (ha₁.join_le_l ha₂ hca)
          (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₁
      | sort r₂ =>
        simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hcm; subst hcm
        cases a₁ with
        | sort s₁ =>
          cases a₂ with
          | sort s₂ =>
            simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hca; subst hca
            simpa [Shape.join] using ht₁
          | _ => cases ht₂
        | _ => cases ht₁
      | _ => cases hcm
    | nat =>
      cases m₂ with
      | bot =>
        change Shape.HasType (n := k + 1) ShapeS.nat (a₁.join a₂)
        exact Shape.HasType.mono_r hm₁ ha₁ (ha₁.join_wf ha₂ hca) (ha₁.join_le_l ha₂ hca)
          (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₁
      | nat =>
        cases a₁ with
        | sort s₁ =>
          cases a₂ with
          | sort s₂ =>
            simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hca; subst hca
            simpa [Shape.join] using ht₁
          | _ => cases ht₂
        | _ => cases ht₁
      | _ => cases hcm
    | zero =>
      cases m₂ with
      | bot =>
        change Shape.HasType (n := k + 1) ShapeS.zero (a₁.join a₂)
        exact Shape.HasType.mono_r hm₁ ha₁ (ha₁.join_wf ha₂ hca) (ha₁.join_le_l ha₂ hca)
          (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₁
      | zero =>
        cases a₁ with
        | nat =>
          cases a₂ with
          | nat => exact Shape.HasType.zero_nat
          | _ => cases ht₂
        | _ => cases ht₁
      | _ => cases hcm
    | succ x₁ =>
      cases m₂ with
      | bot =>
        change Shape.HasType (n := k + 1) (ShapeS.succ x₁) (a₁.join a₂)
        exact Shape.HasType.mono_r hm₁ ha₁ (ha₁.join_wf ha₂ hca) (ha₁.join_le_l ha₂ hca)
          (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₁
      | succ x₂ =>
        cases a₁ with
        | nat =>
          cases a₂ with
          | nat =>
            have hres := ih hm₁ hm₂ Shape.WF.nat Shape.WF.nat hcm Shape.WF.nat.compat_refl ht₁ ht₂
            rw [Shape.join_nat] at hres
            exact hres
          | _ => cases ht₂
        | _ => cases ht₁
      | _ => cases hcm
    | forallE d₁ f₁ =>
      cases m₂ with
      | bot =>
        change Shape.HasType (n := k + 1) (ShapeS.forallE d₁ f₁) (a₁.join a₂)
        exact Shape.HasType.mono_r hm₁ ha₁ (ha₁.join_wf ha₂ hca) (ha₁.join_le_l ha₂ hca)
          (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₁
      | forallE d₂ f₂ =>
        simp only [Shape.Compat, Shape.compat, Bool.and_eq_true] at hcm
        cases a₁ with
        | sort r₁ =>
          cases a₂ with
          | sort r₂ =>
            simp only [Shape.Compat, Shape.compat, beq_iff_eq] at hca; subst hca
            change Shape.HasType (n := k + 1) (ShapeS.forallE d₁ f₁) (.sort r₁) at ht₁
            change Shape.HasType (n := k + 1) (ShapeS.forallE d₂ f₂) (.sort r₁) at ht₂
            rw [Shape.HasType.forallE_sort_iff] at ht₁ ht₂
            have hjs : (Shape.sort (n := k + 1) r₁).join (Shape.sort r₁) = Shape.sort r₁ :=
              Shape.join_sort r₁
            change Shape.HasType (n := k + 1)
              (ShapeS.forallE (d₁.join d₂) (ShapeFun.join Shape.join f₁ f₂))
              ((Shape.sort (n := k + 1) r₁).join (Shape.sort r₁))
            rw [hjs]
            exact Shape.HasType.forallE_sort_iff.2
              (hpi_join hm₁.2 hm₂.2 hm₁.1 hm₂.1 hcm.2 hcm.1 ht₁ ht₂)
          | _ => cases ht₂
        | _ => cases ht₁
      | _ => cases hcm
    | lam g₁ =>
      cases m₂ with
      | bot =>
        change Shape.HasType (n := k + 1) (ShapeS.lam g₁) (a₁.join a₂)
        exact Shape.HasType.mono_r hm₁ ha₁ (ha₁.join_wf ha₂ hca) (ha₁.join_le_l ha₂ hca)
          (hbot_case ha₁ ha₂ hca ht₁.isType ht₂.isType) ht₁
      | lam g₂ =>
        cases a₁ with
        | forallE d₁ f₁ =>
          cases a₂ with
          | forallE d₂ f₂ =>
            simp only [Shape.Compat, Shape.compat, Bool.and_eq_true] at hca
            rw [Shape.HasType.lam_forallE_iff] at ht₁ ht₂
            change Shape.HasType (n := k + 1) (ShapeS.lam (ShapeFun.join Shape.join g₁ g₂))
              (ShapeS.forallE (d₁.join d₂) (ShapeFun.join Shape.join f₁ f₂))
            rw [Shape.HasType.lam_forallE_iff]
            have hpiJ := hpi_join ha₁.2 ha₂.2 ha₁.1 ha₂.1 hca.2 hca.1 ht₁.1 ht₂.1
            obtain ⟨hf1J, hf2J, hfJw, _⟩ := ha₁.2.join_spec ha₂.2 hca.2
            refine ⟨hpiJ, hdom_join hm₁.1 hm₂.1 ha₁.1 ha₂.1 hcm hca.1 ht₁.2.1 ht₂.2.1, fun x y hxy => ?_⟩
            obtain ⟨p, hp, q, hq, hcpq, heq⟩ := ShapeFun.mem_join.1 hxy
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have hkw : (p.1.join q.1).WF := (hm₁.1.2 p hp).1.join_wf (hm₂.1.2 q hq).1 hcpq
            have h1 := Shape.HasType.app_lam hm₁.1 ha₁.2 ht₁ hkw
            have h2 := Shape.HasType.app_lam hm₂.1 ha₂.2 ht₂ hkw
            have hcg := hm₁.1.app_compat hm₂.1 hcm hkw
            have hcf := ha₁.2.app_compat ha₂.2 hca.2 hkw
            have hJ := ih (hm₁.1.app_wf hkw) (hm₂.1.app_wf hkw) (ha₁.2.app_wf hkw) (ha₂.2.app_wf hkw) hcg hcf h1 h2
            have hleJ : (ShapeFun.app f₁ (p.1.join q.1)).join (ShapeFun.app f₂ (p.1.join q.1)) ≤
                ShapeFun.app (ShapeFun.join Shape.join f₁ f₂) (p.1.join q.1) :=
              (ha₁.2.app_wf hkw).join_lub (ha₂.2.app_wf hkw) (hfJw.app_wf hkw) hcf
                (ha₁.2.app_mono_l hfJw hf1J hkw) (ha₂.2.app_mono_l hfJw hf2J hkw)
            exact Shape.HasType.mono_r ((hm₁.1.app_wf hkw).join_wf (hm₂.1.app_wf hkw) hcg)
              ((ha₁.2.app_wf hkw).join_wf (ha₂.2.app_wf hkw) hcf) (hfJw.app_wf hkw)
              hleJ (Shape.HasType.app_pi hfJw hpiJ hkw) hJ
          | _ => cases ht₂
        | _ => cases ht₁
      | _ => cases hcm

/-! ### `WShape.HasType` and `TShape.HasType` wrappers -/

namespace WShape

def HasType {n : Nat} (m a : WShape n) : Prop := m.1.HasType a.1
def HasDom {n : Nat} (f : WShapeFun n) (a : WShape n) : Prop := Shape.HasDom f.1 a.1
def HasTypePi {n : Nat} (f : WShapeFun n) (a : WShape n) (r : Bool) : Prop := Shape.HasTypePi f.1 a.1 r
def HasTypeLam {n : Nat} (g : WShapeFun n) (a : WShape n) (f : WShapeFun n) : Prop := Shape.HasTypeLam g.1 a.1 f.1

theorem HasType.toType {n : Nat} {m : WShape n} {r : Bool} (h : m.HasType (sort r)) : m.HasType type :=
  Shape.HasType.toType h

theorem HasType.isType {n : Nat} {m a : WShape n} (h : m.HasType a) : a.HasType type :=
  Shape.HasType.isType h

theorem HasType.bot_iff {n : Nat} {a : WShape n} : (bot (n := n)).HasType a ↔ a.HasType type :=
  Shape.HasType.bot_iff

theorem HasType.lift_iff {n m : Nat} {x a : WShape n} (le : n ≤ m) :
    (x.lift m le).HasType (a.lift m le) ↔ x.HasType a := Shape.HasType.lift_iff le

theorem HasType.mono_r {n : Nat} {m a₁ a₂ : WShape n} (hle : a₁ ≤ a₂) (ht₂ : a₂.HasType type)
    (ht₁ : m.HasType a₁) : m.HasType a₂ := Shape.HasType.mono_r m.2 a₁.2 a₂.2 hle ht₂ ht₁

theorem HasType.proofIrrel {n : Nat} {m a : WShape n} (hp : a.HasType (sort false))
    (ht : m.HasType a) : m = bot := Subtype.ext (Shape.HasType.proofIrrel m.2 a.2 hp ht)

theorem HasType.retype {n : Nat} {m m' : WShape n} {r₁ r₂ : Bool} (hle : m ≤ m')
    (h1 : m.HasType (sort r₁)) (h2 : m'.HasType (sort r₂)) : m.HasType (sort r₂) :=
  Shape.HasType.retype m.2 m'.2 hle h1 h2

theorem HasType.join {n : Nat} {m₁ m₂ a₁ a₂ : WShape n} (hcm : m₁.Compat m₂) (hca : a₁.Compat a₂)
    (h1 : m₁.HasType a₁) (h2 : m₂.HasType a₂) : (m₁.join m₂ hcm).HasType (a₁.join a₂ hca) :=
  Shape.HasType.join m₁.2 m₂.2 a₁.2 a₂.2 hcm hca h1 h2

theorem HasType.nat_cases_zero {m : WShape 0} (h : m.HasType nat) : m = bot := by
  rcases m with ⟨s, ws⟩
  cases s with
  | bot => rfl
  | sort _ | nat => cases h

theorem HasType.nat_cases {n : Nat} {m : WShape (n + 1)} (h : m.HasType nat) :
    m = bot ∨ m = zero ∨ ∃ k : WShape n, m = succ k ∧ k.HasType nat := by
  rcases m with ⟨s, ws⟩
  cases s with
  | bot => exact Or.inl rfl
  | zero => exact Or.inr (Or.inl rfl)
  | succ k => exact Or.inr (Or.inr ⟨⟨k, ws⟩, rfl, h⟩)
  | sort _ | nat | forallE _ _ | lam _ => cases h

end WShape

namespace TShape

def HasType (m a : TShape) : Prop :=
  (m.2.lift (max m.1 a.1) (Nat.le_max_left _ _)).HasType (a.2.lift (max m.1 a.1) (Nat.le_max_right _ _))

theorem HasType.def {m a : TShape} {k : Nat} (hm : m.1 ≤ k) (ha : a.1 ≤ k) :
    m.HasType a ↔ (m.2.lift k hm).HasType (a.2.lift k ha) := by
  have hmk : max m.1 a.1 ≤ k := Nat.max_le.2 ⟨hm, ha⟩
  change (m.2.lift (max m.1 a.1) _).HasType (a.2.lift (max m.1 a.1) _) ↔ _
  rw [← WShape.HasType.lift_iff hmk, WShape.lift_lift, WShape.lift_lift]

theorem HasType.T_iff {n : Nat} {m a : WShape n} : m.T.HasType a.T ↔ m.HasType a := by
  rw [HasType.def (Nat.le_refl n) (Nat.le_refl n)]
  dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]

theorem HasType.toType {m : TShape} {r : Bool} (h : m.HasType (sort r)) : m.HasType type := by
  rw [HasType.def (Nat.le_refl m.1) (Nat.zero_le m.1)] at h ⊢
  dsimp only [sort, type] at h ⊢
  rw [WShape.lift_self, WShape.lift_sort] at h ⊢
  exact h.toType

theorem HasType.isType {m a : TShape} (h : m.HasType a) : a.HasType type := by
  let k := max m.1 a.1
  have hm : m.1 ≤ k := Nat.le_max_left _ _
  have ha : a.1 ≤ k := Nat.le_max_right _ _
  rw [HasType.def ha (Nat.zero_le k)]
  dsimp only [type, sort]; rw [WShape.lift_sort]
  exact ((HasType.def hm ha).1 h).isType

theorem HasType.bot_iff {a : TShape} : bot.HasType a ↔ a.HasType type := by
  rw [HasType.def (Nat.zero_le a.1) (Nat.le_refl a.1), HasType.def (Nat.le_refl a.1) (Nat.zero_le a.1)]
  dsimp only [bot, type, sort]
  rw [WShape.lift_bot, WShape.lift_self, WShape.lift_sort]
  exact WShape.HasType.bot_iff

theorem HasType.mono_r {m a₁ a₂ : TShape} (hle : a₁ ≤ a₂) (ht₂ : a₂.HasType type)
    (ht₁ : m.HasType a₁) : m.HasType a₂ := by
  let k := max m.1 (max a₁.1 a₂.1)
  have hm : m.1 ≤ k := Nat.le_max_left _ _
  have ha1 : a₁.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have ha2 : a₂.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have ht2' : (a₂.2.lift k ha2).HasType WShape.type := by
    have := (HasType.def ha2 (Nat.zero_le k)).1 ht₂
    dsimp only [type, sort] at this; rwa [WShape.lift_sort] at this
  exact (HasType.def hm ha2).2
    (WShape.HasType.mono_r ((LE.def ha1 ha2).1 hle) ht2' ((HasType.def hm ha1).1 ht₁))

theorem HasType.join {m₁ m₂ a₁ a₂ : TShape} (hcm : m₁.Compat m₂) (hca : a₁.Compat a₂)
    (h1 : m₁.HasType a₁) (h2 : m₂.HasType a₂) :
    (TShape.join m₁ m₂ hcm).HasType (TShape.join a₁ a₂ hca) := by
  let k := max (max m₁.1 m₂.1) (max a₁.1 a₂.1)
  have hmk : max m₁.1 m₂.1 ≤ k := Nat.le_max_left _ _
  have hak : max a₁.1 a₂.1 ≤ k := Nat.le_max_right _ _
  have hm1 : m₁.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hmk
  have hm2 : m₂.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hmk
  have ha1 : a₁.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hak
  have ha2 : a₂.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hak
  refine (HasType.def hmk hak).2 ?_
  have hJ := ((HasType.def hm1 ha1).1 h1).join ((Compat.def hm1 hm2).1 hcm) ((Compat.def ha1 ha2).1 hca)
    ((HasType.def hm2 ha2).1 h2)
  change (((m₁.2.1.lift (max m₁.1 m₂.1)).join (m₂.2.1.lift (max m₁.1 m₂.1))).lift k).HasType
    (((a₁.2.1.lift (max a₁.1 a₂.1)).join (a₂.2.1.lift (max a₁.1 a₂.1))).lift k)
  rw [Shape.lift_join hmk, Shape.lift_join hak,
    Shape.lift_lift (Nat.le_max_left m₁.1 m₂.1) hmk, Shape.lift_lift (Nat.le_max_right m₁.1 m₂.1) hmk,
    Shape.lift_lift (Nat.le_max_left a₁.1 a₂.1) hak, Shape.lift_lift (Nat.le_max_right a₁.1 a₂.1) hak]
  exact hJ

theorem HasType.proofIrrel {m a : TShape} (hp : a.HasType (sort false)) (ht : m.HasType a) :
    m ≤ bot := by
  let k := max m.1 a.1
  have hm : m.1 ≤ k := Nat.le_max_left _ _
  have ha : a.1 ≤ k := Nat.le_max_right _ _
  have hp' : (a.2.lift k ha).HasType (WShape.sort false) := by
    have := (HasType.def ha (Nat.zero_le k)).1 hp
    dsimp only [sort] at this; rwa [WShape.lift_sort] at this
  have hbot := WShape.HasType.proofIrrel hp' ((HasType.def hm ha).1 ht)
  refine (LE.def hm (Nat.zero_le k)).2 ?_
  dsimp only [bot]; rw [WShape.lift_bot, hbot]; exact WShape.bot_le

theorem zero_not_compat_succ (k : TShape) : ¬ zero.Compat (succ k) := by
  intro hc
  have h := (Compat.def (Nat.succ_le_succ (Nat.zero_le k.1)) (Nat.le_refl (k.1 + 1))).1 hc
  dsimp only [zero, succ] at h
  rw [WShape.lift_zero, WShape.lift_self] at h
  cases h

theorem succ_le_succ_iff {k₁ k₂ : TShape} : succ k₁ ≤ succ k₂ ↔ k₁ ≤ k₂ := by
  let m := max k₁.1 k₂.1
  have h1 : k₁.1 ≤ m := Nat.le_max_left _ _
  have h2 : k₂.1 ≤ m := Nat.le_max_right _ _
  rw [LE.def (Nat.succ_le_succ h1) (Nat.succ_le_succ h2), LE.def h1 h2]
  dsimp only [succ]
  rw [WShape.lift_succ h1, WShape.lift_succ h2]
  rfl

theorem succ_compat_succ_iff {k₁ k₂ : TShape} : (succ k₁).Compat (succ k₂) ↔ k₁.Compat k₂ := by
  let m := max k₁.1 k₂.1
  have h1 : k₁.1 ≤ m := Nat.le_max_left _ _
  have h2 : k₂.1 ≤ m := Nat.le_max_right _ _
  rw [Compat.def (Nat.succ_le_succ h1) (Nat.succ_le_succ h2), Compat.def h1 h2]
  dsimp only [succ]
  rw [WShape.lift_succ h1, WShape.lift_succ h2]
  rfl

theorem zero_le_succ_false (k : TShape) : ¬ zero ≤ succ k :=
  fun h => zero_not_compat_succ k ((compat_refl (succ k)).mono h (le_refl _))

theorem succ_le_zero_false (k : TShape) : ¬ succ k ≤ zero :=
  fun h => zero_not_compat_succ k ((compat_refl zero).mono (le_refl _) h)

theorem succ_join_le {k₁ k₂ : TShape} (hc : k₁.Compat k₂) :
    succ (join k₁ k₂ hc) ≤ join (succ k₁) (succ k₂) (succ_compat_succ_iff.2 hc) := by
  let m := max k₁.1 k₂.1
  have hmax : max (k₁.1 + 1) (k₂.1 + 1) ≤ m + 1 := Nat.le_of_eq (Nat.succ_max_succ k₁.1 k₂.1)
  refine (LE.def (Nat.le_refl (m + 1)) hmax).2 ?_
  let s1 : Shape (k₁.1 + 1) := ShapeS.succ k₁.2.1
  let s2 : Shape (k₂.1 + 1) := ShapeS.succ k₂.2.1
  let sJ : Shape (m + 1) := ShapeS.succ ((k₁.2.1.lift m).join (k₂.2.1.lift m))
  have hL : ((succ (join k₁ k₂ hc)).2.lift (m + 1) (Nat.le_refl (m + 1))).1 = sJ :=
    Shape.lift_self sJ
  have hR : ((join (succ k₁) (succ k₂) (succ_compat_succ_iff.2 hc)).2.lift (m + 1) hmax).1 = sJ := by
    change Shape.lift (n := max (k₁.1 + 1) (k₂.1 + 1)) (m + 1)
      ((Shape.lift (n := k₁.1 + 1) (max (k₁.1 + 1) (k₂.1 + 1)) s1).join
        (Shape.lift (n := k₂.1 + 1) (max (k₁.1 + 1) (k₂.1 + 1)) s2)) = sJ
    rw [Shape.lift_join hmax,
      Shape.lift_lift (Nat.le_max_left (k₁.1 + 1) (k₂.1 + 1)) hmax,
      Shape.lift_lift (Nat.le_max_right (k₁.1 + 1) (k₂.1 + 1)) hmax]
    rfl
  change ((succ (join k₁ k₂ hc)).2.lift (m + 1) (Nat.le_refl (m + 1))).1 ≤
    ((join (succ k₁) (succ k₂) (succ_compat_succ_iff.2 hc)).2.lift (m + 1) hmax).1
  rw [hL, hR]
  exact Shape.le_refl _

theorem HasType.nat_mono_l {m₁ m₂ : TShape} (hle : m₁ ≤ m₂) (h2 : m₂.HasType nat) :
    m₁.HasType nat := by
  have aux : ∀ {n : Nat} {x y : Shape n}, x ≤ y → y.HasType Shape.nat → x.HasType Shape.nat := by
    intro n
    induction n with
    | zero =>
      intro x y hle hy
      cases y with
      | bot =>
        cases x with
        | bot => exact Shape.HasType.bot_nat
        | sort _ | nat => cases hle
      | sort _ | nat => cases hy
    | succ k ih =>
      intro x y hle hy
      cases y with
      | bot =>
        cases x with
        | bot => exact Shape.HasType.bot_nat
        | _ => cases hle
      | zero =>
        cases x with
        | bot => exact Shape.HasType.bot_nat
        | zero => exact Shape.HasType.zero_nat
        | _ => cases hle
      | succ y' =>
        cases x with
        | bot => exact Shape.HasType.bot_nat
        | succ x' => exact ih hle hy
        | _ => cases hle
      | sort _ | nat | forallE _ _ | lam _ => cases hy
  let k := max m₁.1 m₂.1
  have h1 : m₁.1 ≤ k := Nat.le_max_left _ _
  have h2k : m₂.1 ≤ k := Nat.le_max_right _ _
  have hle' := (LE.def h1 h2k).1 hle
  have hy' := (HasType.def h2k (Nat.zero_le k)).1 h2
  dsimp only [nat] at hy'
  rw [WShape.lift_nat] at hy'
  refine (HasType.def h1 (Nat.zero_le k)).2 ?_
  dsimp only [nat]
  rw [WShape.lift_nat]
  exact aux hle' hy'

end TShape

/-! ### `NatRecOut`: exact inductive finite-shape semantics for `Nat.rec` -/

/-- Finite-shape output relation for `Nat.rec.{l} m z s t` at shapes `(z, s, t)`. -/
inductive NatRecOut (z s : TShape) : TShape → TShape → Prop where
  | bot {t m : TShape} :
      m ≤ TShape.bot →
      NatRecOut z s t m
  | zero {t m : TShape} :
      TShape.zero ≤ t →
      m ≤ z →
      NatRecOut z s t m
  | succ {t k a₂ m : TShape} :
      TShape.succ k ≤ t →
      NatRecOut z s k a₂ →
      m ≤ TShape.app (TShape.app s k) a₂ →
      NatRecOut z s t m

theorem NatRecOut.mono_out {z s t m₁ m₂ : TShape}
    (h : NatRecOut z s t m₂) (hle : m₁ ≤ m₂) : NatRecOut z s t m₁ := by
  cases h with
  | bot hm => exact .bot (TShape.le_trans hle hm)
  | zero ht hm => exact .zero ht (TShape.le_trans hle hm)
  | succ ht hrec hm => exact .succ ht hrec (TShape.le_trans hle hm)

theorem NatRecOut.mono_args {z₁ z₂ s₁ s₂ t₁ t₂ m : TShape}
    (hz : z₁ ≤ z₂) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (h : NatRecOut z₁ s₁ t₁ m) : NatRecOut z₂ s₂ t₂ m := by
  induction h generalizing t₂ with
  | bot hm => exact .bot hm
  | zero h0 hm => exact .zero (TShape.le_trans h0 ht) (TShape.le_trans hm hz)
  | succ hsk _ hm ih =>
    exact .succ (TShape.le_trans hsk ht) (ih (TShape.le_refl _))
      (TShape.le_trans hm (TShape.app_mono (TShape.app_mono hs (TShape.le_refl _)) (TShape.le_refl _)))

theorem NatRecOut.compat_join {z₁ z₂ s₁ s₂ t₁ t₂ m₁ m₂ : TShape}
    (hz : z₁.Compat z₂) (hs : s₁.Compat s₂) (ht : t₁.Compat t₂)
    (h1 : NatRecOut z₁ s₁ t₁ m₁) (h2 : NatRecOut z₂ s₂ t₂ m₂) :
    ∃ hm : m₁.Compat m₂,
      NatRecOut (TShape.join z₁ z₂ hz) (TShape.join s₁ s₂ hs) (TShape.join t₁ t₂ ht)
        (TShape.join m₁ m₂ hm) := by
  induction h1 generalizing t₂ m₂ with
  | @bot t₁ m₁ hm1 =>
    have hle12 : m₁ ≤ m₂ := TShape.le_trans hm1 (TShape.bot_le m₂)
    have hcm : m₁.Compat m₂ := (TShape.compat_refl m₂).mono hle12 (TShape.le_refl m₂)
    refine ⟨hcm, ?_⟩
    have hjle : TShape.join m₁ m₂ hcm ≤ m₂ := TShape.join_lub hcm hle12 (TShape.le_refl m₂)
    exact (h2.mono_out hjle).mono_args (TShape.join_le_r hz) (TShape.join_le_r hs) (TShape.join_le_r ht)
  | @zero t₁ m₁ h01 hm1 =>
    cases h2 with
    | bot hm2 =>
      have hle21 : m₂ ≤ m₁ := TShape.le_trans hm2 (TShape.bot_le m₁)
      have hcm : m₁.Compat m₂ := (TShape.compat_refl m₁).mono (TShape.le_refl m₁) hle21
      refine ⟨hcm, ?_⟩
      have hjle : TShape.join m₁ m₂ hcm ≤ m₁ := TShape.join_lub hcm (TShape.le_refl m₁) hle21
      exact ((NatRecOut.zero h01 hm1).mono_out hjle).mono_args
        (TShape.join_le_l hz) (TShape.join_le_l hs) (TShape.join_le_l ht)
    | zero h02 hm2 =>
      have hcm : m₁.Compat m₂ := hz.mono hm1 hm2
      refine ⟨hcm, NatRecOut.zero (TShape.le_trans h01 (TShape.join_le_l ht)) ?_⟩
      exact TShape.join_lub hcm (TShape.le_trans hm1 (TShape.join_le_l hz))
        (TShape.le_trans hm2 (TShape.join_le_r hz))
    | succ hsk2 _ _ =>
      exact absurd (ht.mono h01 hsk2) (TShape.zero_not_compat_succ _)
  | @succ t₁ k₁ a₂ m₁ hsk1 hrec1 hm1 ih =>
    cases h2 with
    | bot hm2 =>
      have hle21 : m₂ ≤ m₁ := TShape.le_trans hm2 (TShape.bot_le m₁)
      have hcm : m₁.Compat m₂ := (TShape.compat_refl m₁).mono (TShape.le_refl m₁) hle21
      refine ⟨hcm, ?_⟩
      have hjle : TShape.join m₁ m₂ hcm ≤ m₁ := TShape.join_lub hcm (TShape.le_refl m₁) hle21
      exact ((NatRecOut.succ hsk1 hrec1 hm1).mono_out hjle).mono_args
        (TShape.join_le_l hz) (TShape.join_le_l hs) (TShape.join_le_l ht)
    | zero h02 _ =>
      exact absurd (ht.symm.mono h02 hsk1) (TShape.zero_not_compat_succ _)
    | @succ _ k₂ a₂' m₂ hsk2 hrec2 hm2 =>
      have hk : k₁.Compat k₂ := TShape.succ_compat_succ_iff.1 (ht.mono hsk1 hsk2)
      obtain ⟨ha2, hrecJ⟩ := ih hk hrec2
      let sJ := TShape.join s₁ s₂ hs
      let kJ := TShape.join k₁ k₂ hk
      let aJ := TShape.join a₂ a₂' ha2
      have h1J : m₁ ≤ TShape.app (TShape.app sJ kJ) aJ :=
        TShape.le_trans hm1 (TShape.app_mono
          (TShape.app_mono (TShape.join_le_l hs) (TShape.join_le_l hk)) (TShape.join_le_l ha2))
      have h2J : m₂ ≤ TShape.app (TShape.app sJ kJ) aJ :=
        TShape.le_trans hm2 (TShape.app_mono
          (TShape.app_mono (TShape.join_le_r hs) (TShape.join_le_r hk)) (TShape.join_le_r ha2))
      have hcm : m₁.Compat m₂ := (TShape.compat_refl _).mono h1J h2J
      refine ⟨hcm, NatRecOut.succ ?_ hrecJ (TShape.join_lub hcm h1J h2J)⟩
      have hsuccJ : TShape.join (TShape.succ k₁) (TShape.succ k₂) (TShape.succ_compat_succ_iff.2 hk) ≤
          TShape.join t₁ t₂ ht :=
        TShape.join_lub _ (TShape.le_trans hsk1 (TShape.join_le_l ht))
          (TShape.le_trans hsk2 (TShape.join_le_r ht))
      exact TShape.le_trans (TShape.succ_join_le hk) hsuccJ

/-! ## 5. Valuation interpretation `LE_Interp`, `Valuation.Fits`, and `LE_Interp.sound` -/

/-! ### 5a. Universe non-zero predicate and extra `WShape`/`TShape` utilities -/

/-- Classical boolean indicator of `¬ (l ≈ VLevel.zero)`. -/
noncomputable def vlevelNonZero (l : VLevel) : Bool :=
  @decide (¬ (l ≈ VLevel.zero)) (Classical.propDecidable _)

theorem vlevelNonZero_eq_true {l : VLevel} : vlevelNonZero l = true ↔ ¬ (l ≈ VLevel.zero) := by
  simp [vlevelNonZero]

theorem vlevelNonZero_eq_false {l : VLevel} : vlevelNonZero l = false ↔ l ≈ VLevel.zero := by
  simp [vlevelNonZero]

theorem vlevelNonZero_congr {l₁ l₂ : VLevel} (h : l₁ ≈ l₂) :
    vlevelNonZero l₁ = vlevelNonZero l₂ := by
  cases hb1 : vlevelNonZero l₁ <;> cases hb2 : vlevelNonZero l₂
  · rfl
  · rw [vlevelNonZero_eq_false] at hb1
    rw [vlevelNonZero_eq_true] at hb2
    exact absurd ((VLevel.equiv_congr_left h).1 hb1) hb2
  · rw [vlevelNonZero_eq_true] at hb1
    rw [vlevelNonZero_eq_false] at hb2
    exact absurd ((VLevel.equiv_congr_left h).2 hb2) hb1
  · rfl

theorem vlevelNonZero_zero : vlevelNonZero .zero = false :=
  vlevelNonZero_eq_false.2 rfl

theorem vlevelNonZero_succ (l : VLevel) : vlevelNonZero (.succ l) = true := by
  refine vlevelNonZero_eq_true.2 fun h => ?_
  have hev := congrFun h []
  simp [VLevel.eval] at hev

theorem vlevelNonZero_imax (l₁ l₂ : VLevel) : vlevelNonZero (.imax l₁ l₂) = vlevelNonZero l₂ := by
  cases hb : vlevelNonZero l₂
  · rw [vlevelNonZero_eq_false] at hb ⊢
    exact VLevel.imax_eq_zero.2 hb
  · rw [vlevelNonZero_eq_true] at hb ⊢
    exact fun hz => hb (VLevel.imax_eq_zero.1 hz)

namespace WShapeFun

theorem lift_self {n : Nat} (f : WShapeFun n) : f.lift n (Nat.le_refl n) = f := by
  apply Subtype.ext
  change ShapeFun.lift (Shape.lift n) f.1 = f.1
  induction f.1 with
  | nil => rfl
  | cons p ps ih =>
    change (p.1.lift n, p.2.lift n) :: ShapeFun.lift (Shape.lift n) ps = p :: ps
    rw [Shape.lift_self, Shape.lift_self, ih]

theorem lift_lift {n m k : Nat} {f : WShapeFun n} (h1 : n ≤ m) (h2 : m ≤ k) :
    (f.lift m h1).lift k h2 = f.lift k (Nat.le_trans h1 h2) := by
  apply Subtype.ext
  change ShapeFun.lift (Shape.lift k) (ShapeFun.lift (Shape.lift m) f.1) =
    ShapeFun.lift (Shape.lift k) f.1
  induction f.1 with
  | nil => rfl
  | cons p ps ih =>
    simp only [ShapeFun.lift, List.map_cons, Shape.lift_lift h1 h2]
    exact congrArg _ ih

theorem nonZero_lift_iff {n m : Nat} {f : WShapeFun n} (le : n ≤ m) :
    ShapeFun.NonZero (f.lift m le).1 ↔ ShapeFun.NonZero f.1 := by
  constructor
  · rintro ⟨p, hm, hne⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    refine ⟨q, hq, fun hle => hne ?_⟩
    have := (Shape.lift_le_lift le).2 hle
    rwa [Shape.lift_bot] at this
  · rintro ⟨q, hq, hne⟩
    refine ⟨(q.1.lift m, q.2.lift m), List.mem_map.2 ⟨q, hq, rfl⟩, fun hle => hne ?_⟩
    rw [← Shape.lift_bot (n := n) (m := m)] at hle
    exact (Shape.lift_le_lift le).1 hle

theorem single_le_iff {n : Nat} {x y : WShape n} {f : WShapeFun n} :
    single x y ≤ f ↔ y ≤ f.app x := by
  constructor
  · intro hle
    have := app_mono_l hle x
    rwa [app_single_ge (WShape.le_refl x)] at this
  · intro hy
    obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
    have hy0 : y.1 ≤ y0 := by change y.1 ≤ ShapeFun.app f.1 x.1 at hy; rwa [heq0] at hy
    refine ShapeFun.LE.iff.2 fun a b hab => ?_
    change (a, b) ∈ ShapeFun.single x.1 y.1 at hab
    unfold ShapeFun.single at hab
    split at hab
    · next hxb =>
      rcases List.mem_singleton.mp hab with h1
      cases h1
      have hxbot : x.1 = Shape.bot := Shape.le_bot.1 hxb
      exact ⟨x0, y0, hm0, hxbot ▸ hx0, hy0⟩
    · rcases List.mem_cons.mp hab with h1 | hab'
      · cases h1
        obtain ⟨yb, hmb⟩ := f.2.1.1
        exact ⟨Shape.bot, yb, hmb, Shape.bot_le, Shape.bot_le⟩
      · rcases List.mem_singleton.mp hab' with h1
        cases h1
        exact ⟨x0, y0, hm0, hx0, hy0⟩

theorem compat_single_iff {n : Nat} {f : WShapeFun n} {x y : WShape n} :
    f.Compat (single x y) ↔
      ∀ a b : WShape n, (a.1, b.1) ∈ f.1 → a.Compat x → b.Compat y := by
  constructor
  · intro hc a b hab hax
    have hmem : (x.1, y.1) ∈ (single x y).1 := by
      change (x.1, y.1) ∈ ShapeFun.single x.1 y.1
      unfold ShapeFun.single
      split
      · next hxb =>
        rw [Shape.le_bot.1 hxb]; exact List.mem_singleton_self _
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    exact ShapeFun.Compat.iff.1 hc a.1 b.1 hab x.1 y.1 hmem hax
  · intro hall
    refine ShapeFun.Compat.iff.2 fun a b hab c d hcd hac => ?_
    have hwa := f.2.2 (a, b) hab
    change (c, d) ∈ ShapeFun.single x.1 y.1 at hcd
    unfold ShapeFun.single at hcd
    split at hcd
    · next hxb =>
      rcases List.mem_singleton.mp hcd with h1
      cases h1
      have hxbot : x.1 = Shape.bot := Shape.le_bot.1 hxb
      exact hall ⟨a, hwa.1⟩ ⟨b, hwa.2⟩ hab (by change a.Compat x.1; rw [hxbot]; exact Shape.Compat.bot_r)
    · rcases List.mem_cons.mp hcd with h1 | hcd'
      · cases h1; exact Shape.Compat.bot_r
      · rcases List.mem_singleton.mp hcd' with h1
        cases h1
        exact hall ⟨a, hwa.1⟩ ⟨b, hwa.2⟩ hab hac

theorem join_le_l {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) : f ≤ f.join g hc :=
  (f.2.join_spec g.2 hc).1

theorem join_le_r {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) : g ≤ f.join g hc :=
  (f.2.join_spec g.2 hc).2.1

theorem join_lub {n : Nat} {f g h : WShapeFun n} (hc : f.Compat g)
    (h1 : f ≤ h) (h2 : g ≤ h) : f.join g hc ≤ h :=
  (f.2.join_spec g.2 hc).2.2.2 h.1 h.2 h1 h2

theorem app_of_mem {n : Nat} {f : WShapeFun n} {x y : WShape n} (hm : (x.1, y.1) ∈ f.1) :
    y ≤ f.app x := f.2.app_of_mem hm

theorem lift_le_lift {n m : Nat} {f g : WShapeFun n} (le : n ≤ m) :
    f.lift m le ≤ g.lift m le ↔ f ≤ g := by
  change ShapeFun.lift (Shape.lift m) f.1 ≤ ShapeFun.lift (Shape.lift m) g.1 ↔ f.1 ≤ g.1
  rw [ShapeFun.LE.iff, ShapeFun.LE.iff]
  constructor
  · intro h x y hm
    obtain ⟨x', y', hm', hx', hy'⟩ := h (x.lift m) (y.lift m) (List.mem_map.2 ⟨(x, y), hm, rfl⟩)
    obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨ox, oy, hom, (Shape.lift_le_lift le).1 hx', (Shape.lift_le_lift le).1 hy'⟩
  · intro h _ _ hm
    obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨x', y', hm', hx', hy'⟩ := h ox oy hom
    exact ⟨x'.lift m, y'.lift m, List.mem_map.2 ⟨(x', y'), hm', rfl⟩,
      (Shape.lift_le_lift le).2 hx', (Shape.lift_le_lift le).2 hy'⟩

theorem lift_compat_lift {n m : Nat} {f g : WShapeFun n} (le : n ≤ m) :
    (f.lift m le).Compat (g.lift m le) ↔ f.Compat g := by
  change ShapeFun.Compat (ShapeFun.lift (Shape.lift m) f.1) (ShapeFun.lift (Shape.lift m) g.1) ↔
    ShapeFun.Compat f.1 g.1
  rw [ShapeFun.Compat.iff, ShapeFun.Compat.iff]
  constructor
  · intro h x₁ y₁ hm₁ x₂ y₂ hm₂ hcx
    exact (Shape.Compat.lift le).1 (h (x₁.lift m) (y₁.lift m) (List.mem_map.2 ⟨(x₁, y₁), hm₁, rfl⟩)
      (x₂.lift m) (y₂.lift m) (List.mem_map.2 ⟨(x₂, y₂), hm₂, rfl⟩) ((Shape.Compat.lift le).2 hcx))
  · intro h _ _ hm₁ _ _ hm₂ hcx
    obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
    obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
    exact (Shape.Compat.lift le).2 (h ox₁ oy₁ hom₁ ox₂ oy₂ hom₂ ((Shape.Compat.lift le).1 hcx))

theorem lift_single {n m : Nat} {x y : WShape n} (le : n ≤ m) :
    (single x y).lift m le = single (x.lift m le) (y.lift m le) := by
  apply Subtype.ext
  change ShapeFun.lift (Shape.lift m) (ShapeFun.single x.1 y.1) =
    ShapeFun.single (x.1.lift m) (y.1.lift m)
  unfold ShapeFun.single
  have hbot : x.1.lift m ≤ Shape.bot ↔ x.1 ≤ Shape.bot := by
    rw [← Shape.lift_bot (n := n) (m := m), Shape.lift_le_lift le]
  by_cases hx : x.1 ≤ Shape.bot
  · have hx' : x.1.lift m ≤ Shape.bot := hbot.2 hx
    simp [hx, hx', ShapeFun.lift, Shape.lift_bot]
  · have hx' : ¬ x.1.lift m ≤ Shape.bot := mt hbot.1 hx
    simp [hx, hx', ShapeFun.lift, Shape.lift_bot]

end WShapeFun

namespace WShape

@[simp] theorem lift_forallE {n m : Nat} {d : WShape n} {f : WShapeFun n} (le : n ≤ m) :
    (forallE d f).lift (m + 1) (Nat.succ_le_succ le) = forallE (d.lift m le) (f.lift m le) := rfl

theorem lift_lam' {n m : Nat} {f : WShapeFun n} (le : n ≤ m) :
    (lam' f).lift (m + 1) (Nat.succ_le_succ le) = lam' (f.lift m le) := by
  unfold lam'
  by_cases hnz : ShapeFun.NonZero f.1
  · have hnz' : ShapeFun.NonZero (f.lift m le).1 := (WShapeFun.nonZero_lift_iff le).2 hnz
    simp [hnz, hnz']; rfl
  · have hnz' : ¬ ShapeFun.NonZero (f.lift m le).1 := mt (WShapeFun.nonZero_lift_iff le).1 hnz
    simp [hnz, hnz', lift_bot]

theorem lam'_bot {n : Nat} : lam' (n := n) WShapeFun.bot = bot := by
  unfold lam'
  split
  · next hnz =>
    obtain ⟨⟨x, y⟩, hm, hne⟩ := hnz
    rcases List.mem_singleton.mp hm with h1
    cases h1
    exact absurd (Shape.le_refl Shape.bot) hne
  · rfl

theorem lam'_le_lam' {n : Nat} {f g : WShapeFun n} (h : f ≤ g) : lam' f ≤ lam' g := by
  unfold lam'
  split
  · next hnzf =>
    split
    · exact h
    · next hng =>
      obtain ⟨⟨x, y⟩, hm, hne⟩ := hnzf
      obtain ⟨x', y', hm', _, hy'⟩ := ShapeFun.LE.iff.1 h x y hm
      have hy'b : y' ≤ Shape.bot := Classical.byContradiction fun hne' => hng ⟨(x', y'), hm', hne'⟩
      exact absurd (Shape.le_trans hy' hy'b) hne
  · exact bot_le

theorem HasDom.app_witness {n : Nat} {f : WShapeFun n} {a : WShape n} (hd : HasDom f a)
    (x : WShape n) : ∃ x' : WShape n, x' ≤ x ∧ x'.HasType a ∧ f.app x ≤ f.app x' := by
  obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
  obtain ⟨x', y', hm', hx'0, hy0', htx'⟩ := hd x0 y0 hm0
  have hwx' := (f.2.2 (x', y') hm').1
  refine ⟨⟨x', hwx'⟩, Shape.le_trans hx'0 hx0, htx', ?_⟩
  change ShapeFun.app f.1 x.1 ≤ ShapeFun.app f.1 x'
  rw [heq0]
  exact Shape.le_trans hy0' (f.2.app_of_mem hm')

theorem HasDom.bot {n : Nat} {a : WShape n} (ha : a.HasType type) : HasDom WShapeFun.bot a := by
  intro x y hm
  rcases List.mem_singleton.mp hm with h1
  cases h1
  exact ⟨Shape.bot, Shape.bot, List.mem_singleton_self _, Shape.bot_le, Shape.bot_le,
    Shape.HasType.bot_iff.2 ha⟩

theorem HasDom.single {n : Nat} {x y a : WShape n} (hx : x.HasType a) :
    HasDom (WShapeFun.single x y) a := by
  intro p q hpq
  change (p, q) ∈ ShapeFun.single x.1 y.1 at hpq
  unfold ShapeFun.single at hpq
  split at hpq
  · next hxb =>
    rcases List.mem_singleton.mp hpq with h1
    cases h1
    refine ⟨Shape.bot, y.1, ?_, Shape.bot_le, Shape.le_refl _, ?_⟩
    · unfold WShapeFun.single ShapeFun.single; simp [hxb]
    · exact Shape.HasType.bot_iff.2 hx.isType
  · next hne =>
    rcases List.mem_cons.mp hpq with h1 | hpq'
    · cases h1
      refine ⟨Shape.bot, Shape.bot, ?_, Shape.bot_le, Shape.bot_le, Shape.HasType.bot_iff.2 hx.isType⟩
      unfold WShapeFun.single ShapeFun.single; simp [hne]
    · rcases List.mem_singleton.mp hpq' with h1
      cases h1
      refine ⟨x.1, y.1, ?_, Shape.le_refl _, Shape.le_refl _, hx⟩
      unfold WShapeFun.single ShapeFun.single; simp [hne]

theorem HasDom.isType {n : Nat} {f : WShapeFun n} {a : WShape n} (hd : HasDom f a) :
    a.HasType type := Shape.HasDom.isType f.2 hd

theorem HasDom.mono_r {n : Nat} {f : WShapeFun n} {a₁ a₂ : WShape n}
    (hle : a₁ ≤ a₂) (ht2 : a₂.HasType type) (hd : HasDom f a₁) : HasDom f a₂ := by
  intro x y hm
  obtain ⟨x', y', hm', hx', hy', htx'⟩ := hd x y hm
  exact ⟨x', y', hm', hx', hy',
    Shape.HasType.mono_r (f.2.2 (x', y') hm').1 a₁.2 a₂.2 hle ht2 htx'⟩

theorem HasDom.lift_iff {n m : Nat} {f : WShapeFun n} {a : WShape n} (le : n ≤ m) :
    HasDom (f.lift m le) (a.lift m le) ↔ HasDom f a := by
  have h := Shape.HasType.lift_iff (n := n + 1) (m := m + 1)
    (x := ShapeS.forallE a.1 f.1) (a := Shape.type) (Nat.succ_le_succ le)
  constructor
  · intro hd x y hm
    obtain ⟨x', y', hm', hx', hy', htx'⟩ :=
      hd (x.lift m) (y.lift m) (List.mem_map.2 ⟨(x, y), hm, rfl⟩)
    obtain ⟨⟨a', b'⟩, hm0, hxy⟩ := List.mem_map.1 hm'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨a', b', hm0, (Shape.lift_le_lift le).1 hx', (Shape.lift_le_lift le).1 hy',
      (Shape.HasType.lift_iff le).1 htx'⟩
  · intro hd _ _ hm
    obtain ⟨⟨x, y⟩, hm0, hxy⟩ := List.mem_map.1 hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    obtain ⟨x', y', hm', hx', hy', htx'⟩ := hd x y hm0
    exact ⟨x'.lift m, y'.lift m, List.mem_map.2 ⟨(x', y'), hm', rfl⟩,
      (Shape.lift_le_lift le).2 hx', (Shape.lift_le_lift le).2 hy',
      (Shape.HasType.lift_iff le).2 htx'⟩

theorem HasDom.join {n : Nat} {f₁ f₂ : WShapeFun n} {d₁ d₂ : WShape n}
    (hcf : f₁.Compat f₂) (hcd : d₁.Compat d₂)
    (h1 : HasDom f₁ d₁) (h2 : HasDom f₂ d₂) :
    HasDom (f₁.join f₂ hcf) (d₁.join d₂ hcd) := by
  intro x y hxy
  obtain ⟨p, hp, q, hq, hcpq, heq⟩ := ShapeFun.mem_join.1 hxy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hkw : (p.1.join q.1).WF := (f₁.2.2 p hp).1.join_wf (f₂.2.2 q hq).1 hcpq
  obtain ⟨x1, y1, hm1, hx1k, heq1, _⟩ := f₁.2.app_spec hkw
  obtain ⟨x2, y2, hm2, hx2k, heq2, _⟩ := f₂.2.app_spec hkw
  obtain ⟨x1', y1', hm1', hx1', hy1', htx1'⟩ := h1 x1 y1 hm1
  obtain ⟨x2', y2', hm2', hx2', hy2', htx2'⟩ := h2 x2 y2 hm2
  have hx1'k : x1' ≤ p.1.join q.1 := Shape.le_trans hx1' hx1k
  have hx2'k : x2' ≤ p.1.join q.1 := Shape.le_trans hx2' hx2k
  have hcx' : x1'.Compat x2' := hkw.compat_refl.mono hx1'k hx2'k
  have hwx1' := (f₁.2.2 (x1', y1') hm1').1
  have hwx2' := (f₂.2.2 (x2', y2') hm2').1
  have hk'w : (x1'.join x2').WF := hwx1'.join_wf hwx2' hcx'
  have hk'le : x1'.join x2' ≤ p.1.join q.1 := hwx1'.join_lub hwx2' hkw hcx' hx1'k hx2'k
  have hy1_le : ShapeFun.app f₁.1 (p.1.join q.1) ≤ ShapeFun.app f₁.1 (x1'.join x2') := by
    rw [heq1]
    exact Shape.le_trans hy1' (Shape.le_trans (f₁.2.app_of_mem hm1')
      (f₁.2.app_mono_r hwx1' hk'w (hwx1'.join_le_l hwx2' hcx')))
  have hy2_le : ShapeFun.app f₂.1 (p.1.join q.1) ≤ ShapeFun.app f₂.1 (x1'.join x2') := by
    rw [heq2]
    exact Shape.le_trans hy2' (Shape.le_trans (f₂.2.app_of_mem hm2')
      (f₂.2.app_mono_r hwx2' hk'w (hwx1'.join_le_r hwx2' hcx')))
  have hck := f₁.2.app_compat f₂.2 hcf hkw
  have hck' := f₁.2.app_compat f₂.2 hcf hk'w
  have hj_le : (ShapeFun.app f₁.1 (p.1.join q.1)).join (ShapeFun.app f₂.1 (p.1.join q.1)) ≤
      (ShapeFun.app f₁.1 (x1'.join x2')).join (ShapeFun.app f₂.1 (x1'.join x2')) :=
    (f₁.2.app_wf hkw).join_lub (f₂.2.app_wf hkw) ((f₁.2.app_wf hk'w).join_wf (f₂.2.app_wf hk'w) hck') hck
      (Shape.le_trans hy1_le ((f₁.2.app_wf hk'w).join_le_l (f₂.2.app_wf hk'w) hck'))
      (Shape.le_trans hy2_le ((f₁.2.app_wf hk'w).join_le_r (f₂.2.app_wf hk'w) hck'))
  exact ⟨x1'.join x2', (ShapeFun.app f₁.1 (x1'.join x2')).join (ShapeFun.app f₂.1 (x1'.join x2')),
    ShapeFun.mem_join.2 ⟨(x1', y1'), hm1', (x2', y2'), hm2', hcx', rfl⟩,
    hk'le, hj_le, Shape.HasType.join hwx1' hwx2' d₁.2 d₂.2 hcx' hcd htx1' htx2'⟩

theorem HasType.app_pi {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hpi : HasTypePi f a r) (x : WShape n) : (f.app x).HasType (sort r) :=
  Shape.HasType.app_pi f.2 hpi x.2

theorem HasType.app_lam {n : Nat} {g f : WShapeFun n} {a : WShape n}
    (hlam : HasTypeLam g a f) (x : WShape n) : (g.app x).HasType (f.app x) :=
  Shape.HasType.app_lam g.2 f.2 hlam x.2

theorem HasType.bot_r {n : Nat} {m : WShape n} (h : m.HasType bot) : m = bot := by
  rcases m with ⟨s, ws⟩
  cases n with
  | zero => cases s <;> first | rfl | cases h
  | succ _ => cases s <;> first | rfl | cases h

theorem le_to_T {n : Nat} {x y : WShape n} (h : x ≤ y) : x.T ≤ y.T :=
  (TShape.LE.def (Nat.le_refl n) (Nat.le_refl n)).2 (by
    dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact h)

end WShape

private theorem list_filter_length_lt {α : Type} (l : List α) (p q : α → Bool)
    (hsub : ∀ a, q a = true → p a = true) (hex : ∃ a ∈ l, p a = true ∧ q a = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := hex; cases hm
  | cons x xs ih =>
    have hle : ∀ (ys : List α), (ys.filter q).length ≤ (ys.filter p).length := by
      intro ys; induction ys with
      | nil => exact Nat.le_refl 0
      | cons y ys' ihy =>
        simp only [List.filter]
        cases hqy : q y
        · cases p y <;> simp [ihy, Nat.le_succ_of_le]
        · rw [hsub y hqy]; simp [ihy]
    obtain ⟨a, ha, hpa, hqa⟩ := hex
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [List.filter, hpa, hqa]
      exact Nat.lt_succ_of_le (hle xs)
    · simp only [List.filter]
      have hlt := ih ⟨a, hmem, hpa, hqa⟩
      cases hqx : q x
      · cases p x <;> simp [hlt, Nat.lt_succ_of_lt]
      · rw [hsub x hqx]; simp [hlt]

theorem ShapeFun.WF.app_le_of_mem {n : Nat} {f : ShapeFun n} (hf : ShapeFun.WF Shape.WF f)
    {x y : Shape n} (hm : (x, y) ∈ f) : ShapeFun.app f x ≤ y := by
  obtain ⟨x0, y0, hm0, hx0, heq, _⟩ := hf.app_spec (hf.2 (x, y) hm).1
  rw [heq]
  exact (hf.1.2 (x0, y0) hm0 (x, y) hm).2 hx0

theorem Shape.HasType.mono_equiv {n : Nat} {m₁ m₂ a : Shape n}
    (hm₁ : m₁.WF) (hm₂ : m₂.WF) (ha : a.WF)
    (h1 : m₁ ≤ m₂) (h2 : m₂ ≤ m₁) (ht : m₁.HasType a) : m₂.HasType a := by
  induction n with
  | zero =>
    cases m₁ <;> cases m₂ <;>
      simp [LE.le, Shape.le] at h1 h2
    all_goals first | exact ht | (subst h1; exact ht)
  | succ k ih =>
    have hdom_eq : ∀ {f₁ f₂ : ShapeFun k} {d : Shape k},
        ShapeFun.WF Shape.WF f₁ → ShapeFun.WF Shape.WF f₂ → d.WF →
        f₁ ≤ f₂ → f₂ ≤ f₁ → Shape.HasDom f₁ d → Shape.HasDom f₂ d := by
      intro f₁ f₂ d hf₁ hf₂ hd h12 h21 hdom₁
      have hbound : ∀ (c : Nat) (x y : Shape k), (x, y) ∈ f₂ →
          (f₂.filter (fun p => decide (p.1 ≤ x))).length ≤ c →
          ∃ x' y', (x', y') ∈ f₂ ∧ x' ≤ x ∧ y ≤ y' ∧ x'.HasType d := by
        intro c
        induction c with
        | zero =>
          intro x y hxy hlen
          have hpos : 0 < (f₂.filter (fun p => decide (p.1 ≤ x))).length :=
            List.length_pos_of_mem (List.mem_filter.2 ⟨hxy, decide_eq_true (Shape.le_refl x)⟩)
          omega
        | succ c ihc =>
          intro x y hxy hlen
          obtain ⟨x1, y1, hm1, hx1, hy1⟩ := ShapeFun.LE.iff.1 h21 x y hxy
          obtain ⟨x1', y1', hm1', hx1', hy1', htx1'⟩ := hdom₁ x1 y1 hm1
          obtain ⟨x2, y2, hm2, hx2, hy2⟩ := ShapeFun.LE.iff.1 h12 x1' y1' hm1'
          by_cases hrev : x1' ≤ x2
          · refine ⟨x2, y2, hm2, Shape.le_trans hx2 (Shape.le_trans hx1' hx1),
              Shape.le_trans hy1 (Shape.le_trans hy1' hy2), ?_⟩
            exact ih (hf₁.2 (x1', y1') hm1').1 (hf₂.2 (x2, y2) hm2).1 hd hrev hx2 htx1'
          · have hx2x : x2 ≤ x := Shape.le_trans hx2 (Shape.le_trans hx1' hx1)
            have hlt : (f₂.filter (fun p => decide (p.1 ≤ x2))).length <
                (f₂.filter (fun p => decide (p.1 ≤ x))).length := by
              refine list_filter_length_lt f₂ _ _ (fun p hp => ?_)
                ⟨(x, y), hxy, decide_eq_true (Shape.le_refl x), ?_⟩
              · rw [decide_eq_true_eq] at hp ⊢
                exact Shape.le_trans hp hx2x
              · rw [decide_eq_false_iff_not]
                intro hxx2
                exact hrev (Shape.le_trans (Shape.le_trans hx1' hx1) hxx2)
            obtain ⟨x', y', hm', hx', hy', htx'⟩ := ihc x2 y2 hm2 (by omega)
            exact ⟨x', y', hm', Shape.le_trans hx' hx2x,
              Shape.le_trans hy1 (Shape.le_trans hy1' (Shape.le_trans hy2 hy')), htx'⟩
      intro x y hxy
      exact hbound _ x y hxy (Nat.le_refl _)
    cases m₁ with
    | bot =>
      have hm2b : m₂ = Shape.bot := Shape.le_bot.1 h2
      rwa [hm2b]
    | sort r₁ =>
      cases m₂ with
      | sort r₂ =>
        simp only [LE.le, Shape.le, beq_iff_eq] at h1; subst h1; exact ht
      | _ => cases h1
    | nat =>
      cases m₂ with
      | nat => exact ht
      | _ => cases h1
    | zero =>
      cases m₂ with
      | zero => exact ht
      | _ => cases h1
    | succ x₁ =>
      cases m₂ with
      | succ x₂ =>
        cases a with
        | nat => exact ih hm₁ hm₂ Shape.WF.nat h1 h2 ht
        | _ => cases ht
      | _ => cases h1
    | forallE d₁ f₁ =>
      cases m₂ with
      | forallE d₂ f₂ =>
        simp only [LE.le, Shape.le, Bool.and_eq_true] at h1 h2
        cases a with
        | sort r =>
          change Shape.HasType (n := k + 1) (ShapeS.forallE d₁ f₁) (.sort r) at ht
          change Shape.HasType (n := k + 1) (ShapeS.forallE d₂ f₂) (.sort r)
          rw [Shape.HasType.forallE_sort_iff] at ht ⊢
          have hd₂_ty : d₂.HasType .type :=
            ih hm₁.1 hm₂.1 Shape.WF.sort h1.1 h2.1 (Shape.HasDom.isType hm₁.2 ht.1)
          have hdom_d2 : Shape.HasDom f₁ d₂ := by
            intro x y hxy
            obtain ⟨x', y', hm', hx', hy', htx'⟩ := ht.1 x y hxy
            exact ⟨x', y', hm', hx', hy',
              Shape.HasType.mono_r (hm₁.2.2 (x', y') hm').1 hm₁.1 hm₂.1 h1.1 hd₂_ty htx'⟩
          refine ⟨hdom_eq hm₁.2 hm₂.2 hm₂.1 h1.2 h2.2 hdom_d2, fun x y hxy => ?_⟩
          have hwx := (hm₂.2.2 (x, y) hxy).1
          have hwy := (hm₂.2.2 (x, y) hxy).2
          have hy_le : y ≤ ShapeFun.app f₁ x :=
            Shape.le_trans (hm₂.2.app_of_mem hxy) (hm₂.2.app_mono_l hm₁.2 h2.2 hwx)
          have hle_y : ShapeFun.app f₁ x ≤ y :=
            Shape.le_trans (hm₁.2.app_mono_l hm₂.2 h1.2 hwx) (hm₂.2.app_le_of_mem hxy)
          exact ih (hm₁.2.app_wf hwx) hwy Shape.WF.sort hle_y hy_le
            (Shape.HasType.app_pi hm₁.2 ht hwx)
        | _ => cases ht
      | _ => cases h1
    | lam g₁ =>
      cases m₂ with
      | lam g₂ =>
        cases a with
        | forallE d f =>
          rw [Shape.HasType.lam_forallE_iff] at ht ⊢
          refine ⟨ht.1, hdom_eq hm₁.1 hm₂.1 ha.1 h1 h2 ht.2.1, fun x y hxy => ?_⟩
          have hwx := (hm₂.1.2 (x, y) hxy).1
          have hwy := (hm₂.1.2 (x, y) hxy).2
          have hy_le : y ≤ ShapeFun.app g₁ x :=
            Shape.le_trans (hm₂.1.app_of_mem hxy) (hm₂.1.app_mono_l hm₁.1 h2 hwx)
          have hle_y : ShapeFun.app g₁ x ≤ y :=
            Shape.le_trans (hm₁.1.app_mono_l hm₂.1 h1 hwx) (hm₂.1.app_le_of_mem hxy)
          exact ih (hm₁.1.app_wf hwx) hwy (ha.2.app_wf hwx) hle_y hy_le
            (Shape.HasType.app_lam hm₁.1 ha.2 ht hwx)
        | _ => cases ht
      | _ => cases h1

namespace TShape

theorem HasType.mono_equiv {m₁ m₂ a : TShape} (h1 : m₁ ≤ m₂) (h2 : m₂ ≤ m₁) (ht : m₁.HasType a) :
    m₂.HasType a := by
  let k := max (max m₁.1 m₂.1) a.1
  have hm1 : m₁.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hm2 : m₂.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have ha : a.1 ≤ k := Nat.le_max_right _ _
  exact (HasType.def hm2 ha).2
    (Shape.HasType.mono_equiv (m₁.2.lift k hm1).2 (m₂.2.lift k hm2).2 (a.2.lift k ha).2
      ((LE.def hm1 hm2).1 h1) ((LE.def hm2 hm1).1 h2) ((HasType.def hm1 ha).1 ht))

theorem HasType.bot_r {m a : TShape} (ht : m.HasType a) (ha : a ≤ bot) : m ≤ bot := by
  let k := max m.1 a.1
  have hm : m.1 ≤ k := Nat.le_max_left _ _
  have hak : a.1 ≤ k := Nat.le_max_right _ _
  have hab : a.2.lift k hak = WShape.bot := by
    have h := (LE.def hak (Nat.zero_le k)).1 ha
    dsimp only [bot] at h; rw [WShape.lift_bot] at h
    exact WShape.le_bot.1 h
  have ht' := (HasType.def hm hak).1 ht
  rw [hab] at ht'
  have hmb := WShape.HasType.bot_r ht'
  refine (LE.def hm (Nat.zero_le k)).2 ?_
  dsimp only [bot]; rw [WShape.lift_bot, hmb]; exact WShape.bot_le

theorem HasType.sort_type {r : Bool} : (sort r).HasType type := by
  rw [HasType.def (Nat.le_refl 0) (Nat.le_refl 0)]
  exact Shape.HasType.sort_type

theorem HasType.nat_type : nat.HasType type := by
  rw [HasType.def (Nat.le_refl 0) (Nat.le_refl 0)]
  exact Shape.HasType.nat_type

theorem HasType.zero_nat : zero.HasType nat := by
  rw [HasType.def (Nat.le_refl 1) (Nat.zero_le 1)]
  exact Shape.HasType.zero_nat

theorem HasType.succ_nat {k : TShape} (hk : k.HasType nat) : (succ k).HasType nat := by
  rw [HasType.def (Nat.le_refl (k.1 + 1)) (Nat.zero_le (k.1 + 1))]
  dsimp only [succ, nat]
  rw [WShape.lift_self, WShape.lift_nat]
  have hk' := (HasType.def (Nat.le_refl k.1) (Nat.zero_le k.1)).1 hk
  dsimp only [nat] at hk'
  rw [WShape.lift_self, WShape.lift_nat] at hk'
  exact hk'

theorem le_forallE_inv {a : TShape} {n : Nat} {b : WShape n} {f : WShapeFun n}
    (hle : a ≤ (WShape.forallE b f).T) :
    a ≤ bot ∨ ∃ (m : Nat) (b' : WShape m) (f' : WShapeFun m),
      a = (WShape.forallE b' f').T ∧
      b'.T ≤ b.T ∧
      f'.lift (max m n) (Nat.le_max_left m n) ≤ f.lift (max m n) (Nat.le_max_right m n) := by
  rcases a with ⟨k, ⟨s, ws⟩⟩
  cases k with
  | zero =>
    cases s with
    | bot => exact Or.inl (le_bot.2 rfl)
    | sort _ | nat =>
      have h := (LE.def (Nat.zero_le (n + 1)) (Nat.le_refl (n + 1))).1 hle
      dsimp only [WShape.T] at h
      rw [WShape.lift_self] at h
      cases h
  | succ m =>
    cases s with
    | bot => exact Or.inl (le_bot.2 rfl)
    | forallE b' f' =>
      let b'w : WShape m := ⟨b', ws.1⟩
      let f'w : WShapeFun m := ⟨f', ws.2⟩
      have h := (LE.def (Nat.succ_le_succ (Nat.le_max_left m n))
        (Nat.succ_le_succ (Nat.le_max_right m n))).1 hle
      dsimp only [WShape.T] at h
      rw [WShape.lift_forallE (Nat.le_max_right m n)] at h
      change Shape.le (n := max m n + 1)
        (ShapeS.forallE (b'.lift (max m n)) (ShapeFun.lift (Shape.lift (max m n)) f'))
        (ShapeS.forallE (b.1.lift (max m n)) (ShapeFun.lift (Shape.lift (max m n)) f.1)) = true at h
      simp only [Shape.le, Bool.and_eq_true] at h
      exact Or.inr ⟨m, b'w, f'w, rfl,
        (LE.def (Nat.le_max_left m n) (Nat.le_max_right m n)).2 h.1, h.2⟩
    | sort _ | nat | zero | succ _ | lam _ =>
      have h := (LE.def (Nat.succ_le_succ (Nat.le_max_left m n))
        (Nat.succ_le_succ (Nat.le_max_right m n))).1 hle
      dsimp only [WShape.T] at h
      rw [WShape.lift_forallE (Nat.le_max_right m n)] at h
      cases h

theorem HasType.forallE_inv {x : TShape} {n : Nat} {b : WShape n} {f : WShapeFun n}
    (ht : x.HasType (WShape.forallE b f).T) :
    x ≤ bot ∨ ∃ (m : Nat) (g : WShapeFun m) (hnz : ShapeFun.NonZero g.1),
      x = (WShape.lam g hnz).T ∧
      WShape.HasTypeLam (g.lift (max m n) (Nat.le_max_left m n))
        (b.lift (max m n) (Nat.le_max_right m n))
        (f.lift (max m n) (Nat.le_max_right m n)) := by
  rcases x with ⟨k, ⟨s, ws⟩⟩
  cases k with
  | zero =>
    cases s with
    | bot => exact Or.inl (le_bot.2 rfl)
    | sort _ | nat =>
      have h := (HasType.def (Nat.zero_le (n + 1)) (Nat.le_refl (n + 1))).1 ht
      dsimp only [WShape.T] at h
      rw [WShape.lift_self] at h
      cases h
  | succ m =>
    cases s with
    | bot => exact Or.inl (le_bot.2 rfl)
    | lam g =>
      let gw : WShapeFun m := ⟨g, ws.1⟩
      have h := (HasType.def (Nat.succ_le_succ (Nat.le_max_left m n))
        (Nat.succ_le_succ (Nat.le_max_right m n))).1 ht
      dsimp only [WShape.T] at h
      rw [WShape.lift_forallE (Nat.le_max_right m n)] at h
      exact Or.inr ⟨m, gw, ws.2, rfl, Shape.HasType.lam_forallE_iff.1 h⟩
    | sort _ | nat | zero | succ _ | forallE _ _ =>
      have h := (HasType.def (Nat.succ_le_succ (Nat.le_max_left m n))
        (Nat.succ_le_succ (Nat.le_max_right m n))).1 ht
      dsimp only [WShape.T] at h
      rw [WShape.lift_forallE (Nat.le_max_right m n)] at h
      cases h

theorem le_sort_inv {a : TShape} {r : Bool} (hle : a ≤ sort r) :
    a ≤ bot ∨ (a ≤ sort r ∧ sort r ≤ a) := by
  rcases a with ⟨k, ⟨s, ws⟩⟩
  cases k with
  | zero =>
    cases s with
    | bot => exact Or.inl (le_bot.2 rfl)
    | sort r' =>
      have h := (LE.def (Nat.le_refl 0) (Nat.le_refl 0)).1 hle
      have heq : r' = r := by
        cases r <;> cases r' <;> first | rfl | cases h
      subst heq; exact Or.inr ⟨le_refl _, le_refl _⟩
    | nat =>
      have h := (LE.def (Nat.le_refl 0) (Nat.le_refl 0)).1 hle
      cases h
  | succ m =>
    cases s with
    | bot => exact Or.inl (le_bot.2 rfl)
    | sort r' =>
      have h := (LE.def (Nat.le_refl (m + 1)) (Nat.zero_le (m + 1))).1 hle
      dsimp only [sort] at h; rw [WShape.lift_self, WShape.lift_sort] at h
      have heq : r' = r := by
        cases r <;> cases r' <;> first | rfl | cases h
      subst heq
      refine Or.inr ⟨hle, (LE.def (Nat.zero_le (m + 1)) (Nat.le_refl (m + 1))).2 ?_⟩
      dsimp only [sort]; rw [WShape.lift_self, WShape.lift_sort]; exact WShape.le_refl _
    | nat | zero | succ _ | forallE _ _ | lam _ =>
      have h := (LE.def (Nat.le_refl (m + 1)) (Nat.zero_le (m + 1))).1 hle
      dsimp only [sort] at h; rw [WShape.lift_self, WShape.lift_sort] at h
      cases h

theorem sort_not_le_bot (r : Bool) : ¬ sort r ≤ bot := by
  intro h; have := le_bot.1 h; cases this

theorem sort_le_sort_iff {r₁ r₂ : Bool} : sort r₁ ≤ sort r₂ ↔ r₁ = r₂ := by
  rw [LE.def (Nat.le_refl 0) (Nat.le_refl 0)]
  cases r₁ <;> cases r₂ <;> decide

theorem app_lam_eqv {n : Nat} (g : WShapeFun n) (hnz : ShapeFun.NonZero g.1) (a : WShape n) :
    app (WShape.lam g hnz).T a.T ≤ (g.app a).T ∧ (g.app a).T ≤ app (WShape.lam g hnz).T a.T := by
  have h := app_lam' g a
  unfold WShape.lam' at h
  simpa [hnz] using h

/-- Iterated `Pi`-shape witness at depth `d`, used to prove compatibility of `Nat.rec` shapes. -/
def IsPiAt : Nat → TShape → Prop
  | 0, _ => True
  | d + 1, a =>
      a ≤ bot ∨
      ∃ (n : Nat) (b : WShape n) (f : WShapeFun n),
        a = (WShape.forallE b f).T ∧ ∀ x : WShape n, IsPiAt d (f.app x).T

theorem IsPiAt.mono_down {d : Nat} {a₁ a₂ : TShape} (hle : a₁ ≤ a₂) (h : IsPiAt d a₂) :
    IsPiAt d a₁ := by
  induction d generalizing a₁ a₂ with
  | zero => trivial
  | succ d ih =>
    rcases h with hb | ⟨n, b, f, rfl, hbody⟩
    · exact Or.inl (le_trans hle hb)
    · rcases le_forallE_inv hle with hb1 | ⟨m, b', f', rfl, _, hfle⟩
      · exact Or.inl hb1
      · refine Or.inr ⟨m, b', f', rfl, fun x => ?_⟩
        let k := max m n
        have h1 : m ≤ k := Nat.le_max_left m n
        have h2 : n ≤ k := Nat.le_max_right m n
        obtain ⟨x0, y0, hm0, _, heq0, _⟩ := (f.lift k h2).2.app_spec (x.lift k h1).2
        obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hwox := (f.2.2 (ox, oy) hom).1
        have hwoy := (f.2.2 (ox, oy) hom).2
        let oxw : WShape n := ⟨ox, hwox⟩
        let oyw : WShape n := ⟨oy, hwoy⟩
        have hle1 : (f'.app x).T ≤ ((f'.lift k h1).app (x.lift k h1)).T := by
          rw [← WShapeFun.lift_app f' x h1]; exact (lift_eqv h1).1
        have hle2 : ((f'.lift k h1).app (x.lift k h1)).T ≤ ((f.lift k h2).app (x.lift k h1)).T :=
          WShape.le_to_T (WShapeFun.app_mono_l hfle _)
        have hle3 : ((f.lift k h2).app (x.lift k h1)).T ≤ (f.app oxw).T := by
          have heq' : (f.lift k h2).app (x.lift k h1) = oyw.lift k h2 := Subtype.ext heq0
          rw [heq']
          exact le_trans (lift_eqv h2).2 (WShape.le_to_T (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom))
        exact ih (le_trans hle1 (le_trans hle2 hle3)) (hbody oxw)

theorem compat_of_isPiAt {d : Nat} :
    ∀ {m₁ m₂ a₁ a₂ : TShape},
      IsPiAt d a₁ → IsPiAt d a₂ →
      m₁.HasType a₁ → m₂.HasType a₂ →
      (∀ xs : List TShape, xs.length = d →
        (xs.foldl app m₁).Compat (xs.foldl app m₂)) →
      m₁.Compat m₂ := by
  induction d with
  | zero =>
    intro m₁ m₂ _ _ _ _ _ _ hall
    exact hall [] rfl
  | succ d ih =>
    intro m₁ m₂ a₁ a₂ hp1 hp2 ht1 ht2 hall
    rcases hp1 with hb1 | ⟨n₁, b₁, f₁, rfl, hbody1⟩
    · exact (compat_refl m₂).mono (le_trans (HasType.bot_r ht1 hb1) (bot_le m₂)) (le_refl m₂)
    · rcases hp2 with hb2 | ⟨n₂, b₂, f₂, rfl, hbody2⟩
      · exact (compat_refl m₁).mono (le_refl m₁) (le_trans (HasType.bot_r ht2 hb2) (bot_le m₁))
      · rcases HasType.forallE_inv ht1 with hm1b | ⟨k₁, g₁, hnz₁, rfl, hlam1⟩
        · exact (compat_refl m₂).mono (le_trans hm1b (bot_le m₂)) (le_refl m₂)
        · rcases HasType.forallE_inv ht2 with hm2b | ⟨k₂, g₂, hnz₂, rfl, hlam2⟩
          · exact (compat_refl _).mono (le_refl _) (le_trans hm2b (bot_le _))
          · let K := max (max k₁ n₁) (max k₂ n₂)
            have hk1 : k₁ ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
            have hn1 : n₁ ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
            have hk2 : k₂ ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            have hn2 : n₂ ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            have hK1 : max k₁ n₁ ≤ K := Nat.le_max_left _ _
            have hK2 : max k₂ n₂ ≤ K := Nat.le_max_right _ _
            have hlam1K : WShape.HasTypeLam (g₁.lift K hk1) (b₁.lift K hn1) (f₁.lift K hn1) := by
              have h := (Shape.HasType.lift_iff (n := max k₁ n₁ + 1) (m := K + 1)
                (x := ShapeS.lam (g₁.lift (max k₁ n₁) (Nat.le_max_left _ _)).1)
                (a := ShapeS.forallE (b₁.lift (max k₁ n₁) (Nat.le_max_right _ _)).1
                  (f₁.lift (max k₁ n₁) (Nat.le_max_right _ _)).1)
                (Nat.succ_le_succ hK1)).2 (Shape.HasType.lam_forallE_iff.2 hlam1)
              have h' := Shape.HasType.lam_forallE_iff.1 h
              have hg1 : ShapeFun.lift (Shape.lift K) (g₁.lift (max k₁ n₁) (Nat.le_max_left _ _)).1 =
                  (g₁.lift K hk1).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left _ _) hK1)
              have hb1 : (b₁.lift (max k₁ n₁) (Nat.le_max_right _ _)).1.lift K =
                  (b₁.lift K hn1).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right _ _) hK1)
              have hf1 : ShapeFun.lift (Shape.lift K) (f₁.lift (max k₁ n₁) (Nat.le_max_right _ _)).1 =
                  (f₁.lift K hn1).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right _ _) hK1)
              rwa [hg1, hb1, hf1] at h'
            have hlam2K : WShape.HasTypeLam (g₂.lift K hk2) (b₂.lift K hn2) (f₂.lift K hn2) := by
              have h := (Shape.HasType.lift_iff (n := max k₂ n₂ + 1) (m := K + 1)
                (x := ShapeS.lam (g₂.lift (max k₂ n₂) (Nat.le_max_left _ _)).1)
                (a := ShapeS.forallE (b₂.lift (max k₂ n₂) (Nat.le_max_right _ _)).1
                  (f₂.lift (max k₂ n₂) (Nat.le_max_right _ _)).1)
                (Nat.succ_le_succ hK2)).2 (Shape.HasType.lam_forallE_iff.2 hlam2)
              have h' := Shape.HasType.lam_forallE_iff.1 h
              have hg2 : ShapeFun.lift (Shape.lift K) (g₂.lift (max k₂ n₂) (Nat.le_max_left _ _)).1 =
                  (g₂.lift K hk2).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left _ _) hK2)
              have hb2 : (b₂.lift (max k₂ n₂) (Nat.le_max_right _ _)).1.lift K =
                  (b₂.lift K hn2).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right _ _) hK2)
              have hf2 : ShapeFun.lift (Shape.lift K) (f₂.lift (max k₂ n₂) (Nat.le_max_right _ _)).1 =
                  (f₂.lift K hn2).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right _ _) hK2)
              rwa [hg2, hb2, hf2] at h'
            refine (Compat.def (Nat.succ_le_succ hk1) (Nat.succ_le_succ hk2)).2 ?_
            change ShapeFun.Compat (g₁.lift K hk1).1 (g₂.lift K hk2).1
            refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
            have hwx1 := ((g₁.lift K hk1).2.2 (x₁, y₁) hm₁).1
            have hwy1 := ((g₁.lift K hk1).2.2 (x₁, y₁) hm₁).2
            have hwx2 := ((g₂.lift K hk2).2.2 (x₂, y₂) hm₂).1
            have hwy2 := ((g₂.lift K hk2).2.2 (x₂, y₂) hm₂).2
            let x1w : WShape K := ⟨x₁, hwx1⟩
            let x2w : WShape K := ⟨x₂, hwx2⟩
            have hcxw : x1w.Compat x2w := hcx
            let x : WShape K := x1w.join x2w hcxw
            have hy1_le : (⟨y₁, hwy1⟩ : WShape K) ≤ (g₁.lift K hk1).app x :=
              WShape.le_trans ((g₁.lift K hk1).2.app_of_mem hm₁)
                ((g₁.lift K hk1).app_mono_r (WShape.join_le_l hcxw))
            have hy2_le : (⟨y₂, hwy2⟩ : WShape K) ≤ (g₂.lift K hk2).app x :=
              WShape.le_trans ((g₂.lift K hk2).2.app_of_mem hm₂)
                ((g₂.lift K hk2).app_mono_r (WShape.join_le_r hcxw))
            have hpi_x1 : IsPiAt d ((f₁.lift K hn1).app x).T := by
              obtain ⟨x0, y0, hm0, _, heq0, _⟩ := (f₁.lift K hn1).2.app_spec x.2
              obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              have hwox := (f₁.2.2 (ox, oy) hom).1
              have hwoy := (f₁.2.2 (ox, oy) hom).2
              let oxw : WShape n₁ := ⟨ox, hwox⟩
              let oyw : WShape n₁ := ⟨oy, hwoy⟩
              have heq' : (f₁.lift K hn1).app x = oyw.lift K hn1 := Subtype.ext heq0
              rw [heq']
              exact IsPiAt.mono_down
                (le_trans (lift_eqv hn1).2 (WShape.le_to_T (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom)))
                (hbody1 oxw)
            have hpi_x2 : IsPiAt d ((f₂.lift K hn2).app x).T := by
              obtain ⟨x0, y0, hm0, _, heq0, _⟩ := (f₂.lift K hn2).2.app_spec x.2
              obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              have hwox := (f₂.2.2 (ox, oy) hom).1
              have hwoy := (f₂.2.2 (ox, oy) hom).2
              let oxw : WShape n₂ := ⟨ox, hwox⟩
              let oyw : WShape n₂ := ⟨oy, hwoy⟩
              have heq' : (f₂.lift K hn2).app x = oyw.lift K hn2 := Subtype.ext heq0
              rw [heq']
              exact IsPiAt.mono_down
                (le_trans (lift_eqv hn2).2 (WShape.le_to_T (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom)))
                (hbody2 oxw)
            have hfold_mono : ∀ (ys : List TShape) {u₁ u₂ : TShape}, u₁ ≤ u₂ →
                ys.foldl app u₁ ≤ ys.foldl app u₂ := by
              intro ys
              induction ys with
              | nil => intro _ _ h; exact h
              | cons y ys' ihy => intro _ _ h; exact ihy (app_mono h (le_refl y))
            have happ1_le : ((g₁.lift K hk1).app x).T ≤ app (WShape.lam g₁ hnz₁).T x.T := by
              have h1 := app_def (f := (WShape.lam g₁ hnz₁).T) (a := x.T)
                (Nat.succ_le_succ hk1) (Nat.le_refl K)
              dsimp only [WShape.T] at h1
              rw [WShape.lift_self] at h1
              exact h1.2
            have happ2_le : ((g₂.lift K hk2).app x).T ≤ app (WShape.lam g₂ hnz₂).T x.T := by
              have h2 := app_def (f := (WShape.lam g₂ hnz₂).T) (a := x.T)
                (Nat.succ_le_succ hk2) (Nat.le_refl K)
              dsimp only [WShape.T] at h2
              rw [WShape.lift_self] at h2
              exact h2.2
            have hc_app : ((g₁.lift K hk1).app x).T.Compat ((g₂.lift K hk2).app x).T := by
              refine ih hpi_x1 hpi_x2
                (HasType.T_iff.2 (WShape.HasType.app_lam hlam1K x))
                (HasType.T_iff.2 (WShape.HasType.app_lam hlam2K x))
                fun xs hlen => ?_
              have hmain := hall (x.T :: xs) (by simp [hlen])
              simp only [List.foldl_cons] at hmain
              exact hmain.mono (hfold_mono xs happ1_le) (hfold_mono xs happ2_le)
            have hc_w : ((g₁.lift K hk1).app x).Compat ((g₂.lift K hk2).app x) := by
              have := (Compat.def (Nat.le_refl K) (Nat.le_refl K)).1 hc_app
              dsimp only [WShape.T] at this
              rwa [WShape.lift_self, WShape.lift_self] at this
            exact hc_w.mono hy1_le hy2_le

end TShape

/-! ### 5b. Valuations, `NatRecFun`, and `LE_InterpGen` / `LE_Interp0` / `LE_Interp` -/

abbrev Valuation := Nat → TShape

namespace Valuation

def nil : Valuation := fun _ => TShape.bot

def push (ρ : Valuation) (u : TShape) : Valuation
  | 0 => u
  | i + 1 => ρ i

def LE (ρ₁ ρ₂ : Valuation) : Prop := ∀ i, ρ₁ i ≤ ρ₂ i

theorem LE.refl (ρ : Valuation) : ρ.LE ρ := fun _ => TShape.le_refl _

theorem LE.trans {ρ₁ ρ₂ ρ₃ : Valuation} (h1 : ρ₁.LE ρ₂) (h2 : ρ₂.LE ρ₃) : ρ₁.LE ρ₃ :=
  fun i => TShape.le_trans (h1 i) (h2 i)

theorem LE.push {ρ₁ ρ₂ : Valuation} {a₁ a₂ : TShape} (hρ : ρ₁.LE ρ₂) (ha : a₁ ≤ a₂) :
    (ρ₁.push a₁).LE (ρ₂.push a₂) := by
  intro i; cases i with
  | zero => exact ha
  | succ j => exact hρ j

def Compat (ρ₁ ρ₂ : Valuation) : Prop := ∀ i, (ρ₁ i).Compat (ρ₂ i)

def join (ρ₁ ρ₂ : Valuation) (hc : ρ₁.Compat ρ₂) : Valuation :=
  fun i => TShape.join (ρ₁ i) (ρ₂ i) (hc i)

theorem join_le_l {ρ₁ ρ₂ : Valuation} (hc : ρ₁.Compat ρ₂) : ρ₁.LE (ρ₁.join ρ₂ hc) :=
  fun i => TShape.join_le_l (hc i)

theorem join_le_r {ρ₁ ρ₂ : Valuation} (hc : ρ₁.Compat ρ₂) : ρ₂.LE (ρ₁.join ρ₂ hc) :=
  fun i => TShape.join_le_r (hc i)

end Valuation

/-- Exact 4-argument finite-shape recursor condition for `Nat.rec.{l}`. -/
def NatRecFun (f : TShape) : Prop :=
  ∀ mc mz ms mt,
    NatRecOut mz ms mt (TShape.app (TShape.app (TShape.app (TShape.app f mc) mz) ms) mt)

theorem NatRecFun.bot : NatRecFun TShape.bot := by
  intro mc mz ms mt
  rw [TShape.app_bot_l, TShape.app_bot_l, TShape.app_bot_l, TShape.app_bot_l]
  exact NatRecOut.bot (TShape.le_refl _)

theorem NatRecFun.mono {f₁ f₂ : TShape} (hle : f₁ ≤ f₂) (h : NatRecFun f₂) : NatRecFun f₁ := by
  intro mc mz ms mt
  exact (h mc mz ms mt).mono_out
    (TShape.app_mono (TShape.app_mono (TShape.app_mono (TShape.app_mono hle (TShape.le_refl _))
      (TShape.le_refl _)) (TShape.le_refl _)) (TShape.le_refl _))

theorem NatRecFun.join {f₁ f₂ : TShape} (hc : f₁.Compat f₂)
    (h1 : NatRecFun f₁) (h2 : NatRecFun f₂) : NatRecFun (TShape.join f₁ f₂ hc) := by
  intro mc mz ms mt
  have hc1 := TShape.app_compat (a := mc) hc
  have hc2 := TShape.app_compat (a := mz) hc1
  have hc3 := TShape.app_compat (a := ms) hc2
  have hc4 := TShape.app_compat (a := mt) hc3
  have hstep1 := TShape.app_join_le (a := mc) hc
  have hstep2 := TShape.le_trans (TShape.app_mono hstep1 (TShape.le_refl mz)) (TShape.app_join_le (a := mz) hc1)
  have hstep3 := TShape.le_trans (TShape.app_mono hstep2 (TShape.le_refl ms)) (TShape.app_join_le (a := ms) hc2)
  have hstep4 := TShape.le_trans (TShape.app_mono hstep3 (TShape.le_refl mt)) (TShape.app_join_le (a := mt) hc3)
  obtain ⟨hco, hrecJ⟩ :=
    (h1 mc mz ms mt).compat_join (TShape.compat_refl mz) (TShape.compat_refl ms) (TShape.compat_refl mt)
      (h2 mc mz ms mt)
  have hJle : TShape.join (TShape.app (TShape.app (TShape.app (TShape.app f₁ mc) mz) ms) mt)
      (TShape.app (TShape.app (TShape.app (TShape.app f₂ mc) mz) ms) mt) hc4 ≤
      TShape.join (TShape.app (TShape.app (TShape.app (TShape.app f₁ mc) mz) ms) mt)
        (TShape.app (TShape.app (TShape.app (TShape.app f₂ mc) mz) ms) mt) hco :=
    TShape.join_lub hc4 (TShape.join_le_l hco) (TShape.join_le_r hco)
  have hrec := hrecJ.mono_args
    (TShape.join_lub _ (TShape.le_refl mz) (TShape.le_refl mz))
    (TShape.join_lub _ (TShape.le_refl ms) (TShape.le_refl ms))
    (TShape.join_lub _ (TShape.le_refl mt) (TShape.le_refl mt))
  exact hrec.mono_out (TShape.le_trans hstep4 hJle)

/-- Parameterized relational shape interpretation `m ≤ ⟦e⟧_ρ` on `Spec.Expr`.
Setting `RecTy := fun _ _ => False` yields `LE_Interp0` (recursor-free), and setting
`RecTy l a := LE_Interp0 .nil a (natRecType.instL [l])` yields full `LE_Interp`. -/
inductive LE_InterpGen (RecTy : VLevel → TShape → Prop) : Valuation → TShape → Expr → Prop where
  | bot {ρ : Valuation} {m : TShape} {e : Expr} :
      m ≤ TShape.bot →
      LE_InterpGen RecTy ρ m e
  | bvar {ρ : Valuation} {m : TShape} {i : Nat} :
      m ≤ ρ i →
      LE_InterpGen RecTy ρ m (.bvar i)
  | sort {ρ : Valuation} {m : TShape} {l : VLevel} :
      m ≤ TShape.sort (vlevelNonZero l) →
      LE_InterpGen RecTy ρ m (.sort l)
  | natConst {ρ : Valuation} {m : TShape} :
      m ≤ TShape.nat →
      LE_InterpGen RecTy ρ m (.const natName [])
  | natZero {ρ : Valuation} {m : TShape} :
      m ≤ TShape.zero →
      LE_InterpGen RecTy ρ m (.const natZeroName [])
  | natSucc {ρ : Valuation} {n : Nat} {f : WShapeFun n} {m : TShape} :
      WShape.HasDom f WShape.nat →
      (∀ x y : WShape n, (x.1, y.1) ∈ f.1 → y.T ≤ TShape.succ x.T) →
      m ≤ (WShape.lam' f).T →
      LE_InterpGen RecTy ρ m (.const natSuccName [])
  | natRec {ρ : Valuation} {l : VLevel} {m m' a : TShape} :
      m ≤ m' →
      m'.HasType a →
      RecTy l a →
      NatRecFun m' →
      LE_InterpGen RecTy ρ m (.const natRecName [l])
  | app {ρ : Valuation} {f a m : TShape} {F X : Expr} :
      LE_InterpGen RecTy ρ f F →
      LE_InterpGen RecTy ρ a X →
      m ≤ TShape.app f a →
      LE_InterpGen RecTy ρ m (.app F X)
  | lam {ρ : Valuation} {n : Nat} {a : WShape n} {f : WShapeFun n} {m : TShape} {A F : Expr} :
      LE_InterpGen RecTy ρ a.T A →
      WShape.HasDom f a →
      (∀ x : WShape n, x.HasType a → LE_InterpGen RecTy (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.lam' f).T →
      LE_InterpGen RecTy ρ m (.lam A F)
  | forallE {ρ : Valuation} {n : Nat} {b b' : WShape n} {f : WShapeFun n} {m : TShape} {B F : Expr} :
      LE_InterpGen RecTy ρ b.T B →
      LE_InterpGen RecTy ρ b'.T B →
      WShape.HasDom f b' →
      (∀ x : WShape n, x.HasType b' → LE_InterpGen RecTy (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.forallE b f).T →
      LE_InterpGen RecTy ρ m (.forallE B F)

abbrev LE_Interp0 : Valuation → TShape → Expr → Prop :=
  LE_InterpGen (fun _ _ => False)

abbrev LE_Interp : Valuation → TShape → Expr → Prop :=
  LE_InterpGen (fun l a => LE_Interp0 Valuation.nil a (natRecType.instL [l]))

namespace LE_InterpGen

variable {RecTy RecTy' : VLevel → TShape → Prop}

theorem mono {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hle : m₁ ≤ m₂) (h : LE_InterpGen RecTy ρ m₂ e) : LE_InterpGen RecTy ρ m₁ e := by
  cases h with
  | bot hb => exact .bot (TShape.le_trans hle hb)
  | bvar hb => exact .bvar (TShape.le_trans hle hb)
  | sort hb => exact .sort (TShape.le_trans hle hb)
  | natConst hb => exact .natConst (TShape.le_trans hle hb)
  | natZero hb => exact .natZero (TShape.le_trans hle hb)
  | natSucc hd hs hb => exact .natSucc hd hs (TShape.le_trans hle hb)
  | natRec hm' ht hr hf => exact .natRec (TShape.le_trans hle hm') ht hr hf
  | app hf ha hb => exact .app hf ha (TShape.le_trans hle hb)
  | lam ha hd hb hle' => exact .lam ha hd hb (TShape.le_trans hle hle')
  | forallE hb hb' hd hbody hle' => exact .forallE hb hb' hd hbody (TShape.le_trans hle hle')

theorem mono_l {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h : LE_InterpGen RecTy ρ₁ m e) : LE_InterpGen RecTy ρ₂ m e := by
  induction h generalizing ρ₂ with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar (TShape.le_trans hb (hρ _))
  | sort hb => exact .sort hb
  | natConst hb => exact .natConst hb
  | natZero hb => exact .natZero hb
  | natSucc hd hs hb => exact .natSucc hd hs hb
  | natRec hm' ht hr hf => exact .natRec hm' ht hr hf
  | app _ _ hb ihf iha => exact .app (ihf hρ) (iha hρ) hb
  | lam _ hd _ hle iha ihb =>
    exact .lam (iha hρ) hd (fun x hx => ihb x hx (hρ.push (TShape.le_refl _))) hle
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    exact .forallE (ihb hρ) (ihb' hρ) hd
      (fun x hx => ihbody x hx (hρ.push (TShape.le_refl _))) hle

theorem mono_RecTy (hR : ∀ l a, RecTy l a → RecTy' l a) {ρ : Valuation} {m : TShape} {e : Expr}
    (h : LE_InterpGen RecTy ρ m e) : LE_InterpGen RecTy' ρ m e := by
  induction h with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar hb
  | sort hb => exact .sort hb
  | natConst hb => exact .natConst hb
  | natZero hb => exact .natZero hb
  | natSucc hd hs hb => exact .natSucc hd hs hb
  | natRec hm' ht hr hf => exact .natRec hm' ht (hR _ _ hr) hf
  | app _ _ hb ihf iha => exact .app ihf iha hb
  | lam _ hd _ hle iha ihb => exact .lam iha hd ihb hle
  | forallE _ _ hd _ hle ihb ihb' ihbody => exact .forallE ihb ihb' hd ihbody hle

theorem bvar_iff {ρ : Valuation} {m : TShape} {i : Nat} :
    LE_InterpGen RecTy ρ m (.bvar i) ↔ m ≤ ρ i :=
  ⟨fun h => by cases h with | bot hb => exact TShape.le_trans hb (TShape.bot_le _) | bvar hb => exact hb,
   .bvar⟩

theorem sort_le {ρ : Valuation} {m : TShape} {l : VLevel}
    (h : LE_InterpGen RecTy ρ m (.sort l)) : m ≤ TShape.sort (vlevelNonZero l) := by
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | sort hb => exact hb

theorem const_eq_contra {c₁ c₂ : Name} {ls₁ ls₂ : List VLevel}
    (he : Expr.const c₁ ls₁ = Expr.const c₂ ls₂)
    (hne : c₁ ≠ c₂ := by simp [natName, natZeroName, natSuccName, natRecName, Lean4Lean.recName]) :
    False := by
  injection he with hc
  exact hne hc

theorem natConst_le {ρ : Valuation} {m : TShape}
    (h : LE_InterpGen RecTy ρ m (.const natName [])) : m ≤ TShape.nat := by
  generalize he : Expr.const natName [] = e at h
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | natConst hb => exact hb
  | natZero _ => exact (const_eq_contra he).elim
  | natSucc _ _ _ => exact (const_eq_contra he).elim
  | natRec _ _ _ _ => exact (const_eq_contra he).elim
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem natZero_le {ρ : Valuation} {m : TShape}
    (h : LE_InterpGen RecTy ρ m (.const natZeroName [])) : m ≤ TShape.zero := by
  generalize he : Expr.const natZeroName [] = e at h
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | natZero hb => exact hb
  | natConst _ => exact (const_eq_contra he).elim
  | natSucc _ _ _ => exact (const_eq_contra he).elim
  | natRec _ _ _ _ => exact (const_eq_contra he).elim
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem natSucc_app_inv {ρ : Valuation} {m : TShape} {X : Expr}
    (h : LE_InterpGen RecTy ρ m (.app (.const natSuccName []) X)) :
    m ≤ TShape.bot ∨ ∃ a, LE_InterpGen RecTy ρ a X ∧ m ≤ TShape.succ a := by
  cases h with
  | bot hb => exact Or.inl hb
  | @app _ f a _ _ _ hf ha hle =>
    generalize hfn : Expr.const natSuccName [] = fn at hf
    cases hf with
    | bot hb =>
      refine Or.inl (TShape.le_trans hle ?_)
      have h1 := TShape.app_mono hb (TShape.le_refl a)
      rwa [TShape.app_bot_l] at h1
    | @natSucc _ n g f' _ hstep hf' =>
      refine Or.inr ⟨a, ha, ?_⟩
      let k := max n a.1
      have hn : n ≤ k := Nat.le_max_left _ _
      have ha_k : a.1 ≤ k := Nat.le_max_right _ _
      have h1 : m ≤ TShape.app (WShape.lam' g).T a :=
        TShape.le_trans hle (TShape.app_mono hf' (TShape.le_refl a))
      have h2 : TShape.app (WShape.lam' g).T a ≤ ((g.lift k hn).app (a.2.lift k ha_k)).T := by
        have hlift_lam : (WShape.lam' g).T ≤ (WShape.lam' (g.lift k hn)).T := by
          rw [← WShape.lift_lam' hn]; exact (TShape.lift_eqv (Nat.succ_le_succ hn)).1
        exact TShape.le_trans
          (TShape.app_mono hlift_lam (TShape.lift_eqv ha_k).1)
          (TShape.app_lam' (g.lift k hn) (a.2.lift k ha_k)).1
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g.lift k hn).2.app_spec (a.2.lift k ha_k).2
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwox := (g.2.2 (ox, oy) hom).1
      have hwoy := (g.2.2 (ox, oy) hom).2
      let oxw : WShape n := ⟨ox, hwox⟩
      let oyw : WShape n := ⟨oy, hwoy⟩
      have hy0_eq : (g.lift k hn).app (a.2.lift k ha_k) = oyw.lift k hn := Subtype.ext heq0
      have h3 : ((g.lift k hn).app (a.2.lift k ha_k)).T ≤ TShape.succ oxw.T := by
        rw [hy0_eq]
        exact TShape.le_trans (TShape.lift_eqv hn).2 (hstep oxw oyw hom)
      have hox_le : oxw.T ≤ a := (TShape.LE.def hn ha_k).2 hx0
      exact TShape.le_trans h1 (TShape.le_trans h2 (TShape.le_trans h3 (TShape.succ_le_succ_iff.2 hox_le)))
    | natConst _ => exact (const_eq_contra hfn).elim
    | natZero _ => exact (const_eq_contra hfn).elim
    | natRec _ _ _ _ => exact (const_eq_contra hfn).elim
    | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases hfn

theorem natSucc_app_of {ρ : Valuation} {a : TShape} {X : Expr}
    (ha : LE_InterpGen RecTy ρ a X) (ht : a.HasType TShape.nat) :
    LE_InterpGen RecTy ρ (TShape.succ a) (.app (.const natSuccName []) X) := by
  let n := a.1 + 1
  let x : WShape n := a.2.lift n (Nat.le_succ a.1)
  let y : WShape n := WShape.succ a.2
  have hx_nat : x.HasType WShape.nat := by
    have h := (TShape.HasType.def (Nat.le_succ a.1) (Nat.zero_le n)).1 ht
    dsimp only [TShape.nat] at h
    rwa [WShape.lift_nat] at h
  have hf : LE_InterpGen RecTy ρ (WShape.lam' (WShapeFun.single x y)).T (.const natSuccName []) := by
    refine .natSucc (WShape.HasDom.single hx_nat) ?_ (TShape.le_refl _)
    intro p q hpq
    change (p.1, q.1) ∈ ShapeFun.single x.1 y.1 at hpq
    unfold ShapeFun.single at hpq
    split at hpq
    · next hxb =>
      rcases List.mem_singleton.mp hpq with h1
      obtain ⟨hp, hq⟩ := Prod.mk.inj h1
      have hq' : q = y := Subtype.ext hq
      have hx' : x.1 = Shape.bot := Shape.le_bot.1 hxb
      have hp' : p = x := Subtype.ext (hp.trans hx'.symm)
      rw [hq', hp']
      exact TShape.succ_le_succ_iff.2 (TShape.lift_eqv (Nat.le_succ a.1)).1
    · rcases List.mem_cons.mp hpq with h1 | hpq'
      · obtain ⟨_, hq⟩ := Prod.mk.inj h1
        have hq' : q = WShape.bot := Subtype.ext hq
        rw [hq']
        exact TShape.le_trans (TShape.le_bot.2 rfl) (TShape.bot_le _)
      · rcases List.mem_singleton.mp hpq' with h1
        obtain ⟨hp, hq⟩ := Prod.mk.inj h1
        have hp' : p = x := Subtype.ext hp
        have hq' : q = y := Subtype.ext hq
        rw [hp', hq']
        exact TShape.succ_le_succ_iff.2 (TShape.lift_eqv (Nat.le_succ a.1)).1
  have happ : TShape.succ a ≤ TShape.app (WShape.lam' (WShapeFun.single x y)).T x.T := by
    have h := (TShape.app_lam' (WShapeFun.single x y) x).2
    rwa [WShapeFun.app_single_ge (WShape.le_refl x)] at h
  exact .app hf (ha.mono (TShape.lift_eqv (Nat.le_succ a.1)).2) happ

private theorem push_liftVar {ρ ρ' : Valuation} {x : TShape} {k : Nat}
    (hρ : ∀ i, ρ i = ρ' (Lean4Lean.liftVar 1 i k)) :
    ∀ i, (ρ.push x) i = (ρ'.push x) (Lean4Lean.liftVar 1 i (k + 1)) := by
  intro i
  cases i with
  | zero =>
    change x = (ρ'.push x) (if 0 < k + 1 then 0 else 1 + 0)
    simp [Valuation.push]
  | succ j =>
    change ρ j = (ρ'.push x) (if j + 1 < k + 1 then j + 1 else 1 + (j + 1))
    by_cases hlt : j < k
    · have h1 : j + 1 < k + 1 := Nat.succ_lt_succ hlt
      simp only [h1, ite_true, Valuation.push]
      simpa [Lean4Lean.liftVar, hlt] using hρ j
    · have h1 : ¬ j + 1 < k + 1 := fun h => hlt (Nat.lt_of_succ_lt_succ h)
      have hadd : 1 + (j + 1) = (1 + j) + 1 := by omega
      simp only [h1, ite_false, hadd, Valuation.push]
      simpa [Lean4Lean.liftVar, hlt] using hρ j

theorem weakAt_iff {ρ ρ' : Valuation} {m : TShape} {e : Expr} {k : Nat}
    (hρ : ∀ i, ρ i = ρ' (Lean4Lean.liftVar 1 i k)) :
    LE_InterpGen RecTy ρ' m (e.liftN 1 k) ↔ LE_InterpGen RecTy ρ m e := by
  constructor
  · intro h
    generalize heq : e.liftN 1 k = e' at h
    induction h generalizing e ρ k with
    | bot hb => exact .bot hb
    | bvar hb =>
      cases e with
      | bvar i =>
        simp only [Expr.liftN] at heq
        cases heq
        exact .bvar (hρ i ▸ hb)
      | _ => cases heq
    | sort hb =>
      cases e with
      | sort l => cases heq; exact .sort hb
      | _ => cases heq
    | natConst hb =>
      cases e with
      | const _ _ => cases heq; exact .natConst hb
      | _ => cases heq
    | natZero hb =>
      cases e with
      | const _ _ => cases heq; exact .natZero hb
      | _ => cases heq
    | natSucc hd hs hb =>
      cases e with
      | const _ _ => cases heq; exact .natSucc hd hs hb
      | _ => cases heq
    | natRec hm' ht hr hf =>
      cases e with
      | const _ _ => cases heq; exact .natRec hm' ht hr hf
      | _ => cases heq
    | app _ _ hb ihf iha =>
      cases e with
      | app F X =>
        cases heq
        exact .app (ihf hρ rfl) (iha hρ rfl) hb
      | _ => cases heq
    | lam _ hd _ hle iha ihb =>
      cases e with
      | lam A F =>
        cases heq
        exact .lam (iha hρ rfl) hd (fun x hx => ihb x hx (push_liftVar hρ) rfl) hle
      | _ => cases heq
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      cases e with
      | forallE B F =>
        cases heq
        exact .forallE (ihb hρ rfl) (ihb' hρ rfl) hd (fun x hx => ihbody x hx (push_liftVar hρ) rfl) hle
      | _ => cases heq
  · intro h
    induction h generalizing ρ' k with
    | bot hb => exact .bot hb
    | bvar hb =>
      simp only [Expr.liftN]
      exact .bvar (hρ _ ▸ hb)
    | sort hb => exact .sort hb
    | natConst hb => exact .natConst hb
    | natZero hb => exact .natZero hb
    | natSucc hd hs hb => exact .natSucc hd hs hb
    | natRec hm' ht hr hf => exact .natRec hm' ht hr hf
    | app _ _ hb ihf iha => exact .app (ihf hρ) (iha hρ) hb
    | lam _ hd _ hle iha ihb =>
      exact .lam (iha hρ) hd (fun x hx => ihb x hx (push_liftVar hρ)) hle
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      exact .forallE (ihb hρ) (ihb' hρ) hd (fun x hx => ihbody x hx (push_liftVar hρ)) hle

theorem weak_iff {ρ : Valuation} {x m : TShape} {e : Expr} :
    LE_InterpGen RecTy (ρ.push x) m e.lift ↔ LE_InterpGen RecTy ρ m e :=
  weakAt_iff (k := 0) (fun i => by
    have h : Lean4Lean.liftVar 1 i 0 = i + 1 := by simp [Lean4Lean.liftVar, Nat.add_comm]
    rw [h]; rfl)

theorem weak {ρ : Valuation} {x m : TShape} {e : Expr} (h : LE_InterpGen RecTy ρ m e) :
    LE_InterpGen RecTy (ρ.push x) m e.lift := weak_iff.2 h

theorem closed_eq {ρ ρ' : Valuation} {m : TShape} {e : Expr} {k : Nat}
    (hc : e.ClosedN k) (hρ : ∀ i < k, ρ i = ρ' i)
    (h : LE_InterpGen RecTy ρ m e) : LE_InterpGen RecTy ρ' m e := by
  induction h generalizing ρ' k with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar ((hρ _ hc).symm ▸ hb)
  | sort hb => exact .sort hb
  | natConst hb => exact .natConst hb
  | natZero hb => exact .natZero hb
  | natSucc hd hs hb => exact .natSucc hd hs hb
  | natRec hm' ht hr hf => exact .natRec hm' ht hr hf
  | app _ _ hb ihf iha => exact .app (ihf hc.1 hρ) (iha hc.2 hρ) hb
  | lam _ hd _ hle iha ihb =>
    refine .lam (iha hc.1 hρ) hd (fun x hx => ihb x hx hc.2 ?_) hle
    intro i hi; cases i with
    | zero => rfl
    | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    refine .forallE (ihb hc.1 hρ) (ihb' hc.1 hρ) hd (fun x hx => ihbody x hx hc.2 ?_) hle
    intro i hi; cases i with
    | zero => rfl
    | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)

theorem closed_iff {ρ ρ' : Valuation} {m : TShape} {e : Expr} (hc : e.ClosedN 0) :
    LE_InterpGen RecTy ρ m e ↔ LE_InterpGen RecTy ρ' m e :=
  ⟨closed_eq hc (fun _ h => absurd h (Nat.not_lt_zero _)),
   closed_eq hc (fun _ h => absurd h (Nat.not_lt_zero _))⟩

theorem subst_of {ρ ρ' : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (hM : LE_InterpGen RecTy ρ' m M) (hσ : ∀ i, LE_InterpGen RecTy ρ (ρ' i) (σ i)) :
    LE_InterpGen RecTy ρ m (esubst σ M) := by
  induction hM generalizing ρ σ with
  | bot hb => exact .bot hb
  | bvar hb => exact (hσ _).mono hb
  | sort hb => exact .sort hb
  | natConst hb => exact .natConst hb
  | natZero hb => exact .natZero hb
  | natSucc hd hs hb => exact .natSucc hd hs hb
  | natRec hm' ht hr hf => exact .natRec hm' ht hr hf
  | app _ _ hb ihf iha => exact .app (ihf hσ) (iha hσ) hb
  | lam _ hd _ hle iha ihb =>
    refine .lam (iha hσ) hd (fun x hx => ihb x hx ?_) hle
    intro i; cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    refine .forallE (ihb hσ) (ihb' hσ) hd (fun x hx => ihbody x hx ?_) hle
    intro i; cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak

theorem inst_of {ρ : Valuation} {a m : TShape} {F A : Expr}
    (hF : LE_InterpGen RecTy (ρ.push a) m F) (hA : LE_InterpGen RecTy ρ a A) :
    LE_InterpGen RecTy ρ m (F.inst A) := by
  rw [inst_eq_esubst, Subst.liftAt_zero]
  refine subst_of hF fun i => ?_
  cases i with
  | zero => exact hA
  | succ j => exact .bvar (TShape.le_refl _)

private theorem inst_liftN1_bvar0 (e : Expr) : (e.liftN 1 1).inst (.bvar 0) = e := by
  rw [inst_eq_esubst, Subst.liftAt_zero, liftN_eq_esubst, esubst_comp]
  conv => rhs; rw [← esubst_id e]
  apply esubst_congr
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    have h1 : ¬ j + 1 < 1 := by omega
    simp only [Subst.liftAt, h1, ite_false, Nat.succ_sub_one, Subst.shift]
    rw [Expr.liftN_bvar]
    simp only [Nat.not_lt_zero, ite_false]
    rfl

theorem forallE_inv {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : LE_InterpGen RecTy ρ (WShape.forallE b f).T (.forallE B F)) :
    LE_InterpGen RecTy ρ b.T B ∧
    ∀ {X : Expr} {x : WShape n}, LE_InterpGen RecTy ρ x.T X →
      LE_InterpGen RecTy ρ (f.app x).T (F.inst X) := by
  cases h with
  | bot hb =>
    have hbot := TShape.le_bot.1 hb
    cases hbot
  | @forallE _ n' b₁ b₁' f₁ _ _ _ hb₁ _ hd hbody hle =>
    rcases TShape.le_forallE_inv hle with hbot | ⟨m, b', f', heq, hble, hfle⟩
    · have := TShape.le_bot.1 hbot; cases this
    · have hm : n = m := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hm
      have hs : (WShape.forallE b f).1 = (WShape.forallE b' f').1 :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
      have hb_eq : b = b' := Subtype.ext (ShapeS.forallE.inj hs).1
      have hf_eq : f = f' := Subtype.ext (ShapeS.forallE.inj hs).2
      subst hb_eq; subst hf_eq
      refine ⟨hb₁.mono hble, fun {X} {x} hx => ?_⟩
      let k := max n n'
      have h1 : n ≤ k := Nat.le_max_left n n'
      have h2 : n' ≤ k := Nat.le_max_right n n'
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwx0 := (f.2.2 (x0, y0) hm0).1
      let x0w : WShape n := ⟨x0, hwx0⟩
      have hmem_lift : (x0.lift k, y0.lift k) ∈ (f.lift k h1).1 :=
        List.mem_map.2 ⟨(x0, y0), hm0, rfl⟩
      obtain ⟨x1, y1, hm1, hx1, hy1⟩ := ShapeFun.LE.iff.1 hfle (x0.lift k) (y0.lift k) hmem_lift
      obtain ⟨⟨ox1, oy1⟩, hom1, hpair1⟩ := List.mem_map.1 hm1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair1
      have hwox1 := (f₁.2.2 (ox1, oy1) hom1).1
      have hwoy1 := (f₁.2.2 (ox1, oy1) hom1).2
      let ox1w : WShape n' := ⟨ox1, hwox1⟩
      let oy1w : WShape n' := ⟨oy1, hwoy1⟩
      obtain ⟨xd, hxd_le, hxd_ty, hxd_app⟩ := hd.app_witness ox1w
      have hox1_le_x : ox1w.T ≤ x.T :=
        TShape.le_trans ((TShape.LE.def (x := ox1w.T) (y := x0w.T) h2 h1).2 hx1)
          (WShape.le_to_T (x := x0w) (y := x) hx0)
      have hxd_le_x : xd.T ≤ x.T :=
        TShape.le_trans (WShape.le_to_T hxd_le) hox1_le_x
      have hfx_le : (f.app x).T ≤ (f₁.app xd).T := by
        have h1' : (f.app x).T ≤ oy1w.T := by
          refine (TShape.LE.def h1 h2).2 ?_
          change (ShapeFun.app f.1 x.1).lift k ≤ oy1.lift k
          rw [heq0]; exact hy1
        have h2' : oy1w.T ≤ (f₁.app xd).T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := ox1w) (y := oy1w) hom1) hxd_app)
        exact TShape.le_trans h1' h2'
      exact inst_of ((hbody xd hxd_ty).mono hfx_le) (hx.mono hxd_le_x)

theorem forallE_inv' {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : LE_InterpGen RecTy ρ (WShape.forallE b f).T (.forallE B F)) :
    LE_InterpGen RecTy ρ b.T B ∧ ∀ x : WShape n, LE_InterpGen RecTy (ρ.push x.T) (f.app x).T F := by
  refine ⟨h.forallE_inv.1, fun x => ?_⟩
  have h1 := (h.weak (x := x.T)).forallE_inv.2 (X := .bvar 0) (x := x) (.bvar (TShape.le_refl _))
  simpa [Expr.lift, inst_liftN1_bvar0] using h1

theorem lam_inv {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F : Expr}
    (h : LE_InterpGen RecTy ρ (WShape.lam' f).T (.lam A F))
    {X : Expr} {x : WShape n} (hx : LE_InterpGen RecTy ρ x.T X) :
    LE_InterpGen RecTy ρ (f.app x).T (F.inst X) := by
  by_cases hnz : ShapeFun.NonZero f.1
  · cases h with
    | bot hb =>
      unfold WShape.lam' at hb; simp [hnz] at hb
      have := TShape.le_bot.1 hb; cases this
    | @lam _ n' a₁ f₁ _ _ _ _ hd hbody hle =>
      unfold WShape.lam' at hle; simp only [hnz, dite_true] at hle
      by_cases hnz1 : ShapeFun.NonZero f₁.1
      · simp only [hnz1, dite_true] at hle
        let k := max n n'
        have h1 : n ≤ k := Nat.le_max_left n n'
        have h2 : n' ≤ k := Nat.le_max_right n n'
        have hfle : f.lift k h1 ≤ f₁.lift k h2 := by
          have h := (TShape.LE.def (Nat.succ_le_succ h1) (Nat.succ_le_succ h2)).1 hle
          exact h
        obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
        have hwx0 := (f.2.2 (x0, y0) hm0).1
        let x0w : WShape n := ⟨x0, hwx0⟩
        have hmem_lift : (x0.lift k, y0.lift k) ∈ (f.lift k h1).1 :=
          List.mem_map.2 ⟨(x0, y0), hm0, rfl⟩
        obtain ⟨x1, y1, hm1, hx1, hy1⟩ := ShapeFun.LE.iff.1 hfle (x0.lift k) (y0.lift k) hmem_lift
        obtain ⟨⟨ox1, oy1⟩, hom1, hpair1⟩ := List.mem_map.1 hm1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair1
        have hwox1 := (f₁.2.2 (ox1, oy1) hom1).1
        have hwoy1 := (f₁.2.2 (ox1, oy1) hom1).2
        let ox1w : WShape n' := ⟨ox1, hwox1⟩
        let oy1w : WShape n' := ⟨oy1, hwoy1⟩
        obtain ⟨xd, hxd_le, hxd_ty, hxd_app⟩ := hd.app_witness ox1w
        have hox1_le_x : ox1w.T ≤ x.T :=
          TShape.le_trans ((TShape.LE.def (x := ox1w.T) (y := x0w.T) h2 h1).2 hx1)
            (WShape.le_to_T (x := x0w) (y := x) hx0)
        have hxd_le_x : xd.T ≤ x.T :=
          TShape.le_trans (WShape.le_to_T hxd_le) hox1_le_x
        have hfx_le : (f.app x).T ≤ (f₁.app xd).T := by
          have h1' : (f.app x).T ≤ oy1w.T := by
            refine (TShape.LE.def h1 h2).2 ?_
            change (ShapeFun.app f.1 x.1).lift k ≤ oy1.lift k
            rw [heq0]; exact hy1
          have h2' : oy1w.T ≤ (f₁.app xd).T :=
            WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := ox1w) (y := oy1w) hom1) hxd_app)
          exact TShape.le_trans h1' h2'
        exact inst_of ((hbody xd hxd_ty).mono hfx_le) (hx.mono hxd_le_x)
      · simp only [hnz1, dite_false] at hle
        have := (TShape.LE.def (Nat.succ_le_succ (Nat.le_max_left n n'))
          (Nat.succ_le_succ (Nat.le_max_right n n'))).1 hle
        dsimp only [WShape.T] at this
        rw [WShape.lift_bot] at this
        cases this
  · rw [WShapeFun.app_of_not_nonZero hnz x]
    exact .bot (TShape.le_bot.2 rfl)

theorem lam_inv' {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F : Expr}
    (h : LE_InterpGen RecTy ρ (WShape.lam' f).T (.lam A F)) (x : WShape n) :
    LE_InterpGen RecTy (ρ.push x.T) (f.app x).T F := by
  have h1 := (h.weak (x := x.T)).lam_inv (X := .bvar 0) (x := x) (.bvar (TShape.le_refl _))
  simpa [Expr.lift, inst_liftN1_bvar0] using h1

theorem isPiAt_forallE {d : Nat} {A B : Expr}
    (hB : ∀ {ρ' a'}, LE_InterpGen RecTy ρ' a' B → TShape.IsPiAt d a')
    {ρ : Valuation} {a : TShape} (h : LE_InterpGen RecTy ρ a (.forallE A B)) :
    TShape.IsPiAt (d + 1) a := by
  cases h with
  | bot hb => exact Or.inl hb
  | forallE hb hb' hd hbody hle =>
    refine TShape.IsPiAt.mono_down hle (Or.inr ⟨_, _, _, rfl, fun x => ?_⟩)
    obtain ⟨x', _, hx'ty, hx'app⟩ := hd.app_witness x
    exact hB ((hbody x' hx'ty).mono (WShape.le_to_T hx'app))

theorem compat_join
    (hRecTy : ∀ {l a₁ a₂}, RecTy l a₁ → RecTy l a₂ →
      ∃ hc : a₁.Compat a₂, RecTy l (TShape.join a₁ a₂ hc))
    (hRecPi : ∀ {l a}, RecTy l a → TShape.IsPiAt 4 a)
    {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : LE_InterpGen RecTy ρ₁ m₁ e) (h2 : LE_InterpGen RecTy ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, LE_InterpGen RecTy ρ₂ (TShape.join m₁ m₂ hc) e := by
  have mk : ∀ {x₁ x₂ u : TShape} {ρ : Valuation} {M : Expr},
      x₁ ≤ u → x₂ ≤ u → LE_InterpGen RecTy ρ u M →
      ∃ hc : x₁.Compat x₂, LE_InterpGen RecTy ρ (TShape.join x₁ x₂ hc) M := by
    intro x₁ x₂ u ρ M hx1 hx2 hu
    have hc : x₁.Compat x₂ := (TShape.compat_refl u).mono hx1 hx2
    exact ⟨hc, hu.mono (TShape.join_lub hc hx1 hx2)⟩
  have bot_r : ∀ {x₁ x₂ : TShape} {ρ' ρ : Valuation} {M : Expr},
      ρ'.LE ρ → LE_InterpGen RecTy ρ' x₁ M → x₂ ≤ TShape.bot →
      ∃ hc : x₁.Compat x₂, LE_InterpGen RecTy ρ (TShape.join x₁ x₂ hc) M :=
    fun hρ' hx1 hb2 => mk (TShape.le_refl _) (TShape.le_trans hb2 (TShape.bot_le _)) (hx1.mono_l hρ')
  induction h1 generalizing ρ₂ m₂ with
  | bot hb1 =>
    exact mk (TShape.le_trans hb1 (TShape.bot_le m₂)) (TShape.le_refl m₂) h2
  | bvar hb1 =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.bvar hb1) hb2
    | bvar hb2 => exact mk (TShape.le_trans hb1 (hρ _)) hb2 (.bvar (TShape.le_refl _))
  | sort hb1 =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.sort hb1) hb2
    | sort hb2 => exact mk hb1 hb2 (.sort (TShape.le_refl _))
  | natConst hb1 =>
    generalize he : Expr.const natName [] = e' at h2
    cases h2 with
    | bot hb2 => subst he; exact bot_r hρ (.natConst hb1) hb2
    | natConst hb2 => exact mk hb1 hb2 (.natConst (TShape.le_refl _))
    | natZero _ => exact (const_eq_contra he).elim
    | natSucc _ _ _ => exact (const_eq_contra he).elim
    | natRec _ _ _ _ => exact (const_eq_contra he).elim
    | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
  | natZero hb1 =>
    generalize he : Expr.const natZeroName [] = e' at h2
    cases h2 with
    | bot hb2 => subst he; exact bot_r hρ (.natZero hb1) hb2
    | natZero hb2 => exact mk hb1 hb2 (.natZero (TShape.le_refl _))
    | natConst _ => exact (const_eq_contra he).elim
    | natSucc _ _ _ => exact (const_eq_contra he).elim
    | natRec _ _ _ _ => exact (const_eq_contra he).elim
    | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
  | @natSucc _ n₁ f₁ m₁ hd₁ hs₁ hle₁ =>
    generalize he : Expr.const natSuccName [] = e' at h2
    cases h2 with
    | bot hb2 => subst he; exact bot_r hρ (.natSucc hd₁ hs₁ hle₁) hb2
    | natConst _ => exact (const_eq_contra he).elim
    | natZero _ => exact (const_eq_contra he).elim
    | natRec _ _ _ _ => exact (const_eq_contra he).elim
    | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
    | @natSucc _ n₂ f₂ m₂ hd₂ hs₂ hle₂ =>
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        have hy1 : oy1w.T ≤ TShape.succ (TShape.join ox1w.T ox2w.T hcxT) :=
          TShape.le_trans (hs₁ ox1w oy1w hom₁)
            (TShape.succ_le_succ_iff.2 (TShape.join_le_l hcxT))
        have hy2 : oy2w.T ≤ TShape.succ (TShape.join ox1w.T ox2w.T hcxT) :=
          TShape.le_trans (hs₂ ox2w oy2w hom₂)
            (TShape.succ_le_succ_iff.2 (TShape.join_le_r hcxT))
        exact (TShape.Compat.def le1 le2).1 ((TShape.compat_refl _).mono hy1 hy2)
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hdJ : WShape.HasDom fJ WShape.nat := by
        have hd1' : WShape.HasDom (f₁.lift k le1) WShape.nat := by
          simpa [WShape.lift_nat] using (WShape.HasDom.lift_iff le1).2 hd₁
        have hd2' : WShape.HasDom (f₂.lift k le2) WShape.nat := by
          simpa [WShape.lift_nat] using (WShape.HasDom.lift_iff le2).2 hd₂
        have hj := WShape.HasDom.join hcf (WShape.compat_refl WShape.nat) hd1' hd2'
        have hjn : WShape.join (n := k) WShape.nat WShape.nat (WShape.compat_refl WShape.nat) = WShape.nat :=
          Subtype.ext Shape.join_nat
        rwa [hjn] at hj
      have hsJ : ∀ x y : WShape k, (x.1, y.1) ∈ fJ.1 → y.T ≤ TShape.succ x.T := by
        intro x y hxy
        obtain ⟨p, hp, q, hq, hcpq, heq⟩ := ShapeFun.mem_join.1 hxy
        obtain ⟨hx, hy⟩ := Prod.mk.inj heq
        have hwx := x.2
        have hy1 : ((f₁.lift k le1).app x).T ≤ TShape.succ x.T := by
          obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (f₁.lift k le1).2.app_spec hwx
          obtain ⟨⟨ox, oy⟩, hom, hp0⟩ := List.mem_map.1 hm0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp0
          have hwox := (f₁.2.2 (ox, oy) hom).1; have hwoy := (f₁.2.2 (ox, oy) hom).2
          let oxw : WShape n₁ := ⟨ox, hwox⟩; let oyw : WShape n₁ := ⟨oy, hwoy⟩
          have heq' : (f₁.lift k le1).app x = oyw.lift k le1 := Subtype.ext heq0
          rw [heq']
          have hox_le : oxw.T ≤ x.T :=
            (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx0)
          exact TShape.le_trans (TShape.lift_eqv le1).2
            (TShape.le_trans (hs₁ oxw oyw hom) (TShape.succ_le_succ_iff.2 hox_le))
        have hy2 : ((f₂.lift k le2).app x).T ≤ TShape.succ x.T := by
          obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (f₂.lift k le2).2.app_spec hwx
          obtain ⟨⟨ox, oy⟩, hom, hp0⟩ := List.mem_map.1 hm0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp0
          have hwox := (f₂.2.2 (ox, oy) hom).1; have hwoy := (f₂.2.2 (ox, oy) hom).2
          let oxw : WShape n₂ := ⟨ox, hwox⟩; let oyw : WShape n₂ := ⟨oy, hwoy⟩
          have heq' : (f₂.lift k le2).app x = oyw.lift k le2 := Subtype.ext heq0
          rw [heq']
          have hox_le : oxw.T ≤ x.T :=
            (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx0)
          exact TShape.le_trans (TShape.lift_eqv le2).2
            (TShape.le_trans (hs₂ oxw oyw hom) (TShape.succ_le_succ_iff.2 hox_le))
        have hcy := WShapeFun.app_compat hcf x
        have hy_eq : y = ((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcy :=
          Subtype.ext (by rw [hy]; simp only [WShape.join, WShapeFun.app, hx])
        rw [hy_eq]
        have hcyT : ((f₁.lift k le1).app x).T.Compat ((f₂.lift k le2).app x).T :=
          (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
            dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcy)
        have hjeq : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcy).T ≤
            TShape.join ((f₁.lift k le1).app x).T ((f₂.lift k le2).app x).T hcyT := by
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
          dsimp only [WShape.T]; rw [WShape.lift_self]
          exact WShape.join_lub hcy
            (by
              have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcyT)
              dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
            (by
              have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcyT)
              dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
        exact TShape.le_trans hjeq (TShape.join_lub hcyT hy1 hy2)
      refine mk ?_ ?_ (.natSucc hdJ hsJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_lam' le1]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_l hcf))
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_lam' le2]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_r hcf))
  | @natRec _ l m₁ m₁' a₁ hm₁ ht₁ hr₁ hf₁ =>
    generalize he : Expr.const natRecName [l] = e' at h2
    cases h2 with
    | bot hb2 => subst he; exact bot_r hρ (.natRec hm₁ ht₁ hr₁ hf₁) hb2
    | natConst _ => exact (const_eq_contra he).elim
    | natZero _ => exact (const_eq_contra he).elim
    | natSucc _ _ _ => exact (const_eq_contra he).elim
    | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
    | @natRec _ l₂ m₂ m₂' a₂ hm₂ ht₂ hr₂ hf₂ =>
      have hl : l = l₂ := List.cons.inj (Expr.const.inj he).2 |>.1
      subst hl
      obtain ⟨hca, hraJ⟩ := hRecTy hr₁ hr₂
      have hcm' : m₁'.Compat m₂' := by
        refine TShape.compat_of_isPiAt (hRecPi hr₁) (hRecPi hr₂) ht₁ ht₂ fun xs hlen => ?_
        rcases xs with _ | ⟨mc, _ | ⟨mz, _ | ⟨ms, _ | ⟨mt, _ | _⟩⟩⟩⟩ <;> simp at hlen
        obtain ⟨hco, _⟩ := (hf₁ mc mz ms mt).compat_join
          (TShape.compat_refl mz) (TShape.compat_refl ms) (TShape.compat_refl mt)
          (hf₂ mc mz ms mt)
        exact hco
      refine mk (TShape.le_trans hm₁ (TShape.join_le_l hcm'))
        (TShape.le_trans hm₂ (TShape.join_le_r hcm')) ?_
      exact .natRec (TShape.le_refl _) (TShape.HasType.join hcm' hca ht₁ ht₂) hraJ
        (NatRecFun.join hcm' hf₁ hf₂)
  | app _ _ hb₁ ihf iha =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.app ‹_› ‹_› hb₁) hb2
    | app hf₂ ha₂ hb₂ =>
      obtain ⟨hcf, hfj⟩ := ihf hρ hf₂
      obtain ⟨hca, haj⟩ := iha hρ ha₂
      refine mk (TShape.le_trans hb₁ (TShape.app_mono (TShape.join_le_l hcf) (TShape.join_le_l hca)))
        (TShape.le_trans hb₂ (TShape.app_mono (TShape.join_le_r hcf) (TShape.join_le_r hca)))
        (.app hfj haj (TShape.le_refl _))
  | @lam _ n₁ a₁ f₁ m₁ A F ha₁ hd₁ hbody₁ hle₁ iha ihb =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.lam ha₁ hd₁ hbody₁ hle₁) hb2
    | @lam _ n₂ a₂ f₂ m₂ _ _ ha₂ hd₂ hbody₂ hle₂ =>
      obtain ⟨hca, haJ⟩ := iha hρ ha₂
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            LE_InterpGen RecTy (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT : x₁'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT : x₂'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihb x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le : y₁.T ≤ (f₁.app x₁').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le : y₂.T ≤ (f₂.app x₂').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcaW : (a₁.lift k le1).Compat (a₂.lift k le2) := (TShape.Compat.def le1 le2).1 hca
      let aJW : WShape k := (a₁.lift k le1).join (a₂.lift k le2) hcaW
      have hdJ : WShape.HasDom fJ aJW :=
        WShape.HasDom.join hcf hcaW ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType aJW → LE_InterpGen RecTy (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T :=
          (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]
          rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by
              simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.lam haJ hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_lam' le1]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_l hcf))
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_lam' le2]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_r hcf))
  | @forallE _ n₁ b₁ b₁' f₁ m₁ B F hb₁ hb₁' hd₁ hbody₁ hle₁ ihb ihb' ihbody =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.forallE hb₁ hb₁' hd₁ hbody₁ hle₁) hb2
    | @forallE _ n₂ b₂ b₂' f₂ m₂ _ _ hb₂ hb₂' hd₂ hbody₂ hle₂ =>
      obtain ⟨hcb, hbJ⟩ := ihb hρ hb₂
      obtain ⟨hcb', hb'J⟩ := ihb' hρ hb₂'
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            LE_InterpGen RecTy (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT : x₁'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT : x₂'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihbody x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le : y₁.T ≤ (f₁.app x₁').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le : y₂.T ≤ (f₂.app x₂').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcbW : (b₁.lift k le1).Compat (b₂.lift k le2) := (TShape.Compat.def le1 le2).1 hcb
      have hcb'W : (b₁'.lift k le1).Compat (b₂'.lift k le2) := (TShape.Compat.def le1 le2).1 hcb'
      let bJW : WShape k := (b₁.lift k le1).join (b₂.lift k le2) hcbW
      let b'JW : WShape k := (b₁'.lift k le1).join (b₂'.lift k le2) hcb'W
      have hdJ : WShape.HasDom fJ b'JW :=
        WShape.HasDom.join hcf hcb'W ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType b'JW → LE_InterpGen RecTy (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T :=
          (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]
          rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by
              simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.forallE hbJ hb'J hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_forallE le1]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_l hcbW, WShapeFun.join_le_l hcf⟩)
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_forallE le2]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_r hcbW, WShapeFun.join_le_r hcf⟩)

theorem subst_inv
    (hCJ : ∀ {ρ m₁ m₂ e}, LE_InterpGen RecTy ρ m₁ e → LE_InterpGen RecTy ρ m₂ e →
      ∃ hc : m₁.Compat m₂, LE_InterpGen RecTy ρ (TShape.join m₁ m₂ hc) e)
    {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (h : LE_InterpGen RecTy ρ m (esubst σ M)) :
    ∃ ρ', LE_InterpGen RecTy ρ' m M ∧ ∀ i, LE_InterpGen RecTy ρ (ρ' i) (σ i) := by
  have bvarCase : ∀ {ρ : Valuation} {m : TShape} {j : Nat} {σ : Subst},
      LE_InterpGen RecTy ρ m (σ j) →
      ∃ ρ', LE_InterpGen RecTy ρ' m (.bvar j) ∧ ∀ i, LE_InterpGen RecTy ρ (ρ' i) (σ i) := by
    intro ρ m j σ hN
    refine ⟨fun k => if k = j then m else TShape.bot, .bvar (by simp [TShape.le_refl]), fun k => ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using hN
    · simp [hk]; exact .bot (TShape.le_refl _)
  generalize heq : esubst σ M = N at h
  induction h generalizing M σ with
  | bot hb => exact ⟨Valuation.nil, .bot hb, fun _ => .bot (TShape.le_refl _)⟩
  | bvar hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .bvar hb)
    | _ => cases heq
  | sort hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .sort hb)
    | sort l => cases heq; exact ⟨Valuation.nil, .sort hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | natConst hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .natConst hb)
    | const _ _ => cases heq; exact ⟨Valuation.nil, .natConst hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | natZero hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .natZero hb)
    | const _ _ => cases heq; exact ⟨Valuation.nil, .natZero hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | natSucc hd hs hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .natSucc hd hs hb)
    | const _ _ => cases heq; exact ⟨Valuation.nil, .natSucc hd hs hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | natRec hm' ht hr hf =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .natRec hm' ht hr hf)
    | const _ _ => cases heq; exact ⟨Valuation.nil, .natRec hm' ht hr hf, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | app hf ha hb ihf iha =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .app hf ha hb)
    | app F' X' =>
      cases heq
      obtain ⟨ρ₁, hF, hσ₁⟩ := ihf rfl
      obtain ⟨ρ₂, hX, hσ₂⟩ := iha rfl
      have hc : ρ₁.Compat ρ₂ := fun i => (hCJ (hσ₁ i) (hσ₂ i)).1
      refine ⟨ρ₁.join ρ₂ hc, .app (hF.mono_l (Valuation.join_le_l hc))
        (hX.mono_l (Valuation.join_le_r hc)) hb, fun i => (hCJ (hσ₁ i) (hσ₂ i)).2⟩
    | _ => cases heq
  | @lam ρ n a f m A F ha hd hbody hle iha ihb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .lam ha hd hbody hle)
    | lam A' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', LE_InterpGen RecTy ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, LE_InterpGen RecTy (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        have hwp := f.2.2 p hp
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihb x' hx'ty rfl
        have hple : p2w.T ≤ (f.app x').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρA, hA', hσA⟩ := iha rfl
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', LE_InterpGen RecTy ρ' a.T A' ∧ (∀ i, LE_InterpGen RecTy ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              LE_InterpGen RecTy (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil => intro _; exact ⟨ρA, hA', hσA, fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          have hp0 : p ∈ f.1 := hsub p List.mem_cons_self
          obtain ⟨ρ₁, hFp, hσ₁⟩ := hpair p hp0
          obtain ⟨ρ₂, hA₂, hσ₂, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρ₁' : Valuation := fun i => ρ₁ (i + 1)
          have hσ₁' : ∀ i, LE_InterpGen RecTy ρ (ρ₁' i) (σ i) :=
            fun i => weak_iff.1 (hσ₁ (i + 1))
          have hc : ρ₁'.Compat ρ₂ := fun i => (hCJ (hσ₁' i) (hσ₂ i)).1
          refine ⟨ρ₁'.join ρ₂ hc, hA₂.mono_l (Valuation.join_le_r hc),
            fun i => (hCJ (hσ₁' i) (hσ₂ i)).2, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l ?_
            intro i; cases i with
            | zero =>
              have h0 := hσ₁ 0
              simp only [Subst.lift] at h0
              have hle : ρ₁ 0 ≤ _ := bvar_iff.1 h0
              exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hA', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .lam hA' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwx0 := (f.2.2 (x0, y0) hm0).1
      have hwy0 := (f.2.2 (x0, y0) hm0).2
      have hfx : f.app x = ⟨y0, hwy0⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, hwx0⟩) hx0))
    | _ => cases heq
  | @forallE ρ n b b' f m B F hb hb' hd hbody hle ihb ihb' ihbody =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .forallE hb hb' hd hbody hle)
    | forallE B' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', LE_InterpGen RecTy ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, LE_InterpGen RecTy (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        have hwp := f.2.2 p hp
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihbody x' hx'ty rfl
        have hple : p2w.T ≤ (f.app x').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρ₁, hB₁, hσ₁⟩ := ihb rfl
      obtain ⟨ρ₂, hB₂, hσ₂⟩ := ihb' rfl
      have hc0 : ρ₁.Compat ρ₂ := fun i => (hCJ (hσ₁ i) (hσ₂ i)).1
      let ρ0 := ρ₁.join ρ₂ hc0
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', LE_InterpGen RecTy ρ' b.T B' ∧ LE_InterpGen RecTy ρ' b'.T B' ∧
            (∀ i, LE_InterpGen RecTy ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              LE_InterpGen RecTy (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil =>
          intro _
          exact ⟨ρ0, hB₁.mono_l (Valuation.join_le_l hc0), hB₂.mono_l (Valuation.join_le_r hc0),
            fun i => (hCJ (hσ₁ i) (hσ₂ i)).2, fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          have hp0 : p ∈ f.1 := hsub p List.mem_cons_self
          obtain ⟨ρp, hFp, hσp⟩ := hpair p hp0
          obtain ⟨ρr, hBr, hBr', hσr, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρp' : Valuation := fun i => ρp (i + 1)
          have hσp' : ∀ i, LE_InterpGen RecTy ρ (ρp' i) (σ i) :=
            fun i => weak_iff.1 (hσp (i + 1))
          have hc : ρp'.Compat ρr := fun i => (hCJ (hσp' i) (hσr i)).1
          refine ⟨ρp'.join ρr hc, hBr.mono_l (Valuation.join_le_r hc),
            hBr'.mono_l (Valuation.join_le_r hc), fun i => (hCJ (hσp' i) (hσr i)).2, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l ?_
            intro i; cases i with
            | zero =>
              have h0 := hσp 0
              simp only [Subst.lift] at h0
              have hle : ρp 0 ≤ _ := bvar_iff.1 h0
              exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hB', hB'', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .forallE hB' hB'' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwx0 := (f.2.2 (x0, y0) hm0).1
      have hwy0 := (f.2.2 (x0, y0) hm0).2
      have hfx : f.app x = ⟨y0, hwy0⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, hwx0⟩) hx0))
    | _ => cases heq

end LE_InterpGen

/-! ### 5c. Specializing `compat_join`, `subst_iff`, `inst_iff` to `LE_Interp0` and `LE_Interp` -/

theorem LE_Interp0.compat_join {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : LE_Interp0 ρ₁ m₁ e) (h2 : LE_Interp0 ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, LE_Interp0 ρ₂ (TShape.join m₁ m₂ hc) e :=
  LE_InterpGen.compat_join (fun h => h.elim) (fun h => h.elim) hρ h1 h2

theorem LE_Interp0.natRecType_isPiAt4 {l : VLevel} {ρ : Valuation} {a : TShape}
    (h : LE_Interp0 ρ a (natRecType.instL [l])) : TShape.IsPiAt 4 a := by
  unfold natRecType at h
  simp only [Expr.instL] at h
  exact LE_InterpGen.isPiAt_forallE (d := 3)
    (fun h1 => LE_InterpGen.isPiAt_forallE (d := 2)
      (fun h2 => LE_InterpGen.isPiAt_forallE (d := 1)
        (fun h3 => LE_InterpGen.isPiAt_forallE (d := 0) (fun _ => trivial) h3) h2) h1) h

theorem LE_Interp.compat_join {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : LE_Interp ρ₁ m₁ e) (h2 : LE_Interp ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, LE_Interp ρ₂ (TShape.join m₁ m₂ hc) e :=
  LE_InterpGen.compat_join (RecTy := fun l a => LE_Interp0 Valuation.nil a (natRecType.instL [l]))
    (fun h1 h2 => LE_Interp0.compat_join (Valuation.LE.refl Valuation.nil) h1 h2)
    (fun h => LE_Interp0.natRecType_isPiAt4 h) hρ h1 h2

theorem LE_Interp.compat {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : LE_Interp ρ m₁ e) (h2 : LE_Interp ρ m₂ e) : m₁.Compat m₂ :=
  (LE_Interp.compat_join (Valuation.LE.refl ρ) h1 h2).1

theorem LE_Interp.join {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : LE_Interp ρ m₁ e) (h2 : LE_Interp ρ m₂ e) :
    LE_Interp ρ (TShape.join m₁ m₂ (LE_Interp.compat h1 h2)) e :=
  (LE_Interp.compat_join (Valuation.LE.refl ρ) h1 h2).2

theorem LE_Interp.subst_iff {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst} :
    LE_Interp ρ m (esubst σ M) ↔
      ∃ ρ', LE_Interp ρ' m M ∧ ∀ i, LE_Interp ρ (ρ' i) (σ i) :=
  ⟨LE_InterpGen.subst_inv (fun h1 h2 => LE_Interp.compat_join (Valuation.LE.refl _) h1 h2),
   fun ⟨_, hM, hσ⟩ => LE_InterpGen.subst_of hM hσ⟩

theorem LE_Interp.inst_iff {ρ : Valuation} {m : TShape} {F A : Expr} :
    LE_Interp ρ m (F.inst A) ↔
      ∃ a, LE_Interp (ρ.push a) m F ∧ LE_Interp ρ a A := by
  constructor
  · intro h
    rw [inst_eq_esubst, Subst.liftAt_zero] at h
    obtain ⟨ρ', hF, hσ⟩ := LE_Interp.subst_iff.1 h
    refine ⟨ρ' 0, hF.mono_l ?_, hσ 0⟩
    intro i; cases i with
    | zero => exact TShape.le_refl _
    | succ j =>
      have hj := hσ (j + 1)
      simp only [Subst.cons, Subst.id] at hj
      have hle : ρ' (j + 1) ≤ ρ j := LE_InterpGen.bvar_iff.1 hj
      exact hle
  · rintro ⟨a, hF, hA⟩
    exact LE_InterpGen.inst_of hF hA

/-! ### 5d. `InterpTyped`, `Valuation.Fits`, `sound_app`/`lam`/`forallE`, `Nat.rec`, and `LE_Interp.sound` -/

theorem WShapeFun.le_trans {n : Nat} {f g h : WShapeFun n} (h1 : f ≤ g) (h2 : g ≤ h) : f ≤ h :=
  ShapeFun.LE.iff.2 fun x y hxy =>
    let ⟨x1, y1, hm1, hx1, hy1⟩ := ShapeFun.LE.iff.1 h1 x y hxy
    let ⟨x2, y2, hm2, hx2, hy2⟩ := ShapeFun.LE.iff.1 h2 x1 y1 hm1
    ⟨x2, y2, hm2, Shape.le_trans hx2 hx1, Shape.le_trans hy1 hy2⟩

theorem TShape.nat_eqv (n : Nat) :
    (WShape.nat (n := n)).T ≤ TShape.nat ∧ TShape.nat ≤ (WShape.nat (n := n)).T := by
  have h := TShape.lift_eqv (x := WShape.nat (n := 0)) (Nat.zero_le n)
  rw [WShape.lift_nat] at h
  exact ⟨h.2, h.1⟩

theorem TShape.HasType.nat_T_iff {n : Nat} {x : WShape n} :
    x.T.HasType TShape.nat ↔ x.HasType WShape.nat := by
  rw [TShape.HasType.def (Nat.le_refl n) (Nat.zero_le n)]
  dsimp only [WShape.T, TShape.nat]
  rw [WShape.lift_self, WShape.lift_nat]

namespace WShape

theorem HasTypePi.of_forall {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hd : HasDom f a) (hall : ∀ x : WShape n, x.HasType a → (f.app x).HasType (sort r)) :
    HasTypePi f a r := by
  refine ⟨hd, fun x y hxy => ?_⟩
  have hwx := (f.2.2 (x, y) hxy).1
  have hwy := (f.2.2 (x, y) hxy).2
  let xw : WShape n := ⟨x, hwx⟩
  obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness xw
  have h1 : (f.app x').1 ≤ y :=
    Shape.le_trans (f.app_mono_r hx'le) (f.2.app_le_of_mem hxy)
  have h2 : y ≤ (f.app x').1 :=
    Shape.le_trans (f.2.app_of_mem hxy) hx'app
  exact Shape.HasType.mono_equiv (f.app x').2 hwy Shape.WF.sort h1 h2 (hall x' hx'ty)

theorem HasTypeLam.of_forall {n : Nat} {g f : WShapeFun n} {a : WShape n}
    (hdg : HasDom g a) (hdf : HasDom f a)
    (hall : ∀ x : WShape n, x.HasType a → (g.app x).HasType (f.app x)) :
    HasTypeLam g a f := by
  have hpi : HasTypePi f a true :=
    HasTypePi.of_forall hdf (fun x hx => (hall x hx).isType)
  refine ⟨hpi, hdg, fun x y hxy => ?_⟩
  have hwx := (g.2.2 (x, y) hxy).1
  have hwy := (g.2.2 (x, y) hxy).2
  let xw : WShape n := ⟨x, hwx⟩
  obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hdg.app_witness xw
  have h1 : (g.app x').1 ≤ y :=
    Shape.le_trans (g.app_mono_r hx'le) (g.2.app_le_of_mem hxy)
  have h2 : y ≤ (g.app x').1 :=
    Shape.le_trans (g.2.app_of_mem hxy) hx'app
  have hy_fx' : y.HasType (f.app x').1 :=
    Shape.HasType.mono_equiv (g.app x').2 hwy (f.app x').2 h1 h2 (hall x' hx'ty)
  exact Shape.HasType.mono_r hwy (f.app x').2 (f.app xw).2
    (f.app_mono_r hx'le) (HasType.app_pi hpi xw) hy_fx'

theorem HasType.lam'_of_hasTypeLam {n : Nat} {g f : WShapeFun n} {d : WShape n}
    (h : HasTypeLam g d f) : (lam' g).HasType (forallE d f) := by
  unfold lam'
  split
  · exact Shape.HasType.lam_forallE_iff.2 h
  · exact Shape.HasType.bot_forallE_iff.2 h.1

theorem HasType.lam'_single {n : Nat} {x a v t : WShape n}
    (hx : x.HasType a) (hv : v.HasType t) :
    (lam' (WShapeFun.single x v)).HasType (forallE a (WShapeFun.single x t)) := by
  refine HasType.lam'_of_hasTypeLam (HasTypeLam.of_forall (HasDom.single hx) (HasDom.single hx) fun z _ => ?_)
  by_cases hxz : x ≤ z
  · rw [WShapeFun.app_single_ge hxz, WShapeFun.app_single_ge hxz]
    exact hv
  · rw [WShapeFun.app_single_not_ge hxz, WShapeFun.app_single_not_ge hxz]
    exact HasType.bot_iff.2 (HasType.bot_iff.2 Shape.HasType.sort_type)

theorem HasType.bot_nat {n : Nat} : (bot (n := n)).HasType nat :=
  HasType.bot_iff.2 Shape.HasType.nat_type

end WShape

namespace TShape

theorem app_lam'_single_le {n : Nat} {x v : WShape n} (u : TShape) :
    (x.T ≤ u → app (WShape.lam' (WShapeFun.single x v)).T u ≤ v.T) ∧
    (¬ x.T ≤ u → app (WShape.lam' (WShapeFun.single x v)).T u ≤ bot) := by
  let k := max n u.1
  have hn : n ≤ k := Nat.le_max_left n u.1
  have hu : u.1 ≤ k := Nat.le_max_right n u.1
  have hlift : app (WShape.lam' (WShapeFun.single x v)).T u ≤
      ((WShapeFun.single (x.lift k hn) (v.lift k hn)).app (u.2.lift k hu)).T := by
    have h1 : (WShape.lam' (WShapeFun.single x v)).T ≤
        (WShape.lam' (WShapeFun.single (x.lift k hn) (v.lift k hn))).T := by
      rw [← WShapeFun.lift_single hn, ← WShape.lift_lam' hn]
      exact (lift_eqv (Nat.succ_le_succ hn)).1
    exact le_trans (app_mono h1 (lift_eqv hu).1) (app_lam' _ _).1
  constructor
  · intro hxu
    have hxuW : x.lift k hn ≤ u.2.lift k hu := (LE.def hn hu).1 hxu
    rw [WShapeFun.app_single_ge hxuW] at hlift
    exact le_trans hlift (lift_eqv hn).2
  · intro hnxu
    have hnxuW : ¬ x.lift k hn ≤ u.2.lift k hu := fun h => hnxu ((LE.def hn hu).2 h)
    rw [WShapeFun.app_single_not_ge hnxuW] at hlift
    exact le_trans hlift (le_bot.2 rfl)

theorem le_app_lam'_single {n : Nat} {x v : WShape n} :
    v.T ≤ app (WShape.lam' (WShapeFun.single x v)).T x.T := by
  have h := (app_lam' (WShapeFun.single x v) x).2
  rwa [WShapeFun.app_single_ge (WShape.le_refl x)] at h

end TShape

theorem LE_InterpGen.forallE_single {RecTy : VLevel → TShape → Prop} {ρ : Valuation}
    {n : Nat} {a x t : WShape n} {A B : Expr}
    (ha : LE_InterpGen RecTy ρ a.T A) (hx : x.HasType a)
    (ht : LE_InterpGen RecTy (ρ.push x.T) t.T B) :
    LE_InterpGen RecTy ρ (WShape.forallE a (WShapeFun.single x t)).T (.forallE A B) := by
  refine .forallE ha ha (WShape.HasDom.single hx) (fun z _ => ?_) (TShape.le_refl _)
  by_cases hxz : x ≤ z
  · rw [WShapeFun.app_single_ge hxz]
    exact ht.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hxz))
  · rw [WShapeFun.app_single_not_ge hxz]
    exact .bot (TShape.le_bot.2 rfl)

/-- Relational typing witness `m ≤ ⟦M⟧_ρ` with a dominating typed shape `m' : a ≤ ⟦A⟧_ρ`. -/
def InterpTyped (ρ : Valuation) (m : TShape) (M A : Expr) : Prop :=
  ∃ m' a, m ≤ m' ∧ LE_Interp ρ m' M ∧ LE_Interp ρ a A ∧ m'.HasType a

theorem InterpTyped.bot {ρ : Valuation} {m : TShape} {M A : Expr} (hb : m ≤ TShape.bot) :
    InterpTyped ρ m M A :=
  ⟨TShape.bot, TShape.bot, hb, .bot (TShape.le_refl _), .bot (TShape.le_refl _),
   TShape.HasType.bot_iff.2 (TShape.HasType.bot_iff.2 TShape.HasType.sort_type)⟩

theorem InterpTyped.mono {ρ : Valuation} {m₁ m₂ : TShape} {M A : Expr}
    (hle : m₁ ≤ m₂) (h : InterpTyped ρ m₂ M A) : InterpTyped ρ m₁ M A :=
  let ⟨m', a, hm', hm'M, haA, ht⟩ := h
  ⟨m', a, TShape.le_trans hle hm', hm'M, haA, ht⟩

theorem InterpTyped.hsort' {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, LE_Interp ρ a A → InterpTyped ρ a A (.sort u))
    {a : TShape} (h : LE_Interp ρ a A) :
    ∃ a', a ≤ a' ∧ LE_Interp ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)) := by
  obtain ⟨a', s, ha', ha'A, hs, ht⟩ := H h
  exact ⟨a', ha', ha'A,
    TShape.HasType.mono_r (LE_InterpGen.sort_le hs) TShape.HasType.sort_type ht⟩

theorem InterpTyped.hsort {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, LE_Interp ρ a A → InterpTyped ρ a A (.sort u))
    {a : TShape} (h : LE_Interp ρ a A) :
    ∃ a', a ≤ a' ∧ LE_Interp ρ a' A ∧ a'.HasType TShape.type := by
  obtain ⟨a', h1, h2, h3⟩ := InterpTyped.hsort' H h
  exact ⟨a', h1, h2, h3.toType⟩

/-- A valuation `ρ` fits a local context `Γ` (after `stripExpr` unfolds `.ldecl`s). -/
inductive Valuation.Fits : List LocalDecl → Valuation → Prop where
  | nil : Valuation.Fits [] Valuation.nil
  | cdecl {Γ : List LocalDecl} {ρ : Valuation} {A : Expr} {a x : TShape} :
      Valuation.Fits Γ ρ →
      LE_Interp ρ a (stripExpr Γ A) →
      x.HasType a →
      Valuation.Fits (.cdecl A :: Γ) (ρ.push x)
  | ldecl {Γ : List LocalDecl} {ρ : Valuation} {A v : Expr} :
      Valuation.Fits Γ ρ →
      (∀ {m}, LE_Interp ρ m (stripExpr Γ v) → InterpTyped ρ m (stripExpr Γ v) (stripExpr Γ A)) →
      Valuation.Fits (.ldecl A v :: Γ) ρ

theorem Valuation.Fits.bvar {Γ : List LocalDecl} {ρ : Valuation} (W : Valuation.Fits Γ ρ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) {m : TShape}
    (hm : LE_Interp ρ m (stripExpr Γ (.bvar i))) :
    InterpTyped ρ m (stripExpr Γ (.bvar i)) (stripExpr Γ A) := by
  induction W generalizing i A m with
  | nil => cases h
  | @cdecl Γ ρ B a x _ ha hx ih =>
    cases h with
    | zeroC =>
      rw [stripExpr_bvar_zero_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      exact ⟨x, a, LE_InterpGen.bvar_iff.1 hm, .bvar (TShape.le_refl _), ha.weak, hx⟩
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      obtain ⟨m', b, hm', hm'i, hb, ht⟩ := ih h' (LE_InterpGen.weak_iff.1 hm)
      exact ⟨m', b, hm', hm'i.weak, hb.weak, ht⟩
  | @ldecl Γ ρ B v _ hv ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_bvar_zero_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact hv hm
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact ih h' hm

/-- Soundness of application (`H2`-free: directly uses `LE_InterpGen.forallE_inv` on `s'`). -/
theorem LE_Interp.sound_app {ρ : Valuation} {m : TShape} {F X A B : Expr}
    (H1 : ∀ {m}, LE_Interp ρ m F → InterpTyped ρ m F (.forallE A B))
    (h1 : LE_Interp ρ m (.app F X)) :
    InterpTyped ρ m (.app F X) (B.inst X) := by
  by_cases hm : m ≤ TShape.bot
  · exact InterpTyped.bot hm
  cases h1 with
  | bot hb => exact InterpTyped.bot hb
  | @app _ f a _ _ _ hf ha hle =>
    obtain ⟨f', s', hff', hf', hs', htf'⟩ := H1 hf
    have hf'_nbot : ¬ f' ≤ TShape.bot := fun hb => by
      have h1' : TShape.app f a ≤ TShape.bot := by
        have := TShape.app_mono (TShape.le_trans hff' hb) (TShape.le_refl a)
        rwa [TShape.app_bot_l] at this
      exact hm (TShape.le_trans hle h1')
    have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_nbot (htf'.bot_r hb)
    cases hs' with
    | bot hb => exact absurd hb hs'_nbot
    | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hsle =>
      rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
      · exact absurd hsb hs'_nbot
      · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
        · exact absurd hfb hf'_nbot
        · let K := max n_g n_s
          let L := max K a.1
          have hKL : K ≤ L := Nat.le_max_left K a.1
          have haL : a.1 ≤ L := Nat.le_max_right K a.1
          have hng : n_g ≤ L := Nat.le_trans (Nat.le_max_left n_g n_s) hKL
          have hns : n_s ≤ L := Nat.le_trans (Nat.le_max_right n_g n_s) hKL
          have hlamL : WShape.HasTypeLam (g.lift L hng) (b_s.lift L hns) (f_s.lift L hns) := by
            have h := (Shape.HasType.lift_iff (n := K + 1) (m := L + 1)
              (x := ShapeS.lam (g.lift K (Nat.le_max_left n_g n_s)).1)
              (a := ShapeS.forallE (b_s.lift K (Nat.le_max_right n_g n_s)).1
                (f_s.lift K (Nat.le_max_right n_g n_s)).1)
              (Nat.succ_le_succ hKL)).2 (Shape.HasType.lam_forallE_iff.2 hlam)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgL : ShapeFun.lift (Shape.lift L) (g.lift K (Nat.le_max_left n_g n_s)).1 =
                (g.lift L hng).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left n_g n_s) hKL)
            have hbL : (b_s.lift K (Nat.le_max_right n_g n_s)).1.lift L =
                (b_s.lift L hns).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right n_g n_s) hKL)
            have hfL : ShapeFun.lift (Shape.lift L) (f_s.lift K (Nat.le_max_right n_g n_s)).1 =
                (f_s.lift L hns).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right n_g n_s) hKL)
            rwa [hgL, hbL, hfL] at h'
          let aL : WShape L := a.2.lift L haL
          have happ_eqv := TShape.app_lam_eqv (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) aL
          have hglift : (WShape.lam g hnz).T ≤ (WShape.lam (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz)).T ∧
              (WShape.lam (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz)).T ≤ (WShape.lam g hnz).T :=
            TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
          have hm_le : m ≤ ((g.lift L hng).app aL).T :=
            TShape.le_trans hle
              (TShape.le_trans (TShape.app_mono (TShape.le_trans hff' hglift.1) (TShape.lift_eqv haL).1)
                happ_eqv.1)
          have hm'_app : LE_Interp ρ ((g.lift L hng).app aL).T (.app F X) :=
            .app hf' ha
              (TShape.le_trans happ_eqv.2 (TShape.app_mono hglift.2 (TShape.lift_eqv haL).2))
          have hs'_L : LE_Interp ρ (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T (.forallE A B) := by
            have hs_orig : LE_Interp ρ (WShape.forallE b_s f_s).T (.forallE A B) :=
              .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
            have hle_L : (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T ≤ (WShape.forallE b_s f_s).T := by
              rw [← WShape.lift_forallE hns]
              exact (TShape.lift_eqv (Nat.succ_le_succ hns)).2
            exact hs_orig.mono hle_L
          have ha_out : LE_Interp ρ ((f_s.lift L hns).app aL).T (B.inst X) :=
            hs'_L.forallE_inv.2 (ha.mono (TShape.lift_eqv haL).2)
          exact ⟨((g.lift L hng).app aL).T, ((f_s.lift L hns).app aL).T,
            hm_le, hm'_app, ha_out, TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlamL aL)⟩

/-- One-direction beta soundness `⟦(λ A, F) X⟧ ≤ ⟦F[X]⟧`. -/
theorem LE_Interp.app_lam_le {ρ : Valuation} {m : TShape} {A F X : Expr}
    (h : LE_Interp ρ m (.app (.lam A F) X)) : LE_Interp ρ m (F.inst X) := by
  cases h with
  | bot hb => exact .bot hb
  | @app _ f a _ _ _ hf ha hle =>
    cases hf with
    | bot hb =>
      refine .bot (TShape.le_trans hle ?_)
      have h1 := TShape.app_mono hb (TShape.le_refl a)
      rwa [TShape.app_bot_l] at h1
    | @lam _ n a_d g _ _ _ ha_d hd hbody hf_le =>
      let k := max n a.1
      have hn : n ≤ k := Nat.le_max_left n a.1
      have ha_k : a.1 ≤ k := Nat.le_max_right n a.1
      have hf_orig : LE_Interp ρ (WShape.lam' g).T (.lam A F) :=
        .lam ha_d hd hbody (TShape.le_refl _)
      have hf_k : LE_Interp ρ (WShape.lam' (g.lift k hn)).T (.lam A F) := by
        refine hf_orig.mono ?_
        rw [← WShape.lift_lam' hn]
        exact (TShape.lift_eqv (Nat.succ_le_succ hn)).2
      have hinst := hf_k.lam_inv (ha.mono (TShape.lift_eqv ha_k).2)
      have hm_le : m ≤ ((g.lift k hn).app (a.2.lift k ha_k)).T := by
        have hlift_lam : (WShape.lam' g).T ≤ (WShape.lam' (g.lift k hn)).T := by
          rw [← WShape.lift_lam' hn]
          exact (TShape.lift_eqv (Nat.succ_le_succ hn)).1
        exact TShape.le_trans hle
          (TShape.le_trans (TShape.app_mono (TShape.le_trans hf_le hlift_lam) (TShape.lift_eqv ha_k).1)
            (TShape.app_lam' (g.lift k hn) (a.2.lift k ha_k)).1)
      exact hinst.mono hm_le

/-- Helper for `sound_lam` / `sound_forallE`: `WShape.join a a ≤ a` preserves `HasDom`. -/
private theorem WShape.HasDom.join_self {n : Nat} {f₁ f₂ : WShapeFun n} {a : WShape n}
    (hcf : f₁.Compat f₂) (h1 : WShape.HasDom f₁ a) (h2 : WShape.HasDom f₂ a) :
    WShape.HasDom (f₁.join f₂ hcf) a :=
  (WShape.HasDom.join hcf (WShape.compat_refl a) h1 h2).mono_r
    (WShape.join_lub _ (WShape.le_refl a) (WShape.le_refl a)) h1.isType

/-- Soundness of lambda abstraction (`sound_lam`). -/
theorem LE_Interp.sound_lam {ρ : Valuation} {m : TShape} {A F B : Expr}
    (H2 : ∀ {a x : TShape}, LE_Interp ρ a A → x.HasType a →
      ∀ {e : TShape}, LE_Interp (ρ.push x) e F → InterpTyped (ρ.push x) e F B)
    (h1 : LE_Interp ρ m (.lam A F)) :
    InterpTyped ρ m (.lam A F) (.forallE A B) := by
  by_cases hm : m ≤ TShape.bot
  · exact InterpTyped.bot hm
  cases h1 with
  | bot hb => exact InterpTyped.bot hb
  | @lam _ n a f _ _ _ ha hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' b : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (a.lift k (Nat.le_trans hnn' hnk)) ∧
            WShape.HasDom b (a.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              LE_Interp (ρ.push x.T) (f'.app x).T F) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              LE_Interp (ρ.push x.T) (b.app x).T B) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (b.app x)) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have haK : (a.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType
          rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot haK, WShape.HasDom.bot haK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by
            rw [WShapeFun.bot_app]
            exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        have hwp := f.2.2 p hp_mem
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨k₁, hnk1, H1⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨e', b', hle_e, he', hb', heb'⟩ := H2 ha (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        let m' := max e'.1 b'.1
        refine ⟨max k₁ m', Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ m') hk
        have hmk : m' ≤ k := Nat.le_trans (Nat.le_max_right k₁ m') hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        have hek : e'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hmk
        have hbk : b'.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hmk
        obtain ⟨f₁, b₁, hsing₁, hd1₁, hd2₁, hi1₁, hi2₁, hi3₁⟩ := H1 k hk1
        let x'k : WShape k := x'.lift k hnk
        let e'k : WShape k := e'.2.lift k hek
        let b'k : WShape k := b'.2.lift k hbk
        let sf : WShapeFun k := WShapeFun.single x'k e'k
        let sb : WShapeFun k := WShapeFun.single x'k b'k
        have hi1_any : ∀ z : WShape k, LE_Interp (ρ.push z.T) (f₁.app z).T F := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          exact ((hi1₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have hi2_any : ∀ z : WShape k, LE_Interp (ρ.push z.T) (b₁.app z).T B := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd2₁.app_witness z
          exact ((hi2₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have he'_at : LE_Interp (ρ.push x'k.T) e'k.T F :=
          (he'.mono (TShape.lift_eqv hek).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hb'_at : LE_Interp (ρ.push x'k.T) b'k.T B :=
          (hb'.mono (TShape.lift_eqv hbk).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have h1z : v.T ≤ (f₁.app z).T :=
            WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
              (f₁.app_mono_r (WShape.join_le_l hux)))
          have hcT := LE_Interp.compat (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (f₁.app z).Compat e'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this
            rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        have hcb : b₁.Compat sb := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := LE_Interp.compat (hi2_any z)
            (hb'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (b₁.app z).Compat b'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this
            rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (b₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, b₁.join sb hcb, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            have hle_x : x'k ≤ p1w.lift k hnk := (WShape.lift_le_lift hnk).2 hx'le
            rw [WShapeFun.app_single_ge hle_x]
            have hp2_le : p2w.T ≤ e' :=
              TShape.le_trans (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hek).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · exact WShape.HasDom.join_self hcb hd2₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : LE_Interp (ρ.push x.T) (sf.app x).T F := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']
              exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          have hcxT : (f₁.app x).T.Compat (sf.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (LE_Interp.join (hi1_any x) hsf).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x _
          have hsb : LE_Interp (ρ.push x.T) (sb.app x).T B := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact hb'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']
              exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcb x
          have hcx := WShapeFun.app_compat hcb x
          have hcxT : (b₁.app x).T.Compat (sb.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((b₁.app x).join (sb.app x) hcx).T ≤ TShape.join (b₁.app x).T (sb.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (LE_Interp.join (hi2_any x) hsb).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x hx
          have ht1 := hi3₁ x hx
          have ht2 : (sf.app x).HasType (sb.app x) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle', WShapeFun.app_single_ge hle']
              exact (TShape.HasType.def hek hbk).1 heb'
            · rw [WShapeFun.app_single_not_ge hle', WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)
          have hcfx := WShapeFun.app_compat hcf x
          have hcbx := WShapeFun.app_compat hcb x
          have hJ_ty : ((f₁.app x).join (sf.app x) hcfx).HasType ((b₁.app x).join (sb.app x) hcbx) :=
            WShape.HasType.join hcfx hcbx ht1 ht2
          have hf_eqv1 : ((f₁.join sf hcf).app x) ≤ (f₁.app x).join (sf.app x) hcfx :=
            WShapeFun.app_join_le hcf x
          have hf_eqv2 : (f₁.app x).join (sf.app x) hcfx ≤ ((f₁.join sf hcf).app x) :=
            WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
              (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          have hb_le : (b₁.app x).join (sb.app x) hcbx ≤ (b₁.join sb hcb).app x :=
            WShape.join_lub hcbx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcb) x)
              (WShapeFun.app_mono_l (WShapeFun.join_le_r hcb) x)
          have hb_ge : (b₁.join sb hcb).app x ≤ (b₁.app x).join (sb.app x) hcbx :=
            WShapeFun.app_join_le hcb x
          have hb_istype : ((b₁.join sb hcb).app x).HasType WShape.type :=
            Shape.HasType.mono_equiv ((b₁.app x).join (sb.app x) hcbx).2 ((b₁.join sb hcb).app x).2
              Shape.WF.sort hb_le hb_ge hJ_ty.isType
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            ((b₁.join sb hcb).app x).2 hf_eqv2 hf_eqv1
            (WShape.HasType.mono_r hb_le hb_istype hJ_ty)
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    obtain ⟨f', b, hsing, hd1, hd2, hi1, hi2, hi3⟩ := H n' (Nat.le_refl n')
    have ha' : LE_Interp ρ (a.lift n' hnn').T A := ha.mono (TShape.lift_eqv hnn').2
    have hfl_le : f.lift n' hnn' ≤ f' := by
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f.2.2 (ox, oy) hom
      let oxw : WShape n := ⟨ox, hwo.1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift n' hnn').2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    refine ⟨(WShape.lam' f').T, (WShape.forallE (a.lift n' hnn') b).T, ?_,
      .lam ha' hd1 hi1 (TShape.le_refl _),
      .forallE ha' ha' hd2 hi2 (TShape.le_refl _),
      TShape.HasType.T_iff.2 (WShape.HasType.lam'_of_hasTypeLam (WShape.HasTypeLam.of_forall hd1 hd2 hi3))⟩
    refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnn')).1 ?_)
    rw [WShape.lift_lam' hnn']
    exact WShape.le_to_T (WShape.lam'_le_lam' hfl_le)

/-- Soundness of dependent product formation (`sound_forallE`). -/
theorem LE_Interp.sound_forallE {ρ : Valuation} {m : TShape} {A B : Expr} {u v : VLevel}
    (H1 : ∀ {a : TShape}, LE_Interp ρ a A →
      ∃ a', a ≤ a' ∧ LE_Interp ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)))
    (H2 : ∀ {a x : TShape}, LE_Interp ρ a A → x.HasType a →
      ∀ {e : TShape}, LE_Interp (ρ.push x) e B → InterpTyped (ρ.push x) e B (.sort v))
    (h1 : LE_Interp ρ m (.forallE A B)) :
    InterpTyped ρ m (.forallE A B) (.sort (.imax u v)) := by
  by_cases hm : m ≤ TShape.bot
  · exact InterpTyped.bot hm
  cases h1 with
  | bot hb => exact InterpTyped.bot hb
  | @forallE _ n b₀ b f _ _ _ hb₀ hb hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (b.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              LE_Interp (ρ.push x.T) (f'.app x).T B) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (WShape.sort (vlevelNonZero v))) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have hbK : (b.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType
          rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot hbK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by rw [WShapeFun.bot_app]; exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        have hwp := f.2.2 p hp_mem
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨k₁, hnk1, H1'⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨f'x, s', hle_e, he', hs', hty'⟩ := H2 hb (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        have hf'x_ty : f'x.HasType (TShape.sort (vlevelNonZero v)) :=
          TShape.HasType.mono_r (LE_InterpGen.sort_le hs') TShape.HasType.sort_type hty'
        refine ⟨max k₁ f'x.1, Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ f'x.1) hk
        have hfk : f'x.1 ≤ k := Nat.le_trans (Nat.le_max_right k₁ f'x.1) hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        obtain ⟨f₁, hsing₁, hd1₁, hi1₁, hi2₁⟩ := H1' k hk1
        let x'k : WShape k := x'.lift k hnk
        let f'k : WShape k := f'x.2.lift k hfk
        let sf : WShapeFun k := WShapeFun.single x'k f'k
        have hi1_any : ∀ z : WShape k, LE_Interp (ρ.push z.T) (f₁.app z).T B := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          exact ((hi1₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have he'_at : LE_Interp (ρ.push x'k.T) f'k.T B :=
          (he'.mono (TShape.lift_eqv hfk).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := LE_Interp.compat (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (f₁.app z).Compat f'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this
            rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            have hle_x : x'k ≤ p1w.lift k hnk := (WShape.lift_le_lift hnk).2 hx'le
            rw [WShapeFun.app_single_ge hle_x]
            have hp2_le : p2w.T ≤ f'x :=
              TShape.le_trans (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hfk).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : LE_Interp (ρ.push x.T) (sf.app x).T B := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']
              exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          have hcxT : (f₁.app x).T.Compat (sf.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (LE_Interp.join (hi1_any x) hsf).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x hx
          have ht1 := hi2₁ x hx
          have ht2 : (sf.app x).HasType (WShape.sort (vlevelNonZero v)) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              have h := (TShape.HasType.def hfk (Nat.zero_le k)).1 hf'x_ty
              dsimp only [TShape.sort] at h; rwa [WShape.lift_sort] at h
            · rw [WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type
          have hcfx := WShapeFun.app_compat hcf x
          have hJ_ty : ((f₁.app x).join (sf.app x) hcfx).HasType (WShape.sort (vlevelNonZero v)) := by
            have h := WShape.HasType.join hcfx (WShape.compat_refl (WShape.sort (vlevelNonZero v))) ht1 ht2
            have hjs : WShape.join (n := k) (WShape.sort (vlevelNonZero v)) (WShape.sort (vlevelNonZero v))
                (WShape.compat_refl _) = WShape.sort (vlevelNonZero v) :=
              Subtype.ext (Shape.join_sort (vlevelNonZero v))
            rwa [hjs] at h
          have hf_eqv1 : ((f₁.join sf hcf).app x) ≤ (f₁.app x).join (sf.app x) hcfx :=
            WShapeFun.app_join_le hcf x
          have hf_eqv2 : (f₁.app x).join (sf.app x) hcfx ≤ ((f₁.join sf hcf).app x) :=
            WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
              (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            Shape.WF.sort hf_eqv2 hf_eqv1 hJ_ty
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    obtain ⟨f', hsing, hd1, hi1, hi2⟩ := H n' (Nat.le_refl n')
    have hc_b : b₀.T.Compat b.T := LE_Interp.compat hb₀ hb
    obtain ⟨b₂, hb2_le, hb2_A, hb2_ty⟩ := H1 (LE_Interp.join hb₀ hb)
    let k := max n' b₂.1
    have hn'k : n' ≤ k := Nat.le_max_left n' b₂.1
    have hb2k : b₂.1 ≤ k := Nat.le_max_right n' b₂.1
    have hnk : n ≤ k := Nat.le_trans hnn' hn'k
    let b₂k : WShape k := b₂.2.lift k hb2k
    let f'k : WShapeFun k := f'.lift k hn'k
    have hbk_le : b.lift k hnk ≤ b₂k := by
      exact (TShape.LE.def hnk hb2k).1 (TShape.le_trans (TShape.join_le_r hc_b) hb2_le)
    have hb0k_le : b₀.lift k hnk ≤ b₂k := by
      exact (TShape.LE.def hnk hb2k).1 (TShape.le_trans (TShape.join_le_l hc_b) hb2_le)
    have hb2k_ty : b₂k.HasType WShape.type := by
      have h := (TShape.HasType.def hb2k (Nat.zero_le k)).1 hb2_ty.toType
      dsimp only [TShape.type, TShape.sort] at h; rwa [WShape.lift_sort] at h
    have hd1k : WShape.HasDom f'k (b.lift k hnk) := by
      have h := (WShape.HasDom.lift_iff hn'k).2 hd1
      rwa [WShape.lift_lift] at h
    have hfl_le : f.lift k hnk ≤ f'k := by
      rw [← WShapeFun.lift_lift hnn' hn'k]
      refine (WShapeFun.lift_le_lift hn'k).2 ?_
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f.2.2 (ox, oy) hom
      let oxw : WShape n := ⟨ox, hwo.1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift n' hnn').2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    have hpi_k : WShape.HasTypePi f'k b₂k (vlevelNonZero v) := by
      refine ⟨hd1k.mono_r hbk_le hb2k_ty, fun x y hxy => ?_⟩
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f'.2.2 (ox, oy) hom
      let oxw : WShape n' := ⟨ox, hwo.1⟩
      let oyw : WShape n' := ⟨oy, hwo.2⟩
      obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd1.app_witness oxw
      have hy_eqv1 : (f'.app x').1 ≤ oy :=
        Shape.le_trans (f'.app_mono_r hx'le) (f'.2.app_le_of_mem hom)
      have hy_eqv2 : oy ≤ (f'.app x').1 :=
        Shape.le_trans (f'.2.app_of_mem hom) hx'app
      have hoy_ty : oyw.HasType (WShape.sort (vlevelNonZero v)) :=
        Shape.HasType.mono_equiv (f'.app x').2 oyw.2 Shape.WF.sort hy_eqv1 hy_eqv2 (hi2 x' hx'ty)
      have hl := (WShape.HasType.lift_iff hn'k).2 hoy_ty
      rwa [WShape.lift_sort] at hl
    refine ⟨(WShape.forallE b₂k f'k).T, TShape.sort (vlevelNonZero (.imax u v)), ?_, ?_,
      .sort (TShape.le_refl _), ?_⟩
    · refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnk)).1 ?_)
      rw [WShape.lift_forallE hnk]
      exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨hb0k_le, hfl_le⟩)
    · refine .forallE (hb2_A.mono (TShape.lift_eqv hb2k).2) (hb.mono (TShape.lift_eqv hnk).2) hd1k
        (fun x _ => ?_) (TShape.le_refl _)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'k.2.app_spec x.2
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f'.2.2 (ox, oy) hom
      let oxw : WShape n' := ⟨ox, hwo.1⟩
      let oyw : WShape n' := ⟨oy, hwo.2⟩
      obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd1.app_witness oxw
      have hfx : f'k.app x = oyw.lift k hn'k := Subtype.ext heq0
      rw [hfx]
      have hoy_le : (oyw.lift k hn'k).T ≤ (f'.app x').T :=
        TShape.le_trans (TShape.lift_eqv hn'k).2
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom) hx'app))
      have hx'_le : x'.T ≤ x.T :=
        TShape.le_trans (WShape.le_to_T hx'le)
          ((TShape.LE.def hn'k (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx0))
      exact ((hi1 x' hx'ty).mono hoy_le).mono_l ((Valuation.LE.refl ρ).push hx'_le)
    · rw [vlevelNonZero_imax]
      refine (TShape.HasType.def (Nat.le_refl (k + 1)) (Nat.zero_le (k + 1))).2 ?_
      dsimp only [WShape.T, TShape.sort]
      rw [WShape.lift_self, WShape.lift_sort]
      exact Shape.HasType.forallE_sort_iff.2 hpi_k

/-- Expressions containing no occurrence of `Nat.rec`. -/
def NoRec : Expr → Prop
  | .bvar _ => True
  | .sort _ => True
  | .const c _ => c ≠ natRecName
  | .app f a => NoRec f ∧ NoRec a
  | .lam A b => NoRec A ∧ NoRec b
  | .forallE A B => NoRec A ∧ NoRec B
  | .letE A v b => NoRec A ∧ NoRec v ∧ NoRec b
  | .lit _ => True
  | .proj _ _ e => NoRec e

theorem LE_Interp.to0 {ρ : Valuation} {m : TShape} {e : Expr}
    (hnr : NoRec e) (h : LE_Interp ρ m e) : LE_Interp0 ρ m e := by
  induction h with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar hb
  | sort hb => exact .sort hb
  | natConst hb => exact .natConst hb
  | natZero hb => exact .natZero hb
  | natSucc hd hs hb => exact .natSucc hd hs hb
  | natRec _ _ _ _ => exact absurd rfl hnr
  | app _ _ hb ihf iha => exact .app (ihf hnr.1) (iha hnr.2) hb
  | lam _ hd _ hle iha ihb => exact .lam (iha hnr.1) hd (fun x hx => ihb x hx hnr.2) hle
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    exact .forallE (ihb hnr.1) (ihb' hnr.1) hd (fun x hx => ihbody x hx hnr.2) hle

theorem LE_Interp0.toFull {ρ : Valuation} {m : TShape} {e : Expr}
    (h : LE_Interp0 ρ m e) : LE_Interp ρ m e :=
  LE_InterpGen.mono_RecTy (fun _ _ h => h.elim) h

theorem LE_Interp.lam_iff_of_body {ρ : Valuation} {A B₁ B₂ : Expr}
    (h : ∀ {a x : TShape}, LE_Interp ρ a A → x.HasType a →
      ∀ {m : TShape}, LE_Interp (ρ.push x) m B₁ ↔ LE_Interp (ρ.push x) m B₂) :
    ∀ {m : TShape}, LE_Interp ρ m (.lam A B₁) ↔ LE_Interp ρ m (.lam A B₂) := by
  intro m
  constructor
  · intro hm
    cases hm with
    | bot hb => exact .bot hb
    | lam ha hd hbody hle =>
      exact .lam ha hd (fun x hx => (h ha (TShape.HasType.T_iff.2 hx)).1 (hbody x hx)) hle
  · intro hm
    cases hm with
    | bot hb => exact .bot hb
    | lam ha hd hbody hle =>
      exact .lam ha hd (fun x hx => (h ha (TShape.HasType.T_iff.2 hx)).2 (hbody x hx)) hle

/-- `LE_Interp0` invariance under level-equivalent `VLevel`s on `natRecType.instL [l]`. -/
theorem LE_Interp0.natRecType_congr {l₁ l₂ : VLevel} (heq : l₁ ≈ l₂)
    {ρ : Valuation} {a : TShape} :
    LE_Interp0 ρ a (natRecType.instL [l₁]) ↔ LE_Interp0 ρ a (natRecType.instL [l₂]) := by
  have hsort : ∀ {ρ' : Valuation} {m : TShape},
      LE_Interp0 ρ' m (.sort l₁) ↔ LE_Interp0 ρ' m (.sort l₂) := by
    intro ρ' m
    have hnz : vlevelNonZero l₁ = vlevelNonZero l₂ := vlevelNonZero_congr heq
    constructor <;> intro hs
    · exact .sort (hnz ▸ LE_InterpGen.sort_le hs)
    · exact .sort (hnz.symm ▸ LE_InterpGen.sort_le hs)
  have hA1 : ∀ {ρ' : Valuation} {m : TShape},
      LE_Interp0 ρ' m (.forallE (.const natName []) (.sort l₁)) ↔
      LE_Interp0 ρ' m (.forallE (.const natName []) (.sort l₂)) := by
    intro ρ' m
    constructor <;> (
      intro h; cases h with
      | bot hb => exact .bot hb
      | forallE hb hb' hd hbody hle =>
        exact .forallE hb hb' hd (fun x hx => by
          first | exact hsort.1 (hbody x hx) | exact hsort.2 (hbody x hx)) hle)
  unfold natRecType
  simp only [Expr.instL, VLevel.inst]
  constructor <;> (
    intro h; cases h with
    | bot hb => exact .bot hb
    | forallE hb hb' hd hbody hle =>
      exact .forallE (by first | exact hA1.1 hb | exact hA1.2 hb)
        (by first | exact hA1.1 hb' | exact hA1.2 hb') hd hbody hle)

/-- Typing of `TShape.app mc x` under motive shape `mc : ac ≤ ⟦Nat → Sort l⟧`. -/
private theorem app_mc_sort {l : VLevel} {mc ac : TShape}
    (hac : LE_Interp0 Valuation.nil ac (.forallE (.const natName []) (.sort l)))
    (hmc : mc.HasType ac) (x : TShape) :
    (TShape.app mc x).HasType (TShape.sort (vlevelNonZero l)) := by
  by_cases hmc_bot : mc ≤ TShape.bot
  · have hb : TShape.app mc x ≤ TShape.bot := by
      have := TShape.app_mono hmc_bot (TShape.le_refl x)
      rwa [TShape.app_bot_l] at this
    exact TShape.HasType.mono_equiv (TShape.bot_le _) hb
      (TShape.HasType.bot_iff.2 TShape.HasType.sort_type)
  · have hac_nbot : ¬ ac ≤ TShape.bot := fun hb => hmc_bot (hmc.bot_r hb)
    cases hac with
    | bot hb => exact absurd hb hac_nbot
    | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hle_pi =>
      rcases TShape.le_forallE_inv hle_pi with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
      · exact absurd hsb hac_nbot
      · rcases TShape.HasType.forallE_inv hmc with hmb | ⟨n_g, g, hnz, rfl, hlam⟩
        · exact absurd hmb hmc_bot
        · let K := max n_g n_s
          let L := max K x.1
          have hKL : K ≤ L := Nat.le_max_left K x.1
          have hxL : x.1 ≤ L := Nat.le_max_right K x.1
          have hng : n_g ≤ L := Nat.le_trans (Nat.le_max_left n_g n_s) hKL
          have hns : n_s ≤ L := Nat.le_trans (Nat.le_max_right n_g n_s) hKL
          have hlamL : WShape.HasTypeLam (g.lift L hng) (b_s.lift L hns) (f_s.lift L hns) := by
            have h := (Shape.HasType.lift_iff (n := K + 1) (m := L + 1)
              (x := ShapeS.lam (g.lift K (Nat.le_max_left n_g n_s)).1)
              (a := ShapeS.forallE (b_s.lift K (Nat.le_max_right n_g n_s)).1
                (f_s.lift K (Nat.le_max_right n_g n_s)).1)
              (Nat.succ_le_succ hKL)).2 (Shape.HasType.lam_forallE_iff.2 hlam)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgL : ShapeFun.lift (Shape.lift L) (g.lift K (Nat.le_max_left n_g n_s)).1 =
                (g.lift L hng).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left n_g n_s) hKL)
            have hbL : (b_s.lift K (Nat.le_max_right n_g n_s)).1.lift L =
                (b_s.lift L hns).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right n_g n_s) hKL)
            have hfL : ShapeFun.lift (Shape.lift L) (f_s.lift K (Nat.le_max_right n_g n_s)).1 =
                (f_s.lift L hns).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right n_g n_s) hKL)
            rwa [hgL, hbL, hfL] at h'
          let xL : WShape L := x.2.lift L hxL
          have happ_eqv := TShape.app_lam_eqv (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) xL
          have hglift := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
          have heqv1 : TShape.app (WShape.lam g hnz).T x ≤ ((g.lift L hng).app xL).T :=
            TShape.le_trans (TShape.app_mono hglift.1 (TShape.lift_eqv hxL).1) happ_eqv.1
          have heqv2 : ((g.lift L hng).app xL).T ≤ TShape.app (WShape.lam g hnz).T x :=
            TShape.le_trans happ_eqv.2 (TShape.app_mono hglift.2 (TShape.lift_eqv hxL).2)
          have hcod : LE_Interp0 Valuation.nil (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T
              (.forallE (.const natName []) (.sort l)) := by
            have horig : LE_Interp0 Valuation.nil (WShape.forallE b_s f_s).T
                (.forallE (.const natName []) (.sort l)) :=
              .forallE hb_pi hb_pi' hd_pi hbody_pi hle_pi
            refine horig.mono ?_
            rw [← WShape.lift_forallE hns]
            exact (TShape.lift_eqv (Nat.succ_le_succ hns)).2
          have hfs_le : ((f_s.lift L hns).app xL).T ≤ TShape.sort (vlevelNonZero l) :=
            LE_InterpGen.sort_le (hcod.forallE_inv'.2 xL)
          have hty_g : ((g.lift L hng).app xL).T.HasType (TShape.sort (vlevelNonZero l)) :=
            TShape.HasType.mono_r hfs_le TShape.HasType.sort_type
              (TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlamL xL))
          exact hty_g.mono_equiv heqv2 heqv1

/-- Typing of `TShape.app (TShape.app ms k) r` under step shape `ms : as_`. -/
private theorem app_ms_typed {l : VLevel} {mc ac mz ms as_ : TShape}
    (hac : LE_Interp0 Valuation.nil ac (.forallE (.const natName []) (.sort l)))
    (hmc : mc.HasType ac)
    (has : LE_Interp0 ((Valuation.nil.push mc).push mz) as_
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))))
    (hms : ms.HasType as_) (k r : TShape) :
    (TShape.app (TShape.app ms k) r).HasType (TShape.app mc (TShape.succ k)) := by
  have htarget_ty : (TShape.app mc (TShape.succ k)).HasType TShape.type :=
    (app_mc_sort hac hmc (TShape.succ k)).toType
  by_cases hms_bot : ms ≤ TShape.bot
  · have hb : TShape.app (TShape.app ms k) r ≤ TShape.bot := by
      have h1 := TShape.app_mono hms_bot (TShape.le_refl k)
      rw [TShape.app_bot_l] at h1
      have h2 := TShape.app_mono h1 (TShape.le_refl r)
      rwa [TShape.app_bot_l] at h2
    exact TShape.HasType.mono_equiv (TShape.bot_le _) hb (TShape.HasType.bot_iff.2 htarget_ty)
  · have has_nbot : ¬ as_ ≤ TShape.bot := fun hb => hms_bot (hms.bot_r hb)
    cases has with
    | bot hb => exact absurd hb has_nbot
    | @forallE _ n1 b1 b1' f1 _ _ _ hb1 hb1' hd1 hbody1 hle1 =>
      rcases TShape.le_forallE_inv hle1 with hsb | ⟨ns1, bs1, fs1, rfl, _, _⟩
      · exact absurd hsb has_nbot
      · rcases TShape.HasType.forallE_inv hms with hmb | ⟨ng1, g1, hnz1, rfl, hlam1⟩
        · exact absurd hmb hms_bot
        · let K1 := max ng1 ns1
          let L1 := max K1 k.1
          have hKL1 : K1 ≤ L1 := Nat.le_max_left K1 k.1
          have hkL1 : k.1 ≤ L1 := Nat.le_max_right K1 k.1
          have hng1 : ng1 ≤ L1 := Nat.le_trans (Nat.le_max_left ng1 ns1) hKL1
          have hns1 : ns1 ≤ L1 := Nat.le_trans (Nat.le_max_right ng1 ns1) hKL1
          have hlam1L : WShape.HasTypeLam (g1.lift L1 hng1) (bs1.lift L1 hns1) (fs1.lift L1 hns1) := by
            have h := (Shape.HasType.lift_iff (n := K1 + 1) (m := L1 + 1)
              (x := ShapeS.lam (g1.lift K1 (Nat.le_max_left ng1 ns1)).1)
              (a := ShapeS.forallE (bs1.lift K1 (Nat.le_max_right ng1 ns1)).1
                (fs1.lift K1 (Nat.le_max_right ng1 ns1)).1)
              (Nat.succ_le_succ hKL1)).2 (Shape.HasType.lam_forallE_iff.2 hlam1)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgL : ShapeFun.lift (Shape.lift L1) (g1.lift K1 (Nat.le_max_left ng1 ns1)).1 =
                (g1.lift L1 hng1).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left ng1 ns1) hKL1)
            have hbL : (bs1.lift K1 (Nat.le_max_right ng1 ns1)).1.lift L1 =
                (bs1.lift L1 hns1).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right ng1 ns1) hKL1)
            have hfL : ShapeFun.lift (Shape.lift L1) (fs1.lift K1 (Nat.le_max_right ng1 ns1)).1 =
                (fs1.lift L1 hns1).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right ng1 ns1) hKL1)
            rwa [hgL, hbL, hfL] at h'
          let kL : WShape L1 := k.2.lift L1 hkL1
          let ms_k : TShape := TShape.app (WShape.lam g1 hnz1).T k
          let fs1_k : TShape := ((fs1.lift L1 hns1).app kL).T
          have happ1_eqv := TShape.app_lam_eqv (g1.lift L1 hng1) ((WShapeFun.nonZero_lift_iff hng1).2 hnz1) kL
          have hg1lift := TShape.lift_eqv (x := WShape.lam g1 hnz1) (Nat.succ_le_succ hng1)
          have hmsk_eqv1 : ms_k ≤ ((g1.lift L1 hng1).app kL).T :=
            TShape.le_trans (TShape.app_mono hg1lift.1 (TShape.lift_eqv hkL1).1) happ1_eqv.1
          have hmsk_eqv2 : ((g1.lift L1 hng1).app kL).T ≤ ms_k :=
            TShape.le_trans happ1_eqv.2 (TShape.app_mono hg1lift.2 (TShape.lift_eqv hkL1).2)
          have hmsk_ty : ms_k.HasType fs1_k :=
            (TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlam1L kL)).mono_equiv hmsk_eqv2 hmsk_eqv1
          have has1 : LE_Interp0 (((Valuation.nil.push mc).push mz).push k) fs1_k
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))) := by
            have horig : LE_Interp0 ((Valuation.nil.push mc).push mz) (WShape.forallE bs1 fs1).T
                (.forallE (.const natName [])
                  (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) :=
              .forallE hb1 hb1' hd1 hbody1 hle1
            have hL : LE_Interp0 ((Valuation.nil.push mc).push mz)
                (WShape.forallE (bs1.lift L1 hns1) (fs1.lift L1 hns1)).T
                (.forallE (.const natName [])
                  (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) := by
              refine horig.mono ?_
              rw [← WShape.lift_forallE hns1]
              exact (TShape.lift_eqv (Nat.succ_le_succ hns1)).2
            exact (hL.forallE_inv'.2 kL).mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv hkL1).2)
          by_cases hmsk_bot : ms_k ≤ TShape.bot
          · have hb : TShape.app ms_k r ≤ TShape.bot := by
              have h := TShape.app_mono hmsk_bot (TShape.le_refl r)
              rwa [TShape.app_bot_l] at h
            exact TShape.HasType.mono_equiv (TShape.bot_le _) hb (TShape.HasType.bot_iff.2 htarget_ty)
          · have hfs1_nbot : ¬ fs1_k ≤ TShape.bot := fun hb => hmsk_bot (hmsk_ty.bot_r hb)
            cases has1 with
            | bot hb => exact absurd hb hfs1_nbot
            | @forallE _ n2 b2 b2' f2 _ _ _ hb2 hb2' hd2 hbody2 hle2 =>
              rcases TShape.le_forallE_inv hle2 with hsb | ⟨ns2, bs2, fs2, hfs1_eq, _, _⟩
              · exact absurd hsb hfs1_nbot
              · rw [hfs1_eq] at hmsk_ty
                rcases TShape.HasType.forallE_inv hmsk_ty with hmb | ⟨ng2, g2, hnz2, hmsk_eq, hlam2⟩
                · exact absurd hmb hmsk_bot
                · let K2 := max ng2 ns2
                  let L2 := max K2 r.1
                  have hKL2 : K2 ≤ L2 := Nat.le_max_left K2 r.1
                  have hrL2 : r.1 ≤ L2 := Nat.le_max_right K2 r.1
                  have hng2 : ng2 ≤ L2 := Nat.le_trans (Nat.le_max_left ng2 ns2) hKL2
                  have hns2 : ns2 ≤ L2 := Nat.le_trans (Nat.le_max_right ng2 ns2) hKL2
                  have hlam2L : WShape.HasTypeLam (g2.lift L2 hng2) (bs2.lift L2 hns2) (fs2.lift L2 hns2) := by
                    have h := (Shape.HasType.lift_iff (n := K2 + 1) (m := L2 + 1)
                      (x := ShapeS.lam (g2.lift K2 (Nat.le_max_left ng2 ns2)).1)
                      (a := ShapeS.forallE (bs2.lift K2 (Nat.le_max_right ng2 ns2)).1
                        (fs2.lift K2 (Nat.le_max_right ng2 ns2)).1)
                      (Nat.succ_le_succ hKL2)).2 (Shape.HasType.lam_forallE_iff.2 hlam2)
                    have h' := Shape.HasType.lam_forallE_iff.1 h
                    have hgL : ShapeFun.lift (Shape.lift L2) (g2.lift K2 (Nat.le_max_left ng2 ns2)).1 =
                        (g2.lift L2 hng2).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left ng2 ns2) hKL2)
                    have hbL : (bs2.lift K2 (Nat.le_max_right ng2 ns2)).1.lift L2 =
                        (bs2.lift L2 hns2).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right ng2 ns2) hKL2)
                    have hfL : ShapeFun.lift (Shape.lift L2) (fs2.lift K2 (Nat.le_max_right ng2 ns2)).1 =
                        (fs2.lift L2 hns2).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right ng2 ns2) hKL2)
                    rwa [hgL, hbL, hfL] at h'
                  let rL : WShape L2 := r.2.lift L2 hrL2
                  have happ2_eqv := TShape.app_lam_eqv (g2.lift L2 hng2) ((WShapeFun.nonZero_lift_iff hng2).2 hnz2) rL
                  have hg2lift := TShape.lift_eqv (x := WShape.lam g2 hnz2) (Nat.succ_le_succ hng2)
                  have heqv1 : TShape.app ms_k r ≤ ((g2.lift L2 hng2).app rL).T := by
                    rw [hmsk_eq]
                    exact TShape.le_trans (TShape.app_mono hg2lift.1 (TShape.lift_eqv hrL2).1) happ2_eqv.1
                  have heqv2 : ((g2.lift L2 hng2).app rL).T ≤ TShape.app ms_k r := by
                    rw [hmsk_eq]
                    exact TShape.le_trans happ2_eqv.2 (TShape.app_mono hg2lift.2 (TShape.lift_eqv hrL2).2)
                  have has2 : LE_Interp0 ((((Valuation.nil.push mc).push mz).push k).push r)
                      ((fs2.lift L2 hns2).app rL).T
                      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) := by
                    have horig : LE_Interp0 (((Valuation.nil.push mc).push mz).push k) (WShape.forallE bs2 fs2).T
                        (.forallE (.app (.bvar 2) (.bvar 0))
                          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))) :=
                      .forallE hb2 hb2' hd2 hbody2 (hfs1_eq ▸ hle2)
                    have hL : LE_Interp0 (((Valuation.nil.push mc).push mz).push k)
                        (WShape.forallE (bs2.lift L2 hns2) (fs2.lift L2 hns2)).T
                        (.forallE (.app (.bvar 2) (.bvar 0))
                          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))) := by
                      refine horig.mono ?_
                      rw [← WShape.lift_forallE hns2]
                      exact (TShape.lift_eqv (Nat.succ_le_succ hns2)).2
                    exact (hL.forallE_inv'.2 rL).mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv hrL2).2)
                  have hcod_le : ((fs2.lift L2 hns2).app rL).T ≤ TShape.app mc (TShape.succ k) := by
                    cases has2 with
                    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                    | app hf_b ha_s hle_s =>
                      have hmc' : _ ≤ mc := LE_InterpGen.bvar_iff.1 hf_b
                      rcases LE_InterpGen.natSucc_app_inv ha_s with hsb | ⟨k', hk', hsle⟩
                      · exact TShape.le_trans hle_s (TShape.app_mono hmc' (TShape.le_trans hsb (TShape.bot_le _)))
                      · have hk'_le : k' ≤ k := LE_InterpGen.bvar_iff.1 hk'
                        exact TShape.le_trans hle_s
                          (TShape.app_mono hmc' (TShape.le_trans hsle (TShape.succ_le_succ_iff.2 hk'_le)))
                  have hty_g : ((g2.lift L2 hng2).app rL).T.HasType (TShape.app mc (TShape.succ k)) :=
                    TShape.HasType.mono_r hcod_le htarget_ty
                      (TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlam2L rL))
                  exact hty_g.mono_equiv heqv2 heqv1

/-- Realize any `NatRecOut mz ms mk r` witness as an actual shape of `Nat.rec.{l}`. -/
theorem natRec_realize {l : VLevel} {mc ac mz az ms as_ mk r : TShape}
    (hac : LE_Interp0 Valuation.nil ac (.forallE (.const natName []) (.sort l)))
    (haz : LE_Interp0 (Valuation.nil.push mc) az (.app (.bvar 0) (.const natZeroName [])))
    (has : LE_Interp0 ((Valuation.nil.push mc).push mz) as_
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))))
    (hmc : mc.HasType ac) (hmz : mz.HasType az) (hms : ms.HasType as_) (hmk : mk.HasType TShape.nat)
    (hr_out : NatRecOut mz ms mk r) :
    ∃ f_rec : TShape,
      LE_Interp Valuation.nil f_rec (.const natRecName [l]) ∧
      r ≤ TShape.app (TShape.app (TShape.app (TShape.app f_rec mc) mz) ms) mk := by
  have hmc_mk_ty : (TShape.app mc mk).HasType TShape.type := (app_mc_sort hac hmc mk).toType
  have hex_r' : ∃ r' : TShape, r ≤ r' ∧ NatRecOut mz ms mk r' ∧ r'.HasType (TShape.app mc mk) := by
    cases hr_out with
    | bot hb =>
      exact ⟨TShape.bot, hb, .bot (TShape.le_refl _), TShape.HasType.bot_iff.2 hmc_mk_ty⟩
    | zero hz_le hr_le =>
      have haz_le : az ≤ TShape.app mc TShape.zero := by
        cases haz with
        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
        | app hf ha hle =>
          exact TShape.le_trans hle
            (TShape.app_mono (LE_InterpGen.bvar_iff.1 hf) (LE_InterpGen.natZero_le ha))
      have hmz_ty : mz.HasType (TShape.app mc mk) :=
        TShape.HasType.mono_r (TShape.le_trans haz_le (TShape.app_mono (TShape.le_refl mc) hz_le)) hmc_mk_ty hmz
      exact ⟨mz, hr_le, .zero hz_le (TShape.le_refl _), hmz_ty⟩
    | succ hsk hrec hr_le =>
      exact ⟨_, hr_le, .succ hsk hrec (TShape.le_refl _),
        TShape.HasType.mono_r (TShape.app_mono (TShape.le_refl mc) hsk) hmc_mk_ty
          (app_ms_typed hac hmc has hms _ _)⟩
  obtain ⟨r', hrr', hr'_out, hr'_ty⟩ := hex_r'
  let mc_mk := TShape.app mc mk
  let K0 := max (max mc.1 ac.1) (max mz.1 az.1)
  let K1 := max (max ms.1 as_.1) (max mk.1 (max r'.1 mc_mk.1))
  let K := max K0 K1
  have hK0 : K0 ≤ K := Nat.le_max_left _ _
  have hK1 : K1 ≤ K := Nat.le_max_right _ _
  have hmcK : mc.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hK0
  have hacK : ac.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hK0
  have hmzK : mz.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hK0
  have hazK : az.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hK0
  have hmsK : ms.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hK1
  have hasK : as_.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hK1
  have hmkK : mk.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hK1
  have hr'K : r'.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hK1
  have hcmK : mc_mk.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hK1
  -- Level K
  let mkW : WShape K := mk.2.lift K hmkK
  let rW : WShape K := r'.2.lift K hr'K
  let cmW : WShape K := mc_mk.2.lift K hcmK
  have hmkW : mkW.HasType WShape.nat := by
    have h := (TShape.HasType.def hmkK (Nat.zero_le K)).1 hmk
    dsimp only [TShape.nat] at h; rwa [WShape.lift_nat] at h
  have hrW : rW.HasType cmW := (TShape.HasType.def hr'K hcmK).1 hr'_ty
  -- Level K + 1
  let v1 : WShape (K + 1) := WShape.lam' (WShapeFun.single mkW rW)
  let t1 : WShape (K + 1) := WShape.forallE WShape.nat (WShapeFun.single mkW cmW)
  have hv1 : v1.HasType t1 := WShape.HasType.lam'_single hmkW hrW
  have ht1 : LE_Interp0 (((Valuation.nil.push mc).push mz).push ms) t1.T
      (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))) := by
    refine LE_InterpGen.forallE_single (.natConst (TShape.nat_eqv K).1) hmkW ?_
    exact .app (.bvar (TShape.le_refl mc)) (.bvar (TShape.lift_eqv hmkK).1) (TShape.lift_eqv hcmK).2
  -- Level K + 2
  let msW1 : WShape (K + 1) := ms.2.lift (K + 1) (Nat.le_trans hmsK (Nat.le_succ K))
  let asW1 : WShape (K + 1) := as_.2.lift (K + 1) (Nat.le_trans hasK (Nat.le_succ K))
  have hmsW1 : msW1.HasType asW1 := (TShape.HasType.def _ _).1 hms
  let v2 : WShape (K + 2) := WShape.lam' (WShapeFun.single msW1 v1)
  let t2 : WShape (K + 2) := WShape.forallE asW1 (WShapeFun.single msW1 t1)
  have hv2 : v2.HasType t2 := WShape.HasType.lam'_single hmsW1 hv1
  have ht2 : LE_Interp0 ((Valuation.nil.push mc).push mz) t2.T
      (.forallE (.forallE (.const natName [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
        (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0)))) :=
    LE_InterpGen.forallE_single (has.mono (TShape.lift_eqv _).2) hmsW1
      (ht1.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  -- Level K + 3
  let mzW2 : WShape (K + 2) := mz.2.lift (K + 2) (Nat.le_trans hmzK (Nat.le_trans (Nat.le_succ K) (Nat.le_succ _)))
  let azW2 : WShape (K + 2) := az.2.lift (K + 2) (Nat.le_trans hazK (Nat.le_trans (Nat.le_succ K) (Nat.le_succ _)))
  have hmzW2 : mzW2.HasType azW2 := (TShape.HasType.def _ _).1 hmz
  let v3 : WShape (K + 3) := WShape.lam' (WShapeFun.single mzW2 v2)
  let t3 : WShape (K + 3) := WShape.forallE azW2 (WShapeFun.single mzW2 t2)
  have hv3 : v3.HasType t3 := WShape.HasType.lam'_single hmzW2 hv2
  have ht3 : LE_Interp0 (Valuation.nil.push mc) t3.T
      (.forallE (.app (.bvar 0) (.const natZeroName []))
        (.forallE (.forallE (.const natName [])
            (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
          (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))))) :=
    LE_InterpGen.forallE_single (haz.mono (TShape.lift_eqv _).2) hmzW2
      (ht2.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  -- Level K + 4
  let mcW3 : WShape (K + 3) := mc.2.lift (K + 3)
    (Nat.le_trans hmcK (Nat.le_trans (Nat.le_succ K) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
  let acW3 : WShape (K + 3) := ac.2.lift (K + 3)
    (Nat.le_trans hacK (Nat.le_trans (Nat.le_succ K) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
  have hmcW3 : mcW3.HasType acW3 := (TShape.HasType.def _ _).1 hmc
  let v4 : WShape (K + 4) := WShape.lam' (WShapeFun.single mcW3 v3)
  let t4 : WShape (K + 4) := WShape.forallE acW3 (WShapeFun.single mcW3 t3)
  have hv4 : v4.HasType t4 := WShape.HasType.lam'_single hmcW3 hv3
  have ht4 : LE_Interp0 Valuation.nil t4.T (natRecType.instL [l]) := by
    unfold natRecType
    simp only [Expr.instL, VLevel.inst]
    exact LE_InterpGen.forallE_single (hac.mono (TShape.lift_eqv _).2) hmcW3
      (ht3.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  have hfun : NatRecFun v4.T := by
    intro mc0 mz0 ms0 mt0
    have app_bot_3 : ∀ {f : TShape}, f ≤ TShape.bot →
        NatRecOut mz0 ms0 mt0 (TShape.app (TShape.app (TShape.app f mz0) ms0) mt0) := by
      intro f hf
      refine .bot ?_
      have h1 := TShape.app_mono hf (TShape.le_refl mz0); rw [TShape.app_bot_l] at h1
      have h2 := TShape.app_mono h1 (TShape.le_refl ms0); rw [TShape.app_bot_l] at h2
      have h3 := TShape.app_mono h2 (TShape.le_refl mt0); rwa [TShape.app_bot_l] at h3
    have app_bot_2 : ∀ {f : TShape}, f ≤ TShape.bot →
        NatRecOut mz0 ms0 mt0 (TShape.app (TShape.app f ms0) mt0) := by
      intro f hf
      refine .bot ?_
      have h1 := TShape.app_mono hf (TShape.le_refl ms0); rw [TShape.app_bot_l] at h1
      have h2 := TShape.app_mono h1 (TShape.le_refl mt0); rwa [TShape.app_bot_l] at h2
    have app_bot_1 : ∀ {f : TShape}, f ≤ TShape.bot →
        NatRecOut mz0 ms0 mt0 (TShape.app f mt0) := by
      intro f hf
      refine .bot ?_
      have h1 := TShape.app_mono hf (TShape.le_refl mt0); rwa [TShape.app_bot_l] at h1
    by_cases h1 : mcW3.T ≤ mc0
    · have ha1 : TShape.app v4.T mc0 ≤ v3.T := (TShape.app_lam'_single_le mc0).1 h1
      by_cases h2 : mzW2.T ≤ mz0
      · have ha2 : TShape.app (TShape.app v4.T mc0) mz0 ≤ v2.T :=
          TShape.le_trans (TShape.app_mono ha1 (TShape.le_refl mz0)) ((TShape.app_lam'_single_le mz0).1 h2)
        by_cases h3 : msW1.T ≤ ms0
        · have ha3 : TShape.app (TShape.app (TShape.app v4.T mc0) mz0) ms0 ≤ v1.T :=
            TShape.le_trans (TShape.app_mono ha2 (TShape.le_refl ms0)) ((TShape.app_lam'_single_le ms0).1 h3)
          by_cases h4 : mkW.T ≤ mt0
          · have ha4 : TShape.app (TShape.app (TShape.app (TShape.app v4.T mc0) mz0) ms0) mt0 ≤ r' :=
              TShape.le_trans
                (TShape.le_trans (TShape.app_mono ha3 (TShape.le_refl mt0)) ((TShape.app_lam'_single_le mt0).1 h4))
                (TShape.lift_eqv hr'K).2
            exact (hr'_out.mono_args
              (TShape.le_trans (TShape.lift_eqv _).1 h2)
              (TShape.le_trans (TShape.lift_eqv _).1 h3)
              (TShape.le_trans (TShape.lift_eqv _).1 h4)).mono_out ha4
          · exact app_bot_1 (TShape.le_trans (TShape.app_mono ha3 (TShape.le_refl mt0))
              ((TShape.app_lam'_single_le mt0).2 h4)) |> fun _ =>
              .bot (TShape.le_trans (TShape.app_mono ha3 (TShape.le_refl mt0))
                ((TShape.app_lam'_single_le mt0).2 h4))
        · exact app_bot_1 (TShape.le_trans (TShape.app_mono ha2 (TShape.le_refl ms0))
            ((TShape.app_lam'_single_le ms0).2 h3))
      · exact app_bot_2 (TShape.le_trans (TShape.app_mono ha1 (TShape.le_refl mz0))
          ((TShape.app_lam'_single_le mz0).2 h2))
    · exact app_bot_3 ((TShape.app_lam'_single_le mc0).2 h1)
  have hge : r' ≤ TShape.app (TShape.app (TShape.app (TShape.app v4.T mc) mz) ms) mk := by
    have h1 : v3.T ≤ TShape.app v4.T mc :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv _).2)
    have h2 : v2.T ≤ TShape.app (TShape.app v4.T mc) mz :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h1 (TShape.lift_eqv _).2)
    have h3 : v1.T ≤ TShape.app (TShape.app (TShape.app v4.T mc) mz) ms :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h2 (TShape.lift_eqv _).2)
    have h4 : rW.T ≤ TShape.app (TShape.app (TShape.app (TShape.app v4.T mc) mz) ms) mk :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h3 (TShape.lift_eqv _).2)
    exact TShape.le_trans (TShape.lift_eqv hr'K).1 h4
  exact ⟨v4.T, .natRec (TShape.le_refl _) (TShape.HasType.T_iff.2 hv4) ht4 hfun, TShape.le_trans hrr' hge⟩

/-- Helper: unpack 4-argument `Nat.rec` application in `LE_Interp`. -/
private theorem natRec_app4_inv {ρ : Valuation} {l : VLevel} {m : TShape} {C Z S T : Expr}
    (h : LE_Interp ρ m (.app (.app (.app (.app (.const natRecName [l]) C) Z) S) T)) :
    m ≤ TShape.bot ∨
    ∃ mc mz ms mt,
      LE_Interp ρ mc C ∧ LE_Interp ρ mz Z ∧ LE_Interp ρ ms S ∧ LE_Interp ρ mt T ∧
      NatRecOut mz ms mt m := by
  have app_bot : ∀ {f a : TShape}, f ≤ TShape.bot → TShape.app f a ≤ TShape.bot := fun {f a} hf => by
    have := TShape.app_mono hf (TShape.le_refl a); rwa [TShape.app_bot_l] at this
  cases h with
  | bot hb => exact Or.inl hb
  | app h3 ht hm4 =>
    cases h3 with
    | bot hb => exact Or.inl (TShape.le_trans hm4 (app_bot hb))
    | app h2 hs hm3 =>
      cases h2 with
      | bot hb => exact Or.inl (TShape.le_trans hm4 (app_bot (TShape.le_trans hm3 (app_bot hb))))
      | app h1 hz hm2 =>
        cases h1 with
        | bot hb =>
          exact Or.inl (TShape.le_trans hm4 (app_bot (TShape.le_trans hm3 (app_bot (TShape.le_trans hm2 (app_bot hb))))))
        | app hrec hc hm1 =>
          generalize he : Expr.const natRecName [l] = e at hrec
          cases hrec with
          | bot hb =>
            exact Or.inl (TShape.le_trans hm4 (app_bot (TShape.le_trans hm3 (app_bot
              (TShape.le_trans hm2 (app_bot (TShape.le_trans hm1 (app_bot hb))))))))
          | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
          | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
          | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
          | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
          | natRec hm' _ _ hfun =>
            refine Or.inr ⟨_, _, _, _, hc, hz, hs, ht, ?_⟩
            have hle : m ≤ TShape.app (TShape.app (TShape.app (TShape.app _ _) _) _) _ :=
              TShape.le_trans hm4 (TShape.app_mono
                (TShape.le_trans hm3 (TShape.app_mono
                  (TShape.le_trans hm2 (TShape.app_mono
                    (TShape.le_trans hm1 (TShape.app_mono hm' (TShape.le_refl _)))
                    (TShape.le_refl _)))
                  (TShape.le_refl _)))
                (TShape.le_refl _))
            exact (hfun _ _ _ _).mono_out hle

/-- Typing of `Nat.succ` in `LE_Interp`. -/
theorem natSucc_interp_typed {ρ : Valuation} {m : TShape}
    (hm : LE_Interp ρ m (.const natSuccName [])) :
    InterpTyped ρ m (.const natSuccName []) (.forallE (.const natName []) (.const natName [])) := by
  generalize he : Expr.const natSuccName [] = e at hm
  cases hm with
  | bot hb => exact InterpTyped.bot hb
  | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
  | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
  | natRec _ _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
  | @natSucc _ n f _ hd hs hle =>
    let cod : WShapeFun n := WShapeFun.single WShape.bot WShape.nat
    have hcod_dom : WShape.HasDom cod WShape.nat := WShape.HasDom.single WShape.HasType.bot_nat
    have hlam : WShape.HasTypeLam f WShape.nat cod := by
      refine WShape.HasTypeLam.of_forall hd hcod_dom fun x hx => ?_
      rw [WShapeFun.app_single_ge WShape.bot_le]
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwo := f.2.2 (x0, y0) hm0
      let x0w : WShape n := ⟨x0, hwo.1⟩
      let y0w : WShape n := ⟨y0, hwo.2⟩
      have hfx : f.app x = y0w := Subtype.ext heq0
      rw [hfx]
      have hx0_nat : x0w.T.HasType TShape.nat :=
        TShape.HasType.nat_mono_l (WShape.le_to_T hx0) (TShape.HasType.nat_T_iff.2 hx)
      have hy0_nat : y0w.T.HasType TShape.nat :=
        TShape.HasType.nat_mono_l (hs x0w y0w hm0) (TShape.HasType.succ_nat hx0_nat)
      exact TShape.HasType.nat_T_iff.1 hy0_nat
    have hcod_interp : LE_Interp ρ (WShape.forallE WShape.nat cod).T
        (.forallE (.const natName []) (.const natName [])) :=
      LE_InterpGen.forallE_single (.natConst (TShape.nat_eqv n).1) WShape.HasType.bot_nat
        (.natConst (TShape.nat_eqv n).1)
    exact ⟨(WShape.lam' f).T, (WShape.forallE WShape.nat cod).T, hle,
      .natSucc hd hs (TShape.le_refl _), hcod_interp,
      TShape.HasType.T_iff.2 (WShape.HasType.lam'_of_hasTypeLam hlam)⟩

/-- Typing of `natToPeano n` in `LE_Interp`. -/
theorem natToPeano_interp_typed {ρ : Valuation} {n : Nat} {m : TShape}
    (hm : LE_Interp ρ m (natToPeano n)) :
    InterpTyped ρ m (natToPeano n) (.const natName []) := by
  induction n generalizing m with
  | zero =>
    exact ⟨TShape.zero, TShape.nat, LE_InterpGen.natZero_le hm,
      .natZero (TShape.le_refl _), .natConst (TShape.le_refl _), TShape.HasType.zero_nat⟩
  | succ k ih =>
    rcases LE_InterpGen.natSucc_app_inv hm with hb | ⟨a, ha, hle⟩
    · exact InterpTyped.bot hb
    · obtain ⟨a', t', haa', ha', ht', hta'⟩ := ih ha
      have ha'_nat : a'.HasType TShape.nat :=
        TShape.HasType.mono_r (LE_InterpGen.natConst_le ht') TShape.HasType.nat_type hta'
      exact ⟨TShape.succ a', TShape.nat,
        TShape.le_trans hle (TShape.succ_le_succ_iff.2 haa'),
        LE_InterpGen.natSucc_app_of ha' ha'_nat,
        .natConst (TShape.le_refl _), TShape.HasType.succ_nat ha'_nat⟩

/-- Soundness of `natRecZeroEq` at any level `l`. -/
theorem natRecZeroEq_sound {l : VLevel} {ρ : Valuation} {m : TShape} :
    (LE_Interp ρ m (natRecZeroEq.lhs.instL [l]) ↔ LE_Interp ρ m (natRecZeroEq.rhs.instL [l])) ∧
    (LE_Interp ρ m (natRecZeroEq.lhs.instL [l]) →
      InterpTyped ρ m (natRecZeroEq.lhs.instL [l]) (natRecZeroEq.type.instL [l])) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  have hnr1 : NoRec A₁ := by
    simp [A₁, NoRec, natName, natRecName, Lean4Lean.recName]
  have hnr2 : NoRec A₂ := by
    simp [A₂, NoRec, natZeroName, natRecName, Lean4Lean.recName]
  have hnr3 : NoRec A₃ := by
    simp [A₃, NoRec, natName, natSuccName, natRecName, Lean4Lean.recName]
  have hcl3 : A₃.ClosedN 2 := by
    simp only [A₃, Expr.ClosedN]
    refine ⟨trivial, ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨trivial, by omega⟩⟩⟩⟩
  have hiff : ∀ {m' : TShape},
      LE_Interp ρ m' (natRecZeroEq.lhs.instL [l]) ↔ LE_Interp ρ m' (natRecZeroEq.rhs.instL [l]) := by
    unfold natRecZeroEq
    simp only [Expr.instL, VLevel.inst]
    refine LE_Interp.lam_iff_of_body fun {ac mc} hac hmc =>
      LE_Interp.lam_iff_of_body fun {az mz} haz hmz =>
        LE_Interp.lam_iff_of_body fun {as_ ms} has hms {m'} => ?_
    constructor
    · intro hlhs
      rcases natRec_app4_inv hlhs with hb | ⟨mc', mz', ms', mt', _, hmz', _, hmt', hout⟩
      · exact .bot hb
      · have hmz'_le : mz' ≤ mz := LE_InterpGen.bvar_iff.1 hmz'
        have hmt'_le : mt' ≤ TShape.zero := LE_InterpGen.natZero_le hmt'
        cases hout with
        | bot hb => exact .bot hb
        | zero _ hle => exact .bvar (TShape.le_trans hle hmz'_le)
        | succ hsk _ _ => exact absurd (TShape.le_trans hsk hmt'_le) (TShape.succ_le_zero_false _)
    · intro hrhs
      have hm'_le : m' ≤ mz := LE_InterpGen.bvar_iff.1 hrhs
      have hac0 : LE_Interp0 Valuation.nil ac A₁ :=
        (LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
          (LE_Interp.to0 hnr1 hac))
      have haz0 : LE_Interp0 (Valuation.nil.push mc) az A₂ :=
        LE_InterpGen.closed_eq (k := 1) ⟨Nat.zero_lt_one, trivial⟩
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (LE_Interp.to0 hnr2 haz)
      have has0 : LE_Interp0 ((Valuation.nil.push mc).push mz) as_ A₃ :=
        LE_InterpGen.closed_eq (k := 2) hcl3
          (fun i hi => by
            cases i with
            | zero => rfl
            | succ j => cases j with | zero => rfl | succ _ => omega)
          (LE_Interp.to0 hnr3 has)
      obtain ⟨f_rec, hf_rec, hge⟩ :=
        natRec_realize hac0 haz0 has0 hmc hmz hms TShape.HasType.zero_nat
          (NatRecOut.zero (TShape.le_refl _) hm'_le)
      have hf_rec' : LE_Interp (((ρ.push mc).push mz).push ms) f_rec (.const natRecName [l]) :=
        (LE_InterpGen.closed_iff (e := .const natRecName [l]) trivial).1 hf_rec
      exact .app (.app (.app (.app hf_rec' (.bvar (TShape.le_refl mc)) (TShape.le_refl _))
        (.bvar (TShape.le_refl mz)) (TShape.le_refl _))
        (.bvar (TShape.le_refl ms)) (TShape.le_refl _))
        (.natZero (TShape.le_refl _)) hge
  refine ⟨hiff, fun hm => ?_⟩
  have htrhs : InterpTyped ρ m (natRecZeroEq.rhs.instL [l]) (natRecZeroEq.type.instL [l]) := by
    unfold natRecZeroEq
    simp only [Expr.instL, VLevel.inst]
    refine LE_Interp.sound_lam (fun {ac mc} hac hmc {e1} he1 =>
      LE_Interp.sound_lam (fun {az mz} haz hmz {e2} he2 =>
        LE_Interp.sound_lam (fun {as_ ms} has hms {e3} he3 =>
          ⟨mz, az, LE_InterpGen.bvar_iff.1 he3, .bvar (TShape.le_refl mz),
            by
              have hw1 : LE_Interp ((ρ.push mc).push mz) az (.app (.bvar 1) (.const natZeroName [])) := by
                simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using haz.weak (x := mz)
              simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw1.weak (x := ms),
            hmz⟩) he2) he1) (hiff.1 hm)
  obtain ⟨m', a, hm', hm'r, ha, ht⟩ := htrhs
  exact ⟨m', a, hm', hiff.2 hm'r, ha, ht⟩

/-- Soundness of `natRecSuccEq` at any level `l`. -/
theorem natRecSuccEq_sound {l : VLevel} {ρ : Valuation} {m : TShape} :
    (LE_Interp ρ m (natRecSuccEq.lhs.instL [l]) ↔ LE_Interp ρ m (natRecSuccEq.rhs.instL [l])) ∧
    (LE_Interp ρ m (natRecSuccEq.lhs.instL [l]) →
      InterpTyped ρ m (natRecSuccEq.lhs.instL [l]) (natRecSuccEq.type.instL [l])) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  have hnr1 : NoRec A₁ := by
    simp [A₁, NoRec, natName, natRecName, Lean4Lean.recName]
  have hnr2 : NoRec A₂ := by
    simp [A₂, NoRec, natZeroName, natRecName, Lean4Lean.recName]
  have hnr3 : NoRec A₃ := by
    simp [A₃, NoRec, natName, natSuccName, natRecName, Lean4Lean.recName]
  have hcl3 : A₃.ClosedN 2 := by
    simp only [A₃, Expr.ClosedN]
    refine ⟨trivial, ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨trivial, by omega⟩⟩⟩⟩
  have hiff : ∀ {m' : TShape},
      LE_Interp ρ m' (natRecSuccEq.lhs.instL [l]) ↔ LE_Interp ρ m' (natRecSuccEq.rhs.instL [l]) := by
    unfold natRecSuccEq
    simp only [Expr.instL, VLevel.inst]
    refine LE_Interp.lam_iff_of_body fun {ac mc} hac hmc =>
      LE_Interp.lam_iff_of_body fun {az mz} haz hmz =>
        LE_Interp.lam_iff_of_body fun {as_ ms} has hms =>
          LE_Interp.lam_iff_of_body fun {ak mk} hak hmk {m'} => ?_
    have hac0 : LE_Interp0 Valuation.nil ac A₁ :=
      LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
        (LE_Interp.to0 hnr1 hac)
    have haz0 : LE_Interp0 (Valuation.nil.push mc) az A₂ :=
      LE_InterpGen.closed_eq (k := 1) ⟨Nat.zero_lt_one, trivial⟩
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (LE_Interp.to0 hnr2 haz)
    have has0 : LE_Interp0 ((Valuation.nil.push mc).push mz) as_ A₃ :=
      LE_InterpGen.closed_eq (k := 2) hcl3
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ j => cases j with | zero => rfl | succ _ => omega)
        (LE_Interp.to0 hnr3 has)
    have hmk_nat : mk.HasType TShape.nat :=
      TShape.HasType.mono_r (LE_InterpGen.natConst_le hak) TShape.HasType.nat_type hmk
    let ρ4 := (((ρ.push mc).push mz).push ms).push mk
    constructor
    · intro hlhs
      rcases natRec_app4_inv hlhs with hb | ⟨mc', mz', ms', mt', _, hmz', hms', hmt', hout⟩
      · exact .bot hb
      · have hmz'_le : mz' ≤ mz := LE_InterpGen.bvar_iff.1 hmz'
        have hms'_le : ms' ≤ ms := LE_InterpGen.bvar_iff.1 hms'
        rcases LE_InterpGen.natSucc_app_inv hmt' with htb | ⟨k', hk', htle⟩
        · cases hout with
          | bot hb => exact .bot hb
          | zero h0 _ =>
            have := TShape.le_bot.1 (TShape.le_trans h0 htb); cases this
          | succ hsk _ _ =>
            have := TShape.le_bot.1 (TShape.le_trans hsk htb); cases this
        · have hk'_le : k' ≤ mk := LE_InterpGen.bvar_iff.1 hk'
          cases hout with
          | bot hb => exact .bot hb
          | zero h0 _ => exact absurd (TShape.le_trans h0 htle) (TShape.zero_le_succ_false _)
          | succ hsk hrec hle_m =>
            have hk_le : _ ≤ mk := TShape.le_trans (TShape.succ_le_succ_iff.1 (TShape.le_trans hsk htle)) hk'_le
            have hrec' := hrec.mono_args hmz'_le hms'_le hk_le
            obtain ⟨f_rec, hf_rec, hge⟩ := natRec_realize hac0 haz0 has0 hmc hmz hms hmk_nat hrec'
            have hf_rec' : LE_Interp ρ4 f_rec (.const natRecName [l]) :=
              (LE_InterpGen.closed_iff (e := .const natRecName [l]) trivial).1 hf_rec
            have hrec_interp : LE_Interp ρ4 _
                (.app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) :=
              .app (.app (.app (.app hf_rec' (.bvar (TShape.le_refl mc)) (TShape.le_refl _))
                (.bvar (TShape.le_refl mz)) (TShape.le_refl _))
                (.bvar (TShape.le_refl ms)) (TShape.le_refl _))
                (.bvar (TShape.le_refl mk)) hge
            exact .app (.app (.bvar hms'_le) (.bvar hk_le) (TShape.le_refl _)) hrec_interp hle_m
    · intro hrhs
      cases hrhs with
      | bot hb => exact .bot hb
      | @app _ f_ms a_rec _ _ _ hms_k hrec_e hm'le =>
        cases hms_k with
        | bot hb =>
          refine .bot (TShape.le_trans hm'le ?_)
          have h := TShape.app_mono hb (TShape.le_refl a_rec)
          rwa [TShape.app_bot_l] at h
        | app hms' hk1 hmsk_le =>
          have hms'_le : _ ≤ ms := LE_InterpGen.bvar_iff.1 hms'
          have hk1_le : _ ≤ mk := LE_InterpGen.bvar_iff.1 hk1
          rcases natRec_app4_inv hrec_e with hrb | ⟨mc', mz', ms', k2, _, hmz', hms2', hk2, hout⟩
          · have hrec_bot : NatRecOut mz ms mk TShape.bot := .bot (TShape.le_refl _)
            have hout_s : NatRecOut mz ms (TShape.succ mk) (TShape.app (TShape.app ms mk) TShape.bot) :=
              .succ (TShape.le_refl _) hrec_bot (TShape.le_refl _)
            have hm'_le_s : m' ≤ TShape.app (TShape.app ms mk) TShape.bot :=
              TShape.le_trans hm'le (TShape.app_mono
                (TShape.le_trans hmsk_le (TShape.app_mono hms'_le hk1_le)) hrb)
            obtain ⟨f_rec, hf_rec, hge⟩ :=
              natRec_realize hac0 haz0 has0 hmc hmz hms (TShape.HasType.succ_nat hmk_nat)
                (hout_s.mono_out hm'_le_s)
            have hf_rec' : LE_Interp ρ4 f_rec (.const natRecName [l]) :=
              (LE_InterpGen.closed_iff (e := .const natRecName [l]) trivial).1 hf_rec
            exact .app (.app (.app (.app hf_rec' (.bvar (TShape.le_refl mc)) (TShape.le_refl _))
              (.bvar (TShape.le_refl mz)) (TShape.le_refl _))
              (.bvar (TShape.le_refl ms)) (TShape.le_refl _))
              (LE_InterpGen.natSucc_app_of (.bvar (TShape.le_refl mk)) hmk_nat) hge
          · have hmz'_le : mz' ≤ mz := LE_InterpGen.bvar_iff.1 hmz'
            have hms2'_le : ms' ≤ ms := LE_InterpGen.bvar_iff.1 hms2'
            have hk2_le : k2 ≤ mk := LE_InterpGen.bvar_iff.1 hk2
            have hout' := hout.mono_args hmz'_le hms2'_le hk2_le
            have hout_s : NatRecOut mz ms (TShape.succ mk) m' :=
              .succ (TShape.le_refl _) hout'
                (TShape.le_trans hm'le (TShape.app_mono
                  (TShape.le_trans hmsk_le (TShape.app_mono hms'_le hk1_le)) (TShape.le_refl _)))
            obtain ⟨f_rec, hf_rec, hge⟩ :=
              natRec_realize hac0 haz0 has0 hmc hmz hms (TShape.HasType.succ_nat hmk_nat) hout_s
            have hf_rec' : LE_Interp ρ4 f_rec (.const natRecName [l]) :=
              (LE_InterpGen.closed_iff (e := .const natRecName [l]) trivial).1 hf_rec
            exact .app (.app (.app (.app hf_rec' (.bvar (TShape.le_refl mc)) (TShape.le_refl _))
              (.bvar (TShape.le_refl mz)) (TShape.le_refl _))
              (.bvar (TShape.le_refl ms)) (TShape.le_refl _))
              (LE_InterpGen.natSucc_app_of (.bvar (TShape.le_refl mk)) hmk_nat) hge
  refine ⟨hiff, fun hm => ?_⟩
  have htrhs : InterpTyped ρ m (natRecSuccEq.rhs.instL [l]) (natRecSuccEq.type.instL [l]) := by
    unfold natRecSuccEq
    simp only [Expr.instL, VLevel.inst]
    refine LE_Interp.sound_lam (fun {ac mc} hac hmc {e1} he1 =>
      LE_Interp.sound_lam (fun {az mz} haz hmz {e2} he2 =>
        LE_Interp.sound_lam (fun {as_ ms} has hms {e3} he3 =>
          LE_Interp.sound_lam (fun {ak mk} hak hmk {e4} he4 => ?_) he3) he2) he1) (hiff.1 hm)
    let ρ4 := (((ρ.push mc).push mz).push ms).push mk
    have hms_ty : ∀ {x}, LE_Interp ρ4 x (.bvar 1) →
        InterpTyped ρ4 x (.bvar 1)
          (.forallE (.const natName [])
            (.forallE (.app (.bvar 4) (.bvar 0))
              (.app (.bvar 5) (.app (.const natSuccName []) (.bvar 1))))) := by
      intro x hx
      refine ⟨ms, as_, LE_InterpGen.bvar_iff.1 hx, .bvar (TShape.le_refl ms), ?_, hms⟩
      have hw1 := has.weak (x := ms)
      have hw2 := hw1.weak (x := mk)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw2
    have hms_k : ∀ {x}, LE_Interp ρ4 x (.app (.bvar 1) (.bvar 0)) →
        InterpTyped ρ4 x (.app (.bvar 1) (.bvar 0))
          (.forallE (.app (.bvar 3) (.bvar 0))
            (.app (.bvar 4) (.app (.const natSuccName []) (.bvar 1)))) := by
      intro x hx
      simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar] using LE_Interp.sound_app hms_ty hx
    simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar] using LE_Interp.sound_app hms_k he4
  obtain ⟨m', a, hm', hm'r, ha, ht⟩ := htrhs
  exact ⟨m', a, hm', hiff.2 hm'r, ha, ht⟩

/-- Main soundness theorem: every `Derives natTheory U .safe Γ M N A` preserves `LE_Interp`
and maps shapes of `stripExpr Γ M` into typed shapes of `stripExpr Γ A`. -/
theorem LE_Interp.sound {U : Nat} {Γ : List LocalDecl} {M N A : Expr}
    (h : Derives natTheory U .safe Γ M N A) :
    ∀ {ρ : Valuation}, Valuation.Fits Γ ρ →
      (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) ↔ LE_Interp ρ m (stripExpr Γ N)) ∧
      (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) →
        InterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  induction h with
  | bvar hv =>
    intro ρ W
    exact ⟨fun {_} => Iff.rfl, fun hm => W.bvar hv hm⟩
  | bvarZeta hv =>
    intro ρ W
    rw [stripExpr_bvarZeta hv]
    exact ⟨fun {_} => Iff.rfl, fun hm => by
      rw [← stripExpr_bvarZeta hv] at hm ⊢
      exact W.bvar (LocalValLookup.toTyLookup hv) hm⟩
  | symm _ ih =>
    intro ρ W
    obtain ⟨heq, hty⟩ := ih W
    refine ⟨fun {_} => heq.symm, fun hm => ?_⟩
    obtain ⟨m', a, hm', hm'M, haA, ht⟩ := hty (heq.2 hm)
    exact ⟨m', a, hm', heq.1 hm'M, haA, ht⟩
  | trans _ _ ih1 ih2 =>
    intro ρ W
    obtain ⟨heq1, hty1⟩ := ih1 W
    obtain ⟨heq2, _⟩ := ih2 W
    exact ⟨fun {_} => heq1.trans heq2, hty1⟩
  | @sortDF Γ l₁ l₂ _ _ heq =>
    intro ρ _
    have hnz : vlevelNonZero l₁ = vlevelNonZero l₂ := vlevelNonZero_congr heq
    simp only [stripExpr_sort]
    refine ⟨fun {_} => ⟨fun h => .sort (hnz ▸ LE_InterpGen.sort_le h),
      fun h => .sort (hnz.symm ▸ LE_InterpGen.sort_le h)⟩, fun {m} hm => ?_⟩
    refine ⟨TShape.sort (vlevelNonZero l₁), TShape.type, LE_InterpGen.sort_le hm,
      .sort (TShape.le_refl _), ?_, TShape.HasType.sort_type⟩
    have hsucc : vlevelNonZero (.succ l₁) = true := vlevelNonZero_succ l₁
    exact .sort (by rw [hsucc]; exact TShape.le_refl _)
  | @constDF Γ c ci ls ls' hit _ _ _ _ len heqs =>
    intro ρ _
    rcases natTheory_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ls with
      | cons _ _ => cases len
      | nil =>
        cases heqs
        have hty_eq : stripExpr Γ (natInductInfo.type.instL []) = .sort (.succ .zero) := rfl
        rw [stripExpr_const, hty_eq]
        refine ⟨fun {_} => Iff.rfl, fun hm => ?_⟩
        refine ⟨TShape.nat, TShape.type, LE_InterpGen.natConst_le hm,
          .natConst (TShape.le_refl _), ?_, TShape.HasType.nat_type⟩
        have hsucc : vlevelNonZero (.succ .zero) = true := vlevelNonZero_succ .zero
        exact .sort (by rw [hsucc]; exact TShape.le_refl _)
    · cases ls with
      | cons _ _ => cases len
      | nil =>
        cases heqs
        have hty_eq : stripExpr Γ (natZeroInfo.type.instL []) = .const natName [] := rfl
        rw [stripExpr_const, hty_eq]
        exact ⟨fun {_} => Iff.rfl, fun hm =>
          ⟨TShape.zero, TShape.nat, LE_InterpGen.natZero_le hm,
           .natZero (TShape.le_refl _), .natConst (TShape.le_refl _), TShape.HasType.zero_nat⟩⟩
    · cases ls with
      | cons _ _ => cases len
      | nil =>
        cases heqs
        have hty_eq : stripExpr Γ (natSuccInfo.type.instL []) =
            .forallE (.const natName []) (.const natName []) := rfl
        rw [stripExpr_const, hty_eq]
        exact ⟨fun {_} => Iff.rfl, fun hm => natSucc_interp_typed hm⟩
    · cases ls with
      | nil => cases len
      | cons l₁ rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          cases ls' with
          | nil => cases heqs
          | cons l₂ rest' =>
            cases rest' with
            | cons _ _ => cases heqs with | cons _ hnil => cases hnil
            | nil =>
              cases heqs with
              | cons hl _ =>
                rw [natRecInfo_type_eq]
                have hclosed : (natRecType.instL [l₁]).ClosedN 0 := by
                  unfold natRecType
                  simp only [Expr.instL, VLevel.inst, Expr.ClosedN]
                  refine ⟨⟨trivial, trivial⟩, ⟨⟨by omega, trivial⟩,
                    ⟨⟨trivial, ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨trivial, by omega⟩⟩⟩⟩,
                      ⟨trivial, ⟨by omega, by omega⟩⟩⟩⟩⟩
                have hstrip_ty : stripExpr Γ (natRecType.instL [l₁]) = natRecType.instL [l₁] := by
                  rw [stripExpr_closed hclosed]
                  unfold natRecType; rfl
                rw [stripExpr_const, stripExpr_const, hstrip_ty]
                refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun {m} hm => ?_⟩
                · generalize he : Expr.const natRecName [l₁] = e at hm
                  cases hm with
                  | bot hb => exact .bot hb
                  | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
                  | natRec hm' ht hr hf =>
                    have hle := List.cons.inj (Expr.const.inj he).2 |>.1
                    subst hle
                    exact .natRec hm' ht ((LE_Interp0.natRecType_congr hl).1 hr) hf
                · generalize he : Expr.const natRecName [l₂] = e at hm
                  cases hm with
                  | bot hb => exact .bot hb
                  | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
                  | natRec hm' ht hr hf =>
                    have hle := List.cons.inj (Expr.const.inj he).2 |>.1
                    subst hle
                    exact .natRec hm' ht ((LE_Interp0.natRecType_congr hl).2 hr) hf
                · generalize he : Expr.const natRecName [l₁] = e at hm
                  cases hm with
                  | bot hb => exact InterpTyped.bot hb
                  | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
                  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
                  | natRec hm' ht hr hf =>
                    have hle := List.cons.inj (Expr.const.inj he).2 |>.1
                    subst hle
                    exact ⟨_, _, hm', .natRec (TShape.le_refl _) ht hr hf,
                      (LE_InterpGen.closed_iff hclosed).1 (LE_Interp0.toFull hr), ht⟩
  | appDF _ _ ihf iha =>
    intro ρ W
    obtain ⟨hf_eq, hf_ty⟩ := ihf W
    obtain ⟨ha_eq, _⟩ := iha W
    rw [stripExpr_app, stripExpr_app, stripExpr_inst_cdecl _ _ _ _]
    refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · cases hm with
      | bot hb => exact .bot hb
      | app hf ha hle => exact .app (hf_eq.1 hf) (ha_eq.1 ha) hle
    · cases hm with
      | bot hb => exact .bot hb
      | app hf ha hle => exact .app (hf_eq.2 hf) (ha_eq.2 ha) hle
    · exact LE_Interp.sound_app (fun {m'} hm' => by simpa [stripExpr_forallE] using hf_ty hm') hm
  | lamDF _ _ ihA ihb =>
    intro ρ W
    obtain ⟨hA_eq, _⟩ := ihA W
    rw [stripExpr_lam, stripExpr_lam, stripExpr_forallE]
    refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · cases hm with
      | bot hb => exact .bot hb
      | lam ha hd hbody hle =>
        exact .lam (hA_eq.1 ha) hd
          (fun x hx => (ihb (W.cdecl ha (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
    · cases hm with
      | bot hb => exact .bot hb
      | lam ha hd hbody hle =>
        exact .lam (hA_eq.2 ha) hd
          (fun x hx => (ihb (W.cdecl (hA_eq.2 ha) (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
    · exact LE_Interp.sound_lam (fun ha hx => (ihb (W.cdecl ha hx)).2) hm
  | forallEDF _ _ ihA ihB =>
    intro ρ W
    obtain ⟨hA_eq, hA_ty⟩ := ihA W
    rw [stripExpr_forallE, stripExpr_forallE, stripExpr_sort]
    refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · cases hm with
      | bot hb => exact .bot hb
      | forallE hb hb' hd hbody hle =>
        exact .forallE (hA_eq.1 hb) (hA_eq.1 hb') hd
          (fun x hx => (ihB (W.cdecl hb' (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
    · cases hm with
      | bot hb => exact .bot hb
      | forallE hb hb' hd hbody hle =>
        exact .forallE (hA_eq.2 hb) (hA_eq.2 hb') hd
          (fun x hx => (ihB (W.cdecl (hA_eq.2 hb') (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
    · exact LE_Interp.sound_forallE
        (fun {a} ha => InterpTyped.hsort' (fun {x} hx => by simpa [stripExpr_sort] using hA_ty hx) ha)
        (fun {a x} ha hx {e} he => by simpa [stripExpr_sort] using (ihB (W.cdecl ha hx)).2 he) hm
  | defeqDF _ _ ihAB ihxy =>
    intro ρ W
    obtain ⟨hAB_eq, _⟩ := ihAB W
    obtain ⟨hxy_eq, hxy_ty⟩ := ihxy W
    refine ⟨hxy_eq, fun hm => ?_⟩
    obtain ⟨m', a, hm', hm'x, haA, ht⟩ := hxy_ty hm
    exact ⟨m', a, hm', hm'x, hAB_eq.1 haA, ht⟩
  | beta _ _ ihb iha =>
    intro ρ W
    obtain ⟨_, ha_ty⟩ := iha W
    rw [stripExpr_app, stripExpr_lam, stripExpr_inst_cdecl _ _ _ _, stripExpr_inst_cdecl _ _ _ _]
    refine ⟨fun {m} => ⟨LE_Interp.app_lam_le, fun hm => ?_⟩, fun hm => ?_⟩
    · obtain ⟨x, hb_m, hx_a⟩ := LE_Interp.inst_iff.1 hm
      obtain ⟨x', a_ty, hxx', hx'a, haA, htx'⟩ := ha_ty hx_a
      let k := max (max x'.1 a_ty.1) m.1
      have hx'k : x'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have ha_k : a_ty.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hmk : m.1 ≤ k := Nat.le_max_right _ _
      let x'W : WShape k := x'.2.lift k hx'k
      let aW : WShape k := a_ty.2.lift k ha_k
      let mW : WShape k := m.2.lift k hmk
      let f : WShapeFun k := WShapeFun.single x'W mW
      have htx'W : x'W.HasType aW := (TShape.HasType.def hx'k ha_k).1 htx'
      have hm_le : m ≤ TShape.app (WShape.lam' f).T x' :=
        TShape.le_trans (TShape.lift_eqv hmk).1
          (TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv hx'k).2))
      refine .app (.lam (haA.mono (TShape.lift_eqv ha_k).2) (WShape.HasDom.single htx'W) (fun z _ => ?_) (TShape.le_refl _)) hx'a hm_le
      by_cases hxz : x'W ≤ z
      · rw [WShapeFun.app_single_ge hxz]
        have hle_z : x ≤ z.T :=
          TShape.le_trans hxx' (TShape.le_trans (TShape.lift_eqv hx'k).1 (WShape.le_to_T hxz))
        exact (hb_m.mono (TShape.lift_eqv hmk).2).mono_l ((Valuation.LE.refl ρ).push hle_z)
      · rw [WShapeFun.app_single_not_ge hxz]
        exact .bot (TShape.le_bot.2 rfl)
    · exact LE_Interp.sound_app (LE_Interp.sound_lam (fun ha hx => (ihb (W.cdecl ha hx)).2)) hm
  | @eta Γ A B f _ ihf =>
    intro ρ W
    obtain ⟨_, hf_ty⟩ := ihf W
    rw [stripExpr_lam, stripExpr_app, stripExpr_lift_cdecl, stripExpr_bvar_zero_cdecl]
    have heq : ∀ {m : TShape},
        LE_Interp ρ m (.lam (stripExpr Γ A) (.app (stripExpr Γ f).lift (.bvar 0))) ↔
        LE_Interp ρ m (stripExpr Γ f) := by
      intro m
      constructor
      · intro hm
        cases hm with
        | bot hb => exact .bot hb
        | @lam _ n a g _ _ _ ha hd hbody hle =>
          have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ g.1),
              ∃ fp : TShape, LE_Interp ρ fp (stripExpr Γ f) ∧
                (WShape.T ⟨p.2, (g.2.2 p hp).2⟩) ≤ TShape.app fp (WShape.T ⟨p.1, (g.2.2 p hp).1⟩) := by
            intro p hp
            have hwp := g.2.2 p hp
            let p1w : WShape n := ⟨p.1, hwp.1⟩
            let p2w : WShape n := ⟨p.2, hwp.2⟩
            obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
            have hgx' := hbody x' hx'ty
            have hp2_gx' : p2w.T ≤ (g.app x').T :=
              WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
            cases hgx' with
            | bot hb =>
              exact ⟨TShape.bot, .bot (TShape.le_refl _),
                TShape.le_trans hp2_gx' (TShape.le_trans hb (TShape.bot_le _))⟩
            | app hfp ha0 hle0 =>
              have hfp' : LE_Interp ρ _ (stripExpr Γ f) := LE_InterpGen.weak_iff.1 hfp
              have ha0_le : _ ≤ p1w.T :=
                TShape.le_trans (LE_InterpGen.bvar_iff.1 ha0) (WShape.le_to_T hx'le)
              exact ⟨_, hfp', TShape.le_trans hp2_gx'
                (TShape.le_trans hle0 (TShape.app_mono (TShape.le_refl _) ha0_le))⟩
          have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ g.1),
              ∃ fJ : TShape, LE_Interp ρ fJ (stripExpr Γ f) ∧
                ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
                  (WShape.T ⟨p.2, (g.2.2 p (hsub p hp)).2⟩) ≤
                    TShape.app fJ (WShape.T ⟨p.1, (g.2.2 p (hsub p hp)).1⟩) := by
            intro fl
            induction fl with
            | nil => intro _; exact ⟨TShape.bot, .bot (TShape.le_refl _), fun _ h => absurd h List.not_mem_nil⟩
            | cons p fl ih =>
              intro hsub
              obtain ⟨fp, hfp, hp_le⟩ := hpair p (hsub p List.mem_cons_self)
              obtain ⟨fr, hfr, hr_le⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
              have hc := LE_Interp.compat hfp hfr
              refine ⟨TShape.join fp fr hc, LE_Interp.join hfp hfr, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact TShape.le_trans hp_le (TShape.app_mono (TShape.join_le_l hc) (TShape.le_refl _))
              · exact TShape.le_trans (hr_le q hq') (TShape.app_mono (TShape.join_le_r hc) (TShape.le_refl _))
          obtain ⟨fJ, hfJ, hall⟩ := hfold g.1 (fun _ h => h)
          obtain ⟨f', s', hfJ_le, hf', hs', htf'⟩ := hf_ty hfJ
          by_cases hf'_bot : f' ≤ TShape.bot
          · have hnotnz : ¬ ShapeFun.NonZero g.1 := by
              rintro ⟨p, hp, hne⟩
              have hwp := g.2.2 p hp
              have h1 := TShape.le_trans (hall p hp)
                (TShape.app_mono (TShape.le_trans hfJ_le hf'_bot) (TShape.le_refl _))
              rw [TShape.app_bot_l] at h1
              exact hne (Shape.le_bot.2 (congrArg Subtype.val (TShape.le_bot.1 h1)))
            have hm_bot : m ≤ TShape.bot := by
              refine TShape.le_trans hle ?_
              unfold WShape.lam'; simp [hnotnz]; exact TShape.le_bot.2 rfl
            exact .bot hm_bot
          · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
            rw [stripExpr_forallE] at hs'
            cases hs' with
            | bot hb => exact absurd hb hs'_nbot
            | forallE _ _ _ _ hsle =>
              rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
              · exact absurd hsb hs'_nbot
              · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g', hnz', rfl, _⟩
                · exact absurd hfb hf'_bot
                · let K := max n n_g
                  have hnK : n ≤ K := Nat.le_max_left n n_g
                  have hngK : n_g ≤ K := Nat.le_max_right n n_g
                  have hg_le : g.lift K hnK ≤ g'.lift K hngK := by
                    refine ShapeFun.LE.iff.2 fun x y hxy => ?_
                    obtain ⟨⟨ox, oy⟩, hom, hpair'⟩ := List.mem_map.1 hxy
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair'
                    have hwo := g.2.2 (ox, oy) hom
                    let oxw : WShape n := ⟨ox, hwo.1⟩
                    let oyw : WShape n := ⟨oy, hwo.2⟩
                    have hoy_app : oyw.T ≤ ((g'.lift K hngK).app (oxw.lift K hnK)).T := by
                      have h1 := TShape.le_trans (hall (ox, oy) hom) (TShape.app_mono hfJ_le (TShape.le_refl _))
                      have hgl := TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)
                      have heqv := TShape.app_lam_eqv (g'.lift K hngK)
                        ((WShapeFun.nonZero_lift_iff hngK).2 hnz') (oxw.lift K hnK)
                      exact TShape.le_trans h1
                        (TShape.le_trans (TShape.app_mono hgl.1 (TShape.lift_eqv hnK).1) heqv.1)
                    have hoy_w : oyw.lift K hnK ≤ (g'.lift K hngK).app (oxw.lift K hnK) := by
                      have := (TShape.LE.def hnK (Nat.le_refl K)).1 hoy_app
                      dsimp only [WShape.T] at this; rwa [WShape.lift_self] at this
                    obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g'.lift K hngK).2.app_spec (oxw.lift K hnK).2
                    exact ⟨x0, y0, hm0, hx0, heq0 ▸ hoy_w⟩
                  have hlam_le : (WShape.lam' g).T ≤ (WShape.lam g' hnz').T := by
                    have h1 : (WShape.lam' g).T ≤ (WShape.lam' (g.lift K hnK)).T := by
                      rw [← WShape.lift_lam' hnK]; exact (TShape.lift_eqv (Nat.succ_le_succ hnK)).1
                    have h2 : (WShape.lam' (g.lift K hnK)).T ≤ (WShape.lam' (g'.lift K hngK)).T :=
                      WShape.le_to_T (WShape.lam'_le_lam' hg_le)
                    have h3 : (WShape.lam' (g'.lift K hngK)).T ≤ (WShape.lam g' hnz').T := by
                      have hnzK := (WShapeFun.nonZero_lift_iff hngK).2 hnz'
                      unfold WShape.lam'; simp only [hnzK, dite_true]
                      exact (TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)).2
                    exact TShape.le_trans h1 (TShape.le_trans h2 h3)
                  exact hf'.mono (TShape.le_trans hle hlam_le)
      · intro hm
        obtain ⟨f', s', hmf', hf', hs', htf'⟩ := hf_ty hm
        by_cases hf'_bot : f' ≤ TShape.bot
        · exact .bot (TShape.le_trans hmf' hf'_bot)
        · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
          rw [stripExpr_forallE] at hs'
          cases hs' with
          | bot hb => exact absurd hb hs'_nbot
          | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hsle =>
            rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
            · exact absurd hsb hs'_nbot
            · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
              · exact absurd hfb hf'_bot
              · let K := max n_g n_s
                have hng : n_g ≤ K := Nat.le_max_left n_g n_s
                have hns : n_s ≤ K := Nat.le_max_right n_g n_s
                have hs_orig : LE_Interp ρ (WShape.forallE b_s f_s).T
                    (.forallE (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) B)) :=
                  .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
                have hb_A : LE_Interp ρ (b_s.lift K hns).T (stripExpr Γ A) :=
                  hs_orig.forallE_inv.1.mono (TShape.lift_eqv hns).2
                have hm_le : m ≤ (WShape.lam' (g.lift K hng)).T := by
                  have hnzK := (WShapeFun.nonZero_lift_iff hng).2 hnz
                  unfold WShape.lam'; simp only [hnzK, dite_true]
                  exact TShape.le_trans hmf' (TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)).1
                refine .lam hb_A hlam.2.1 (fun x _ => ?_) hm_le
                have happ_le : ((g.lift K hng).app x).T ≤ TShape.app (WShape.lam g hnz).T x.T := by
                  have heqv := TShape.app_lam_eqv (g.lift K hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) x
                  have hgl := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
                  exact TShape.le_trans heqv.2 (TShape.app_mono hgl.2 (TShape.le_refl _))
                exact .app hf'.weak (.bvar (TShape.le_refl x.T)) happ_le
    refine ⟨heq, fun hm => ?_⟩
    obtain ⟨m', a, hm', hm'f, ha, ht⟩ := hf_ty (heq.1 hm)
    exact ⟨m', a, hm', heq.2 hm'f, ha, ht⟩
  | @proofIrrel Γ P p q _ _ _ ihP ihp ihq =>
    intro ρ W
    obtain ⟨_, hP_ty⟩ := ihP W
    obtain ⟨_, hp_ty⟩ := ihp W
    obtain ⟨_, hq_ty⟩ := ihq W
    have toBot : ∀ {M : Expr},
        (∀ {m}, LE_Interp ρ m M → InterpTyped ρ m M (stripExpr Γ P)) →
        ∀ {m}, LE_Interp ρ m M → m ≤ TShape.bot := by
      intro M hM m hm
      obtain ⟨m', a, hmm', _, haP, htm'⟩ := hM hm
      obtain ⟨a', s, haa', _, hs0, hta'⟩ := hP_ty haP
      rw [stripExpr_sort] at hs0
      have ha'_prop : a'.HasType (TShape.sort false) := by
        have hle := LE_InterpGen.sort_le hs0
        rw [vlevelNonZero_zero] at hle
        exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
      have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
      exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
    exact ⟨fun {_} => ⟨fun h => .bot (toBot hp_ty h), fun h => .bot (toBot hq_ty h)⟩,
      fun h => InterpTyped.bot (toBot hp_ty h)⟩
  | delta hit _ hval =>
    have hnone := natTheory_no_delta hit
    rw [hval] at hnone
    cases hnone
  | @extra Γ df ls law _ _ _ _ _ len =>
    intro ρ _
    rcases natTheory_equations_iff.mp law with rfl | rfl
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          obtain ⟨cl, cr, ct⟩ := natTheory_closed.eqn_closed law
          have h1 : stripExpr Γ (natRecZeroEq.lhs.instL [l]) = natRecZeroEq.lhs.instL [l] := by
            rw [stripExpr_closed (cl.instL _)]; unfold natRecZeroEq; rfl
          have h2 : stripExpr Γ (natRecZeroEq.rhs.instL [l]) = natRecZeroEq.rhs.instL [l] := by
            rw [stripExpr_closed (cr.instL _)]; unfold natRecZeroEq; rfl
          have h3 : stripExpr Γ (natRecZeroEq.type.instL [l]) = natRecZeroEq.type.instL [l] := by
            rw [stripExpr_closed (ct.instL _)]; unfold natRecZeroEq; rfl
          rw [h1, h2, h3]
          exact ⟨fun {_} => natRecZeroEq_sound.1, fun hm => natRecZeroEq_sound.2 hm⟩
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          obtain ⟨cl, cr, ct⟩ := natTheory_closed.eqn_closed law
          have h1 : stripExpr Γ (natRecSuccEq.lhs.instL [l]) = natRecSuccEq.lhs.instL [l] := by
            rw [stripExpr_closed (cl.instL _)]; unfold natRecSuccEq; rfl
          have h2 : stripExpr Γ (natRecSuccEq.rhs.instL [l]) = natRecSuccEq.rhs.instL [l] := by
            rw [stripExpr_closed (cr.instL _)]; unfold natRecSuccEq; rfl
          have h3 : stripExpr Γ (natRecSuccEq.type.instL [l]) = natRecSuccEq.type.instL [l] := by
            rw [stripExpr_closed (ct.instL _)]; unfold natRecSuccEq; rfl
          rw [h1, h2, h3]
          exact ⟨fun {_} => natRecSuccEq_sound.1, fun hm => natRecSuccEq_sound.2 hm⟩
  | @letDF Γ A A' _ v v' b b' B _ _ _ _ ihv ihb =>
    intro ρ W
    obtain ⟨hv_eq, hv_ty⟩ := ihv W
    obtain ⟨hb_eq, hb_ty⟩ := ihb (W.ldecl hv_ty)
    rw [stripExpr_letE, stripExpr_letE, ← stripExpr_inst_ldecl Γ A v B]
    refine ⟨fun {m} => ?_, hb_ty⟩
    refine hb_eq.trans ?_
    rw [stripExpr_inst_ldecl Γ A v b', stripExpr_inst_ldecl Γ A' v' b',
      stripExpr_inst_cdecl Γ A b' v, stripExpr_inst_cdecl Γ A b' v']
    simp only [LE_Interp.inst_iff]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.1 h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.2 h2⟩⟩
  | zeta _ _ ihv ihb =>
    intro ρ W
    obtain ⟨_, hv_ty⟩ := ihv W
    obtain ⟨_, hb_ty⟩ := ihb (W.ldecl hv_ty)
    rw [stripExpr_letE, ← stripExpr_inst_ldecl _ _ _ _, ← stripExpr_inst_ldecl _ _ _ _]
    exact ⟨fun {_} => Iff.rfl, hb_ty⟩
  | natLitDF _ _ _ =>
    intro ρ _
    rw [stripExpr_natLit, stripExpr_natLitToConstructor, stripExpr_const]
    exact ⟨fun {_} => Iff.rfl, fun hm => natToPeano_interp_typed hm⟩
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant natTheory_no_proj
  | projBeta grant => exact absurd grant natTheory_no_proj
  | structEta grant => exact absurd grant natTheory_no_eta
  | @unique Γ A x y _ _ _ _ ihx ihy ihg =>
    intro ρ W
    obtain ⟨_, hx_ty⟩ := ihx W
    obtain ⟨_, hy_ty⟩ := ihy W
    have toBot : ∀ {M : Expr},
        (∀ {m}, LE_Interp ρ m M → InterpTyped ρ m M (stripExpr Γ A)) →
        ∀ {m}, LE_Interp ρ m M → m ≤ TShape.bot := by
      intro M hM m hm
      obtain ⟨m', a, hmm', _, haA, htm'⟩ := hM hm
      have W1 : Valuation.Fits (.cdecl A :: Γ) (ρ.push m') := W.cdecl haA htm'
      have haA1 : LE_Interp (ρ.push m') a (stripExpr (.cdecl A :: Γ) A.lift) := by
        rw [stripExpr_lift_cdecl]; exact haA.weak
      have W2 : Valuation.Fits (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
        W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
      have hb1 : LE_Interp ((ρ.push m').push TShape.bot) m'
          (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
        dsimp only [GenericPair.context]
        rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
        exact .bvar (TShape.le_refl m')
      have hb0 := (ihg W2).1.1 hb1
      dsimp only [GenericPair.context] at hb0
      rw [stripExpr_bvar_zero_cdecl] at hb0
      exact TShape.le_trans hmm' (LE_InterpGen.bvar_iff.1 hb0)
    exact ⟨fun {_} => ⟨fun h => .bot (toBot hx_ty h), fun h => .bot (toBot hy_ty h)⟩,
      fun h => InterpTyped.bot (toBot hx_ty h)⟩

/-- Every well-formed `NatCtx U Γ` is fitted by the all-`bot` valuation `Valuation.nil`. -/
theorem NatCtx.fits {U : Nat} {Γ : List LocalDecl} (hctx : NatCtx U Γ) :
    Valuation.Fits Γ Valuation.nil := by
  induction hctx with
  | nil => exact .nil
  | cdecl _ hA ih =>
    obtain ⟨a', _, ha'A, ha'_ty⟩ := InterpTyped.hsort
      (fun {a} ha => by simpa [stripExpr_sort] using (LE_Interp.sound hA ih).2 ha)
      (.bot (TShape.le_refl _))
    have hpush : Valuation.nil.push TShape.bot = Valuation.nil := by
      funext i; cases i <;> rfl
    rw [← hpush]
    exact ih.cdecl ha'A (TShape.HasType.bot_iff.2 ha'_ty)
  | ldecl _ _ hv ih =>
    exact ih.ldecl (LE_Interp.sound hv ih).2

/-! ## 6. Generic constant-parameterized interpretation `LE_InterpWith` -/

/-- Generic relational shape interpretation `m ≤ ⟦e⟧_ρ` parameterized by an arbitrary
constant interpretation predicate `Const m c ls`. Reuses `Shape`/`WShape`/`TShape`/`Valuation`
without altering `ShapeS` or `LE_InterpGen`. -/
inductive LE_InterpWith (Const : TShape → Name → List VLevel → Prop) :
    Valuation → TShape → Expr → Prop where
  | bot {ρ : Valuation} {m : TShape} {e : Expr} :
      m ≤ TShape.bot →
      LE_InterpWith Const ρ m e
  | bvar {ρ : Valuation} {m : TShape} {i : Nat} :
      m ≤ ρ i →
      LE_InterpWith Const ρ m (.bvar i)
  | sort {ρ : Valuation} {m : TShape} {l : VLevel} :
      m ≤ TShape.sort (vlevelNonZero l) →
      LE_InterpWith Const ρ m (.sort l)
  | const {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel} :
      Const m c ls →
      LE_InterpWith Const ρ m (.const c ls)
  | app {ρ : Valuation} {f a m : TShape} {F X : Expr} :
      LE_InterpWith Const ρ f F →
      LE_InterpWith Const ρ a X →
      m ≤ TShape.app f a →
      LE_InterpWith Const ρ m (.app F X)
  | lam {ρ : Valuation} {n : Nat} {a : WShape n} {f : WShapeFun n} {m : TShape} {A F : Expr} :
      LE_InterpWith Const ρ a.T A →
      WShape.HasDom f a →
      (∀ x : WShape n, x.HasType a → LE_InterpWith Const (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.lam' f).T →
      LE_InterpWith Const ρ m (.lam A F)
  | forallE {ρ : Valuation} {n : Nat} {b b' : WShape n} {f : WShapeFun n} {m : TShape} {B F : Expr} :
      LE_InterpWith Const ρ b.T B →
      LE_InterpWith Const ρ b'.T B →
      WShape.HasDom f b' →
      (∀ x : WShape n, x.HasType b' → LE_InterpWith Const (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.forallE b f).T →
      LE_InterpWith Const ρ m (.forallE B F)

/-- Constant predicate recovering `LE_InterpGen RecTy` identically. -/
inductive NatConstPred (RecTy : VLevel → TShape → Prop) : TShape → Name → List VLevel → Prop where
  | natConst {m : TShape} :
      m ≤ TShape.nat → NatConstPred RecTy m natName []
  | natZero {m : TShape} :
      m ≤ TShape.zero → NatConstPred RecTy m natZeroName []
  | natSucc {n : Nat} {f : WShapeFun n} {m : TShape} :
      WShape.HasDom f WShape.nat →
      (∀ x y : WShape n, (x.1, y.1) ∈ f.1 → y.T ≤ TShape.succ x.T) →
      m ≤ (WShape.lam' f).T →
      NatConstPred RecTy m natSuccName []
  | natRec {l : VLevel} {m m' a : TShape} :
      m ≤ m' → m'.HasType a → RecTy l a → NatRecFun m' →
      NatConstPred RecTy m natRecName [l]

theorem NatConstPred.mono {RecTy : VLevel → TShape → Prop} {m₁ m₂ : TShape} {c : Name} {ls : List VLevel}
    (hle : m₁ ≤ m₂) (h : NatConstPred RecTy m₂ c ls) : NatConstPred RecTy m₁ c ls := by
  cases h with
  | natConst hb => exact .natConst (TShape.le_trans hle hb)
  | natZero hb => exact .natZero (TShape.le_trans hle hb)
  | natSucc hd hs hb => exact .natSucc hd hs (TShape.le_trans hle hb)
  | natRec hm' ht hr hf => exact .natRec (TShape.le_trans hle hm') ht hr hf

theorem LE_InterpWith.iff_LE_InterpGen {RecTy : VLevel → TShape → Prop}
    {ρ : Valuation} {m : TShape} {e : Expr} :
    LE_InterpWith (NatConstPred RecTy) ρ m e ↔ LE_InterpGen RecTy ρ m e := by
  constructor
  · intro h
    induction h with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar hb
    | sort hb => exact .sort hb
    | const hc =>
      cases hc with
      | natConst hb => exact .natConst hb
      | natZero hb => exact .natZero hb
      | natSucc hd hs hb => exact .natSucc hd hs hb
      | natRec hm' ht hr hf => exact .natRec hm' ht hr hf
    | app _ _ hb ihf iha => exact .app ihf iha hb
    | lam _ hd _ hle iha ihb => exact .lam iha hd ihb hle
    | forallE _ _ hd _ hle ihb ihb' ihbody => exact .forallE ihb ihb' hd ihbody hle
  · intro h
    induction h with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar hb
    | sort hb => exact .sort hb
    | natConst hb => exact .const (.natConst hb)
    | natZero hb => exact .const (.natZero hb)
    | natSucc hd hs hb => exact .const (.natSucc hd hs hb)
    | natRec hm' ht hr hf => exact .const (.natRec hm' ht hr hf)
    | app _ _ hb ihf iha => exact .app ihf iha hb
    | lam _ hd _ hle iha ihb => exact .lam iha hd ihb hle
    | forallE _ _ hd _ hle ihb ihb' ihbody => exact .forallE ihb ihb' hd ihbody hle

theorem NatConstPred.compat_join {RecTy : VLevel → TShape → Prop}
    (hRecTy : ∀ ⦃l a₁ a₂⦄, RecTy l a₁ → RecTy l a₂ →
      ∃ hc : a₁.Compat a₂, RecTy l (TShape.join a₁ a₂ hc))
    (hRecPi : ∀ ⦃l a⦄, RecTy l a → TShape.IsPiAt 4 a)
    {m₁ m₂ : TShape} {c : Name} {ls : List VLevel}
    (h1 : NatConstPred RecTy m₁ c ls) (h2 : NatConstPred RecTy m₂ c ls) :
    ∃ hc : m₁.Compat m₂,
      TShape.join m₁ m₂ hc ≤ TShape.bot ∨ NatConstPred RecTy (TShape.join m₁ m₂ hc) c ls := by
  obtain ⟨hc, hj⟩ := LE_InterpGen.compat_join (RecTy := RecTy)
    (fun h1' h2' => hRecTy h1' h2') (fun h' => hRecPi h') (Valuation.LE.refl Valuation.nil)
    (LE_InterpWith.iff_LE_InterpGen.1 (.const h1))
    (LE_InterpWith.iff_LE_InterpGen.1 (.const h2))
  have hj' := LE_InterpWith.iff_LE_InterpGen.2 hj
  cases hj' with
  | bot hb => exact ⟨hc, Or.inl hb⟩
  | const hJ => exact ⟨hc, Or.inr hJ⟩

namespace LE_InterpWith

variable {Const Const' : TShape → Name → List VLevel → Prop}

theorem mono (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hle : m₁ ≤ m₂) (h : LE_InterpWith Const ρ m₂ e) : LE_InterpWith Const ρ m₁ e := by
  cases h with
  | bot hb => exact .bot (TShape.le_trans hle hb)
  | bvar hb => exact .bvar (TShape.le_trans hle hb)
  | sort hb => exact .sort (TShape.le_trans hle hb)
  | const hc => exact .const (hC hle hc)
  | app hf ha hb => exact .app hf ha (TShape.le_trans hle hb)
  | lam ha hd hb hle' => exact .lam ha hd hb (TShape.le_trans hle hle')
  | forallE hb hb' hd hbody hle' => exact .forallE hb hb' hd hbody (TShape.le_trans hle hle')

theorem mono_l {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h : LE_InterpWith Const ρ₁ m e) : LE_InterpWith Const ρ₂ m e := by
  induction h generalizing ρ₂ with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar (TShape.le_trans hb (hρ _))
  | sort hb => exact .sort hb
  | const hc => exact .const hc
  | app _ _ hb ihf iha => exact .app (ihf hρ) (iha hρ) hb
  | lam _ hd _ hle iha ihb =>
    exact .lam (iha hρ) hd (fun x hx => ihb x hx (hρ.push (TShape.le_refl _))) hle
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    exact .forallE (ihb hρ) (ihb' hρ) hd
      (fun x hx => ihbody x hx (hρ.push (TShape.le_refl _))) hle

theorem mono_Const (hC : ∀ {m c ls}, Const m c ls → Const' m c ls)
    {ρ : Valuation} {m : TShape} {e : Expr}
    (h : LE_InterpWith Const ρ m e) : LE_InterpWith Const' ρ m e := by
  induction h with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar hb
  | sort hb => exact .sort hb
  | const hc => exact .const (hC hc)
  | app _ _ hb ihf iha => exact .app ihf iha hb
  | lam _ hd _ hle iha ihb => exact .lam iha hd ihb hle
  | forallE _ _ hd _ hle ihb ihb' ihbody => exact .forallE ihb ihb' hd ihbody hle

theorem bvar_iff {ρ : Valuation} {m : TShape} {i : Nat} :
    LE_InterpWith Const ρ m (.bvar i) ↔ m ≤ ρ i :=
  ⟨fun h => by cases h with | bot hb => exact TShape.le_trans hb (TShape.bot_le _) | bvar hb => exact hb,
   .bvar⟩

theorem sort_le {ρ : Valuation} {m : TShape} {l : VLevel}
    (h : LE_InterpWith Const ρ m (.sort l)) : m ≤ TShape.sort (vlevelNonZero l) := by
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | sort hb => exact hb

theorem const_bot {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    (hno : ∀ m', ¬ Const m' c ls) (h : LE_InterpWith Const ρ m (.const c ls)) :
    m ≤ TShape.bot := by
  cases h with
  | bot hb => exact hb
  | const hc => exact (hno m hc).elim

theorem appN_const_bot {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    (hno : ∀ m', ¬ Const m' c ls) (args : List Expr)
    (h : LE_InterpWith Const ρ m ((Expr.const c ls).appN args)) :
    m ≤ TShape.bot := by
  suffices ∀ (f : Expr) (xs : List Expr),
      (∀ {m'}, LE_InterpWith Const ρ m' f → m' ≤ TShape.bot) →
      ∀ {m'}, LE_InterpWith Const ρ m' (f.appN xs) → m' ≤ TShape.bot from
    this (.const c ls) args (fun hm => const_bot hno hm) h
  intro f xs
  induction xs generalizing f with
  | nil => intro hf _ hm; exact hf hm
  | cons x xs ih =>
    intro hf m' hm'
    refine ih (.app f x) (fun {m0} hm0 => ?_) hm'
    cases hm0 with
    | bot hb => exact hb
    | @app _ _ a _ _ _ hf0 _ hle =>
      have h1 := TShape.app_mono (hf hf0) (TShape.le_refl a)
      rw [TShape.app_bot_l] at h1
      exact TShape.le_trans hle h1

theorem proj_le {ρ : Valuation} {m : TShape} {tn : Name} {i : Nat} {e : Expr}
    (h : LE_InterpWith Const ρ m (.proj tn i e)) : m ≤ TShape.bot := by
  cases h with | bot hb => exact hb

theorem weakAt_iff {ρ ρ' : Valuation} {m : TShape} {e : Expr} {k : Nat}
    (hρ : ∀ i, ρ i = ρ' (Lean4Lean.liftVar 1 i k)) :
    LE_InterpWith Const ρ' m (e.liftN 1 k) ↔ LE_InterpWith Const ρ m e := by
  have hpush : ∀ {ρ₁ ρ₂ : Valuation} {x : TShape} {k : Nat},
      (∀ i, ρ₁ i = ρ₂ (Lean4Lean.liftVar 1 i k)) →
      ∀ i, (ρ₁.push x) i = (ρ₂.push x) (Lean4Lean.liftVar 1 i (k + 1)) := by
    intro ρ₁ ρ₂ x k hρ i
    cases i with
    | zero =>
      change x = (ρ₂.push x) (if 0 < k + 1 then 0 else 1 + 0)
      simp [Valuation.push]
    | succ j =>
      change ρ₁ j = (ρ₂.push x) (if j + 1 < k + 1 then j + 1 else 1 + (j + 1))
      by_cases hlt : j < k
      · have h1 : j + 1 < k + 1 := Nat.succ_lt_succ hlt
        simp only [h1, ite_true, Valuation.push]
        simpa [Lean4Lean.liftVar, hlt] using hρ j
      · have h1 : ¬ j + 1 < k + 1 := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        have hadd : 1 + (j + 1) = (1 + j) + 1 := by omega
        simp only [h1, ite_false, hadd, Valuation.push]
        simpa [Lean4Lean.liftVar, hlt] using hρ j
  constructor
  · intro h
    generalize heq : e.liftN 1 k = e' at h
    induction h generalizing e ρ k with
    | bot hb => exact .bot hb
    | bvar hb =>
      cases e with
      | bvar i => simp only [Expr.liftN] at heq; cases heq; exact .bvar (hρ i ▸ hb)
      | _ => cases heq
    | sort hb =>
      cases e with
      | sort _ => cases heq; exact .sort hb
      | _ => cases heq
    | const hc =>
      cases e with
      | const _ _ => cases heq; exact .const hc
      | _ => cases heq
    | app _ _ hb ihf iha =>
      cases e with
      | app F X => cases heq; exact .app (ihf hρ rfl) (iha hρ rfl) hb
      | _ => cases heq
    | lam _ hd _ hle iha ihb =>
      cases e with
      | lam A F => cases heq; exact .lam (iha hρ rfl) hd (fun x hx => ihb x hx (hpush hρ) rfl) hle
      | _ => cases heq
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      cases e with
      | forallE B F =>
        cases heq
        exact .forallE (ihb hρ rfl) (ihb' hρ rfl) hd (fun x hx => ihbody x hx (hpush hρ) rfl) hle
      | _ => cases heq
  · intro h
    induction h generalizing ρ' k with
    | bot hb => exact .bot hb
    | bvar hb => simp only [Expr.liftN]; exact .bvar (hρ _ ▸ hb)
    | sort hb => exact .sort hb
    | const hc => exact .const hc
    | app _ _ hb ihf iha => exact .app (ihf hρ) (iha hρ) hb
    | lam _ hd _ hle iha ihb =>
      exact .lam (iha hρ) hd (fun x hx => ihb x hx (hpush hρ)) hle
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      exact .forallE (ihb hρ) (ihb' hρ) hd (fun x hx => ihbody x hx (hpush hρ)) hle

theorem weak_iff {ρ : Valuation} {x m : TShape} {e : Expr} :
    LE_InterpWith Const (ρ.push x) m e.lift ↔ LE_InterpWith Const ρ m e :=
  weakAt_iff (k := 0) (fun i => by
    have h : Lean4Lean.liftVar 1 i 0 = i + 1 := by simp [Lean4Lean.liftVar, Nat.add_comm]
    rw [h]; rfl)

theorem weak {ρ : Valuation} {x m : TShape} {e : Expr} (h : LE_InterpWith Const ρ m e) :
    LE_InterpWith Const (ρ.push x) m e.lift := weak_iff.2 h

theorem closed_eq {ρ ρ' : Valuation} {m : TShape} {e : Expr} {k : Nat}
    (hc : e.ClosedN k) (hρ : ∀ i < k, ρ i = ρ' i)
    (h : LE_InterpWith Const ρ m e) : LE_InterpWith Const ρ' m e := by
  induction h generalizing ρ' k with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar ((hρ _ hc).symm ▸ hb)
  | sort hb => exact .sort hb
  | const hc' => exact .const hc'
  | app _ _ hb ihf iha => exact .app (ihf hc.1 hρ) (iha hc.2 hρ) hb
  | lam _ hd _ hle iha ihb =>
    refine .lam (iha hc.1 hρ) hd (fun x hx => ihb x hx hc.2 ?_) hle
    intro i hi; cases i with
    | zero => rfl
    | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    refine .forallE (ihb hc.1 hρ) (ihb' hc.1 hρ) hd (fun x hx => ihbody x hx hc.2 ?_) hle
    intro i hi; cases i with
    | zero => rfl
    | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)

theorem closed_iff {ρ ρ' : Valuation} {m : TShape} {e : Expr} (hc : e.ClosedN 0) :
    LE_InterpWith Const ρ m e ↔ LE_InterpWith Const ρ' m e :=
  ⟨closed_eq hc (fun _ h => absurd h (Nat.not_lt_zero _)),
   closed_eq hc (fun _ h => absurd h (Nat.not_lt_zero _))⟩

theorem subst_of (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ ρ' : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (hM : LE_InterpWith Const ρ' m M) (hσ : ∀ i, LE_InterpWith Const ρ (ρ' i) (σ i)) :
    LE_InterpWith Const ρ m (esubst σ M) := by
  induction hM generalizing ρ σ with
  | bot hb => exact .bot hb
  | bvar hb => exact (hσ _).mono hC hb
  | sort hb => exact .sort hb
  | const hc => exact .const hc
  | app _ _ hb ihf iha => exact .app (ihf hσ) (iha hσ) hb
  | lam _ hd _ hle iha ihb =>
    refine .lam (iha hσ) hd (fun x hx => ihb x hx ?_) hle
    intro i; cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    refine .forallE (ihb hσ) (ihb' hσ) hd (fun x hx => ihbody x hx ?_) hle
    intro i; cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak

theorem inst_of (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {a m : TShape} {F A : Expr}
    (hF : LE_InterpWith Const (ρ.push a) m F) (hA : LE_InterpWith Const ρ a A) :
    LE_InterpWith Const ρ m (F.inst A) := by
  rw [inst_eq_esubst, Subst.liftAt_zero]
  refine subst_of hC hF fun i => ?_
  cases i with
  | zero => exact hA
  | succ j => exact .bvar (TShape.le_refl _)

theorem forallE_single {ρ : Valuation} {n : Nat} {a x t : WShape n} {A B : Expr}
    (ha : LE_InterpWith Const ρ a.T A) (hx : x.HasType a)
    (ht : LE_InterpWith Const (ρ.push x.T) t.T B) :
    LE_InterpWith Const ρ (WShape.forallE a (WShapeFun.single x t)).T (.forallE A B) := by
  refine .forallE ha ha (WShape.HasDom.single hx) (fun z _ => ?_) (TShape.le_refl _)
  by_cases hxz : x ≤ z
  · rw [WShapeFun.app_single_ge hxz]
    exact ht.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hxz))
  · rw [WShapeFun.app_single_not_ge hxz]
    exact .bot (TShape.le_bot.2 rfl)

theorem forallE_shape_cases0 {ρ : Valuation} {B F : Expr} {a : WShape 0}
    (h : LE_InterpWith Const ρ a.T (.forallE B F)) : a = WShape.bot := by
  cases h with
  | bot hb => exact TShape.le_bot.1 hb
  | forallE _ _ _ _ hle =>
    rcases TShape.le_forallE_inv hle with hb | ⟨m, _, _, heq, _, _⟩
    · exact TShape.le_bot.1 hb
    · have h0 : (0 : Nat) = m + 1 := congrArg Sigma.fst heq
      cases h0

theorem forallE_shape_casesS {ρ : Valuation} {B F : Expr} {k : Nat} {a : WShape (k + 1)}
    (h : LE_InterpWith Const ρ a.T (.forallE B F)) (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ ∃ d f, a = WShape.forallE d f ∧ WShape.HasTypePi f d true := by
  cases h with
  | bot hb => exact Or.inl (TShape.le_bot.1 hb)
  | forallE _ _ _ _ hle =>
    rcases TShape.le_forallE_inv hle with hb | ⟨m, b', f', heq, _, _⟩
    · exact Or.inl (TShape.le_bot.1 hb)
    · have hkm : k = m := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hkm
      have haeq : a = WShape.forallE b' f' := eq_of_heq (Sigma.mk.inj heq).2
      subst haeq
      exact Or.inr ⟨b', f', rfl, Shape.HasType.forallE_sort_iff.1 ha⟩

theorem forallE_inv (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : LE_InterpWith Const ρ (WShape.forallE b f).T (.forallE B F)) :
    LE_InterpWith Const ρ b.T B ∧
    ∀ {X : Expr} {x : WShape n}, LE_InterpWith Const ρ x.T X →
      LE_InterpWith Const ρ (f.app x).T (F.inst X) := by
  cases h with
  | bot hb =>
    have hbot := TShape.le_bot.1 hb; cases hbot
  | @forallE _ n' b₁ b₁' f₁ _ _ _ hb₁ _ hd hbody hle =>
    rcases TShape.le_forallE_inv hle with hbot | ⟨m, b', f', heq, hble, hfle⟩
    · have := TShape.le_bot.1 hbot; cases this
    · have hm : n = m := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hm
      have hs : (WShape.forallE b f).1 = (WShape.forallE b' f').1 :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
      have hb_eq : b = b' := Subtype.ext (ShapeS.forallE.inj hs).1
      have hf_eq : f = f' := Subtype.ext (ShapeS.forallE.inj hs).2
      subst hb_eq; subst hf_eq
      refine ⟨hb₁.mono hC hble, fun {X} {x} hx => ?_⟩
      let k := max n n'
      have h1 : n ≤ k := Nat.le_max_left n n'
      have h2 : n' ≤ k := Nat.le_max_right n n'
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwx0 := (f.2.2 (x0, y0) hm0).1
      let x0w : WShape n := ⟨x0, hwx0⟩
      have hmem_lift : (x0.lift k, y0.lift k) ∈ (f.lift k h1).1 :=
        List.mem_map.2 ⟨(x0, y0), hm0, rfl⟩
      obtain ⟨x1, y1, hm1, hx1, hy1⟩ := ShapeFun.LE.iff.1 hfle (x0.lift k) (y0.lift k) hmem_lift
      obtain ⟨⟨ox1, oy1⟩, hom1, hpair1⟩ := List.mem_map.1 hm1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair1
      have hwox1 := (f₁.2.2 (ox1, oy1) hom1).1
      have hwoy1 := (f₁.2.2 (ox1, oy1) hom1).2
      let ox1w : WShape n' := ⟨ox1, hwox1⟩
      let oy1w : WShape n' := ⟨oy1, hwoy1⟩
      obtain ⟨xd, hxd_le, hxd_ty, hxd_app⟩ := hd.app_witness ox1w
      have hox1_le_x : ox1w.T ≤ x.T :=
        TShape.le_trans ((TShape.LE.def (x := ox1w.T) (y := x0w.T) h2 h1).2 hx1)
          (WShape.le_to_T (x := x0w) (y := x) hx0)
      have hxd_le_x : xd.T ≤ x.T :=
        TShape.le_trans (WShape.le_to_T hxd_le) hox1_le_x
      have hfx_le : (f.app x).T ≤ (f₁.app xd).T := by
        have h1' : (f.app x).T ≤ oy1w.T := by
          refine (TShape.LE.def h1 h2).2 ?_
          change (ShapeFun.app f.1 x.1).lift k ≤ oy1.lift k
          rw [heq0]; exact hy1
        have h2' : oy1w.T ≤ (f₁.app xd).T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := ox1w) (y := oy1w) hom1) hxd_app)
        exact TShape.le_trans h1' h2'
      exact inst_of hC ((hbody xd hxd_ty).mono hC hfx_le) (hx.mono hC hxd_le_x)

theorem forallE_inv' (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : LE_InterpWith Const ρ (WShape.forallE b f).T (.forallE B F)) :
    LE_InterpWith Const ρ b.T B ∧ ∀ x : WShape n, LE_InterpWith Const (ρ.push x.T) (f.app x).T F := by
  refine ⟨(h.forallE_inv hC).1, fun x => ?_⟩
  have h1 := ((h.weak (x := x.T)).forallE_inv hC).2 (X := .bvar 0) (x := x) (.bvar (TShape.le_refl _))
  have hinst : (F.liftN 1 1).inst (.bvar 0) = F := by
    rw [inst_eq_esubst, Subst.liftAt_zero, liftN_eq_esubst, esubst_comp]
    conv => rhs; rw [← esubst_id F]
    apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j =>
      have h1' : ¬ j + 1 < 1 := by omega
      simp only [Subst.liftAt, h1', ite_false, Nat.succ_sub_one, Subst.shift]
      rw [Expr.liftN_bvar]; simp only [Nat.not_lt_zero, ite_false]; rfl
  simpa [Expr.lift, hinst] using h1

theorem lam_inv (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F : Expr}
    (h : LE_InterpWith Const ρ (WShape.lam' f).T (.lam A F))
    {X : Expr} {x : WShape n} (hx : LE_InterpWith Const ρ x.T X) :
    LE_InterpWith Const ρ (f.app x).T (F.inst X) := by
  by_cases hnz : ShapeFun.NonZero f.1
  · cases h with
    | bot hb =>
      unfold WShape.lam' at hb; simp [hnz] at hb
      have := TShape.le_bot.1 hb; cases this
    | @lam _ n' a₁ f₁ _ _ _ _ hd hbody hle =>
      unfold WShape.lam' at hle; simp only [hnz, dite_true] at hle
      by_cases hnz1 : ShapeFun.NonZero f₁.1
      · simp only [hnz1, dite_true] at hle
        let k := max n n'
        have h1 : n ≤ k := Nat.le_max_left n n'
        have h2 : n' ≤ k := Nat.le_max_right n n'
        have hfle : f.lift k h1 ≤ f₁.lift k h2 := by
          have h := (TShape.LE.def (Nat.succ_le_succ h1) (Nat.succ_le_succ h2)).1 hle
          exact h
        obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
        have hwx0 := (f.2.2 (x0, y0) hm0).1
        let x0w : WShape n := ⟨x0, hwx0⟩
        have hmem_lift : (x0.lift k, y0.lift k) ∈ (f.lift k h1).1 :=
          List.mem_map.2 ⟨(x0, y0), hm0, rfl⟩
        obtain ⟨x1, y1, hm1, hx1, hy1⟩ := ShapeFun.LE.iff.1 hfle (x0.lift k) (y0.lift k) hmem_lift
        obtain ⟨⟨ox1, oy1⟩, hom1, hpair1⟩ := List.mem_map.1 hm1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair1
        have hwox1 := (f₁.2.2 (ox1, oy1) hom1).1
        have hwoy1 := (f₁.2.2 (ox1, oy1) hom1).2
        let ox1w : WShape n' := ⟨ox1, hwox1⟩
        let oy1w : WShape n' := ⟨oy1, hwoy1⟩
        obtain ⟨xd, hxd_le, hxd_ty, hxd_app⟩ := hd.app_witness ox1w
        have hox1_le_x : ox1w.T ≤ x.T :=
          TShape.le_trans ((TShape.LE.def (x := ox1w.T) (y := x0w.T) h2 h1).2 hx1)
            (WShape.le_to_T (x := x0w) (y := x) hx0)
        have hxd_le_x : xd.T ≤ x.T :=
          TShape.le_trans (WShape.le_to_T hxd_le) hox1_le_x
        have hfx_le : (f.app x).T ≤ (f₁.app xd).T := by
          have h1' : (f.app x).T ≤ oy1w.T := by
            refine (TShape.LE.def h1 h2).2 ?_
            change (ShapeFun.app f.1 x.1).lift k ≤ oy1.lift k
            rw [heq0]; exact hy1
          have h2' : oy1w.T ≤ (f₁.app xd).T :=
            WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := ox1w) (y := oy1w) hom1) hxd_app)
          exact TShape.le_trans h1' h2'
        exact inst_of hC ((hbody xd hxd_ty).mono hC hfx_le) (hx.mono hC hxd_le_x)
      · simp only [hnz1, dite_false] at hle
        have := (TShape.LE.def (Nat.succ_le_succ (Nat.le_max_left n n'))
          (Nat.succ_le_succ (Nat.le_max_right n n'))).1 hle
        dsimp only [WShape.T] at this
        rw [WShape.lift_bot] at this
        cases this
  · rw [WShapeFun.app_of_not_nonZero hnz x]
    exact .bot (TShape.le_bot.2 rfl)

theorem lam_inv' (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F : Expr}
    (h : LE_InterpWith Const ρ (WShape.lam' f).T (.lam A F)) (x : WShape n) :
    LE_InterpWith Const (ρ.push x.T) (f.app x).T F := by
  have h1 := (h.weak (x := x.T)).lam_inv hC (X := .bvar 0) (x := x) (.bvar (TShape.le_refl _))
  have hinst : (F.liftN 1 1).inst (.bvar 0) = F := by
    rw [inst_eq_esubst, Subst.liftAt_zero, liftN_eq_esubst, esubst_comp]
    conv => rhs; rw [← esubst_id F]
    apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j =>
      have h1' : ¬ j + 1 < 1 := by omega
      simp only [Subst.liftAt, h1', ite_false, Nat.succ_sub_one, Subst.shift]
      rw [Expr.liftN_bvar]; simp only [Nat.not_lt_zero, ite_false]; rfl
  simpa [Expr.lift, hinst] using h1

theorem isPiAt_forallE (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {d : Nat} {A B : Expr}
    (hB : ∀ {ρ' a'}, LE_InterpWith Const ρ' a' B → TShape.IsPiAt d a')
    {ρ : Valuation} {a : TShape} (h : LE_InterpWith Const ρ a (.forallE A B)) :
    TShape.IsPiAt (d + 1) a := by
  cases h with
  | bot hb => exact Or.inl hb
  | forallE _ _ hd hbody hle =>
    refine TShape.IsPiAt.mono_down hle (Or.inr ⟨_, _, _, rfl, fun x => ?_⟩)
    obtain ⟨x', _, hx'ty, hx'app⟩ := hd.app_witness x
    exact hB ((hbody x' hx'ty).mono hC (WShape.le_to_T hx'app))

theorem compat_join
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJoin : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
      ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls)
    {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : LE_InterpWith Const ρ₁ m₁ e) (h2 : LE_InterpWith Const ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, LE_InterpWith Const ρ₂ (TShape.join m₁ m₂ hc) e := by
  have mk : ∀ {x₁ x₂ u : TShape} {ρ : Valuation} {M : Expr},
      x₁ ≤ u → x₂ ≤ u → LE_InterpWith Const ρ u M →
      ∃ hc : x₁.Compat x₂, LE_InterpWith Const ρ (TShape.join x₁ x₂ hc) M := by
    intro x₁ x₂ u ρ M hx1 hx2 hu
    have hc : x₁.Compat x₂ := (TShape.compat_refl u).mono hx1 hx2
    exact ⟨hc, hu.mono hCMono (TShape.join_lub hc hx1 hx2)⟩
  have bot_r : ∀ {x₁ x₂ : TShape} {ρ' ρ : Valuation} {M : Expr},
      ρ'.LE ρ → LE_InterpWith Const ρ' x₁ M → x₂ ≤ TShape.bot →
      ∃ hc : x₁.Compat x₂, LE_InterpWith Const ρ (TShape.join x₁ x₂ hc) M :=
    fun hρ' hx1 hb2 => mk (TShape.le_refl _) (TShape.le_trans hb2 (TShape.bot_le _)) (hx1.mono_l hρ')
  induction h1 generalizing ρ₂ m₂ with
  | bot hb1 =>
    exact mk (TShape.le_trans hb1 (TShape.bot_le m₂)) (TShape.le_refl m₂) h2
  | bvar hb1 =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.bvar hb1) hb2
    | bvar hb2 => exact mk (TShape.le_trans hb1 (hρ _)) hb2 (.bvar (TShape.le_refl _))
  | sort hb1 =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.sort hb1) hb2
    | sort hb2 => exact mk hb1 hb2 (.sort (TShape.le_refl _))
  | const hc1 =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.const hc1) hb2
    | const hc2 =>
      obtain ⟨hc, hj | hj⟩ := hCJoin hc1 hc2
      · exact ⟨hc, .bot hj⟩
      · exact ⟨hc, .const hj⟩
  | app _ _ hb₁ ihf iha =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.app ‹_› ‹_› hb₁) hb2
    | app hf₂ ha₂ hb₂ =>
      obtain ⟨hcf, hfj⟩ := ihf hρ hf₂
      obtain ⟨hca, haj⟩ := iha hρ ha₂
      refine mk (TShape.le_trans hb₁ (TShape.app_mono (TShape.join_le_l hcf) (TShape.join_le_l hca)))
        (TShape.le_trans hb₂ (TShape.app_mono (TShape.join_le_r hcf) (TShape.join_le_r hca)))
        (.app hfj haj (TShape.le_refl _))
  | @lam _ n₁ a₁ f₁ m₁ A F ha₁ hd₁ hbody₁ hle₁ iha ihb =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.lam ha₁ hd₁ hbody₁ hle₁) hb2
    | @lam _ n₂ a₂ f₂ m₂ _ _ ha₂ hd₂ hbody₂ hle₂ =>
      obtain ⟨hca, haJ⟩ := iha hρ ha₂
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            LE_InterpWith Const (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT : x₁'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT : x₂'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihb x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le : y₁.T ≤ (f₁.app x₁').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le : y₂.T ≤ (f₂.app x₂').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcaW : (a₁.lift k le1).Compat (a₂.lift k le2) := (TShape.Compat.def le1 le2).1 hca
      let aJW : WShape k := (a₁.lift k le1).join (a₂.lift k le2) hcaW
      have hdJ : WShape.HasDom fJ aJW :=
        WShape.HasDom.join hcf hcaW ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType aJW → LE_InterpWith Const (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]
          rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by
              simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hCMono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.lam haJ hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_lam' le1]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_l hcf))
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_lam' le2]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_r hcf))
  | @forallE _ n₁ b₁ b₁' f₁ m₁ B F hb₁ hb₁' hd₁ hbody₁ hle₁ ihb ihb' ihbody =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.forallE hb₁ hb₁' hd₁ hbody₁ hle₁) hb2
    | @forallE _ n₂ b₂ b₂' f₂ m₂ _ _ hb₂ hb₂' hd₂ hbody₂ hle₂ =>
      obtain ⟨hcb, hbJ⟩ := ihb hρ hb₂
      obtain ⟨hcb', hb'J⟩ := ihb' hρ hb₂'
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            LE_InterpWith Const (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT : x₁'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT : x₂'.T ≤ TShape.join x₁.T x₂.T hcx :=
          TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihbody x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le : y₁.T ≤ (f₁.app x₁').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le : y₂.T ≤ (f₂.app x₂').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcbW : (b₁.lift k le1).Compat (b₂.lift k le2) := (TShape.Compat.def le1 le2).1 hcb
      have hcb'W : (b₁'.lift k le1).Compat (b₂'.lift k le2) := (TShape.Compat.def le1 le2).1 hcb'
      let bJW : WShape k := (b₁.lift k le1).join (b₂.lift k le2) hcbW
      let b'JW : WShape k := (b₁'.lift k le1).join (b₂'.lift k le2) hcb'W
      have hdJ : WShape.HasDom fJ b'JW :=
        WShape.HasDom.join hcf hcb'W ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType b'JW → LE_InterpWith Const (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        have hwox1 := (f₁.2.2 (ox₁, oy₁) hom₁).1; have hwoy1 := (f₁.2.2 (ox₁, oy₁) hom₁).2
        have hwox2 := (f₂.2.2 (ox₂, oy₂) hom₂).1; have hwoy2 := (f₂.2.2 (ox₂, oy₂) hom₂).2
        let ox1w : WShape n₁ := ⟨ox₁, hwox1⟩; let oy1w : WShape n₁ := ⟨oy₁, hwoy1⟩
        let ox2w : WShape n₂ := ⟨ox₂, hwox2⟩; let oy2w : WShape n₂ := ⟨oy₂, hwoy2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]
          rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by
              simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hCMono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.forallE hbJ hb'J hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_forallE le1]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_l hcbW, WShapeFun.join_le_l hcf⟩)
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_forallE le2]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_r hcbW, WShapeFun.join_le_r hcf⟩)

theorem subst_inv
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJ : ∀ {ρ m₁ m₂ e}, LE_InterpWith Const ρ m₁ e → LE_InterpWith Const ρ m₂ e →
      ∃ hc : m₁.Compat m₂, LE_InterpWith Const ρ (TShape.join m₁ m₂ hc) e)
    {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (h : LE_InterpWith Const ρ m (esubst σ M)) :
    ∃ ρ', LE_InterpWith Const ρ' m M ∧ ∀ i, LE_InterpWith Const ρ (ρ' i) (σ i) := by
  have bvarCase : ∀ {ρ : Valuation} {m : TShape} {j : Nat} {σ : Subst},
      LE_InterpWith Const ρ m (σ j) →
      ∃ ρ', LE_InterpWith Const ρ' m (.bvar j) ∧ ∀ i, LE_InterpWith Const ρ (ρ' i) (σ i) := by
    intro ρ m j σ hN
    refine ⟨fun k => if k = j then m else TShape.bot, .bvar (by simp [TShape.le_refl]), fun k => ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using hN
    · simp [hk]; exact .bot (TShape.le_refl _)
  generalize heq : esubst σ M = N at h
  induction h generalizing M σ with
  | bot hb => exact ⟨Valuation.nil, .bot hb, fun _ => .bot (TShape.le_refl _)⟩
  | bvar hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .bvar hb)
    | _ => cases heq
  | sort hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .sort hb)
    | sort _ => cases heq; exact ⟨Valuation.nil, .sort hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | const hc =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .const hc)
    | const _ _ => cases heq; exact ⟨Valuation.nil, .const hc, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | app hf ha hb ihf iha =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .app hf ha hb)
    | app F' X' =>
      cases heq
      obtain ⟨ρ₁, hF, hσ₁⟩ := ihf rfl
      obtain ⟨ρ₂, hX, hσ₂⟩ := iha rfl
      have hc : ρ₁.Compat ρ₂ := fun i => (hCJ (hσ₁ i) (hσ₂ i)).1
      refine ⟨ρ₁.join ρ₂ hc, .app (hF.mono_l (Valuation.join_le_l hc))
        (hX.mono_l (Valuation.join_le_r hc)) hb, fun i => (hCJ (hσ₁ i) (hσ₂ i)).2⟩
    | _ => cases heq
  | @lam ρ n a f m A F ha hd hbody hle iha ihb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .lam ha hd hbody hle)
    | lam A' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', LE_InterpWith Const ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, LE_InterpWith Const (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        have hwp := f.2.2 p hp
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihb x' hx'ty rfl
        have hple : p2w.T ≤ (f.app x').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hCMono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρA, hA', hσA⟩ := iha rfl
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', LE_InterpWith Const ρ' a.T A' ∧ (∀ i, LE_InterpWith Const ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              LE_InterpWith Const (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil => intro _; exact ⟨ρA, hA', hσA, fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          have hp0 : p ∈ f.1 := hsub p List.mem_cons_self
          obtain ⟨ρ₁, hFp, hσ₁⟩ := hpair p hp0
          obtain ⟨ρ₂, hA₂, hσ₂, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρ₁' : Valuation := fun i => ρ₁ (i + 1)
          have hσ₁' : ∀ i, LE_InterpWith Const ρ (ρ₁' i) (σ i) :=
            fun i => weak_iff.1 (hσ₁ (i + 1))
          have hc : ρ₁'.Compat ρ₂ := fun i => (hCJ (hσ₁' i) (hσ₂ i)).1
          refine ⟨ρ₁'.join ρ₂ hc, hA₂.mono_l (Valuation.join_le_r hc),
            fun i => (hCJ (hσ₁' i) (hσ₂ i)).2, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l ?_
            intro i; cases i with
            | zero =>
              have h0 := hσ₁ 0
              simp only [Subst.lift] at h0
              have hle : ρ₁ 0 ≤ _ := bvar_iff.1 h0
              exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hA', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .lam hA' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwx0 := (f.2.2 (x0, y0) hm0).1
      have hwy0 := (f.2.2 (x0, y0) hm0).2
      have hfx : f.app x = ⟨y0, hwy0⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, hwx0⟩) hx0))
    | _ => cases heq
  | @forallE ρ n b b' f m B F hb hb' hd hbody hle ihb ihb' ihbody =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .forallE hb hb' hd hbody hle)
    | forallE B' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', LE_InterpWith Const ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, LE_InterpWith Const (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        have hwp := f.2.2 p hp
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihbody x' hx'ty rfl
        have hple : p2w.T ≤ (f.app x').T :=
          WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hCMono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρ₁, hB₁, hσ₁⟩ := ihb rfl
      obtain ⟨ρ₂, hB₂, hσ₂⟩ := ihb' rfl
      have hc0 : ρ₁.Compat ρ₂ := fun i => (hCJ (hσ₁ i) (hσ₂ i)).1
      let ρ0 := ρ₁.join ρ₂ hc0
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', LE_InterpWith Const ρ' b.T B' ∧ LE_InterpWith Const ρ' b'.T B' ∧
            (∀ i, LE_InterpWith Const ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              LE_InterpWith Const (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil =>
          intro _
          exact ⟨ρ0, hB₁.mono_l (Valuation.join_le_l hc0), hB₂.mono_l (Valuation.join_le_r hc0),
            fun i => (hCJ (hσ₁ i) (hσ₂ i)).2, fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          have hp0 : p ∈ f.1 := hsub p List.mem_cons_self
          obtain ⟨ρp, hFp, hσp⟩ := hpair p hp0
          obtain ⟨ρr, hBr, hBr', hσr, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρp' : Valuation := fun i => ρp (i + 1)
          have hσp' : ∀ i, LE_InterpWith Const ρ (ρp' i) (σ i) :=
            fun i => weak_iff.1 (hσp (i + 1))
          have hc : ρp'.Compat ρr := fun i => (hCJ (hσp' i) (hσr i)).1
          refine ⟨ρp'.join ρr hc, hBr.mono_l (Valuation.join_le_r hc),
            hBr'.mono_l (Valuation.join_le_r hc), fun i => (hCJ (hσp' i) (hσr i)).2, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l ?_
            intro i; cases i with
            | zero =>
              have h0 := hσp 0
              simp only [Subst.lift] at h0
              have hle : ρp 0 ≤ _ := bvar_iff.1 h0
              exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hB', hB'', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .forallE hB' hB'' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hwx0 := (f.2.2 (x0, y0) hm0).1
      have hwy0 := (f.2.2 (x0, y0) hm0).2
      have hfx : f.app x = ⟨y0, hwy0⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, hwx0⟩) hx0))
    | _ => cases heq

theorem inst_iff
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJoin : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
      ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls)
    {ρ : Valuation} {m : TShape} {F A : Expr} :
    LE_InterpWith Const ρ m (F.inst A) ↔
      ∃ a, LE_InterpWith Const (ρ.push a) m F ∧ LE_InterpWith Const ρ a A := by
  constructor
  · intro h
    rw [inst_eq_esubst, Subst.liftAt_zero] at h
    obtain ⟨ρ', hF, hσ⟩ := subst_inv hCMono
      (fun h1 h2 => compat_join hCMono hCJoin (Valuation.LE.refl _) h1 h2) h
    refine ⟨ρ' 0, hF.mono_l ?_, hσ 0⟩
    intro i; cases i with
    | zero => exact TShape.le_refl _
    | succ j =>
      have hj := hσ (j + 1)
      simp only [Subst.cons, Subst.id] at hj
      have hle : ρ' (j + 1) ≤ ρ j := bvar_iff.1 hj
      exact hle
  · rintro ⟨a, hF, hA⟩
    exact inst_of hCMono hF hA

/-- Relational typing witness over `LE_InterpWith Const`. -/
def InterpTypedWith (Const : TShape → Name → List VLevel → Prop)
    (ρ : Valuation) (m : TShape) (M A : Expr) : Prop :=
  ∃ m' a, m ≤ m' ∧ LE_InterpWith Const ρ m' M ∧ LE_InterpWith Const ρ a A ∧ m'.HasType a

theorem InterpTypedWith.bot {ρ : Valuation} {m : TShape} {M A : Expr} (hb : m ≤ TShape.bot) :
    InterpTypedWith Const ρ m M A :=
  ⟨TShape.bot, TShape.bot, hb, .bot (TShape.le_refl _), .bot (TShape.le_refl _),
   TShape.HasType.bot_iff.2 (TShape.HasType.bot_iff.2 TShape.HasType.sort_type)⟩

theorem InterpTypedWith.mono {ρ : Valuation} {m₁ m₂ : TShape} {M A : Expr}
    (hle : m₁ ≤ m₂) (h : InterpTypedWith Const ρ m₂ M A) : InterpTypedWith Const ρ m₁ M A :=
  let ⟨m', a, hm', hm'M, haA, ht⟩ := h
  ⟨m', a, TShape.le_trans hle hm', hm'M, haA, ht⟩

theorem InterpTypedWith.hsort' {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, LE_InterpWith Const ρ a A → InterpTypedWith Const ρ a A (.sort u))
    {a : TShape} (h : LE_InterpWith Const ρ a A) :
    ∃ a', a ≤ a' ∧ LE_InterpWith Const ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)) := by
  obtain ⟨a', s, ha', ha'A, hs, ht⟩ := H h
  exact ⟨a', ha', ha'A, TShape.HasType.mono_r (sort_le hs) TShape.HasType.sort_type ht⟩

theorem InterpTypedWith.hsort {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, LE_InterpWith Const ρ a A → InterpTypedWith Const ρ a A (.sort u))
    {a : TShape} (h : LE_InterpWith Const ρ a A) :
    ∃ a', a ≤ a' ∧ LE_InterpWith Const ρ a' A ∧ a'.HasType TShape.type := by
  obtain ⟨a', h1, h2, h3⟩ := InterpTypedWith.hsort' H h
  exact ⟨a', h1, h2, h3.toType⟩

/-- Context-fitting predicate over `LE_InterpWith Const`. -/
inductive FitsWith (Const : TShape → Name → List VLevel → Prop) : List LocalDecl → Valuation → Prop where
  | nil : FitsWith Const [] Valuation.nil
  | cdecl {Γ : List LocalDecl} {ρ : Valuation} {A : Expr} {a x : TShape} :
      FitsWith Const Γ ρ →
      LE_InterpWith Const ρ a (stripExpr Γ A) →
      x.HasType a →
      FitsWith Const (.cdecl A :: Γ) (ρ.push x)
  | ldecl {Γ : List LocalDecl} {ρ : Valuation} {A v : Expr} :
      FitsWith Const Γ ρ →
      (∀ {m}, LE_InterpWith Const ρ m (stripExpr Γ v) →
        InterpTypedWith Const ρ m (stripExpr Γ v) (stripExpr Γ A)) →
      FitsWith Const (.ldecl A v :: Γ) ρ

theorem FitsWith.bvar {Γ : List LocalDecl} {ρ : Valuation} (W : FitsWith Const Γ ρ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) {m : TShape}
    (hm : LE_InterpWith Const ρ m (stripExpr Γ (.bvar i))) :
    InterpTypedWith Const ρ m (stripExpr Γ (.bvar i)) (stripExpr Γ A) := by
  induction W generalizing i A m with
  | nil => cases h
  | @cdecl Γ ρ B a x _ ha hx ih =>
    cases h with
    | zeroC =>
      rw [stripExpr_bvar_zero_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      exact ⟨x, a, bvar_iff.1 hm, .bvar (TShape.le_refl _), ha.weak, hx⟩
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      obtain ⟨m', b, hm', hm'i, hb, ht⟩ := ih h' (weak_iff.1 hm)
      exact ⟨m', b, hm', hm'i.weak, hb.weak, ht⟩
  | @ldecl Γ ρ B v _ hv ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_bvar_zero_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact hv hm
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact ih h' hm

/-- Soundness of application for arbitrary `LE_InterpWith Const`. -/
theorem sound_app (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {m : TShape} {F X A B : Expr}
    (H1 : ∀ {m}, LE_InterpWith Const ρ m F → InterpTypedWith Const ρ m F (.forallE A B))
    (h1 : LE_InterpWith Const ρ m (.app F X)) :
    InterpTypedWith Const ρ m (.app F X) (B.inst X) := by
  by_cases hm : m ≤ TShape.bot
  · exact InterpTypedWith.bot hm
  cases h1 with
  | bot hb => exact InterpTypedWith.bot hb
  | @app _ f a _ _ _ hf ha hle =>
    obtain ⟨f', s', hff', hf', hs', htf'⟩ := H1 hf
    have hf'_nbot : ¬ f' ≤ TShape.bot := fun hb => by
      have h1' : TShape.app f a ≤ TShape.bot := by
        have := TShape.app_mono (TShape.le_trans hff' hb) (TShape.le_refl a)
        rwa [TShape.app_bot_l] at this
      exact hm (TShape.le_trans hle h1')
    have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_nbot (htf'.bot_r hb)
    cases hs' with
    | bot hb => exact absurd hb hs'_nbot
    | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hsle =>
      rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
      · exact absurd hsb hs'_nbot
      · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
        · exact absurd hfb hf'_nbot
        · let K := max n_g n_s
          let L := max K a.1
          have hKL : K ≤ L := Nat.le_max_left K a.1
          have haL : a.1 ≤ L := Nat.le_max_right K a.1
          have hng : n_g ≤ L := Nat.le_trans (Nat.le_max_left n_g n_s) hKL
          have hns : n_s ≤ L := Nat.le_trans (Nat.le_max_right n_g n_s) hKL
          have hlamL : WShape.HasTypeLam (g.lift L hng) (b_s.lift L hns) (f_s.lift L hns) := by
            have h := (Shape.HasType.lift_iff (n := K + 1) (m := L + 1)
              (x := ShapeS.lam (g.lift K (Nat.le_max_left n_g n_s)).1)
              (a := ShapeS.forallE (b_s.lift K (Nat.le_max_right n_g n_s)).1
                (f_s.lift K (Nat.le_max_right n_g n_s)).1)
              (Nat.succ_le_succ hKL)).2 (Shape.HasType.lam_forallE_iff.2 hlam)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgL : ShapeFun.lift (Shape.lift L) (g.lift K (Nat.le_max_left n_g n_s)).1 =
                (g.lift L hng).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left n_g n_s) hKL)
            have hbL : (b_s.lift K (Nat.le_max_right n_g n_s)).1.lift L =
                (b_s.lift L hns).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right n_g n_s) hKL)
            have hfL : ShapeFun.lift (Shape.lift L) (f_s.lift K (Nat.le_max_right n_g n_s)).1 =
                (f_s.lift L hns).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right n_g n_s) hKL)
            rwa [hgL, hbL, hfL] at h'
          let aL : WShape L := a.2.lift L haL
          have happ_eqv := TShape.app_lam_eqv (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) aL
          have hglift : (WShape.lam g hnz).T ≤ (WShape.lam (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz)).T ∧
              (WShape.lam (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz)).T ≤ (WShape.lam g hnz).T :=
            TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
          have hm_le : m ≤ ((g.lift L hng).app aL).T :=
            TShape.le_trans hle
              (TShape.le_trans (TShape.app_mono (TShape.le_trans hff' hglift.1) (TShape.lift_eqv haL).1)
                happ_eqv.1)
          have hm'_app : LE_InterpWith Const ρ ((g.lift L hng).app aL).T (.app F X) :=
            .app hf' ha
              (TShape.le_trans happ_eqv.2 (TShape.app_mono hglift.2 (TShape.lift_eqv haL).2))
          have hs'_L : LE_InterpWith Const ρ (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T (.forallE A B) := by
            have hs_orig : LE_InterpWith Const ρ (WShape.forallE b_s f_s).T (.forallE A B) :=
              .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
            have hle_L : (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T ≤ (WShape.forallE b_s f_s).T := by
              rw [← WShape.lift_forallE hns]
              exact (TShape.lift_eqv (Nat.succ_le_succ hns)).2
            exact hs_orig.mono hC hle_L
          have ha_out : LE_InterpWith Const ρ ((f_s.lift L hns).app aL).T (B.inst X) :=
            (hs'_L.forallE_inv hC).2 (ha.mono hC (TShape.lift_eqv haL).2)
          exact ⟨((g.lift L hng).app aL).T, ((f_s.lift L hns).app aL).T,
            hm_le, hm'_app, ha_out, TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlamL aL)⟩

/-- One-direction beta soundness for arbitrary `LE_InterpWith Const`. -/
theorem app_lam_le (hC : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    {ρ : Valuation} {m : TShape} {A F X : Expr}
    (h : LE_InterpWith Const ρ m (.app (.lam A F) X)) : LE_InterpWith Const ρ m (F.inst X) := by
  cases h with
  | bot hb => exact .bot hb
  | @app _ f a _ _ _ hf ha hle =>
    cases hf with
    | bot hb =>
      refine .bot (TShape.le_trans hle ?_)
      have h1 := TShape.app_mono hb (TShape.le_refl a)
      rwa [TShape.app_bot_l] at h1
    | @lam _ n a_d g _ _ _ ha_d hd hbody hf_le =>
      let k := max n a.1
      have hn : n ≤ k := Nat.le_max_left n a.1
      have ha_k : a.1 ≤ k := Nat.le_max_right n a.1
      have hf_orig : LE_InterpWith Const ρ (WShape.lam' g).T (.lam A F) :=
        .lam ha_d hd hbody (TShape.le_refl _)
      have hf_k : LE_InterpWith Const ρ (WShape.lam' (g.lift k hn)).T (.lam A F) := by
        refine hf_orig.mono hC ?_
        rw [← WShape.lift_lam' hn]
        exact (TShape.lift_eqv (Nat.succ_le_succ hn)).2
      have hinst := hf_k.lam_inv hC (ha.mono hC (TShape.lift_eqv ha_k).2)
      have hm_le : m ≤ ((g.lift k hn).app (a.2.lift k ha_k)).T := by
        have hlift_lam : (WShape.lam' g).T ≤ (WShape.lam' (g.lift k hn)).T := by
          rw [← WShape.lift_lam' hn]
          exact (TShape.lift_eqv (Nat.succ_le_succ hn)).1
        exact TShape.le_trans hle
          (TShape.le_trans (TShape.app_mono (TShape.le_trans hf_le hlift_lam) (TShape.lift_eqv ha_k).1)
            (TShape.app_lam' (g.lift k hn) (a.2.lift k ha_k)).1)
      exact hinst.mono hC hm_le

/-- Soundness of lambda abstraction for arbitrary `LE_InterpWith Const`. -/
theorem sound_lam
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJoin : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
      ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls)
    {ρ : Valuation} {m : TShape} {A F B : Expr}
    (H2 : ∀ {a x : TShape}, LE_InterpWith Const ρ a A → x.HasType a →
      ∀ {e : TShape}, LE_InterpWith Const (ρ.push x) e F → InterpTypedWith Const (ρ.push x) e F B)
    (h1 : LE_InterpWith Const ρ m (.lam A F)) :
    InterpTypedWith Const ρ m (.lam A F) (.forallE A B) := by
  have hCJ := fun {ρ' m₁ m₂ e} (x₁ : LE_InterpWith Const ρ' m₁ e) (x₂ : LE_InterpWith Const ρ' m₂ e) =>
    compat_join hCMono hCJoin (Valuation.LE.refl ρ') x₁ x₂
  by_cases hm : m ≤ TShape.bot
  · exact InterpTypedWith.bot hm
  cases h1 with
  | bot hb => exact InterpTypedWith.bot hb
  | @lam _ n a f _ _ _ ha hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' b : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (a.lift k (Nat.le_trans hnn' hnk)) ∧
            WShape.HasDom b (a.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              LE_InterpWith Const (ρ.push x.T) (f'.app x).T F) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              LE_InterpWith Const (ρ.push x.T) (b.app x).T B) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (b.app x)) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have haK : (a.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType
          rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot haK, WShape.HasDom.bot haK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by
            rw [WShapeFun.bot_app]
            exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        have hwp := f.2.2 p hp_mem
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨k₁, hnk1, H1⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨e', b', hle_e, he', hb', heb'⟩ := H2 ha (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        let m' := max e'.1 b'.1
        refine ⟨max k₁ m', Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ m') hk
        have hmk : m' ≤ k := Nat.le_trans (Nat.le_max_right k₁ m') hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        have hek : e'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hmk
        have hbk : b'.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hmk
        obtain ⟨f₁, b₁, hsing₁, hd1₁, hd2₁, hi1₁, hi2₁, hi3₁⟩ := H1 k hk1
        let x'k : WShape k := x'.lift k hnk
        let e'k : WShape k := e'.2.lift k hek
        let b'k : WShape k := b'.2.lift k hbk
        let sf : WShapeFun k := WShapeFun.single x'k e'k
        let sb : WShapeFun k := WShapeFun.single x'k b'k
        have hi1_any : ∀ z : WShape k, LE_InterpWith Const (ρ.push z.T) (f₁.app z).T F := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          exact ((hi1₁ z' hz'ty).mono hCMono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have hi2_any : ∀ z : WShape k, LE_InterpWith Const (ρ.push z.T) (b₁.app z).T B := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd2₁.app_witness z
          exact ((hi2₁ z' hz'ty).mono hCMono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have he'_at : LE_InterpWith Const (ρ.push x'k.T) e'k.T F :=
          (he'.mono hCMono (TShape.lift_eqv hek).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hb'_at : LE_InterpWith Const (ρ.push x'k.T) b'k.T B :=
          (hb'.mono hCMono (TShape.lift_eqv hbk).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := (hCJ (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))).1
          have hcW : (f₁.app z).Compat e'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this
            rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        have hcb : b₁.Compat sb := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := (hCJ (hi2_any z)
            (hb'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))).1
          have hcW : (b₁.app z).Compat b'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this
            rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (b₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, b₁.join sb hcb, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            have hle_x : x'k ≤ p1w.lift k hnk := (WShape.lift_le_lift hnk).2 hx'le
            rw [WShapeFun.app_single_ge hle_x]
            have hp2_le : p2w.T ≤ e' :=
              TShape.le_trans (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hek).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · exact WShape.HasDom.join_self hcb hd2₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : LE_InterpWith Const (ρ.push x.T) (sf.app x).T F := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']
              exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          obtain ⟨hcxT, hJ⟩ := hCJ (hi1_any x) hsf
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact hJ.mono hCMono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x _
          have hsb : LE_InterpWith Const (ρ.push x.T) (sb.app x).T B := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact hb'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']
              exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcb x
          have hcx := WShapeFun.app_compat hcb x
          obtain ⟨hcxT, hJ⟩ := hCJ (hi2_any x) hsb
          have hjeq : ((b₁.app x).join (sb.app x) hcx).T ≤ TShape.join (b₁.app x).T (sb.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact hJ.mono hCMono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x hx
          have ht1 := hi3₁ x hx
          have ht2 : (sf.app x).HasType (sb.app x) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle', WShapeFun.app_single_ge hle']
              exact (TShape.HasType.def hek hbk).1 heb'
            · rw [WShapeFun.app_single_not_ge hle', WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)
          have hcfx := WShapeFun.app_compat hcf x
          have hcbx := WShapeFun.app_compat hcb x
          have hJ_ty : ((f₁.app x).join (sf.app x) hcfx).HasType ((b₁.app x).join (sb.app x) hcbx) :=
            WShape.HasType.join hcfx hcbx ht1 ht2
          have hf_eqv1 : ((f₁.join sf hcf).app x) ≤ (f₁.app x).join (sf.app x) hcfx :=
            WShapeFun.app_join_le hcf x
          have hf_eqv2 : (f₁.app x).join (sf.app x) hcfx ≤ ((f₁.join sf hcf).app x) :=
            WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
              (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          have hb_le : (b₁.app x).join (sb.app x) hcbx ≤ (b₁.join sb hcb).app x :=
            WShape.join_lub hcbx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcb) x)
              (WShapeFun.app_mono_l (WShapeFun.join_le_r hcb) x)
          have hb_ge : (b₁.join sb hcb).app x ≤ (b₁.app x).join (sb.app x) hcbx :=
            WShapeFun.app_join_le hcb x
          have hb_istype : ((b₁.join sb hcb).app x).HasType WShape.type :=
            Shape.HasType.mono_equiv ((b₁.app x).join (sb.app x) hcbx).2 ((b₁.join sb hcb).app x).2
              Shape.WF.sort hb_le hb_ge hJ_ty.isType
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            ((b₁.join sb hcb).app x).2 hf_eqv2 hf_eqv1
            (WShape.HasType.mono_r hb_le hb_istype hJ_ty)
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    obtain ⟨f', b, hsing, hd1, hd2, hi1, hi2, hi3⟩ := H n' (Nat.le_refl n')
    have ha' : LE_InterpWith Const ρ (a.lift n' hnn').T A := ha.mono hCMono (TShape.lift_eqv hnn').2
    have hfl_le : f.lift n' hnn' ≤ f' := by
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f.2.2 (ox, oy) hom
      let oxw : WShape n := ⟨ox, hwo.1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift n' hnn').2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    refine ⟨(WShape.lam' f').T, (WShape.forallE (a.lift n' hnn') b).T, ?_,
      .lam ha' hd1 hi1 (TShape.le_refl _),
      .forallE ha' ha' hd2 hi2 (TShape.le_refl _),
      TShape.HasType.T_iff.2 (WShape.HasType.lam'_of_hasTypeLam (WShape.HasTypeLam.of_forall hd1 hd2 hi3))⟩
    refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnn')).1 ?_)
    rw [WShape.lift_lam' hnn']
    exact WShape.le_to_T (WShape.lam'_le_lam' hfl_le)

/-- Soundness of dependent product formation for arbitrary `LE_InterpWith Const`. -/
theorem sound_forallE
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJoin : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
      ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls)
    {ρ : Valuation} {m : TShape} {A B : Expr} {u v : VLevel}
    (H1 : ∀ {a : TShape}, LE_InterpWith Const ρ a A →
      ∃ a', a ≤ a' ∧ LE_InterpWith Const ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)))
    (H2 : ∀ {a x : TShape}, LE_InterpWith Const ρ a A → x.HasType a →
      ∀ {e : TShape}, LE_InterpWith Const (ρ.push x) e B → InterpTypedWith Const (ρ.push x) e B (.sort v))
    (h1 : LE_InterpWith Const ρ m (.forallE A B)) :
    InterpTypedWith Const ρ m (.forallE A B) (.sort (.imax u v)) := by
  have hCJ := fun {ρ' m₁ m₂ e} (x₁ : LE_InterpWith Const ρ' m₁ e) (x₂ : LE_InterpWith Const ρ' m₂ e) =>
    compat_join hCMono hCJoin (Valuation.LE.refl ρ') x₁ x₂
  by_cases hm : m ≤ TShape.bot
  · exact InterpTypedWith.bot hm
  cases h1 with
  | bot hb => exact InterpTypedWith.bot hb
  | @forallE _ n b₀ b f _ _ _ hb₀ hb hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (b.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              LE_InterpWith Const (ρ.push x.T) (f'.app x).T B) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (WShape.sort (vlevelNonZero v))) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have hbK : (b.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType
          rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot hbK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by rw [WShapeFun.bot_app]; exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        have hwp := f.2.2 p hp_mem
        let p1w : WShape n := ⟨p.1, hwp.1⟩
        let p2w : WShape n := ⟨p.2, hwp.2⟩
        obtain ⟨k₁, hnk1, H1'⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨f'x, s', hle_e, he', hs', hty'⟩ := H2 hb (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        have hf'x_ty : f'x.HasType (TShape.sort (vlevelNonZero v)) :=
          TShape.HasType.mono_r (sort_le hs') TShape.HasType.sort_type hty'
        refine ⟨max k₁ f'x.1, Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ f'x.1) hk
        have hfk : f'x.1 ≤ k := Nat.le_trans (Nat.le_max_right k₁ f'x.1) hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        obtain ⟨f₁, hsing₁, hd1₁, hi1₁, hi2₁⟩ := H1' k hk1
        let x'k : WShape k := x'.lift k hnk
        let f'k : WShape k := f'x.2.lift k hfk
        let sf : WShapeFun k := WShapeFun.single x'k f'k
        have hi1_any : ∀ z : WShape k, LE_InterpWith Const (ρ.push z.T) (f₁.app z).T B := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          exact ((hi1₁ z' hz'ty).mono hCMono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have he'_at : LE_InterpWith Const (ρ.push x'k.T) f'k.T B :=
          (he'.mono hCMono (TShape.lift_eqv hfk).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := (hCJ (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))).1
          have hcW : (f₁.app z).Compat f'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this
            rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            have hle_x : x'k ≤ p1w.lift k hnk := (WShape.lift_le_lift hnk).2 hx'le
            rw [WShapeFun.app_single_ge hle_x]
            have hp2_le : p2w.T ≤ f'x :=
              TShape.le_trans (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hfk).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : LE_InterpWith Const (ρ.push x.T) (sf.app x).T B := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']
              exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          obtain ⟨hcxT, hJ⟩ := hCJ (hi1_any x) hsf
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact hJ.mono hCMono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x hx
          have ht1 := hi2₁ x hx
          have ht2 : (sf.app x).HasType (WShape.sort (vlevelNonZero v)) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              have h := (TShape.HasType.def hfk (Nat.zero_le k)).1 hf'x_ty
              dsimp only [TShape.sort] at h; rwa [WShape.lift_sort] at h
            · rw [WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type
          have hcfx := WShapeFun.app_compat hcf x
          have hJ_ty : ((f₁.app x).join (sf.app x) hcfx).HasType (WShape.sort (vlevelNonZero v)) := by
            have h := WShape.HasType.join hcfx (WShape.compat_refl (WShape.sort (vlevelNonZero v))) ht1 ht2
            have hjs : WShape.join (n := k) (WShape.sort (vlevelNonZero v)) (WShape.sort (vlevelNonZero v))
                (WShape.compat_refl _) = WShape.sort (vlevelNonZero v) :=
              Subtype.ext (Shape.join_sort (vlevelNonZero v))
            rwa [hjs] at h
          have hf_eqv1 : ((f₁.join sf hcf).app x) ≤ (f₁.app x).join (sf.app x) hcfx :=
            WShapeFun.app_join_le hcf x
          have hf_eqv2 : (f₁.app x).join (sf.app x) hcfx ≤ ((f₁.join sf hcf).app x) :=
            WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
              (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            Shape.WF.sort hf_eqv2 hf_eqv1 hJ_ty
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    obtain ⟨f', hsing, hd1, hi1, hi2⟩ := H n' (Nat.le_refl n')
    obtain ⟨hc_b, hbJ⟩ := hCJ hb₀ hb
    obtain ⟨b₂, hb2_le, hb2_A, hb2_ty⟩ := H1 hbJ
    let k := max n' b₂.1
    have hn'k : n' ≤ k := Nat.le_max_left n' b₂.1
    have hb2k : b₂.1 ≤ k := Nat.le_max_right n' b₂.1
    have hnk : n ≤ k := Nat.le_trans hnn' hn'k
    let b₂k : WShape k := b₂.2.lift k hb2k
    let f'k : WShapeFun k := f'.lift k hn'k
    have hbk_le : b.lift k hnk ≤ b₂k :=
      (TShape.LE.def hnk hb2k).1 (TShape.le_trans (TShape.join_le_r hc_b) hb2_le)
    have hb0k_le : b₀.lift k hnk ≤ b₂k :=
      (TShape.LE.def hnk hb2k).1 (TShape.le_trans (TShape.join_le_l hc_b) hb2_le)
    have hb2k_ty : b₂k.HasType WShape.type := by
      have h := (TShape.HasType.def hb2k (Nat.zero_le k)).1 hb2_ty.toType
      dsimp only [TShape.type, TShape.sort] at h; rwa [WShape.lift_sort] at h
    have hd1k : WShape.HasDom f'k (b.lift k hnk) := by
      have h := (WShape.HasDom.lift_iff hn'k).2 hd1
      rwa [WShape.lift_lift] at h
    have hfl_le : f.lift k hnk ≤ f'k := by
      rw [← WShapeFun.lift_lift hnn' hn'k]
      refine (WShapeFun.lift_le_lift hn'k).2 ?_
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f.2.2 (ox, oy) hom
      let oxw : WShape n := ⟨ox, hwo.1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift n' hnn').2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    have hpi_k : WShape.HasTypePi f'k b₂k (vlevelNonZero v) := by
      refine ⟨hd1k.mono_r hbk_le hb2k_ty, fun x y hxy => ?_⟩
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f'.2.2 (ox, oy) hom
      let oxw : WShape n' := ⟨ox, hwo.1⟩
      let oyw : WShape n' := ⟨oy, hwo.2⟩
      obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd1.app_witness oxw
      have hy_eqv1 : (f'.app x').1 ≤ oy :=
        Shape.le_trans (f'.app_mono_r hx'le) (f'.2.app_le_of_mem hom)
      have hy_eqv2 : oy ≤ (f'.app x').1 :=
        Shape.le_trans (f'.2.app_of_mem hom) hx'app
      have hoy_ty : oyw.HasType (WShape.sort (vlevelNonZero v)) :=
        Shape.HasType.mono_equiv (f'.app x').2 oyw.2 Shape.WF.sort hy_eqv1 hy_eqv2 (hi2 x' hx'ty)
      have hl := (WShape.HasType.lift_iff hn'k).2 hoy_ty
      rwa [WShape.lift_sort] at hl
    refine ⟨(WShape.forallE b₂k f'k).T, TShape.sort (vlevelNonZero (.imax u v)), ?_, ?_,
      .sort (TShape.le_refl _), ?_⟩
    · refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnk)).1 ?_)
      rw [WShape.lift_forallE hnk]
      exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨hb0k_le, hfl_le⟩)
    · refine .forallE (hb2_A.mono hCMono (TShape.lift_eqv hb2k).2) (hb.mono hCMono (TShape.lift_eqv hnk).2) hd1k
        (fun x _ => ?_) (TShape.le_refl _)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'k.2.app_spec x.2
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hwo := f'.2.2 (ox, oy) hom
      let oxw : WShape n' := ⟨ox, hwo.1⟩
      let oyw : WShape n' := ⟨oy, hwo.2⟩
      obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd1.app_witness oxw
      have hfx : f'k.app x = oyw.lift k hn'k := Subtype.ext heq0
      rw [hfx]
      have hoy_le : (oyw.lift k hn'k).T ≤ (f'.app x').T :=
        TShape.le_trans (TShape.lift_eqv hn'k).2
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom) hx'app))
      have hx'_le : x'.T ≤ x.T :=
        TShape.le_trans (WShape.le_to_T hx'le)
          ((TShape.LE.def hn'k (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx0))
      exact ((hi1 x' hx'ty).mono hCMono hoy_le).mono_l ((Valuation.LE.refl ρ).push hx'_le)
    · rw [vlevelNonZero_imax]
      refine (TShape.HasType.def (Nat.le_refl (k + 1)) (Nat.zero_le (k + 1))).2 ?_
      dsimp only [WShape.T, TShape.sort]
      rw [WShape.lift_self, WShape.lift_sort]
      exact Shape.HasType.forallE_sort_iff.2 hpi_k

end LE_InterpWith

end Mettapedia.Languages.Lean.Spec.NatShapeLattice
