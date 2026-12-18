module

public import Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness
public import Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness

/-!
# Unified As-Written `Spec.Expr` Soundness (`letE` + `.proj` + `.lit`) for Byte-Certified `proj.mm0`

Closes the projection-route as-written soundness obligation by unifying all three extended Lean
surface features — `letE`, `.proj`, and `.lit (.natVal n)` — inside **one single relation**
`SpecAsWrittenTr` over raw as-written `Spec.Expr` (preserving `.letE`, `.proj`, and `.lit (.natVal n)`
verbatim prior to literal expansion and zeta reduction) and connecting it end-to-end to shipped
`.mmb` replay over byte-certified `proj.mm0` (including `0x0E` local theorems via
`ProofEncoding.readExport_derives_with_sorts`).

## Main Theorems

1. **`natBlock_infos_mem` & `natLiteralsReady_of_admittedNatBlock`**:
   Whenever an admitted `Nat` inductive block (`blk.isNatInductBlock = true`,
   `exportMatchesVInduct blk v = true`) appears in `hist`, `NatLiteralsReady (specEnvOfProjHistory hist) .safe`
   holds as a theorem — no unproved literal readiness assumption is needed.
2. **`SpecAsWrittenTr` + `specAsWrittenTr_of_letObligations_and_natReady` + `SpecAsWrittenTr.deterministic` +
   `SpecAsWrittenTr.allLetObligations_typed`**:
   A single inductive relation over as-written `Spec.Expr` covering `bvar`, `sort`, `const`, `app`,
   `lam`, `forallE`, `letE` (requiring `Spec.TypedHasType true .strictNeverZero` on each binding value
   in its binder context), `.proj`, and `.lit (.natVal n)` (requiring `NatLiteralsReady`,
   `n ≤ natLitUnaryBound`, and `Spec.TypedDefEq true .strictNeverZero ... (.lit (.natVal n)) (natLitSpecExpr n) Nat`).
3. **`shipped_mmb_replay_proj_asWritten_trust_theorem`**:
   Composes `ProjSpecTables.leanProjTheory_verified`, `ProofEncoding.readExport?` (supporting both
   plain and `0x0E`-compressed `.mmb` binaries), `ProjStatement.checkProjDeclWorldFacts`,
   `ProjLetSoundness.shipped_mmb_replay_proj_let_trust_theorem`, and `natLiteralsReady_of_admittedNatBlock`
   to establish `AsWrittenProjDeclValid` (unified `SpecAsWrittenTr` on raw as-written type/value
   together with `Spec.TypedHasType true .strictNeverZero` on the lowered formation and value).
4. **Positive and Negative Controls** (all proved in Lean with standard axioms only):
   - `positive_control_let_proj_natLit`: `let p : ProdNat := ProdNat.mk 1 2; p.1` satisfies BOTH
     `SpecAsWrittenTr` AND direct `Spec.TypedDefEq true .strictNeverZero ... e_asWritten (natLitSpecExpr 2) Nat`.
   - `negative_control_illTyped_unused_let`: an ill-typed unused `let` cannot satisfy `SpecAsWrittenTr`.
   - `negative_control_natLit_without_prelude_nat`: `.lit (.natVal 0)` cannot satisfy `SpecAsWrittenTr`
     when `Nat` is missing or declared as an axiom.
   - `negative_control_natLit_above_bound`: `.lit (.natVal 65)` cannot satisfy `SpecAsWrittenTr`.
   - `negative_control_forged_natLit_mismatch`: a proof for literal `3` cannot satisfy `SpecAsWrittenTr` for `2`.
   - `negative_control_prop_proj_refused`: projecting a `Type` field out of a `Prop` structure fails
     `projFieldAllowed .strictNeverZero`.

## Explicit Trust Boundaries

1. **Stock `mm0-c` C code boundary**: these Lean theorems verify the formalized MM0 kernel
   (`Kernel.Derives`, `ProofWitness.check`) and formalized MMB proof machine (`ProofEncoding.readExport?`,
   `FastVerify.verifyExportFast`). They do not verify stock `mm0-c`'s C source code.
2. **Model boundary**: replaying verified `.mmb` claims certifies `Spec.TypedDefEq true .strictNeverZero`
   and `SpecAsWrittenTr` without constructing a set-theoretic model.
3. **Inversion boundary**: `SpecAsWrittenTr` certifies every `letE` binding and every `.lit (.natVal n)`
   inside `Spec.TypedDefEq true .strictNeverZero` and certifies the lowered declaration inside
   `Spec.TypedDefEq true .strictNeverZero`; lifting an arbitrary lowered `Spec.TypedDefEq` derivation back
   to `Spec.TypedDefEq ... e_asWritten e_lowered T` for general `app`/`lam`/`proj` contexts would
   additionally require inversion/regularity for `Spec.TypedDefEq true`, which is not assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes?)
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
open Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness
open Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness

/-! ## Section 1: Proving `NatLiteralsReady` from an Admitted `Nat` Inductive Block -/

private theorem find?_constInfo_of_nodup {xs : List Spec.ConstInfo} {ci : Spec.ConstInfo}
    (hnd : (xs.map Spec.ConstInfo.name).Nodup) (hmem : ci ∈ xs) :
    xs.find? (fun y => y.name == ci.name) = some ci := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp
      · have hne : a.name ≠ ci.name := fun heq =>
          hnd.1 (heq ▸ List.mem_map.mpr ⟨ci, htl, rfl⟩)
        have hbf : (a.name == ci.name) = false := beq_false_of_ne hne
        simp [List.find?, hbf, ih hnd.2 htl]

/-- Every admitted `ArenaInductBlock` passing `isNatInductBlock` and `exportMatchesVInduct`
installs `Spec.natInductInfo`, `Spec.natZeroInfo`, and `Spec.natSuccInfo` inside
`Spec.Block.blockInfos (.ofV v) false`. -/
theorem natBlock_infos_mem {blk : ArenaInductBlock} {v : VInductDecl}
    (hNat : blk.isNatInductBlock = true)
    (hMatch : exportMatchesVInduct blk v = true) :
    Spec.natInductInfo ∈ Spec.Block.blockInfos (.ofV v) false ∧
    Spec.natZeroInfo ∈ Spec.Block.blockInfos (.ofV v) false ∧
    Spec.natSuccInfo ∈ Spec.Block.blockInfos (.ofV v) false := by
  obtain ⟨t, cZero, cSucc, r, hTs, hCs, hRs,
    htNm, htLp, htTy, htP, htI, htN, htAll, htCtors, htRec, htRefl, htUns,
    hzNm, hzInd, hzLp, hzIdx, hzP, hzF, hzUns, hzTy,
    hsNm, hsInd, hsLp, hsIdx, hsP, hsF, hsUns, hsTy,
    _, _, _⟩ := isNatInductBlock_spec hNat
  have hHeadLp : blk.headType.levelParams = [] := by
    cases blk with
    | mk types ctors recs hne =>
        simp only at hTs
        subst hTs
        exact htLp
  unfold exportMatchesVInduct at hMatch
  simp only [hHeadLp, hTs, hCs, Bool.and_eq_true] at hMatch
  have hTypesMatch : pairwiseAll (exportTypeMatches []) [t] (Spec.Block.typeInfos (.ofV v) false) = true :=
    hMatch.1.1.2
  have hCtorsMatch : pairwiseAll (exportCtorMatches []) [cZero, cSucc] (specCtorInfos (.ofV v) false) = true :=
    hMatch.1.2
  have hNatMem : Spec.natInductInfo ∈ Spec.Block.typeInfos (.ofV v) false := by
    cases hTI : Spec.Block.typeInfos (.ofV v) false with
    | nil => simp [hTI, pairwiseAll] at hTypesMatch
    | cons ciT restT =>
        cases restT with
        | cons _ _ => simp [hTI, pairwiseAll] at hTypesMatch
        | nil =>
            simp only [hTI, pairwiseAll, Bool.and_true] at hTypesMatch
            cases ciT with
            | inductInfo nm uvars ty np ni nn all ctors isRec isRefl isUnsafe =>
                unfold exportTypeMatches at hTypesMatch
                simp only [Bool.and_eq_true, Spec.nameEqB_iff, Spec.Check.namesEqB_iff,
                  Spec.Expr.eqB_iff, beq_iff_eq] at hTypesMatch
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩, h13⟩ :=
                  hTypesMatch
                rw [htNm] at h1; rw [htLp] at h3; rw [htTy] at h4
                rw [htP] at h5; rw [htI] at h6; rw [htN] at h7
                rw [htAll] at h8; rw [htCtors] at h9; rw [htRec] at h10; rw [htRefl] at h11
                have hTyEq : Spec.Expr.sort (.succ .zero) = ty := by simpa [Spec.ofV] using h4
                subst h1; subst h3; subst hTyEq; subst h5; subst h6; subst h7
                subst h8; subst h9; subst h10; subst h11; subst h13
                exact List.mem_cons_self
            | _ => simp [exportTypeMatches] at hTypesMatch
  have hCtorsMem :
      Spec.natZeroInfo ∈ specCtorInfos (.ofV v) false ∧
      Spec.natSuccInfo ∈ specCtorInfos (.ofV v) false := by
    cases hCI : specCtorInfos (.ofV v) false with
    | nil => simp [hCI, pairwiseAll] at hCtorsMatch
    | cons ci0 rest0 =>
        cases rest0 with
        | nil => simp [hCI, pairwiseAll] at hCtorsMatch
        | cons ci1 rest1 =>
            cases rest1 with
            | cons _ _ => simp [hCI, pairwiseAll] at hCtorsMatch
            | nil =>
                simp only [hCI, pairwiseAll, Bool.and_true, Bool.and_eq_true] at hCtorsMatch
                have hci0 : ci0 = Spec.natZeroInfo := by
                  have hm := hCtorsMatch.1
                  cases ci0 with
                  | ctorInfo nm uvars ty induct cidx np nf isUnsafe =>
                      unfold exportCtorMatches at hm
                      simp only [Bool.and_eq_true, Spec.nameEqB_iff, Spec.Check.namesEqB_iff,
                        Spec.Expr.eqB_iff, beq_iff_eq] at hm
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, h10⟩ := hm
                      rw [hzNm] at h1; rw [hzLp] at h3; rw [hzTy] at h4; rw [hzInd] at h5
                      rw [hzIdx] at h6; rw [hzP] at h7; rw [hzF] at h8
                      have hTyEq : Spec.Expr.const Spec.natName [] = ty := by
                        simpa [Spec.ofV, natLitNames_eq_spec.1] using h4
                      subst h1; subst h3; subst hTyEq; subst h5; subst h6; subst h7; subst h8; subst h10
                      rfl
                  | _ => simp [exportCtorMatches] at hm
                have hci1 : ci1 = Spec.natSuccInfo := by
                  have hm := hCtorsMatch.2
                  cases ci1 with
                  | ctorInfo nm uvars ty induct cidx np nf isUnsafe =>
                      unfold exportCtorMatches at hm
                      simp only [Bool.and_eq_true, Spec.nameEqB_iff, Spec.Check.namesEqB_iff,
                        Spec.Expr.eqB_iff, beq_iff_eq] at hm
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, h10⟩ := hm
                      rw [hsNm] at h1; rw [hsLp] at h3; rw [hsTy] at h4; rw [hsInd] at h5
                      rw [hsIdx] at h6; rw [hsP] at h7; rw [hsF] at h8
                      have hTyEq : Spec.Expr.forallE (.const Spec.natName []) (.const Spec.natName []) = ty := by
                        simpa [Spec.ofV, natLitNames_eq_spec.1] using h4
                      subst h1; subst h3; subst hTyEq; subst h5; subst h6; subst h7; subst h8; subst h10
                      rfl
                  | _ => simp [exportCtorMatches] at hm
                subst hci0; subst hci1
                exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hBlockEq : Spec.Block.blockInfos (.ofV v) false =
      Spec.Block.typeInfos (.ofV v) false ++ specCtorInfos (.ofV v) false ++ specRecInfos (.ofV v) false :=
    rfl
  rw [hBlockEq]
  refine ⟨?_, ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ hNatMem)
  · exact List.mem_append_left _ (List.mem_append_right _ hCtorsMem.1)
  · exact List.mem_append_left _ (List.mem_append_right _ hCtorsMem.2)

/-- **Admitted `Nat` inductive block ⇒ `NatLiteralsReady`:**
Whenever `hist` has nodup constant names and contains an admitted `Nat` inductive entry
(`blk.isNatInductBlock = true`, `exportMatchesVInduct blk v = true`), the reconstructed
`Spec.Env` satisfies `NatLiteralsReady (specEnvOfProjHistory hist) .safe`. -/
theorem natLiteralsReady_of_admittedNatBlock
    {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    {e : ProjAdmittedEntry} (he : e ∈ hist)
    {blk : ArenaInductBlock} {v : VInductDecl}
    (hNat : blk.isNatInductBlock = true)
    (hMatch : exportMatchesVInduct blk v = true)
    (heInfos : e.constInfos = Spec.Block.blockInfos (.ofV v) false) :
    NatLiteralsReady (specEnvOfProjHistory hist) .safe := by
  obtain ⟨hNatIn, hZeroIn, hSuccIn⟩ := natBlock_infos_mem hNat hMatch
  have hMemAll : ∀ {ci : Spec.ConstInfo},
      ci ∈ Spec.Block.blockInfos (.ofV v) false → ci ∈ hist.flatMap ProjAdmittedEntry.constInfos :=
    fun hci => List.mem_flatMap.mpr ⟨e, he, heInfos ▸ hci⟩
  have hLkNat : (specEnvOfProjHistory hist).lookup Spec.natName = some Spec.natInductInfo :=
    find?_constInfo_of_nodup hnd (hMemAll hNatIn)
  have hLkZero : (specEnvOfProjHistory hist).lookup Spec.natZeroName = some Spec.natZeroInfo :=
    find?_constInfo_of_nodup hnd (hMemAll hZeroIn)
  have hLkSucc : (specEnvOfProjHistory hist).lookup Spec.natSuccName = some Spec.natSuccInfo :=
    find?_constInfo_of_nodup hnd (hMemAll hSuccIn)
  exact {
    nat := hLkNat
    natZero := ⟨Spec.natZeroInfo, hLkZero, Spec.allowed_ctor, rfl, rfl⟩
    natSucc := ⟨Spec.natSuccInfo, hLkSucc, Spec.allowed_ctor, rfl, rfl⟩
  }

/-! ## Section 2: Unified As-Written Translation Relation (`letE` + `.proj` + `.lit`) -/

/-- `specZetaEnv` leaves unary natural-number constructor expressions untouched. -/
theorem specZetaEnv_natLitSpecExpr (Δ : SpecZetaCtx) : ∀ n : Nat,
    specZetaEnv Δ (natLitSpecExpr n) = natLitSpecExpr n
  | 0 => rfl
  | k + 1 => by simp [natLitSpecExpr, specZetaEnv, specZetaEnv_natLitSpecExpr Δ k]

/-- **Unified as-written translation relation (`SpecAsWrittenTr`)**:
relates a raw as-written `Spec.Expr` (retaining `.letE`, `.proj`, AND `.lit (.natVal n)` verbatim)
to its lowered `Spec.Expr` in ONE single inductive relation over `Spec.TypedDefEq true .strictNeverZero`:

- Every `.letE ty val body` binding requires `Spec.TypedHasType true .strictNeverZero E eqs U .safe (Δ.toCtx.map .cdecl) val' ty'`,
  so an ill-typed unused `let` can never satisfy `SpecAsWrittenTr`.
- Every `.lit (.natVal n)` requires `NatLiteralsReady E .safe`, `n ≤ natLitUnaryBound`, and
  `Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Δ.toCtx.map .cdecl) (.lit (.natVal n)) (natLitSpecExpr n) (.const Spec.natName [])`,
  so literals without an admitted Prelude `Nat` inductive can never satisfy `SpecAsWrittenTr`.
- Every `.proj tn i s` is preserved structurally alongside `.letE` and `.lit`. -/
inductive SpecAsWrittenTr (E : Spec.Env) (eqs : Spec.Equation → Prop) (U : Nat) :
    SpecZetaCtx → Spec.Expr → Spec.Expr → Prop where
  | bvar {Δ : SpecZetaCtx} {i : Nat} {e A : Spec.Expr} :
      SpecZetaCtx.find? Δ i = some (e, A) →
      SpecAsWrittenTr E eqs U Δ (.bvar i) e
  | sort {Δ : SpecZetaCtx} {l : VLevel} :
      l.WF U →
      SpecAsWrittenTr E eqs U Δ (.sort l) (.sort l)
  | const {Δ : SpecZetaCtx} {c : Lean.Name} {ls : List VLevel} :
      (∀ l ∈ ls, l.WF U) →
      SpecAsWrittenTr E eqs U Δ (.const c ls) (.const c ls)
  | app {Δ : SpecZetaCtx} {f a f' a' : Spec.Expr} :
      SpecAsWrittenTr E eqs U Δ f f' →
      SpecAsWrittenTr E eqs U Δ a a' →
      SpecAsWrittenTr E eqs U Δ (.app f a) (.app f' a')
  | lam {Δ : SpecZetaCtx} {ty body ty' body' : Spec.Expr} :
      SpecAsWrittenTr E eqs U Δ ty ty' →
      SpecAsWrittenTr E eqs U (.vlam ty' :: Δ) body body' →
      SpecAsWrittenTr E eqs U Δ (.lam ty body) (.lam ty' body')
  | forallE {Δ : SpecZetaCtx} {ty body ty' body' : Spec.Expr} :
      SpecAsWrittenTr E eqs U Δ ty ty' →
      SpecAsWrittenTr E eqs U (.vlam ty' :: Δ) body body' →
      SpecAsWrittenTr E eqs U Δ (.forallE ty body) (.forallE ty' body')
  | letE {Δ : SpecZetaCtx} {ty val body ty' val' body' : Spec.Expr} :
      Spec.TypedHasType true .strictNeverZero E eqs U .safe (Δ.toCtx.map Spec.LocalDecl.cdecl) val' ty' →
      SpecAsWrittenTr E eqs U Δ ty ty' →
      SpecAsWrittenTr E eqs U Δ val val' →
      SpecAsWrittenTr E eqs U (.vlet ty' val' :: Δ) body body' →
      SpecAsWrittenTr E eqs U Δ (.letE ty val body) body'
  | proj {Δ : SpecZetaCtx} {tn : Lean.Name} {i : Nat} {s s' : Spec.Expr} :
      SpecAsWrittenTr E eqs U Δ s s' →
      SpecAsWrittenTr E eqs U Δ (.proj tn i s) (.proj tn i s')
  | natLit {Δ : SpecZetaCtx} {n : Nat} :
      NatLiteralsReady E .safe →
      n ≤ natLitUnaryBound →
      Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Δ.toCtx.map Spec.LocalDecl.cdecl)
        (.lit (.natVal n)) (natLitSpecExpr n) (.const Spec.natName []) →
      SpecAsWrittenTr E eqs U Δ (.lit (.natVal n)) (natLitSpecExpr n)

/-- **Determinism:** every `SpecAsWrittenTr` derivation relates `e` uniquely to
`specZetaEnv Δ (expandNatLits e)`. -/
theorem SpecAsWrittenTr.deterministic {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {Δ : SpecZetaCtx} {e e' : Spec.Expr} (h : SpecAsWrittenTr E eqs U Δ e e') :
    e' = specZetaEnv Δ (expandNatLits e) := by
  induction h with
  | bvar hf =>
      simpa [expandNatLits, specZetaEnv] using find?_fst_eq_lookupSpecZeta hf
  | sort _ => rfl
  | const _ => rfl
  | app _ _ ihf iha =>
      simp [expandNatLits, specZetaEnv, ihf, iha]
  | lam _ _ ihA ihb =>
      subst ihA
      simp [expandNatLits, specZetaEnv, ihb]
  | forallE _ _ ihA ihb =>
      subst ihA
      simp [expandNatLits, specZetaEnv, ihb]
  | letE _ _ _ _ ihTy ihVal ihBody =>
      subst ihTy; subst ihVal
      simp [expandNatLits, specZetaEnv, ihBody]
  | proj _ ihs =>
      simp [expandNatLits, specZetaEnv, ihs]
  | natLit _ _ _ =>
      simp [expandNatLits, specZetaEnv_natLitSpecExpr]

/-- **Literal injectivity under `SpecAsWrittenTr`:** a proof for literal `n` can never witness
a distinct literal `m ≠ n`. -/
theorem SpecAsWrittenTr.natLit_injective {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {Δ : SpecZetaCtx} {m n : Nat}
    (h : SpecAsWrittenTr E eqs U Δ (.lit (.natVal m)) (natLitSpecExpr n)) : m = n := by
  have hd := h.deterministic
  simp only [expandNatLits, specZetaEnv_natLitSpecExpr] at hd
  exact (natLitSpecExpr_injective hd).symm

/-- **Soundness of `letE` obligations:** every `SpecAsWrittenTr` derivation guarantees that every
syntactic `ProjLetObligation` collected from `expandNatLits e` holds in `Spec.TypedHasType`. -/
theorem SpecAsWrittenTr.allLetObligations_typed {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {Δ : SpecZetaCtx} {e e' : Spec.Expr} (h : SpecAsWrittenTr E eqs U Δ e e')
    (hΔc : SpecZetaCtxClosed Δ) (hΔl : SpecZetaCtxLevelWF U Δ) (hΔn : SpecZetaCtxNoLetLit Δ)
    (hcl : (expandNatLits e).ClosedN Δ.length)
    (hlw : (expandNatLits e).LevelWF U)
    (hnl : specNoLit (expandNatLits e) = true) :
    ∀ ob ∈ collectSpecLetObligations U Δ hΔc hΔl hΔn (expandNatLits e) hcl hlw hnl,
      Spec.TypedHasType true .strictNeverZero E eqs U .safe
        (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type := by
  induction h with
  | bvar _ | sort _ | const _ =>
      intro ob hob
      simp [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM] at hob
  | natLit _ _ _ =>
      intro ob hob
      have hEmpty : ∀ k (hkc : (natLitSpecExpr k).ClosedN _) (hkl : (natLitSpecExpr k).LevelWF U)
          (hkn : specNoLit (natLitSpecExpr k) = true),
          collectSpecLetObligations U _ hΔc hΔl hΔn (natLitSpecExpr k) hkc hkl hkn = [] := by
        intro k
        induction k with
        | zero => intros; rfl
        | succ j ih =>
            intro hkc hkl hkn
            simp [natLitSpecExpr, collectSpecLetObligations, collectSpecLetObligationsM,
              ih hkc.2 hkl.2 ((Bool.and_eq_true _ _).mp hkn).2]
      simp only [expandNatLits] at hob
      rw [hEmpty _ hcl hlw hnl] at hob
      cases hob
  | app hf ha ihf iha =>
      intro ob hob
      simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append] at hob
      rcases hob with hobL | hobR
      · exact ihf hΔc hΔl hΔn hcl.1 hlw.1 (Bool.and_eq_true _ _ |>.mp hnl).1 ob hobL
      · exact iha hΔc hΔl hΔn hcl.2 hlw.2 (Bool.and_eq_true _ _ |>.mp hnl).2 ob hobR
  | lam hty hbody ihTy ihBody =>
      intro ob hob
      have htyEq := hty.deterministic
      simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append] at hob
      rcases hob with hobL | hobR
      · exact ihTy hΔc hΔl hΔn hcl.1 hlw.1 (Bool.and_eq_true _ _ |>.mp hnl).1 ob hobL
      · subst htyEq
        exact ihBody ⟨specZetaEnv_closedN hΔc hcl.1, hΔc⟩
          ⟨specZetaEnv_levelWF hΔl hlw.1, hΔl⟩
          ⟨specZetaEnv_noLetLit hΔn (Bool.and_eq_true _ _ |>.mp hnl).1, hΔn⟩
          hcl.2 hlw.2 (Bool.and_eq_true _ _ |>.mp hnl).2 ob hobR
  | forallE hty hbody ihTy ihBody =>
      intro ob hob
      have htyEq := hty.deterministic
      simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append] at hob
      rcases hob with hobL | hobR
      · exact ihTy hΔc hΔl hΔn hcl.1 hlw.1 (Bool.and_eq_true _ _ |>.mp hnl).1 ob hobL
      · subst htyEq
        exact ihBody ⟨specZetaEnv_closedN hΔc hcl.1, hΔc⟩
          ⟨specZetaEnv_levelWF hΔl hlw.1, hΔl⟩
          ⟨specZetaEnv_noLetLit hΔn (Bool.and_eq_true _ _ |>.mp hnl).1, hΔn⟩
          hcl.2 hlw.2 (Bool.and_eq_true _ _ |>.mp hnl).2 ob hobR
  | letE hvalT hty hval hbody ihTy ihVal ihBody =>
      intro ob hob
      have htyEq := hty.deterministic
      have hvalEq := hval.deterministic
      have hnl1 := Bool.and_eq_true _ _ |>.mp hnl
      have hnl2 := Bool.and_eq_true _ _ |>.mp hnl1.1
      simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append, List.mem_singleton] at hob
      rcases hob with ((hobTy | hobVal) | rfl) | hobBody
      · exact ihTy hΔc hΔl hΔn hcl.1 hlw.1 hnl2.1 ob hobTy
      · exact ihVal hΔc hΔl hΔn hcl.2.1 hlw.2.1 hnl2.2 ob hobVal
      · subst htyEq; subst hvalEq
        exact hvalT
      · subst htyEq; subst hvalEq
        exact ihBody
          ⟨specZetaEnv_closedN hΔc hcl.1, specZetaEnv_closedN hΔc hcl.2.1, hΔc⟩
          ⟨specZetaEnv_levelWF hΔl hlw.1, specZetaEnv_levelWF hΔl hlw.2.1, hΔl⟩
          ⟨specZetaEnv_noLetLit hΔn hnl2.1, specZetaEnv_noLetLit hΔn hnl2.2, hΔn⟩
          hcl.2.2 hlw.2.2 hnl1.2 ob hobBody
  | proj _ ihs =>
      intro ob hob
      exact ihs hΔc hΔl hΔn hcl hlw hnl ob hob

/-- **Bridge Theorem (`ProjLetObligation`s + `NatLiteralsReady` ⇒ `SpecAsWrittenTr`)**:
for any closed, level-well-formed, literal-bounded as-written `Spec.Expr` (combining `letE`,
`.proj`, and `.lit (.natVal n)` freely), once every syntactic `ProjLetObligation` holds in
`Spec.TypedHasType true .strictNeverZero` and `NatLiteralsReady E .safe` holds whenever a literal
occurs, the full unified `SpecAsWrittenTr E eqs U Δ e (specZetaEnv Δ (expandNatLits e))` holds. -/
theorem specAsWrittenTr_of_letObligations_and_natReady
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat} :
    ∀ {Δ : SpecZetaCtx}
      (hΔc : SpecZetaCtxClosed Δ) (hΔl : SpecZetaCtxLevelWF U Δ) (hΔn : SpecZetaCtxNoLetLit Δ)
      {e : Spec.Expr}
      (hcl : e.ClosedN Δ.length) (hlw : e.LevelWF U)
      (hbnd : specNatLitsBounded natLitUnaryBound e = true)
      (_hnat : specNoLit e = false → NatLiteralsReady E .safe)
      (_hlets : ∀ ob ∈ collectSpecLetObligations U Δ hΔc hΔl hΔn (expandNatLits e)
          (expandNatLits_closedN hcl) (expandNatLits_levelWF hlw) (expandNatLits_noLit hbnd),
          Spec.TypedHasType true .strictNeverZero E eqs U .safe
            (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type),
      SpecAsWrittenTr E eqs U Δ e (specZetaEnv Δ (expandNatLits e))
  | Δ, _, _, _, .bvar i, hcl, _, _, _, _ =>
      let ⟨_, hfind⟩ := lookupSpecZeta_eq_find? hcl
      .bvar hfind
  | _, _, _, _, .sort _, _, hlw, _, _, _ =>
      .sort hlw
  | _, _, _, _, .const _ _, _, hlw, _, _, _ =>
      .const hlw
  | _, _, _, _, .lit (.strVal _), _, _, hbnd, _, _ => by
      cases hbnd
  | Δ, _, _, _, .lit (.natVal n), _, _, hbnd, hnat, _ => by
      have hReady : NatLiteralsReady E .safe := hnat rfl
      have hle : n ≤ natLitUnaryBound := by
        simpa [specNatLitsBounded] using hbnd
      have hDefEq := (natLitSpecExpr_defEq_lit (pg := .strictNeverZero) (eqs := eqs) (U := U)
        (Γ := Δ.toCtx.map Spec.LocalDecl.cdecl) hReady n).1
      simpa [expandNatLits, specZetaEnv_natLitSpecExpr] using
        SpecAsWrittenTr.natLit hReady hle hDefEq
  | Δ, hΔc, hΔl, hΔn, .app f a, hcl, hlw, hbnd, hnat, hlets =>
      have hbnd' := Bool.and_eq_true _ _ |>.mp hbnd
      have hnatF : specNoLit f = false → NatLiteralsReady E .safe := fun hf =>
        hnat (by simp [specNoLit, hf])
      have hnatA : specNoLit a = false → NatLiteralsReady E .safe := fun ha =>
        hnat (by simp [specNoLit, ha])
      .app
        (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl.1 hlw.1 hbnd'.1 hnatF
          fun ob hob => hlets ob (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inl hob))
        (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl.2 hlw.2 hbnd'.2 hnatA
          fun ob hob => hlets ob (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inr hob))
  | Δ, hΔc, hΔl, hΔn, .lam ty body, hcl, hlw, hbnd, hnat, hlets =>
      have hbnd' := Bool.and_eq_true _ _ |>.mp hbnd
      have hnatTy : specNoLit ty = false → NatLiteralsReady E .safe := fun ht =>
        hnat (by simp [specNoLit, ht])
      have hnatBody : specNoLit body = false → NatLiteralsReady E .safe := fun hb =>
        hnat (by simp [specNoLit, hb])
      let ty' := specZetaEnv Δ (expandNatLits ty)
      let hty'c : ty'.ClosedN Δ.toCtx.length := specZetaEnv_closedN hΔc (expandNatLits_closedN hcl.1)
      let hty'l : ty'.LevelWF U := specZetaEnv_levelWF hΔl (expandNatLits_levelWF hlw.1)
      let hty'n : specNoLetLit ty' = true := specZetaEnv_noLetLit hΔn (expandNatLits_noLit hbnd'.1)
      .lam
        (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl.1 hlw.1 hbnd'.1 hnatTy
          fun ob hob => hlets ob (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inl hob))
        (specAsWrittenTr_of_letObligations_and_natReady (Δ := .vlam ty' :: Δ)
          ⟨hty'c, hΔc⟩ ⟨hty'l, hΔl⟩ ⟨hty'n, hΔn⟩ hcl.2 hlw.2 hbnd'.2 hnatBody
          fun ob hob => hlets ob (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inr hob))
  | Δ, hΔc, hΔl, hΔn, .forallE ty body, hcl, hlw, hbnd, hnat, hlets =>
      have hbnd' := Bool.and_eq_true _ _ |>.mp hbnd
      have hnatTy : specNoLit ty = false → NatLiteralsReady E .safe := fun ht =>
        hnat (by simp [specNoLit, ht])
      have hnatBody : specNoLit body = false → NatLiteralsReady E .safe := fun hb =>
        hnat (by simp [specNoLit, hb])
      let ty' := specZetaEnv Δ (expandNatLits ty)
      let hty'c : ty'.ClosedN Δ.toCtx.length := specZetaEnv_closedN hΔc (expandNatLits_closedN hcl.1)
      let hty'l : ty'.LevelWF U := specZetaEnv_levelWF hΔl (expandNatLits_levelWF hlw.1)
      let hty'n : specNoLetLit ty' = true := specZetaEnv_noLetLit hΔn (expandNatLits_noLit hbnd'.1)
      .forallE
        (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl.1 hlw.1 hbnd'.1 hnatTy
          fun ob hob => hlets ob (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inl hob))
        (specAsWrittenTr_of_letObligations_and_natReady (Δ := .vlam ty' :: Δ)
          ⟨hty'c, hΔc⟩ ⟨hty'l, hΔl⟩ ⟨hty'n, hΔn⟩ hcl.2 hlw.2 hbnd'.2 hnatBody
          fun ob hob => hlets ob (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inr hob))
  | Δ, hΔc, hΔl, hΔn, .letE ty val body, hcl, hlw, hbnd, hnat, hlets =>
      have hbnd1 := Bool.and_eq_true _ _ |>.mp hbnd
      have hbnd2 := Bool.and_eq_true _ _ |>.mp hbnd1.1
      have hnatTy : specNoLit ty = false → NatLiteralsReady E .safe := fun h =>
        hnat (by simp [specNoLit, h])
      have hnatVal : specNoLit val = false → NatLiteralsReady E .safe := fun h =>
        hnat (by simp [specNoLit, h])
      have hnatBody : specNoLit body = false → NatLiteralsReady E .safe := fun h =>
        hnat (by simp [specNoLit, h])
      let ty' := specZetaEnv Δ (expandNatLits ty)
      let val' := specZetaEnv Δ (expandNatLits val)
      let hty'c : ty'.ClosedN Δ.toCtx.length := specZetaEnv_closedN hΔc (expandNatLits_closedN hcl.1)
      let hval'c : val'.ClosedN Δ.toCtx.length := specZetaEnv_closedN hΔc (expandNatLits_closedN hcl.2.1)
      let hty'l : ty'.LevelWF U := specZetaEnv_levelWF hΔl (expandNatLits_levelWF hlw.1)
      let hval'l : val'.LevelWF U := specZetaEnv_levelWF hΔl (expandNatLits_levelWF hlw.2.1)
      let hty'n : specNoLetLit ty' = true := specZetaEnv_noLetLit hΔn (expandNatLits_noLit hbnd2.1)
      let hval'n : specNoLetLit val' = true := specZetaEnv_noLetLit hΔn (expandNatLits_noLit hbnd2.2)
      let ob : ProjLetObligation := {
        uvars := U
        ctx := Δ.toCtx
        val := val'
        type := ty'
        ctxClosed := hΔc.toCtxClosed
        valClosed := hval'c
        typeClosed := hty'c
        ctxLevelWF := hΔl.toCtxLevelWF
        valLevelWF := hval'l
        typeLevelWF := hty'l
        ctxNoLetLit := hΔn.toCtxNoLetLit
        valNoLetLit := hval'n
        typeNoLetLit := hty'n
      }
      have hobMem : ob ∈ collectSpecLetObligations U Δ hΔc hΔl hΔn
          (expandNatLits (.letE ty val body))
          (expandNatLits_closedN hcl) (expandNatLits_levelWF hlw) (expandNatLits_noLit hbnd) := by
        simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append, List.mem_singleton]
        exact .inl (.inr rfl)
      .letE (hlets ob hobMem)
        (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl.1 hlw.1 hbnd2.1 hnatTy
          fun ob' hob' => hlets ob' (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inl (.inl (.inl hob'))))
        (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl.2.1 hlw.2.1 hbnd2.2 hnatVal
          fun ob' hob' => hlets ob' (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inl (.inl (.inr hob'))))
        (specAsWrittenTr_of_letObligations_and_natReady (Δ := .vlet ty' val' :: Δ)
          ⟨hty'c, hval'c, hΔc⟩ ⟨hty'l, hval'l, hΔl⟩ ⟨hty'n, hval'n, hΔn⟩
          hcl.2.2 hlw.2.2 hbnd1.2 hnatBody
          fun ob' hob' => hlets ob' (by
            simp only [expandNatLits, collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append]
            exact .inr hob'))
  | Δ, hΔc, hΔl, hΔn, .proj _ _ s, hcl, hlw, hbnd, hnat, hlets =>
      .proj (specAsWrittenTr_of_letObligations_and_natReady hΔc hΔl hΔn hcl hlw hbnd hnat hlets)

/-! ## Section 3: Unified End-to-End Shipped `.mmb` As-Written Declaration Trust Theorem -/

/-- Unified as-written declaration validity over `Spec.TypedDefEq true .strictNeverZero` and
`SpecAsWrittenTr`, covering `letE`, `.proj`, and `.lit (.natVal n)` simultaneously. -/
def AsWrittenProjDeclValid (E : Spec.Env) (eqs : Spec.Equation → Prop) : ArenaProjDecl → Prop
  | .thm t =>
      SpecAsWrittenTr E eqs t.levelParams.length [] t.rawType.asWritten t.type ∧
      SpecAsWrittenTr E eqs t.levelParams.length [] t.rawValue.asWritten t.value ∧
      Spec.TypedHasType true .strictNeverZero E eqs t.levelParams.length .safe [] t.type (.sort .zero) ∧
      Spec.TypedHasType true .strictNeverZero E eqs t.levelParams.length .safe [] t.value t.type
  | .defn dfn =>
      SpecAsWrittenTr E eqs dfn.levelParams.length [] dfn.rawType.asWritten dfn.type ∧
      SpecAsWrittenTr E eqs dfn.levelParams.length [] dfn.rawValue.asWritten dfn.value ∧
      Spec.TypedHasType true .strictNeverZero E eqs dfn.levelParams.length .safe [] dfn.value dfn.type
  | .axm a =>
      SpecAsWrittenTr E eqs a.levelParams.length [] a.rawType.asWritten a.type ∧
      ∃ ℓ : VLevel,
        Spec.TypedHasType true .strictNeverZero E eqs a.levelParams.length .safe [] a.type (.sort ℓ)
  | .induct _ => True
  | .quot _ => True

/-- Every `ProjLetObligation` produced by `collectSpecLetObligations U ...` has `ob.uvars = U`. -/
theorem collectSpecLetObligations_uvars {U : Nat} :
    ∀ {Δ : SpecZetaCtx}
      (hΔc : SpecZetaCtxClosed Δ) (hΔl : SpecZetaCtxLevelWF U Δ) (hΔn : SpecZetaCtxNoLetLit Δ)
      {e : Spec.Expr} (hcl : e.ClosedN Δ.length) (hlw : e.LevelWF U) (hnl : specNoLit e = true)
      {ob : ProjLetObligation},
      ob ∈ collectSpecLetObligations U Δ hΔc hΔl hΔn e hcl hlw hnl →
      ob.uvars = U
  | _, _, _, _, .bvar _, _, _, _, _, h => by simp [collectSpecLetObligations, collectSpecLetObligationsM] at h
  | _, _, _, _, .sort _, _, _, _, _, h => by simp [collectSpecLetObligations, collectSpecLetObligationsM] at h
  | _, _, _, _, .const _ _, _, _, _, _, h => by simp [collectSpecLetObligations, collectSpecLetObligationsM] at h
  | _, _, _, _, .lit _, _, _, hnl, _, _ => by cases hnl
  | _, hΔc, hΔl, hΔn, .app f a, hcl, hlw, hnl, _, h => by
      simp only [collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append] at h
      rcases h with hL | hR
      · exact collectSpecLetObligations_uvars hΔc hΔl hΔn hcl.1 hlw.1 (Bool.and_eq_true _ _ |>.mp hnl).1 hL
      · exact collectSpecLetObligations_uvars hΔc hΔl hΔn hcl.2 hlw.2 (Bool.and_eq_true _ _ |>.mp hnl).2 hR
  | _, hΔc, hΔl, hΔn, .lam A b, hcl, hlw, hnl, _, h => by
      simp only [collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append] at h
      rcases h with hL | hR
      · exact collectSpecLetObligations_uvars hΔc hΔl hΔn hcl.1 hlw.1 (Bool.and_eq_true _ _ |>.mp hnl).1 hL
      · exact collectSpecLetObligations_uvars _ _ _ hcl.2 hlw.2 (Bool.and_eq_true _ _ |>.mp hnl).2 hR
  | _, hΔc, hΔl, hΔn, .forallE A b, hcl, hlw, hnl, _, h => by
      simp only [collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append] at h
      rcases h with hL | hR
      · exact collectSpecLetObligations_uvars hΔc hΔl hΔn hcl.1 hlw.1 (Bool.and_eq_true _ _ |>.mp hnl).1 hL
      · exact collectSpecLetObligations_uvars _ _ _ hcl.2 hlw.2 (Bool.and_eq_true _ _ |>.mp hnl).2 hR
  | _, hΔc, hΔl, hΔn, .letE ty val body, hcl, hlw, hnl, _, h => by
      have hnl1 := Bool.and_eq_true _ _ |>.mp hnl
      have hnl2 := Bool.and_eq_true _ _ |>.mp hnl1.1
      simp only [collectSpecLetObligations, collectSpecLetObligationsM, List.mem_append, List.mem_singleton] at h
      rcases h with ((hTy | hVal) | rfl) | hBody
      · exact collectSpecLetObligations_uvars hΔc hΔl hΔn hcl.1 hlw.1 hnl2.1 hTy
      · exact collectSpecLetObligations_uvars hΔc hΔl hΔn hcl.2.1 hlw.2.1 hnl2.2 hVal
      · rfl
      · exact collectSpecLetObligations_uvars _ _ _ hcl.2.2 hlw.2.2 hnl1.2 hBody
  | _, hΔc, hΔl, hΔn, .proj _ _ s, hcl, hlw, hnl, _, h =>
      collectSpecLetObligations_uvars hΔc hΔl hΔn (e := s) hcl hlw hnl h

/-- Helper: unpack a `SpecRawExpr`'s as-written translation from certified `ProjLetObligation`s and
`NatLiteralsReady`. -/
theorem specRawExpr_asWrittenTr
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat} {target : Spec.Expr}
    (raw : SpecRawExpr U target)
    (hnat : specNoLit raw.asWritten = false → NatLiteralsReady E .safe)
    (hlets : ∀ ob ∈ collectSpecLetObligations U [] trivial trivial trivial
        raw.expr raw.closed raw.levelWF raw.noLit,
        Spec.TypedHasType true .strictNeverZero E eqs U .safe
          (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type) :
    SpecAsWrittenTr E eqs U [] raw.asWritten target := by
  have htr := specAsWrittenTr_of_letObligations_and_natReady (E := E) (eqs := eqs) (U := U)
    (Δ := []) trivial trivial trivial
    raw.asWrittenClosed raw.asWrittenLevelWF raw.asWrittenNatBounded hnat
    (fun ob hob => by
      have hob' : ob ∈ collectSpecLetObligations U [] trivial trivial trivial
          raw.expr raw.closed raw.levelWF raw.noLit := by
        cases raw with
        | mk expr closed levelWF noLit zeta_eq asWritten awCl awLw awBnd expand_eq =>
          subst expand_eq
          exact hob
      exact hlets ob hob')
  have hEq : specZetaEnv [] (expandNatLits raw.asWritten) = target := by
    have hExp : expandNatLits raw.asWritten = raw.expr := raw.expand_eq
    rw [hExp]
    exact raw.zeta_eq
  simpa [hEq] using htr

/-- **Layer D Unified As-Written Trust Theorem (`shipped_mmb_replay_proj_asWritten_trust_theorem`)**:
composes:
1. Byte-certified `proj.mm0` specification (`ProjSpecTables.leanProjTheory_verified`),
2. Formalized MMB binary replay (`ProofEncoding.readExport?`, supporting both plain and `0x0E`
   local-theorem binaries via `ProofEncoding.readExport_derives_with_sorts`),
3. Independent world-fact license verification (`ProjStatement.checkProjDeclWorldFacts`),
4. Admitted `Nat` inductive readiness (`natLiteralsReady_of_admittedNatBlock`, discharged whenever
   any as-written expression mentions a `.natVal` literal),

directly into `AsWrittenProjDeclValid (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) d`,
certifying `.letE`, `.proj`, and `.lit (.natVal n)` together in ONE unified relation over the raw
as-written `Spec.Expr` declaration. -/
theorem shipped_mmb_replay_proj_asWritten_trust_theorem
    {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos,
      r.DeclaredIn e.constInfos)
    (hwf : SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist))
    {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? leanProjTheory projRuleNames.size file expected = some result)
    {d : ArenaProjDecl}
    (hNatBlock : d.usesAsWrittenNatLit = true →
      ∃ e ∈ hist, ∃ (blk : ArenaInductBlock) (v : VInductDecl),
        blk.isNatInductBlock = true ∧
        exportMatchesVInduct blk v = true ∧
        e.constInfos = Spec.Block.blockInfos (.ofV v) false)
    (hLetReplayed : ∀ ob ∈ d.letObligations,
      ∃ (base H : Nat) (hs : List Preterm) (pt : Preterm),
        (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected ∧
        checkProjDeclWorldFacts hist hs = true ∧
        (∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx) ∧
        Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx ∧
        H + ob.ctx.length ≤ base ∧
        projJudgmentApartInScope ob.uvars H ob.ctx ob.val ob.val ob.type = some pt)
    (hMainReplayed :
      match d with
      | .thm t =>
          (∃ (baseF : Nat) (hsF : List Preterm) (ptF : Preterm),
            (⟨pubCtx baseF, hsF, ptF⟩ : TheoremDecl) ∈ expected ∧
            checkProjDeclWorldFacts hist hsF = true ∧
            (∀ f ∈ hsF, Preterm.HasType leanProjTheory.termSignature (pubCtx baseF) f [] claimSortIdx) ∧
            Preterm.HasType leanProjTheory.termSignature (pubCtx baseF) ptF [] claimSortIdx ∧
            projJudgmentApart t.levelParams.length t.type t.type (.sort .zero) = some ptF) ∧
          (∃ (baseV : Nat) (hsV : List Preterm) (ptV : Preterm),
            (⟨pubCtx baseV, hsV, ptV⟩ : TheoremDecl) ∈ expected ∧
            checkProjDeclWorldFacts hist hsV = true ∧
            (∀ f ∈ hsV, Preterm.HasType leanProjTheory.termSignature (pubCtx baseV) f [] claimSortIdx) ∧
            Preterm.HasType leanProjTheory.termSignature (pubCtx baseV) ptV [] claimSortIdx ∧
            projJudgmentApart t.levelParams.length t.value t.value t.type = some ptV)
      | .defn dfn =>
          ∃ (baseV : Nat) (hsV : List Preterm) (ptV : Preterm),
            (⟨pubCtx baseV, hsV, ptV⟩ : TheoremDecl) ∈ expected ∧
            checkProjDeclWorldFacts hist hsV = true ∧
            (∀ f ∈ hsV, Preterm.HasType leanProjTheory.termSignature (pubCtx baseV) f [] claimSortIdx) ∧
            Preterm.HasType leanProjTheory.termSignature (pubCtx baseV) ptV [] claimSortIdx ∧
            projJudgmentApart dfn.levelParams.length dfn.value dfn.value dfn.type = some ptV
      | .axm a =>
          ∃ (ℓ : VLevel) (baseA : Nat) (hsA : List Preterm) (ptA : Preterm),
            (⟨pubCtx baseA, hsA, ptA⟩ : TheoremDecl) ∈ expected ∧
            checkProjDeclWorldFacts hist hsA = true ∧
            (∀ f ∈ hsA, Preterm.HasType leanProjTheory.termSignature (pubCtx baseA) f [] claimSortIdx) ∧
            Preterm.HasType leanProjTheory.termSignature (pubCtx baseA) ptA [] claimSortIdx ∧
            projJudgmentApart a.levelParams.length a.type a.type (.sort ℓ) = some ptA
      | .induct _ | .quot _ => True) :
    specVerifyBytes? leanProjBytes leanProjDecls = some leanProjTheory ∧
    AsWrittenProjDeclValid (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) d := by
  have hLetTyped : ∀ ob ∈ d.letObligations,
      Spec.TypedHasType true .strictNeverZero
        (specEnvOfProjHistory hist) (specEqsOfProjHistory hist)
        ob.uvars .safe (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type := by
    intro ob hob
    obtain ⟨base, H, hs, pt, hmem, hlic, hht, hct, hH, hpt⟩ := hLetReplayed ob hob
    exact (shipped_mmb_replay_proj_let_trust_theorem hnd hstruct hwf checked hmem hlic hht hct
      hH ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed hpt).2
  have hNatReady : d.usesAsWrittenNatLit = true →
      NatLiteralsReady (specEnvOfProjHistory hist) .safe := by
    intro huses
    obtain ⟨e, he, blk, v, hNat, hMatch, hInfos⟩ := hNatBlock huses
    exact natLiteralsReady_of_admittedNatBlock hnd he hNat hMatch hInfos
  refine ⟨leanProjTheory_verified, ?_⟩
  cases d with
  | induct _ => trivial
  | quot _ => trivial
  | thm t =>
      obtain ⟨⟨baseF, hsF, ptF, hmemF, hlicF, hhtF, hctF, hptF⟩,
              ⟨baseV, hsV, ptV, hmemV, hlicV, hhtV, hctV, hptV⟩⟩ := hMainReplayed
      have hForm := (shipped_mmb_replay_proj_trust_theorem (A := .sort .zero) hnd hstruct hwf checked
        hmemF hlicF hhtF hctF t.typeClosed t.typeClosed trivial hptF).2
      have hVal := (shipped_mmb_replay_proj_trust_theorem hnd hstruct hwf checked hmemV hlicV
        hhtV hctV t.valueClosed t.valueClosed t.typeClosed hptV).2
      have hTrTy : SpecAsWrittenTr (specEnvOfProjHistory hist) (specEqsOfProjHistory hist)
          t.levelParams.length [] t.rawType.asWritten t.type :=
        specRawExpr_asWrittenTr t.rawType
          (fun hnl => hNatReady (by
            rw [specNoLit_eq_specNoNatLit_of_natBounded t.rawType.asWrittenNatBounded] at hnl
            simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
          (fun ob hob => by
            have huv := collectSpecLetObligations_uvars (Δ := []) trivial trivial trivial
              t.rawType.closed t.rawType.levelWF t.rawType.noLit hob
            rw [← huv]
            exact hLetTyped ob (List.mem_append_left _ hob))
      have hTrVal : SpecAsWrittenTr (specEnvOfProjHistory hist) (specEqsOfProjHistory hist)
          t.levelParams.length [] t.rawValue.asWritten t.value :=
        specRawExpr_asWrittenTr t.rawValue
          (fun hnl => hNatReady (by
            rw [specNoLit_eq_specNoNatLit_of_natBounded t.rawValue.asWrittenNatBounded] at hnl
            simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
          (fun ob hob => by
            have huv := collectSpecLetObligations_uvars (Δ := []) trivial trivial trivial
              t.rawValue.closed t.rawValue.levelWF t.rawValue.noLit hob
            rw [← huv]
            exact hLetTyped ob (List.mem_append_right _ hob))
      exact ⟨hTrTy, hTrVal, hForm, hVal⟩
  | defn dfn =>
      obtain ⟨baseV, hsV, ptV, hmemV, hlicV, hhtV, hctV, hptV⟩ := hMainReplayed
      have hVal := (shipped_mmb_replay_proj_trust_theorem hnd hstruct hwf checked hmemV hlicV
        hhtV hctV dfn.valueClosed dfn.valueClosed dfn.typeClosed hptV).2
      have hTrTy : SpecAsWrittenTr (specEnvOfProjHistory hist) (specEqsOfProjHistory hist)
          dfn.levelParams.length [] dfn.rawType.asWritten dfn.type :=
        specRawExpr_asWrittenTr dfn.rawType
          (fun hnl => hNatReady (by
            rw [specNoLit_eq_specNoNatLit_of_natBounded dfn.rawType.asWrittenNatBounded] at hnl
            simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
          (fun ob hob => by
            have huv := collectSpecLetObligations_uvars (Δ := []) trivial trivial trivial
              dfn.rawType.closed dfn.rawType.levelWF dfn.rawType.noLit hob
            rw [← huv]
            exact hLetTyped ob (List.mem_append_left _ hob))
      have hTrVal : SpecAsWrittenTr (specEnvOfProjHistory hist) (specEqsOfProjHistory hist)
          dfn.levelParams.length [] dfn.rawValue.asWritten dfn.value :=
        specRawExpr_asWrittenTr dfn.rawValue
          (fun hnl => hNatReady (by
            rw [specNoLit_eq_specNoNatLit_of_natBounded dfn.rawValue.asWrittenNatBounded] at hnl
            simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
          (fun ob hob => by
            have huv := collectSpecLetObligations_uvars (Δ := []) trivial trivial trivial
              dfn.rawValue.closed dfn.rawValue.levelWF dfn.rawValue.noLit hob
            rw [← huv]
            exact hLetTyped ob (List.mem_append_right _ hob))
      exact ⟨hTrTy, hTrVal, hVal⟩
  | axm a =>
      obtain ⟨ℓ, baseA, hsA, ptA, hmemA, hlicA, hhtA, hctA, hptA⟩ := hMainReplayed
      have hForm := (shipped_mmb_replay_proj_trust_theorem (A := .sort ℓ) hnd hstruct hwf checked
        hmemA hlicA hhtA hctA a.typeClosed a.typeClosed trivial hptA).2
      have hTrTy : SpecAsWrittenTr (specEnvOfProjHistory hist) (specEqsOfProjHistory hist)
          a.levelParams.length [] a.rawType.asWritten a.type :=
        specRawExpr_asWrittenTr a.rawType
          (fun hnl => hNatReady (by
            rw [specNoLit_eq_specNoNatLit_of_natBounded a.rawType.asWrittenNatBounded] at hnl
            simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
          (fun ob hob => by
            have huv := collectSpecLetObligations_uvars (Δ := []) trivial trivial trivial
              a.rawType.closed a.rawType.levelWF a.rawType.noLit hob
            rw [← huv]
            exact hLetTyped ob hob)
      exact ⟨hTrTy, ℓ, hForm⟩

/-! ## Section 3.5: End-to-End Bridge from `buildProjDeclStatementsWithBlocks` -/

/-- Public MM0 `TheoremDecl`s emitted for a single `PublicProjDeclStatement` given producer-chosen
universe levels for axioms (mirrors `WorldHypBridge.publicDeclTheoremDeclsWithLevels` and
`scripts/arena_mm0.lean`'s `publicProjDeclTheoremDecls?`). -/
def projDeclTheoremDeclsWithLevels (s : PublicProjDeclStatement)
    (axLevels : Lean.Name → VLevel) : List TheoremDecl :=
  match s.claim with
  | .inductBlock _ _ | .quotBlock _ => []
  | .value concl =>
      (s.letClaims.map fun lc => ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩) ++
      (match s.formation? with
       | some fc => [⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩]
       | none => []) ++
      [⟨pubCtx s.bound, s.facts, concl⟩]
  | .axiomSort a =>
      (s.letClaims.map fun lc => ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩) ++
      (match projAxiomFormation? a (axLevels a.name) with
       | some concl => [⟨pubCtx s.bound, s.facts, concl⟩]
       | none => [])

/-- Ordered list of all public MM0 `TheoremDecl`s for a list of `PublicProjDeclStatement`s. -/
def publicProjDeclTheoremDeclsWithLevels (stmts : List PublicProjDeclStatement)
    (axLevels : Lean.Name → VLevel) : List TheoremDecl :=
  stmts.flatMap (projDeclTheoremDeclsWithLevels · axLevels)

/-- Admitted `ProjAdmittedEntry` history obtained by processing `decls` under block map `vOf`. -/
def projDeclHistoryWithBlocks (vOf : BlockMap) (decls : List ArenaProjDecl) :
    Option (List ProjAdmittedEntry) :=
  decls.mapM (ProjAdmittedEntry.ofDeclWithBlocks vOf)

private theorem projDeclHistoryWithBlocks_append (vOf : BlockMap)
    (xs ys : List ArenaProjDecl) :
    projDeclHistoryWithBlocks vOf (xs ++ ys) =
      (do
        let hx ← projDeclHistoryWithBlocks vOf xs
        let hy ← projDeclHistoryWithBlocks vOf ys
        pure (hx ++ hy)) := by
  induction xs with
  | nil => simp [projDeclHistoryWithBlocks]
  | cons a xs ih =>
      simp only [List.cons_append, projDeclHistoryWithBlocks, List.mapM_cons] at ih ⊢
      cases h : ProjAdmittedEntry.ofDeclWithBlocks vOf a with
      | none => simp
      | some e =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [ih]
          cases hxs : xs.mapM (ProjAdmittedEntry.ofDeclWithBlocks vOf) with
          | none => simp
          | some hx =>
              cases hys : ys.mapM (ProjAdmittedEntry.ofDeclWithBlocks vOf) with
              | none => simp
              | some hy => simp

private theorem projEntry_extracted {vOf : BlockMap} {d : ArenaProjDecl} {e : ProjAdmittedEntry}
    (h : ProjAdmittedEntry.ofDeclWithBlocks vOf d = some e) :
    e.structInfos = extractStructInfos e.constInfos := by
  cases d <;> simp only [ProjAdmittedEntry.ofDeclWithBlocks] at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl

private theorem next_proj_decl_statement {vOf : BlockMap}
    {hist : List ProjAdmittedEntry} {seen : List String}
    {d : ArenaProjDecl} {ds : List ArenaProjDecl} {ss : List PublicProjDeclStatement}
    (ok : buildProjDeclStatementsAux vOf hist seen (d :: ds) = .ok ss) :
    (d.usesAsWrittenNatLit = true → projHistoryHasNat hist = true) ∧
    ∃ s entry rest,
      ss = s :: rest ∧
      mkPublicProjDeclStatement vOf hist d = .ok s ∧
      ProjAdmittedEntry.ofDeclWithBlocks vOf d = some entry ∧
      entry.names.Nodup ∧
      (∀ c ∈ entry.names, c ∉ hist.flatMap ProjAdmittedEntry.names) ∧
      projEntryScoped entry = true ∧
      buildProjDeclStatementsAux vOf (hist ++ [entry]) (s.allLabels ++ seen) ds = .ok rest := by
  unfold buildProjDeclStatementsAux buildProjDeclStatementsAuxWith at ok
  by_cases hNatBad : (d.usesAsWrittenNatLit && !projHistoryHasNat hist) = true
  · simp [hNatBad] at ok
  · simp only [hNatBad, Bool.false_eq_true, ↓reduceIte] at ok
    have hNatOk : d.usesAsWrittenNatLit = true → projHistoryHasNat hist = true := by
      intro hu
      cases hn : projHistoryHasNat hist with
      | true => rfl
      | false => exact absurd (by simp [hu, hn]) hNatBad
    cases hmk : mkPublicProjDeclStatement vOf hist d with
    | error _ => simp [hmk] at ok
    | ok s =>
        simp only [hmk] at ok
        cases hent : ProjAdmittedEntry.ofDeclWithBlocks vOf d with
        | none => simp [hent] at ok
        | some entry =>
            simp only [hent] at ok
            split at ok
            · cases ok
            · rename_i hdup
              split at ok
              · cases ok
              · rename_i hfresh
                split at ok
                · cases ok
                · rename_i hsc
                  split at ok
                  · cases ok
                  · cases htail : buildProjDeclStatementsAux vOf (hist ++ [entry])
                        (s.allLabels ++ seen) ds with
                    | error _ => simp [htail] at ok
                    | ok rest =>
                        simp only [htail, Except.ok.injEq] at ok
                        have hndE : entry.names.Nodup :=
                          (ArenaStatement.hasDuplicateNames_false_iff_nodup entry.names).mp
                            (Bool.eq_false_iff.mpr hdup)
                        have hfrE : ∀ c ∈ entry.names, c ∉ hist.flatMap ProjAdmittedEntry.names := by
                          intro c hc hmem
                          apply hfresh
                          exact List.any_eq_true.mpr ⟨c, hc, List.contains_iff_mem.mpr hmem⟩
                        have hscE : projEntryScoped entry = true := by
                          cases hs : projEntryScoped entry with
                          | true => rfl
                          | false => exact absurd (by simp [hs]) hsc
                        exact ⟨hNatOk, s, entry, rest, ok.symm, rfl, rfl, hndE, hfrE, hscE, htail⟩

private theorem proj_decl_history_invariants_aux {vOf : BlockMap}
    {hist : List ProjAdmittedEntry} {seen : List String}
    {ds : List ArenaProjDecl} {ss : List PublicProjDeclStatement}
    (hndHist : (hist.flatMap ProjAdmittedEntry.names).Nodup)
    (hscHist : ∀ e ∈ hist, projEntryScoped e = true)
    (hstHist : ∀ e ∈ hist, e.structInfos = extractStructInfos e.constInfos)
    (ok : buildProjDeclStatementsAux vOf hist seen ds = .ok ss) :
    ∃ histTail,
      projDeclHistoryWithBlocks vOf ds = some histTail ∧
      ((hist ++ histTail).flatMap ProjAdmittedEntry.names).Nodup ∧
      (∀ e ∈ hist ++ histTail, projEntryScoped e = true) ∧
      (∀ e ∈ hist ++ histTail, e.structInfos = extractStructInfos e.constInfos) := by
  induction ds generalizing hist seen ss with
  | nil =>
      exact ⟨[], rfl, by simpa using hndHist, by simpa using hscHist, by simpa using hstHist⟩
  | cons d ds ih =>
      obtain ⟨_, s, entry, rest, _, _, hent, hndE, hfrE, hscE, htail⟩ := next_proj_decl_statement ok
      have hndNext : ((hist ++ [entry]).flatMap ProjAdmittedEntry.names).Nodup := by
        rw [List.flatMap_append, List.flatMap_singleton, List.nodup_append]
        exact ⟨hndHist, hndE, fun a ha b hb hEq => hfrE b hb (hEq ▸ ha)⟩
      have hscNext : ∀ e ∈ hist ++ [entry], projEntryScoped e = true := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hscHist e h1
        · rw [List.mem_singleton.mp h2]; exact hscE
      have hstNext : ∀ e ∈ hist ++ [entry], e.structInfos = extractStructInfos e.constInfos := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hstHist e h1
        · rw [List.mem_singleton.mp h2]; exact projEntry_extracted hent
      obtain ⟨tailEntries, htailH, hndAll, hscAll, hstAll⟩ := ih hndNext hscNext hstNext htail
      refine ⟨entry :: tailEntries, ?_, ?_, ?_, ?_⟩
      · unfold projDeclHistoryWithBlocks at htailH ⊢
        simp [List.mapM_cons, hent, htailH]
      · simpa [List.append_assoc] using hndAll
      · simpa [List.append_assoc] using hscAll
      · simpa [List.append_assoc] using hstAll

private theorem proj_decl_statement_at_aux {vOf : BlockMap}
    {hist : List ProjAdmittedEntry} {seen : List String}
    {earlier later : List ArenaProjDecl} {d : ArenaProjDecl} {ss : List PublicProjDeclStatement}
    (ok : buildProjDeclStatementsAux vOf hist seen (earlier ++ d :: later) = .ok ss) :
    ∃ priorTail s,
      projDeclHistoryWithBlocks vOf earlier = some priorTail ∧
      s ∈ ss ∧
      (d.usesAsWrittenNatLit = true → projHistoryHasNat (hist ++ priorTail) = true) ∧
      mkPublicProjDeclStatement vOf (hist ++ priorTail) d = .ok s := by
  induction earlier generalizing hist seen ss with
  | nil =>
      obtain ⟨hNat, s, _, _, rfl, hmk, _⟩ := next_proj_decl_statement ok
      exact ⟨[], s, rfl, List.mem_cons_self, by simpa using hNat, by simpa using hmk⟩
  | cons a xs ih =>
      obtain ⟨_, s, entry, rest, rfl, _, hent, _, _, _, htail⟩ := next_proj_decl_statement ok
      obtain ⟨pt, t, hpt, mt, hNat, ht⟩ := ih htail
      refine ⟨entry :: pt, t, ?_, List.mem_cons_of_mem _ mt,
        by simpa [List.append_assoc] using hNat,
        by simpa [List.append_assoc] using ht⟩
      unfold projDeclHistoryWithBlocks at hpt ⊢
      simp [List.mapM_cons, hent, hpt]

private theorem specEnvWF_of_projEntryScoped {hist : List ProjAdmittedEntry}
    (hsc : ∀ e ∈ hist, projEntryScoped e = true) :
    SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) := by
  constructor
  · intro c ci hlk
    obtain ⟨e, he, hci⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hlk)
    have hprops := hsc e he
    simp only [projEntryScoped, Bool.and_eq_true, List.all_eq_true] at hprops
    have h := hprops.1 ci hci
    simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff, specLevelWF_iff] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro v hv
    simpa [hv, specScopedAt, specClosedN_iff, specLevelWF_iff] using h.2
  · intro df hdf
    obtain ⟨e, he, hf⟩ := List.mem_flatMap.mp hdf
    have hprops := hsc e he
    simp only [projEntryScoped, Bool.and_eq_true, List.all_eq_true] at hprops
    have h := hprops.2 df hf
    simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff, specLevelWF_iff] at h
    exact ⟨h.1.1.1, h.1.2.1, h.2.1, h.1.1.2, h.1.2.2, h.2.2⟩

private theorem isNatInductInfoB_eq {ci : Spec.ConstInfo}
    (h : isNatInductInfoB ci = true) : ci = Spec.natInductInfo := by
  cases ci with
  | inductInfo nm u ty np ni nn all ctors isRec isRefl isU =>
      simp only [isNatInductInfoB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
  | _ => simp [isNatInductInfoB] at h

private theorem isNatZeroInfoB_eq {ci : Spec.ConstInfo}
    (h : isNatZeroInfoB ci = true) : ci = Spec.natZeroInfo := by
  cases ci with
  | ctorInfo nm u ty ind cidx np nf isU =>
      simp only [isNatZeroInfoB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
  | _ => simp [isNatZeroInfoB] at h

private theorem isNatSuccInfoB_eq {ci : Spec.ConstInfo}
    (h : isNatSuccInfoB ci = true) : ci = Spec.natSuccInfo := by
  cases ci with
  | ctorInfo nm u ty ind cidx np nf isU =>
      simp only [isNatSuccInfoB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
  | _ => simp [isNatSuccInfoB] at h

private theorem natLiteralsReady_of_projHistoryHasNat {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hnat : projHistoryHasNat hist = true) :
    NatLiteralsReady (specEnvOfProjHistory hist) .safe := by
  simp only [projHistoryHasNat, Bool.and_eq_true, List.any_eq_true] at hnat
  obtain ⟨⟨⟨eN, heN, ciN, hciN, hbN⟩, ⟨eZ, heZ, ciZ, hciZ, hbZ⟩⟩, ⟨eS, heS, ciS, hciS, hbS⟩⟩ := hnat
  have heqN := isNatInductInfoB_eq hbN; subst heqN
  have heqZ := isNatZeroInfoB_eq hbZ; subst heqZ
  have heqS := isNatSuccInfoB_eq hbS; subst heqS
  have hlkN : (specEnvOfProjHistory hist).lookup Spec.natName = some Spec.natInductInfo :=
    find?_constInfo_of_nodup hnd (List.mem_flatMap.mpr ⟨eN, heN, hciN⟩)
  have hlkZ : (specEnvOfProjHistory hist).lookup Spec.natZeroName = some Spec.natZeroInfo :=
    find?_constInfo_of_nodup hnd (List.mem_flatMap.mpr ⟨eZ, heZ, hciZ⟩)
  have hlkS : (specEnvOfProjHistory hist).lookup Spec.natSuccName = some Spec.natSuccInfo :=
    find?_constInfo_of_nodup hnd (List.mem_flatMap.mpr ⟨eS, heS, hciS⟩)
  exact {
    nat := hlkN
    natZero := ⟨Spec.natZeroInfo, hlkZ, Spec.allowed_ctor, rfl, rfl⟩
    natSucc := ⟨Spec.natSuccInfo, hlkS, Spec.allowed_ctor, rfl, rfl⟩
  }

private theorem collectCitedProjRev_subset (needed : List Lean.Name) :
    ∀ (xs : List ProjAdmittedEntry) {e : ProjAdmittedEntry},
      e ∈ collectCitedProjRev needed xs → e ∈ xs
  | [], _, h => by simp [collectCitedProjRev, collectCitedProjRevWith] at h
  | a :: rest, e, h => by
      simp only [collectCitedProjRev, collectCitedProjRevWith] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (collectCitedProjRev_subset _ rest htl)
      · exact List.mem_cons_of_mem _ (collectCitedProjRev_subset _ rest h)

private theorem checkProjDeclWorldFacts_of_subset {hist cited : List ProjAdmittedEntry}
    (hsub : ∀ e ∈ cited, e ∈ hist) :
    checkProjDeclWorldFacts hist (cited.flatMap ProjAdmittedEntry.facts) = true :=
  checkProjDeclWorldFactsWith_of_subset (mode := .unary natLitUnaryBound) hsub

/-! ### `Preterm.HasType` in `leanProjTheory.termSignature` for public statements -/

private theorem projHasType_num {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType leanProjTheory.termSignature ctx (num n) [] numSortIdx := by
  induction n with
  | zero => exact .term (rfl : leanProjTheory.termSignature 0 = some ⟨[], numSortIdx, ∅⟩)
  | succ n ih =>
      exact .regular (.term (rfl : leanProjTheory.termSignature 1 =
        some ⟨[.regular numSortIdx ∅], numSortIdx, ∅⟩)) ih

private theorem projHasType_word {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType leanProjTheory.termSignature ctx (word n) [] wordSortIdx := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [word]
          exact .term (rfl : leanProjTheory.termSignature 2 = some ⟨[], wordSortIdx, ∅⟩)
      | succ k =>
          rw [word]
          have hsub := ih ((k + 1) / 2) (by omega)
          split
          · exact .regular (.term (rfl : leanProjTheory.termSignature 3 =
              some ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩)) hsub
          · exact .regular (.term (rfl : leanProjTheory.termSignature 4 =
              some ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩)) hsub

private theorem projHasType_encodeName {ctx : Kernel.Context} (n : Lean.Name) :
    Preterm.HasType leanProjTheory.termSignature ctx (encodeName n) [] nameSortIdx := by
  induction n with
  | anonymous => exact .term (rfl : leanProjTheory.termSignature 5 = some ⟨[], nameSortIdx, ∅⟩)
  | str p s ih =>
      exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 6 =
        some ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩)) ih)
        (projHasType_word _)
  | num p k ih =>
      exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 7 =
        some ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩)) ih)
        (projHasType_word _)

private theorem projHasType_level {ctx : Kernel.Context} (l : VLevel) :
    Preterm.HasType leanProjTheory.termSignature ctx (level l) [] levelSortIdx := by
  induction l with
  | zero => exact .term (rfl : leanProjTheory.termSignature 8 = some ⟨[], levelSortIdx, ∅⟩)
  | param i =>
      exact .regular (.term (rfl : leanProjTheory.termSignature 9 =
        some ⟨[.regular numSortIdx ∅], levelSortIdx, ∅⟩)) (projHasType_num i)
  | succ l ih =>
      exact .regular (.term (rfl : leanProjTheory.termSignature 10 =
        some ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩)) ih
  | max a b iha ihb =>
      exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 11 =
        some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)) iha) ihb
  | imax a b iha ihb =>
      exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 12 =
        some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)) iha) ihb

private theorem projHasType_levels {ctx : Kernel.Context} (ls : List VLevel) :
    Preterm.HasType leanProjTheory.termSignature ctx (levels ls) [] levelsSortIdx := by
  induction ls with
  | nil => exact .term (rfl : leanProjTheory.termSignature 13 = some ⟨[], levelsSortIdx, ∅⟩)
  | cons l ls ih =>
      exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 14 =
        some ⟨[.regular levelSortIdx ∅, .regular levelsSortIdx ∅], levelsSortIdx, ∅⟩))
        (projHasType_level l)) ih

private theorem projHasType_world (base : Nat) :
    Preterm.HasType leanProjTheory.termSignature (pubCtx base) world [] worldSortIdx :=
  .var (binder := .regular worldSortIdx ∅) (pubCtx_zero base)

private theorem projApartTerm_hasType {base : Nat} :
    ∀ {e : Spec.Expr} {σ : Nat → Preterm} {d next n : Nat} {t : Preterm},
      (∀ i, i < d → Preterm.HasType leanProjTheory.termSignature (pubCtx base) (σ i) [] exprSortIdx) →
      e.ClosedN d →
      1 ≤ next →
      next + specBinderCount e ≤ base + 1 →
      projApartTerm σ next e = some (t, n) →
      Preterm.HasType leanProjTheory.termSignature (pubCtx base) t [] exprSortIdx
  | .bvar i, σ, d, _, _, _, hσ, hcl, _, _, h => by
      simp only [projApartTerm, projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact hσ i hcl
  | .sort l, _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTerm, projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.term (rfl : leanProjTheory.termSignature 17 =
        some ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩)) (projHasType_level l)
  | .const c ls, _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTerm, projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 18 =
        some ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩))
        (projHasType_encodeName c)) (projHasType_levels ls)
  | .app f a, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTerm, projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hf : projApartTermWith (.unary natLitUnaryBound) σ next f with
      | none => simp [hf] at h
      | some pf =>
          cases ha : projApartTermWith (.unary natLitUnaryBound) σ next a with
          | none => simp [hf, ha] at h
          | some pa =>
              simp only [hf, ha, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have htf := projApartTerm_hasType hσ hcl.1 h1 (by simp [specBinderCount] at hbd; omega) hf
              have hta := projApartTerm_hasType hσ hcl.2 h1 (by simp [specBinderCount] at hbd; omega) ha
              exact .regular (.regular (.term (rfl : leanProjTheory.termSignature 19 =
                some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩)) htf) hta
  | .lam A b, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTerm, projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hA : projApartTermWith (.unary natLitUnaryBound) σ (next + 1) A with
      | none => simp [hA] at h
      | some pA =>
          cases hb : projApartTermWith (.unary natLitUnaryBound) (bind (.var next) σ) (next + 1) b with
          | none => simp [hA, hb] at h
          | some pb =>
              simp only [hA, hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hnextLe : next ≤ base := by simp [specBinderCount] at hbd; omega
              have hxB := pubCtx_bound h1 hnextLe
              have htA := projApartTerm_hasType hσ hcl.1 (by omega)
                (by simp [specBinderCount] at hbd; omega) hA
              have hσ' : ∀ i, i < d + 1 →
                  Preterm.HasType leanProjTheory.termSignature (pubCtx base)
                    (bind (.var next) σ i) [] exprSortIdx := by
                intro i hi
                cases i with
                | zero => exact .var (binder := .bound exprSortIdx) hxB
                | succ j => exact hσ j (by omega)
              have htb := projApartTerm_hasType hσ' hcl.2 (by omega)
                (by simp [specBinderCount] at hbd; omega) hb
              exact .regular (.regular (.bound (.term (rfl : leanProjTheory.termSignature 20 =
                some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
                  exprSortIdx, ∅⟩)) hxB) htA) htb
  | .forallE A b, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTerm, projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hA : projApartTermWith (.unary natLitUnaryBound) σ (next + 1) A with
      | none => simp [hA] at h
      | some pA =>
          cases hb : projApartTermWith (.unary natLitUnaryBound) (bind (.var next) σ) (next + 1) b with
          | none => simp [hA, hb] at h
          | some pb =>
              simp only [hA, hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hnextLe : next ≤ base := by simp [specBinderCount] at hbd; omega
              have hxB := pubCtx_bound h1 hnextLe
              have htA := projApartTerm_hasType hσ hcl.1 (by omega)
                (by simp [specBinderCount] at hbd; omega) hA
              have hσ' : ∀ i, i < d + 1 →
                  Preterm.HasType leanProjTheory.termSignature (pubCtx base)
                    (bind (.var next) σ i) [] exprSortIdx := by
                intro i hi
                cases i with
                | zero => exact .var (binder := .bound exprSortIdx) hxB
                | succ j => exact hσ j (by omega)
              have htb := projApartTerm_hasType hσ' hcl.2 (by omega)
                (by simp [specBinderCount] at hbd; omega) hb
              exact .regular (.regular (.bound (.term (rfl : leanProjTheory.termSignature 21 =
                some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
                  exprSortIdx, ∅⟩)) hxB) htA) htb
  | .proj tn i s, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTerm, projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hs : projApartTermWith (.unary natLitUnaryBound) σ next s with
      | none => simp [hs] at h
      | some ps =>
          rcases ps with ⟨ts, n1⟩
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          have hts := projApartTerm_hasType (e := s) hσ hcl h1 (by simpa [specBinderCount] using hbd) hs
          exact .regular (.regular (.regular (.term (rfl : leanProjTheory.termSignature 45 =
            some ⟨[.regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅],
              exprSortIdx, ∅⟩)) (projHasType_encodeName tn)) (projHasType_num i)) hts
  | .letE _ _ _, _, _, _, _, _, _, _, _, _, h => by simp [projApartTerm, projApartTermWith] at h
  | .lit l, _, _, _, _, _, _, _, _, _, h => by cases l <;> simp [projApartTerm, projApartTermWith, LitMode.allowsCompactNat, LitMode.allowsCompactStr] at h

private theorem projExprApart_hasType {base : Nat} {e : Spec.Expr} {t : Preterm}
    (hcl : e.ClosedN 0) (hbd : specBinderCount e ≤ base)
    (h : projExprApart e = some t) :
    Preterm.HasType leanProjTheory.termSignature (pubCtx base) t [] exprSortIdx := by
  unfold projExprApart at h
  obtain ⟨⟨t', n'⟩, hpa, rfl⟩ := Option.map_eq_some_iff.mp h
  exact projApartTerm_hasType (d := 0) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    hcl le_rfl (by omega) hpa

private theorem projScopeApartAux_hasType {base H next : Nat} :
    ∀ {Γ : List Spec.Expr} {tG : Preterm} {n : Nat},
      SpecCtxClosed Γ →
      1 ≤ next →
      H + Γ.length < next →
      next + projScopeBinderCount Γ ≤ base + 1 →
      projScopeApartAux H next Γ = some (tG, n) →
      Preterm.HasType leanProjTheory.termSignature (pubCtx base) tG [] scopeSortIdx
  | [], _, _, _, _, _, _, h => by
      simp only [projScopeApartAux, projScopeApartAuxWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .term (rfl : leanProjTheory.termSignature 15 = some ⟨[], scopeSortIdx, ∅⟩)
  | A :: Γ, _, _, hΓ, h1, hlt, hbd, h => by
      simp only [projScopeApartAux, projScopeApartAuxWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hG : projScopeApartAuxWith (.unary natLitUnaryBound) H next Γ with
      | none => simp [hG] at h
      | some pG =>
          cases hA : projApartTermWith (.unary natLitUnaryBound) (projScopeVarSubst H Γ.length) next A with
          | none => simp [hG, hA] at h
          | some pA =>
              simp only [hG, hA, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have htG := projScopeApartAux_hasType (base := base) hΓ.2 h1 (by simp at hlt; omega)
                (by simp only [projScopeBinderCount] at hbd; omega) hG
              have hvarLe : H + Γ.length + 1 ≤ base := by
                simp only [List.length_cons] at hlt
                simp only [projScopeBinderCount] at hbd
                omega
              have htVar : Preterm.HasType leanProjTheory.termSignature (pubCtx base)
                  (.var (H + Γ.length + 1)) [] exprSortIdx :=
                .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) hvarLe)
              have hσ : ∀ i, i < Γ.length →
                  Preterm.HasType leanProjTheory.termSignature (pubCtx base)
                    (projScopeVarSubst H Γ.length i) [] exprSortIdx := by
                intro i hi
                exact .var (binder := .bound exprSortIdx)
                  (pubCtx_bound (by omega) (by omega))
              have htA := projApartTerm_hasType hσ hΓ.1 h1
                (by simp only [projScopeBinderCount] at hbd; omega) hA
              exact .regular (.regular (.regular (.term (rfl : leanProjTheory.termSignature 16 =
                some ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                  scopeSortIdx, ∅⟩)) htG) htVar) htA

private theorem projJudgmentApart_hasType {base U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : specBinderCount l ≤ base) (hbr : specBinderCount r ≤ base)
    (hbA : specBinderCount A ≤ base)
    (h : projJudgmentApart U l r A = some pt) :
    Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx := by
  simp only [projJudgmentApart, projJudgmentApartWith, Bind.bind, Option.bind, Pure.pure] at h
  cases htl : projExprApartWith (.unary natLitUnaryBound) l with
  | none => simp [htl] at h
  | some tl =>
      cases htr : projExprApartWith (.unary natLitUnaryBound) r with
      | none => simp [htl, htr] at h
      | some tr =>
          cases htA : projExprApartWith (.unary natLitUnaryBound) A with
          | none => simp [htl, htr, htA] at h
          | some tA =>
              simp only [htl, htr, htA, Option.some.injEq] at h; subst h
              exact .regular (.regular (.regular (.regular (.regular (.regular
                (.term (rfl : leanProjTheory.termSignature 43 =
                  some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
                    .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                    claimSortIdx, ∅⟩))
                (projHasType_world base))
                (projHasType_num U))
                (.term (rfl : leanProjTheory.termSignature 15 = some ⟨[], scopeSortIdx, ∅⟩)))
                (projExprApart_hasType hl hbl htl))
                (projExprApart_hasType hr hbr htr))
                (projExprApart_hasType hA hbA htA)

private theorem projJudgmentApartInScope_hasType {base U H : Nat}
    {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbd : projScopeJudgmentBound H Γ l r A ≤ base)
    (h : projJudgmentApartInScope U H Γ l r A = some pt) :
    Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx := by
  simp only [projJudgmentApartInScope, projJudgmentApartInScopeWith, projScopeApartWith, projExprApartInScopeWith,
    Bind.bind, Option.bind, Pure.pure] at h
  cases hG : projScopeApartAuxWith (.unary natLitUnaryBound) H (H + Γ.length + 1) Γ with
  | none => simp [hG] at h
  | some pG =>
      cases hl' : projApartTermWith (.unary natLitUnaryBound) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) l with
      | none => simp [hG, hl'] at h
      | some pl =>
          cases hr' : projApartTermWith (.unary natLitUnaryBound) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) r with
          | none => simp [hG, hl', hr'] at h
          | some pr =>
              cases hA' : projApartTermWith (.unary natLitUnaryBound) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) A with
              | none => simp [hG, hl', hr', hA'] at h
              | some pA =>
                  simp only [hG, hl', hr', hA', Option.map_some, Option.some.injEq] at h; subst h
                  unfold projScopeJudgmentBound at hbd
                  have hσ : ∀ i, i < Γ.length →
                      Preterm.HasType leanProjTheory.termSignature (pubCtx base)
                        (projScopeVarSubst H Γ.length i) [] exprSortIdx := by
                    intro i hi
                    exact .var (binder := .bound exprSortIdx)
                      (pubCtx_bound (by omega) (by omega))
                  have hbdG : H + Γ.length + 1 + projScopeBinderCount Γ ≤ base + 1 := by omega
                  have htG := projScopeApartAux_hasType hΓ (by omega) (by omega) hbdG hG
                  have htl := projApartTerm_hasType hσ hl (by omega) (by omega) hl'
                  have htr := projApartTerm_hasType hσ hr (by omega) (by omega) hr'
                  have htA := projApartTerm_hasType hσ hA (by omega) (by omega) hA'
                  exact .regular (.regular (.regular (.regular (.regular (.regular
                    (.term (rfl : leanProjTheory.termSignature 43 =
                      some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
                        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                        claimSortIdx, ∅⟩))
                    (projHasType_world base))
                    (projHasType_num U))
                    htG) htl) htr) htA

private theorem foldl_max_ge {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | a :: xs, init => by
      have ih := foldl_max_ge f xs (max init (f a))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
      · exact ih.2 x htl

private theorem projEntry_facts_hasType {base : Nat} {e : ProjAdmittedEntry}
    (hsc : projEntryScoped e = true)
    (hst : e.structInfos = extractStructInfos e.constInfos)
    (hbd : e.binderBound ≤ base) :
    ∀ f ∈ e.facts, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx := by
  have hb1 : ∀ ci ∈ e.constInfos,
      specBinderCount ci.type ≤ e.binderBound ∧
      (∀ v, ci.deltaValue? = some v → specBinderCount v ≤ e.binderBound) := by
    intro ci hci
    unfold ProjAdmittedEntry.binderBound
    set b1 := e.constInfos.foldl (fun acc ci =>
      let bT := max acc (specBinderCount ci.type)
      match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) 0
    set b2 := e.equations.foldl (fun acc df =>
      max acc (max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))) b1
    have hb2_ge : b1 ≤ b2 := (foldl_max_ge _ e.equations b1).1
    have hb3_ge : b2 ≤ e.structInfos.foldl (fun acc r => max acc (specBinderCount r.ctorTy)) b2 :=
      (foldl_max_ge _ e.structInfos b2).1
    have hci_le : (match ci.deltaValue? with
        | some v => max (specBinderCount ci.type) (specBinderCount v)
        | none => specBinderCount ci.type) ≤ b1 := by
      have hstep : ∀ (xs : List Spec.ConstInfo) (init : Nat),
          init ≤ xs.foldl (fun acc ci =>
            let bT := max acc (specBinderCount ci.type)
            match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) init ∧
          ∀ c ∈ xs, (match c.deltaValue? with
            | some v => max (specBinderCount c.type) (specBinderCount v)
            | none => specBinderCount c.type) ≤
            xs.foldl (fun acc ci =>
              let bT := max acc (specBinderCount ci.type)
              match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) init := by
        intro xs
        induction xs with
        | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
        | cons a xs ih =>
            intro init
            dsimp only [List.foldl]
            set init' := match a.deltaValue? with
              | some v => max (max init (specBinderCount a.type)) (specBinderCount v)
              | none => max init (specBinderCount a.type)
            have hih := ih init'
            have hinit_le : init ≤ init' := by
              cases hv : a.deltaValue? with
              | none => simp only [init', hv]; exact Nat.le_max_left _ _
              | some v => simp only [init', hv]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
            have ha_le : (match a.deltaValue? with
                | some v => max (specBinderCount a.type) (specBinderCount v)
                | none => specBinderCount a.type) ≤ init' := by
              cases hv : a.deltaValue? with
              | none => simp only [init', hv]; exact Nat.le_max_right _ _
              | some v =>
                  simp only [init', hv]
                  exact Nat.max_le.mpr
                    ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
                     Nat.le_max_right _ _⟩
            refine ⟨Nat.le_trans hinit_le hih.1, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | htl
            · exact Nat.le_trans ha_le hih.1
            · exact hih.2 c htl
      exact (hstep e.constInfos 0).2 ci hci
    have hci_end := Nat.le_trans hci_le (Nat.le_trans hb2_ge hb3_ge)
    cases hv : ci.deltaValue? with
    | none =>
        rw [hv] at hci_end
        exact ⟨hci_end, fun _ h => by cases h⟩
    | some v =>
        rw [hv] at hci_end
        exact ⟨Nat.le_trans (Nat.le_max_left _ _) hci_end,
          fun v' hv' => by cases hv'; exact Nat.le_trans (Nat.le_max_right _ _) hci_end⟩
  have hb2 : ∀ df ∈ e.equations,
      specBinderCount df.lhs ≤ e.binderBound ∧
      specBinderCount df.rhs ≤ e.binderBound ∧
      specBinderCount df.type ≤ e.binderBound := by
    intro df hdf
    unfold ProjAdmittedEntry.binderBound
    set b1 := e.constInfos.foldl (fun acc ci =>
      let bT := max acc (specBinderCount ci.type)
      match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) 0
    set b2 := e.equations.foldl (fun acc df =>
      max acc (max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))) b1
    have hle := (foldl_max_ge (fun df : Spec.Equation =>
      max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))
      e.equations b1).2 df hdf
    have hb3 := (foldl_max_ge (fun r : StructInfoRecord => specBinderCount r.ctorTy)
      e.structInfos b2).1
    have hall := Nat.le_trans hle hb3
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hall,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hall),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hall)⟩
  have hb3 : ∀ r ∈ e.structInfos, specBinderCount r.ctorTy ≤ e.binderBound := by
    intro r hr
    unfold ProjAdmittedEntry.binderBound
    exact (foldl_max_ge (fun r : StructInfoRecord => specBinderCount r.ctorTy) e.structInfos _).2 r hr
  simp only [projEntryScoped, Bool.and_eq_true, List.all_eq_true] at hsc
  intro f hf
  unfold ProjAdmittedEntry.facts ProjAdmittedEntry.factsWith at hf
  simp only [LitMode.allowsCompactNat, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hf
  rcases hf with ((hHas | hDelta) | hExtra) | hStruct
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hHas
    split at hres
    · simp only [projHasApartWith, Bind.bind, Option.bind, Pure.pure] at hres
      cases htA : projExprApartWith (.unary natLitUnaryBound) ci.type with
      | none => simp [htA] at hres
      | some tA =>
          simp only [htA, Option.some.injEq] at hres; subst hres
          have hciSc := hsc.1 ci hci
          simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff] at hciSc
          exact .regular (.regular (.regular (.regular
            (.term (rfl : leanProjTheory.termSignature 40 =
              some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular numSortIdx ∅,
                .regular exprSortIdx ∅], claimSortIdx, ∅⟩))
            (projHasType_world base))
            (projHasType_encodeName ci.name))
            (projHasType_num ci.uvars))
            (projExprApart_hasType hciSc.1.1 (Nat.le_trans (hb1 ci hci).1 hbd) htA)
    · cases hres
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hDelta
    split at hres
    · cases hv : ci.deltaValue? with
      | none => simp [hv] at hres
      | some v =>
          simp only [hv, projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
          cases htl : projExprApartWith (.unary natLitUnaryBound) (.const ci.name (VLevel.params ci.uvars)) with
          | none => simp [htl] at hres
          | some tl =>
              cases htr : projExprApartWith (.unary natLitUnaryBound) v with
              | none => simp [htl, htr] at hres
              | some tr =>
                  cases htT : projExprApartWith (.unary natLitUnaryBound) ci.type with
                  | none => simp [htl, htr, htT] at hres
                  | some tT =>
                      simp only [htl, htr, htT, Option.some.injEq] at hres; subst hres
                      have hciSc := hsc.1 ci hci
                      simp only [hv, specScopedAt, Bool.and_eq_true, specClosedN_iff] at hciSc
                      exact .regular (.regular (.regular (.regular (.regular
                        (.term (rfl : leanProjTheory.termSignature 41 =
                          some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
                            .regular exprSortIdx ∅, .regular exprSortIdx ∅,
                            .regular exprSortIdx ∅], claimSortIdx, ∅⟩))
                        (projHasType_world base))
                        (projHasType_num ci.uvars))
                        (projExprApart_hasType
                          (show (Spec.Expr.const ci.name (VLevel.params ci.uvars)).ClosedN 0 from trivial)
                          (Nat.zero_le _) htl))
                        (projExprApart_hasType hciSc.2.1 (Nat.le_trans ((hb1 ci hci).2 v hv) hbd) htr))
                        (projExprApart_hasType hciSc.1.1 (Nat.le_trans (hb1 ci hci).1 hbd) htT)
    · cases hres
  · obtain ⟨df, hdf, hres⟩ := List.mem_filterMap.mp hExtra
    split at hres
    · simp only [projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
      cases htl : projExprApartWith (.unary natLitUnaryBound) df.lhs with
      | none => simp [htl] at hres
      | some tl =>
          cases htr : projExprApartWith (.unary natLitUnaryBound) df.rhs with
          | none => simp [htl, htr] at hres
          | some tr =>
              cases htT : projExprApartWith (.unary natLitUnaryBound) df.type with
              | none => simp [htl, htr, htT] at hres
              | some tT =>
                  simp only [htl, htr, htT, Option.some.injEq] at hres; subst hres
                  have hdfSc := hsc.2 df hdf
                  simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff] at hdfSc
                  have hbdEq := hb2 df hdf
                  exact .regular (.regular (.regular (.regular (.regular
                    (.term (rfl : leanProjTheory.termSignature 41 =
                      some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
                        .regular exprSortIdx ∅, .regular exprSortIdx ∅,
                        .regular exprSortIdx ∅], claimSortIdx, ∅⟩))
                    (projHasType_world base))
                    (projHasType_num df.uvars))
                    (projExprApart_hasType hdfSc.1.1.1 (Nat.le_trans hbdEq.1 hbd) htl))
                    (projExprApart_hasType hdfSc.1.2.1 (Nat.le_trans hbdEq.2.1 hbd) htr))
                    (projExprApart_hasType hdfSc.2.1 (Nat.le_trans hbdEq.2.2 hbd) htT)
    · cases hres
  · obtain ⟨r, hr, hrf⟩ := List.mem_flatMap.mp hStruct
    unfold StructInfoRecord.factsWith at hrf
    simp only [List.mem_append] at hrf
    rcases hrf with hSI | hSEI
    · cases hsf : r.structInfoFactWith? (.unary natLitUnaryBound) with
      | none => simp [hsf] at hSI
      | some f' =>
          simp only [hsf, List.mem_singleton] at hSI; subst hSI
          simp only [StructInfoRecord.structInfoFactWith?, projStructInfoApartWith,
            Bind.bind, Option.bind, Pure.pure] at hsf
          cases htC : projExprApartWith (.unary natLitUnaryBound) r.ctorTy with
          | none => simp [htC] at hsf
          | some tC =>
              simp only [htC, Option.some.injEq] at hsf; subst hsf
              obtain ⟨_, _, _, uCtor, _, _, hCtorMem⟩ := extractStructInfos_sound (hst ▸ hr)
              have hCtorSc := hsc.1 _ hCtorMem
              simp only [specScopedAt, Spec.ConstInfo.type, Bool.and_eq_true, specClosedN_iff]
                at hCtorSc
              exact .regular (.regular (.regular (.regular (.regular (.regular (.regular (.regular
                (.regular
                (.term (rfl : leanProjTheory.termSignature 52 =
                  some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
                    .regular numSortIdx ∅, .regular numSortIdx ∅, .regular numSortIdx ∅,
                    .regular numSortIdx ∅, .regular exprSortIdx ∅, .regular levelSortIdx ∅],
                    claimSortIdx, ∅⟩))
                (projHasType_world base))
                (projHasType_encodeName r.tn))
                (projHasType_encodeName r.ctor))
                (projHasType_num r.nL))
                (projHasType_num r.nP))
                (projHasType_num r.nI))
                (projHasType_num r.nF))
                (projExprApart_hasType hCtorSc.1.1 (Nat.le_trans (hb3 r hr) hbd) htC))
                (projHasType_level r.lT)
    · cases hsef : r.structEtaInfoFact? with
      | none => simp [hsef] at hSEI
      | some f' =>
          simp only [hsef, List.mem_singleton] at hSEI; subst hSEI
          unfold StructInfoRecord.structEtaInfoFact? at hsef
          split at hsef
          · cases hsef
            exact .regular (.regular (.regular (.regular (.regular (.regular
              (.term (rfl : leanProjTheory.termSignature 53 =
                some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
                  .regular numSortIdx ∅, .regular numSortIdx ∅, .regular numSortIdx ∅],
                  claimSortIdx, ∅⟩))
              (projHasType_world base))
              (projHasType_encodeName r.tn))
              (projHasType_encodeName r.ctor))
              (projHasType_num r.nL))
              (projHasType_num r.nP))
              (projHasType_num r.nF)
          · cases hsef

private theorem projApartTerm_isSome_of_noLetLit :
    ∀ {e : Spec.Expr} (σ : Nat → Preterm) (next : Nat),
      specNoLetLit e = true → (projApartTerm σ next e).isSome = true
  | .bvar _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, σ, next, h => by
      simp only [specNoLetLit, Bool.and_eq_true] at h
      obtain ⟨pf, hf⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit σ next h.1)
      obtain ⟨pa, ha⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit σ next h.2)
      simp [projApartTerm, projApartTermWith, show projApartTermWith (.unary natLitUnaryBound) σ next f = some pf from hf,
        show projApartTermWith (.unary natLitUnaryBound) σ next a = some pa from ha]
  | .lam A b, σ, next, h => by
      simp only [specNoLetLit, Bool.and_eq_true] at h
      obtain ⟨pA, hA⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit σ (next + 1) h.1)
      obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit (bind (.var next) σ) (next + 1) h.2)
      simp [projApartTerm, projApartTermWith, show projApartTermWith (.unary natLitUnaryBound) σ (next + 1) A = some pA from hA,
        show projApartTermWith (.unary natLitUnaryBound) (bind (.var next) σ) (next + 1) b = some pb from hb]
  | .forallE A b, σ, next, h => by
      simp only [specNoLetLit, Bool.and_eq_true] at h
      obtain ⟨pA, hA⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit σ (next + 1) h.1)
      obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit (bind (.var next) σ) (next + 1) h.2)
      simp [projApartTerm, projApartTermWith, show projApartTermWith (.unary natLitUnaryBound) σ (next + 1) A = some pA from hA,
        show projApartTermWith (.unary natLitUnaryBound) (bind (.var next) σ) (next + 1) b = some pb from hb]
  | .proj _ _ s, σ, next, h => by
      simp only [specNoLetLit] at h
      obtain ⟨ps, hs⟩ := Option.isSome_iff_exists.mp (projApartTerm_isSome_of_noLetLit σ next h)
      simp [projApartTerm, projApartTermWith, show projApartTermWith (.unary natLitUnaryBound) σ next s = some ps from hs]
  | .letE _ _ _, _, _, h => by simp [specNoLetLit] at h
  | .lit _, _, _, h => by simp [specNoLetLit] at h

private theorem mem_mapM_zipIdx {ε α β : Type} {f : α × Nat → Except ε β} :
    ∀ {xs : List α} {k : Nat} {ys : List β},
      (xs.zipIdx k).mapM f = .ok ys →
      ∀ x ∈ xs, ∃ idx y, y ∈ ys ∧ f (x, idx) = .ok y
  | [], _, _, h, _, hx => by cases hx
  | a :: xs, k, ys, h, x, hx => by
      simp only [List.zipIdx_cons, List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hfa : f (a, k) with
      | error _ => simp [hfa] at h
      | ok ya =>
          cases hrest : (xs.zipIdx (k + 1)).mapM f with
          | error _ => simp [hfa, hrest] at h
          | ok yr =>
              simp only [hfa, hrest, Except.ok.injEq] at h; subst h
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ⟨k, ya, List.mem_cons_self, hfa⟩
              · obtain ⟨idx, y, hy, hfy⟩ := mem_mapM_zipIdx hrest x htl
                exact ⟨idx, y, List.mem_cons_of_mem _ hy, hfy⟩

/-- **End-to-end unified as-written trust theorem from `buildProjDeclStatementsWithBlocks`:**
starting solely from
1. `built : buildProjDeclStatementsWithBlocks vOf (earlier ++ d :: later) = .ok ss` and
2. `checked : ProofEncoding.readExport? leanProjTheory projRuleNames.size file (publicProjDeclTheoremDeclsWithLevels ss axLevels) = some result`,
derives the exact admitted prefix history `prior` of `earlier`, its distinctness (`Nodup`), its
`SpecEnvWF` well-formedness, its `NatLiteralsReady` license whenever `d` contains as-written
natural-number literals, and `AsWrittenProjDeclValid` for `d` over `prior` (with zero external
premises on `expected`, `hnd`, `hstruct`, `hwf`, or `Nat` blocks). -/
theorem shipped_mmb_replay_proj_asWritten_end_to_end
    {vOf : BlockMap}
    {earlier later : List ArenaProjDecl} {d : ArenaProjDecl}
    {ss : List PublicProjDeclStatement} {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildProjDeclStatementsWithBlocks vOf (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanProjTheory projRuleNames.size file
      (publicProjDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    specVerifyBytes? leanProjBytes leanProjDecls = some leanProjTheory ∧
    ∃ prior : List ProjAdmittedEntry,
      projDeclHistoryWithBlocks vOf earlier = some prior ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      AsWrittenProjDeclValid (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d := by
  obtain ⟨prior, s, hPrior, hsMem, hNatOk, hmk⟩ :=
    proj_decl_statement_at_aux (hist := []) (seen := []) built
  rw [List.nil_append] at hNatOk hmk
  obtain ⟨allEntries, hAll, hndAll, hscAll, hstAll⟩ :=
    proj_decl_history_invariants_aux (hist := []) .nil (fun _ h => nomatch h) (fun _ h => nomatch h) built
  rw [List.nil_append] at hndAll hscAll hstAll
  have hpriorSub : ∀ e ∈ prior, e ∈ allEntries := by
    rw [projDeclHistoryWithBlocks_append, hPrior] at hAll
    cases hTail : projDeclHistoryWithBlocks vOf (d :: later) with
    | none => simp [hTail] at hAll
    | some tail =>
        simp only [hTail, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hAll
        subst hAll
        exact fun e he => List.mem_append_left _ he
  have hndPriorNames : (prior.flatMap ProjAdmittedEntry.names).Nodup := by
    rw [projDeclHistoryWithBlocks_append, hPrior] at hAll
    cases hTail : projDeclHistoryWithBlocks vOf (d :: later) with
    | none => simp [hTail] at hAll
    | some tail =>
        simp only [hTail, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hAll
        subst hAll
        rw [List.flatMap_append, List.nodup_append] at hndAll
        exact hndAll.1
  have hndPrior : ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup := by
    have hm : (prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name =
        prior.flatMap ProjAdmittedEntry.names := by
      rw [List.map_flatMap]; rfl
    rw [hm]; exact hndPriorNames
  have hscPrior : ∀ e ∈ prior, projEntryScoped e = true :=
    fun e he => hscAll e (hpriorSub e he)
  have hstPrior : ∀ e ∈ prior, e.structInfos = extractStructInfos e.constInfos :=
    fun e he => hstAll e (hpriorSub e he)
  have hstructPrior : ∀ e ∈ prior, ∀ r ∈ e.structInfos,
      r.DeclaredIn e.constInfos :=
    fun e he r hr => extractStructInfos_sound (hstPrior e he ▸ hr)
  have hwfPrior : SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) :=
    specEnvWF_of_projEntryScoped hscPrior
  have hNatReady : d.usesAsWrittenNatLit = true →
      NatLiteralsReady (specEnvOfProjHistory prior) .safe :=
    fun hu => natLiteralsReady_of_projHistoryHasNat hndPrior (hNatOk hu)
  have hCitedFactsOk : ∀ (cited : List ProjAdmittedEntry) (base : Nat),
      (∀ e ∈ cited, e ∈ prior) →
      (∀ e ∈ cited, e.binderBound ≤ base) →
      checkProjDeclWorldFacts prior (cited.flatMap ProjAdmittedEntry.facts) = true ∧
      ∀ f ∈ cited.flatMap ProjAdmittedEntry.facts,
        Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx := by
    intro cited base hsub hbd
    refine ⟨checkProjDeclWorldFacts_of_subset hsub, fun f hf => ?_⟩
    obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
    exact projEntry_facts_hasType (hscPrior e (hsub e he)) (hstPrior e (hsub e he)) (hbd e he) f hfe
  have hLetClaimsTyped : ∀ (U : Nat) (lbl : String) (lcs : List ProjLetClaim),
      ((d.letObligations.zipIdx).mapM fun (ob, i) => mkProjLetClaim prior U lbl i ob) = .ok lcs →
      (∀ lc ∈ lcs, (⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩ : TheoremDecl) ∈
        publicProjDeclTheoremDeclsWithLevels ss axLevels) →
      ∀ ob ∈ d.letObligations,
        Spec.TypedHasType true .strictNeverZero
          (specEnvOfProjHistory prior) (specEqsOfProjHistory prior)
          U .safe (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type := by
    intro U lbl lcs hlcs hmemAll ob hob
    obtain ⟨idx, lc, hlcMem, hmkLc⟩ := mem_mapM_zipIdx hlcs ob hob
    simp only [mkProjLetClaim, mkProjLetClaimWith, Bind.bind, Except.bind, Pure.pure, Except.pure] at hmkLc
    cases hconcl : projLetClaimConclusionWith U (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob with
    | none => simp [hconcl] at hmkLc
    | some pt =>
        simp only [hconcl] at hmkLc
        cases hpack : packWorldFacts (.unary natLitUnaryBound)
            ((citedProjLetAdmittedWith prior ob).flatMap (ProjAdmittedEntry.factsWith (.unary natLitUnaryBound))) with
        | error _ => simp [hpack] at hmkLc
        | ok pfacts =>
            simp only [hpack, Except.ok.injEq] at hmkLc
            have hpfEq := packWorldFacts_eq_of_noWConj (mode := .unary natLitUnaryBound) rfl hpack
            subst hpfEq; subst hmkLc
            have hsub : ∀ e ∈ citedProjLetAdmitted prior ob, e ∈ prior := fun e he =>
              List.mem_reverse.mp (collectCitedProjRev_subset _ prior.reverse (List.mem_reverse.mp he))
            have hfb_le : ∀ e ∈ citedProjLetAdmitted prior ob,
                e.binderBound ≤ projLetFactsBound (citedProjLetAdmitted prior ob) :=
              (foldl_max_ge ProjAdmittedEntry.binderBound (citedProjLetAdmitted prior ob) 0).2
            have hbound_ge : projLetFactsBound (citedProjLetAdmitted prior ob) ≤
                projLetClaimBound (projLetFactsBound (citedProjLetAdmitted prior ob)) ob := by
              unfold projLetClaimBound projScopeJudgmentBound; omega
            obtain ⟨hlic, hht⟩ := hCitedFactsOk (citedProjLetAdmitted prior ob)
              (projLetClaimBound (projLetFactsBound (citedProjLetAdmitted prior ob)) ob)
              hsub (fun e he => Nat.le_trans (hfb_le e he) hbound_ge)
            have hct := projJudgmentApartInScope_hasType ob.ctxClosed ob.valClosed ob.valClosed
              ob.typeClosed le_rfl hconcl
            have hH : projLetFactsBound (citedProjLetAdmitted prior ob) + ob.ctx.length ≤
                projLetClaimBound (projLetFactsBound (citedProjLetAdmitted prior ob)) ob := by
              unfold projLetClaimBound projScopeJudgmentBound; omega
            exact (shipped_mmb_replay_proj_let_trust_theorem hndPrior hstructPrior hwfPrior checked
              (hmemAll _ hlcMem) hlic hht hct hH ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed
              hconcl).2
  refine ⟨leanProjTheory_verified, prior, hPrior, hndPrior, hwfPrior, ?_⟩
  cases d with
  | induct _ => trivial
  | quot _ => trivial
  | thm t =>
      simp only [mkPublicProjDeclStatement, mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure] at hmk
      cases hlbl : projMM0Label t.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hconcl : projJudgmentApart t.levelParams.length t.value t.value t.type with
          | none => simp [hconcl] at hmk
          | some concl =>
              simp only [hconcl] at hmk
              cases hform : projJudgmentApart t.levelParams.length t.type t.type (.sort .zero) with
              | none => simp [hform] at hmk
              | some formConcl =>
                  simp only [hform] at hmk
                  cases hlcs : ((ArenaProjDeclM.thm t).letObligations.zipIdx.mapM fun (ob, i) =>
                      mkProjLetClaimWith prior t.levelParams.length lbl i ob) with
                  | error _ => simp [hlcs] at hmk
                  | ok lcs =>
                      simp only [hlcs] at hmk
                      cases hpack : packWorldFacts (.unary natLitUnaryBound)
                          ((citedProjAdmittedWith prior (.thm t)).flatMap (ProjAdmittedEntry.factsWith (.unary natLitUnaryBound))) with
                      | error _ => simp [hpack] at hmk
                      | ok pfacts =>
                          simp only [hpack] at hmk
                          cases hfpack : packWorldFacts (.unary natLitUnaryBound)
                              ((citedProjTypeAdmittedWith prior (.thm t)).flatMap (ProjAdmittedEntry.factsWith (.unary natLitUnaryBound))) with
                          | error _ => simp [hfpack] at hmk
                          | ok fpfacts =>
                              have hpfEq := packWorldFacts_eq_of_noWConj (mode := .unary natLitUnaryBound) rfl hpack
                              have hfpfEq := packWorldFacts_eq_of_noWConj (mode := .unary natLitUnaryBound) rfl hfpack
                              subst hpfEq; subst hfpfEq
                              have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevels s axLevels,
                                  td ∈ publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                                fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                              simp only [hfpack, Except.ok.injEq] at hmk
                              rw [← hmk] at hInExp
                              have hLetTyped := hLetClaimsTyped t.levelParams.length lbl lcs hlcs
                                (fun lc hlc => hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevels]
                                  exact List.mem_append_left _ (List.mem_append_left _
                                    (List.mem_map.mpr ⟨lc, hlc, rfl⟩))))
                              -- Formation claim (`__prop`)
                              have hfSub : ∀ e ∈ citedProjTypeAdmitted prior (.thm t), e ∈ prior := fun e he =>
                                List.mem_reverse.mp (collectCitedProjRev_subset _ prior.reverse (List.mem_reverse.mp he))
                              have hfBd := foldl_max_ge ProjAdmittedEntry.binderBound
                                (citedProjTypeAdmitted prior (.thm t)) (specBinderCount t.type)
                              obtain ⟨hfLic, hfHt⟩ := hCitedFactsOk _ _ hfSub hfBd.2
                              have hfCt := projJudgmentApart_hasType t.typeClosed t.typeClosed
                                (show (Spec.Expr.sort .zero).ClosedN 0 from trivial)
                                hfBd.1 hfBd.1 (Nat.zero_le _) hform
                              have hfMem : (⟨pubCtx _, _, formConcl⟩ : TheoremDecl) ∈
                                  publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                                hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevels]
                                  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                              have hForm := (shipped_mmb_replay_proj_trust_theorem (A := .sort .zero)
                                hndPrior hstructPrior hwfPrior checked hfMem hfLic hfHt hfCt
                                t.typeClosed t.typeClosed trivial hform).2
                              -- Main value claim
                              have hvSub : ∀ e ∈ citedProjAdmitted prior (.thm t), e ∈ prior := fun e he =>
                                List.mem_reverse.mp (collectCitedProjRev_subset _ prior.reverse (List.mem_reverse.mp he))
                              have hvBd := foldl_max_ge ProjAdmittedEntry.binderBound
                                (citedProjAdmitted prior (.thm t)) (projDeclBinderBase (.thm t))
                              obtain ⟨hvLic, hvHt⟩ := hCitedFactsOk _ _ hvSub hvBd.2
                              have hbv : specBinderCount t.value ≤ _ :=
                                Nat.le_trans (Nat.le_max_left _ _) hvBd.1
                              have hbt : specBinderCount t.type ≤ _ :=
                                Nat.le_trans (Nat.le_max_right _ _) hvBd.1
                              have hvCt := projJudgmentApart_hasType t.valueClosed t.valueClosed t.typeClosed
                                hbv hbv hbt hconcl
                              have hvMem : (⟨pubCtx _, _, concl⟩ : TheoremDecl) ∈
                                  publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                                hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevels]
                                  exact List.mem_append_right _ List.mem_cons_self)
                              have hVal := (shipped_mmb_replay_proj_trust_theorem hndPrior hstructPrior
                                hwfPrior checked hvMem hvLic hvHt hvCt
                                t.valueClosed t.valueClosed t.typeClosed hconcl).2
                              -- Unified as-written relation for both type and value
                              have hTrTy := specRawExpr_asWrittenTr t.rawType
                                (fun hnl => hNatReady (by
                                  rw [specNoLit_eq_specNoNatLit_of_natBounded t.rawType.asWrittenNatBounded] at hnl
                                  simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
                                (fun ob hob => hLetTyped ob (List.mem_append_left _ hob))
                              have hTrVal := specRawExpr_asWrittenTr t.rawValue
                                (fun hnl => hNatReady (by
                                  rw [specNoLit_eq_specNoNatLit_of_natBounded t.rawValue.asWrittenNatBounded] at hnl
                                  simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
                                (fun ob hob => hLetTyped ob (List.mem_append_right _ hob))
                              exact ⟨hTrTy, hTrVal, hForm, hVal⟩
  | defn dfn =>
      simp only [mkPublicProjDeclStatement, mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure] at hmk
      cases hlbl : projMM0Label dfn.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hconcl : projJudgmentApart dfn.levelParams.length dfn.value dfn.value dfn.type with
          | none => simp [hconcl] at hmk
          | some concl =>
              simp only [hconcl] at hmk
              cases hlcs : ((ArenaProjDeclM.defn dfn).letObligations.zipIdx.mapM fun (ob, i) =>
                  mkProjLetClaimWith prior dfn.levelParams.length lbl i ob) with
              | error _ => simp [hlcs] at hmk
              | ok lcs =>
                  simp only [hlcs] at hmk
                  cases hpack : packWorldFacts (.unary natLitUnaryBound)
                      ((citedProjAdmittedWith prior (.defn dfn)).flatMap (ProjAdmittedEntry.factsWith (.unary natLitUnaryBound))) with
                  | error _ => simp [hpack] at hmk
                  | ok pfacts =>
                      have hpfEq := packWorldFacts_eq_of_noWConj (mode := .unary natLitUnaryBound) rfl hpack
                      subst hpfEq
                      have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevels s axLevels,
                          td ∈ publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                        fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                      simp only [hpack, Except.ok.injEq] at hmk
                      rw [← hmk] at hInExp
                      have hLetTyped := hLetClaimsTyped dfn.levelParams.length lbl lcs hlcs
                        (fun lc hlc => hInExp _ (by
                          simp only [projDeclTheoremDeclsWithLevels]
                          exact List.mem_append_left _ (List.mem_append_left _
                            (List.mem_map.mpr ⟨lc, hlc, rfl⟩))))
                      have hvSub : ∀ e ∈ citedProjAdmitted prior (.defn dfn), e ∈ prior := fun e he =>
                        List.mem_reverse.mp (collectCitedProjRev_subset _ prior.reverse (List.mem_reverse.mp he))
                      have hvBd := foldl_max_ge ProjAdmittedEntry.binderBound
                        (citedProjAdmitted prior (.defn dfn)) (projDeclBinderBase (.defn dfn))
                      obtain ⟨hvLic, hvHt⟩ := hCitedFactsOk _ _ hvSub hvBd.2
                      have hbv : specBinderCount dfn.value ≤ _ :=
                        Nat.le_trans (Nat.le_max_left _ _) hvBd.1
                      have hbt : specBinderCount dfn.type ≤ _ :=
                        Nat.le_trans (Nat.le_max_right _ _) hvBd.1
                      have hvCt := projJudgmentApart_hasType dfn.valueClosed dfn.valueClosed dfn.typeClosed
                        hbv hbv hbt hconcl
                      have hvMem : (⟨pubCtx _, _, concl⟩ : TheoremDecl) ∈
                          publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                        hInExp _ (by
                          simp only [projDeclTheoremDeclsWithLevels]
                          exact List.mem_append_right _ List.mem_cons_self)
                      have hVal := (shipped_mmb_replay_proj_trust_theorem hndPrior hstructPrior
                        hwfPrior checked hvMem hvLic hvHt hvCt
                        dfn.valueClosed dfn.valueClosed dfn.typeClosed hconcl).2
                      have hTrTy := specRawExpr_asWrittenTr dfn.rawType
                        (fun hnl => hNatReady (by
                          rw [specNoLit_eq_specNoNatLit_of_natBounded dfn.rawType.asWrittenNatBounded] at hnl
                          simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
                        (fun ob hob => hLetTyped ob (List.mem_append_left _ hob))
                      have hTrVal := specRawExpr_asWrittenTr dfn.rawValue
                        (fun hnl => hNatReady (by
                          rw [specNoLit_eq_specNoNatLit_of_natBounded dfn.rawValue.asWrittenNatBounded] at hnl
                          simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
                        (fun ob hob => hLetTyped ob (List.mem_append_right _ hob))
                      exact ⟨hTrTy, hTrVal, hVal⟩
  | axm a =>
      simp only [mkPublicProjDeclStatement, mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure] at hmk
      cases hlbl : projMM0Label a.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hlcs : ((ArenaProjDeclM.axm a).letObligations.zipIdx.mapM fun (ob, i) =>
              mkProjLetClaimWith prior a.levelParams.length lbl i ob) with
          | error _ => simp [hlcs] at hmk
          | ok lcs =>
              simp only [hlcs] at hmk
              cases hpack : packWorldFacts (.unary natLitUnaryBound)
                  ((citedProjAdmittedWith prior (.axm a)).flatMap (ProjAdmittedEntry.factsWith (.unary natLitUnaryBound))) with
              | error _ => simp [hpack] at hmk
              | ok pfacts =>
                  have hpfEq := packWorldFacts_eq_of_noWConj (mode := .unary natLitUnaryBound) rfl hpack
                  subst hpfEq
                  have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevels s axLevels,
                      td ∈ publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                    fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                  simp only [hpack, Except.ok.injEq] at hmk
                  rw [← hmk] at hInExp
                  have hLetTyped := hLetClaimsTyped a.levelParams.length lbl lcs hlcs
                    (fun lc hlc => hInExp _ (by
                      simp only [projDeclTheoremDeclsWithLevels]
                      exact List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)))
                  have hTypeNoLetLit : specNoLetLit a.type = true := by
                    rw [← a.rawType.zeta_eq]
                    exact specZeta_noLetLit a.rawType.noLit
                  obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp
                    (projApartTerm_isSome_of_noLetLit (fun _ => .var 1) 1 hTypeNoLetLit)
                  have hconcl : projAxiomFormation? a (axLevels a.name) =
                      some (op .eq [world, num a.levelParams.length, op .empty [],
                        pa.1, pa.1, op .univ [level (axLevels a.name)]]) := by
                    simp [projAxiomFormation?, projAxiomFormationWith?, projJudgmentApartWith,
                      projExprApartWith, projApartTermWith,
                      show projApartTermWith (.unary natLitUnaryBound) (fun _ => .var 1) 1 a.type = some pa from hpa]
                  have haSub : ∀ e ∈ citedProjAdmitted prior (.axm a), e ∈ prior := fun e he =>
                    List.mem_reverse.mp (collectCitedProjRev_subset _ prior.reverse (List.mem_reverse.mp he))
                  have haBd := foldl_max_ge ProjAdmittedEntry.binderBound
                    (citedProjAdmitted prior (.axm a)) (projDeclBinderBase (.axm a))
                  obtain ⟨haLic, haHt⟩ := hCitedFactsOk _ _ haSub haBd.2
                  have haCt := projJudgmentApart_hasType a.typeClosed a.typeClosed
                    (show (Spec.Expr.sort (axLevels a.name)).ClosedN 0 from trivial)
                    haBd.1 haBd.1 (Nat.zero_le _) hconcl
                  have haMem : (⟨pubCtx _, _, op .eq [world, num a.levelParams.length, op .empty [],
                      pa.1, pa.1, op .univ [level (axLevels a.name)]]⟩ : TheoremDecl) ∈
                      publicProjDeclTheoremDeclsWithLevels ss axLevels :=
                    hInExp _ (by
                      simp only [projDeclTheoremDeclsWithLevels, hconcl]
                      exact List.mem_append_right _ List.mem_cons_self)
                  have hForm := (shipped_mmb_replay_proj_trust_theorem (A := .sort (axLevels a.name))
                    hndPrior hstructPrior hwfPrior checked haMem haLic haHt haCt
                    a.typeClosed a.typeClosed trivial hconcl).2
                  have hTrTy := specRawExpr_asWrittenTr a.rawType
                    (fun hnl => hNatReady (by
                      rw [specNoLit_eq_specNoNatLit_of_natBounded a.rawType.asWrittenNatBounded] at hnl
                      simp [ArenaProjDeclM.usesAsWrittenNatLit, hnl]))
                    (fun ob hob => hLetTyped ob hob)
                  exact ⟨hTrTy, axLevels a.name, hForm⟩

/-! ## Section 4: Positive and Negative Controls -/

namespace Controls

def kProdNat : Lean.Name := `ProdNat
def kProdNatMk : Lean.Name := `ProdNat.mk

def prodNatMkTy : Spec.Expr :=
  .forallE (.const Spec.natName []) (.forallE (.const Spec.natName []) (.const kProdNat []))

def prodNatIndInfo : Spec.ConstInfo :=
  .inductInfo kProdNat 0 (.sort (.succ .zero)) 0 0 0 [kProdNat] [kProdNatMk] false false false

def prodNatMkInfo : Spec.ConstInfo :=
  .ctorInfo kProdNatMk 0 prodNatMkTy kProdNat 0 0 2 false

/-- Minimal Prelude-compatible environment with `Nat` (`Nat.zero`, `Nat.succ`) and a 2-field
structure `ProdNat` (`ProdNat.mk : Nat → Nat → ProdNat`). -/
def natProdEnv : Spec.Env :=
  ((((Spec.Env.empty.extend Spec.natInductInfo).extend Spec.natZeroInfo).extend
    Spec.natSuccInfo).extend prodNatIndInfo).extend prodNatMkInfo

theorem natProdEnv_lookup_nat : natProdEnv.lookup Spec.natName = some Spec.natInductInfo := by
  simp [natProdEnv, Spec.Env.extend, Spec.Env.empty, Spec.ConstInfo.name,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, prodNatIndInfo, prodNatMkInfo,
    Spec.natName, Spec.natZeroName, Spec.natSuccName, kProdNat, kProdNatMk]

theorem natProdEnv_lookup_zero : natProdEnv.lookup Spec.natZeroName = some Spec.natZeroInfo := by
  simp [natProdEnv, Spec.Env.extend, Spec.Env.empty, Spec.ConstInfo.name,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, prodNatIndInfo, prodNatMkInfo,
    Spec.natName, Spec.natZeroName, Spec.natSuccName, kProdNat, kProdNatMk]

theorem natProdEnv_lookup_succ : natProdEnv.lookup Spec.natSuccName = some Spec.natSuccInfo := by
  simp [natProdEnv, Spec.Env.extend, Spec.Env.empty, Spec.ConstInfo.name,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, prodNatIndInfo, prodNatMkInfo,
    Spec.natName, Spec.natZeroName, Spec.natSuccName, kProdNat, kProdNatMk]

theorem natProdEnv_lookup_prod : natProdEnv.lookup kProdNat = some prodNatIndInfo := by
  simp [natProdEnv, Spec.Env.extend, Spec.Env.empty, Spec.ConstInfo.name,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, prodNatIndInfo, prodNatMkInfo,
    Spec.natName, Spec.natZeroName, Spec.natSuccName, kProdNat, kProdNatMk]

theorem natProdEnv_lookup_mk : natProdEnv.lookup kProdNatMk = some prodNatMkInfo := by
  simp [natProdEnv, Spec.Env.extend, Spec.Env.empty, Spec.ConstInfo.name,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, prodNatIndInfo, prodNatMkInfo,
    Spec.natName, Spec.natZeroName, Spec.natSuccName, kProdNat, kProdNatMk]

theorem natProdEnv_natReady : NatLiteralsReady natProdEnv .safe where
  nat := natProdEnv_lookup_nat
  natZero := ⟨Spec.natZeroInfo, natProdEnv_lookup_zero, Spec.allowed_ctor, rfl, rfl⟩
  natSucc := ⟨Spec.natSuccInfo, natProdEnv_lookup_succ, Spec.allowed_ctor, rfl, rfl⟩

/-- Combined as-written expression exercising `letE`, `.proj`, and `.lit (.natVal _)` together:
`let p : ProdNat := ProdNat.mk 1 2; p.1`. -/
def exLetProjLit : Spec.Expr :=
  .letE (.const kProdNat [])
    (.app (.app (.const kProdNatMk []) (.lit (.natVal 1))) (.lit (.natVal 2)))
    (.proj kProdNat 1 (.bvar 0))

/-- Lowered `specZeta (expandNatLits exLetProjLit)`:
`(ProdNat.mk (Nat.succ Nat.zero) (Nat.succ (Nat.succ Nat.zero))).1`. -/
def exLetProjLitLowered : Spec.Expr :=
  .proj kProdNat 1
    (.app (.app (.const kProdNatMk []) (natLitSpecExpr 1)) (natLitSpecExpr 2))

private theorem prodNat_const_typed {Γ : List Spec.LocalDecl} :
    Spec.TypedHasType true .strictNeverZero natProdEnv (fun _ => False) 0 .safe Γ
      (.const kProdNat []) (.sort (.succ .zero)) :=
  Spec.TypedDefEq.constDF (ls := []) (ls' := []) natProdEnv_lookup_prod
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
    (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

private theorem nat_const_typed {Γ : List Spec.LocalDecl} :
    Spec.TypedHasType true .strictNeverZero natProdEnv (fun _ => False) 0 .safe Γ
      (.const Spec.natName []) (.sort (.succ .zero)) :=
  Spec.TypedDefEq.constDF (ls := []) (ls' := []) natProdEnv_lookup_nat
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
    (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

private theorem prodNatMk_const_typed {Γ : List Spec.LocalDecl} :
    Spec.TypedHasType true .strictNeverZero natProdEnv (fun _ => False) 0 .safe Γ
      (.const kProdNatMk []) prodNatMkTy :=
  Spec.TypedDefEq.constDF (ls := []) (ls' := []) natProdEnv_lookup_mk
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
    (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

private theorem proj1_of_pair {Γ : List Spec.LocalDecl} {s₁ s₂ : Spec.Expr}
    (hs : Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe Γ
      s₁ s₂ (.const kProdNat [])) :
    Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe Γ
      (.proj kProdNat 1 s₁) (.proj kProdNat 1 s₂) (.const Spec.natName []) := by
  refine Spec.TypedDefEq.projDF (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.const Spec.natName [], .const Spec.natName []])
    (BC := .const kProdNat []) (fieldLvl := .succ .zero)
    (rTys := [prodNatMkTy, .forallE (.const Spec.natName []) (.const kProdNat [])])
    (stepDoms := [.const Spec.natName []])
    (stepBodies := [.forallE (.const Spec.natName []) (.const kProdNat [])])
    (finalBody := .const kProdNat [])
    rfl natProdEnv_lookup_prod natProdEnv_lookup_mk rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ h => by cases h) (by decide) prodNat_const_typed hs rfl rfl rfl rfl
    ?_ ?_ ?_ rfl nat_const_typed (Or.inl (Spec.ProjControl.succ_zero_allowed .strictNeverZero))
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | k + 1, hk => exact absurd hk (by omega)
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | k + 1, hk => exact absurd hk (by omega)
  · intro ⟨k, hk⟩ _ hnp _
    exact absurd (Spec.ProjControl.succ_zero_allowed .strictNeverZero) hnp

/-- **Positive control P1 (`letE` + `.proj` + `.lit` simultaneously):**
`let p : ProdNat := ProdNat.mk 1 2; p.1` satisfies BOTH:
1. `SpecAsWrittenTr natProdEnv (fun _ => False) 0 [] exLetProjLit exLetProjLitLowered`, AND
2. `Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe [] exLetProjLit (natLitSpecExpr 2) Nat`
   (direct in-relation definitional equality from the raw as-written term to `2`!). -/
theorem positive_control_let_proj_natLit :
    SpecAsWrittenTr natProdEnv (fun _ => False) 0 [] exLetProjLit exLetProjLitLowered ∧
    Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      exLetProjLit (natLitSpecExpr 2) (.const Spec.natName []) := by
  have h1 := natLitSpecExpr_defEq_lit (pg := .strictNeverZero) (eqs := fun _ => False) (U := 0)
    (Γ := []) natProdEnv_natReady 1
  have h2 := natLitSpecExpr_defEq_lit (pg := .strictNeverZero) (eqs := fun _ => False) (U := 0)
    (Γ := []) natProdEnv_natReady 2
  have hPairUn : Spec.TypedHasType true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      (.app (.app (.const kProdNatMk []) (natLitSpecExpr 1)) (natLitSpecExpr 2))
      (.const kProdNat []) :=
    .appDF (.appDF prodNatMk_const_typed h1.2) h2.2
  have hPairLitEq : Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      (.app (.app (.const kProdNatMk []) (.lit (.natVal 1))) (.lit (.natVal 2)))
      (.app (.app (.const kProdNatMk []) (natLitSpecExpr 1)) (natLitSpecExpr 2))
      (.const kProdNat []) :=
    .appDF (.appDF prodNatMk_const_typed h1.1) h2.1
  have hPairLit : Spec.TypedHasType true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      (.app (.app (.const kProdNatMk []) (.lit (.natVal 1))) (.lit (.natVal 2)))
      (.const kProdNat []) :=
    .trans hPairLitEq (.symm hPairLitEq)
  have hTr : SpecAsWrittenTr natProdEnv (fun _ => False) 0 [] exLetProjLit exLetProjLitLowered :=
    .letE hPairUn
      (.const (fun _ h => by cases h))
      (.app (.app (.const (fun _ h => by cases h))
          (.natLit natProdEnv_natReady (by decide) h1.1))
        (.natLit natProdEnv_natReady (by decide) h2.1))
      (.proj (.bvar rfl))
  have hBodyTyped : Spec.TypedHasType true .strictNeverZero natProdEnv (fun _ => False) 0 .safe
      [.ldecl (.const kProdNat [])
        (.app (.app (.const kProdNatMk []) (.lit (.natVal 1))) (.lit (.natVal 2)))]
      (.proj kProdNat 1 (.bvar 0)) (.const Spec.natName []) :=
    proj1_of_pair (.bvar .zeroL)
  have hZeta : Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      exLetProjLit
      (.proj kProdNat 1 (.app (.app (.const kProdNatMk []) (.lit (.natVal 1))) (.lit (.natVal 2))))
      (.const Spec.natName []) :=
    .zeta rfl hPairLit hBodyTyped
  have hCong : Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      (.proj kProdNat 1 (.app (.app (.const kProdNatMk []) (.lit (.natVal 1))) (.lit (.natVal 2))))
      exLetProjLitLowered
      (.const Spec.natName []) :=
    proj1_of_pair hPairLitEq
  have hBeta : Spec.TypedDefEq true .strictNeverZero natProdEnv (fun _ => False) 0 .safe []
      exLetProjLitLowered (natLitSpecExpr 2) (.const Spec.natName []) := by
    refine .projBeta (ls := []) (args := [natLitSpecExpr 1, natLitSpecExpr 2])
      (ΓT := []) (lT := .succ .zero) (ΔC := [.const Spec.natName [], .const Spec.natName []])
      (BC := .const kProdNat [])
      (aTys := [prodNatMkTy, .forallE (.const Spec.natName []) (.const kProdNat []),
        .const kProdNat []])
      (aDoms := [.const Spec.natName [], .const Spec.natName []])
      (aBodies := [.forallE (.const Spec.natName []) (.const kProdNat []), .const kProdNat []])
      rfl natProdEnv_lookup_prod natProdEnv_lookup_mk rfl rfl rfl (by decide) rfl rfl rfl rfl rfl
      rfl ?_ ?_ ?_ (proj1_of_pair hPairUn) h2.2
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => exact absurd hk (by omega)
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => exact absurd hk (by omega)
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact h1.2
      | 1, _ => exact h2.2
      | k + 2, hk => exact absurd hk (by omega)
  exact ⟨hTr, .trans hZeta (.trans hCong hBeta)⟩

/-- **Negative control N1 (ill-typed unused `let`):**
an unused `let x : Nat := Sort 0; Nat.zero` cannot satisfy `SpecAsWrittenTr` whenever `Sort 0 : Nat`
is not derivable — even though its zeta expansion `Nat.zero : Nat` is well-typed. -/
theorem negative_control_illTyped_unused_let
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    (hNo : ¬ Spec.TypedHasType true .strictNeverZero E eqs U .safe []
      (.sort .zero) (.const Spec.natName [])) :
    ¬ SpecAsWrittenTr E eqs U []
        (.letE (.const Spec.natName []) (.sort .zero) (.const Spec.natZeroName []))
        (.const Spec.natZeroName []) := by
  intro h
  cases h with
  | letE hvalT hty hval _ =>
      have htyEq := hty.deterministic
      have hvalEq := hval.deterministic
      simp only [expandNatLits, specZetaEnv] at htyEq hvalEq
      subst htyEq; subst hvalEq
      exact hNo hvalT

/-- **Negative control N2 (literal without Prelude `Nat`):**
`.lit (.natVal 0)` cannot satisfy `SpecAsWrittenTr` in any environment where `Nat` is missing
or is merely an axiom (such as `Spec.LiteralControl.natEnv`). -/
theorem negative_control_natLit_without_prelude_nat
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat} {e' : Spec.Expr}
    (hNoNat : E.lookup Spec.natName ≠ some Spec.natInductInfo) :
    ¬ SpecAsWrittenTr E eqs U [] (.lit (.natVal 0)) e' := by
  intro h
  cases h with
  | natLit hReady _ _ => exact hNoNat hReady.nat

/-- **Negative control N3 (literal exceeding unary cap `natLitUnaryBound = 64`):**
`.lit (.natVal 65)` cannot satisfy `SpecAsWrittenTr`. -/
theorem negative_control_natLit_above_bound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat} {e' : Spec.Expr} :
    ¬ SpecAsWrittenTr E eqs U [] (.lit (.natVal 65)) e' := by
  intro h
  cases h with
  | natLit _ hle _ =>
      rw [natLitUnaryBound_eq] at hle
      omega

/-- **Negative control N4 (forged literal swap):**
a verified proof for `natLitSpecExpr 3` can never satisfy `SpecAsWrittenTr` for `.lit (.natVal 2)`. -/
theorem negative_control_forged_natLit_mismatch
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat} :
    ¬ SpecAsWrittenTr E eqs U [] (.lit (.natVal 2)) (natLitSpecExpr 3) := fun h => by
  have heq := h.natLit_injective
  omega

/-- **Negative control N5 (Prop-structure non-Prop projection refused):**
under `.strictNeverZero`, a `Prop`-sorted structure (`structLvl = .zero`) can never project a
`Type`-sorted field (`fieldLvl = .succ .zero`). -/
theorem negative_control_prop_proj_refused :
    ¬ Spec.projFieldAllowed .strictNeverZero .zero (.succ .zero) := by
  rintro (h | h)
  · exact h [] rfl
  · have := VLevel.equiv_def.mp h []
    simp [VLevel.eval] at this

end Controls

end Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness
