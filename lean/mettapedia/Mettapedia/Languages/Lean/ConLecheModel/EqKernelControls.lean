module

public import Mettapedia.Languages.Lean.ConLecheModel.EqKernelErasure
public import Mettapedia.Languages.Lean.ConLecheModel.InductiveEta
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Controls of the kernel's condition on `Eq`

**Positive.** The specification admits `Eq` as Lean declares it (`eqDecl`), with a diagonal
constructor over one parameter (`diagEqDecl`), with no parameter and three indices
(`indexEqDecl`), and with its constructor renamed (`renamedEqDecl`), which con-leche's basis
refuses and the kernel admits. Each installs `Eq` as the kernel checks it (`EqInstalled`), so every
erasure has `Eq` installed as the kernel asks (`EqKernelInstalled`), and `Eq` is equality in every
model of it (`leanEq_positive`, `diagEq_positive`, `indexEq_positive`, `renamedEq_positive`).

Such models exist: Lean's own `Eq` has one reading `Eq` as equality, `Eq.refl` as the proof and
`Eq.rec` as its minor premise (`leanEqModel_models`); with it, `Eq` and then the quotient over it
form a safe environment (`leanEq_safe`, `leanEqQuot_safe`, `leanEqQuot_installs`).

**Negative.** Three admitted declarations of `Eq` that the kernel refuses: the empty block named
`Eq` (`fakeEqDecl`), a block with a second constructor making `Eq` total (`totalEqDecl`), and `Eq`
and `Eq.refl` declared by axioms (`axiomEq_admitted`). The kernel's condition excludes each, without
assuming any model: the empty block declares no constructor of `Eq.refl`'s type
(`fakeEq_not_eqKernelInstalled`); the axioms register no computation rule
(`axiomEq_not_eqKernelInstalled`); and a block installing `Eq` as the kernel asks, below the total
block's environment, would have the total block's `Eq.rec` as its recursor, which takes two minor
premises where `Eq`'s one constructor gives one (`totalEq_not_eqKernelInstalled`). The empty block is
nevertheless safe, with `Eq` read as the empty relation (`fakeEq_safe`), and no model of it reads
`Eq` as equality (`fakeEq_counterexample`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Block
open VModel

universe u

/-! ## Positive controls -/

section Positive

/-- **A block of one type former `Eq`, with `Eq`'s type, one universe parameter and one
constructor of `Eq.refl`'s type, installs `Eq` as the kernel checks it.** -/
theorem eqInstalled_of_eqBlock {D : InductDecl} {t : InductiveType} {c : Constructor}
    (hD : D.types = [t]) (hcont : t.container = none) (hn : t.name = eqName) (hu : D.uvars = 1)
    (hty : t.type = canonicalEqType) (hc : t.ctors = [c])
    (hct : D.ctorType 0 c = canonicalEqReflType)
    (hnd : ((blockInfos D false).map ConstInfo.name).Nodup) :
    EqInstalled ((blockInfos D false).foldl Env.extend Env.empty) := by
  have hnorig : D.norig = 1 := by simp [InductDecl.norig, hD, hcont]
  refine ⟨D.nparams, t.indices.length, D.ntypes - D.norig, D.typeNames, c.name, isRecB D,
    isReflexiveB D, false, ?_, ctorInfo D false 0 c, ?_, ?_, ?_⟩
  · have hm : typeInfo D false t ∈ blockInfos D false := by
      simp only [blockInfos, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨t, by simp [hD, hnorig], rfl⟩)
    have := Env.lookup_foldl_extend_of_mem (E := Env.empty) hnd hm
    simpa [typeInfo, ConstInfo.name, hn, hu, hty, hc] using this
  · have hm : ctorInfo D false 0 c ∈ blockInfos D false := by
      simp only [blockInfos, List.mem_append, List.mem_map]
      refine Or.inl (Or.inr ⟨(0, c), List.mem_filter.2 ⟨?_, by simp [hnorig]⟩, rfl⟩)
      simp [InductDecl.ctors, hD, hc]
    have := Env.lookup_foldl_extend_of_mem (E := Env.empty) hnd hm
    simpa [ctorInfo, ConstInfo.name] using this
  · simp [ctorInfo, ConstInfo.uvars, hu]
  · simp [ctorInfo, ConstInfo.type, hct]

/-- **A block admitted from the empty environment and installing `Eq` as the kernel checks it
has erasures, and every erasure has `Eq` installed as the kernel asks.** -/
theorem eqKernel_of_admitted (pg : ProjGuardPolicy) {D : InductDecl}
    (hv : D = InductDecl.ofV D.eraseV) (hwf : D.eraseV.WF VEnv.empty)
    (hnd : ((blockInfos D false).map ConstInfo.name).Nodup)
    (hq : ∀ n ∈ (blockInfos D false).map ConstInfo.name, isQuotFamily n = false)
    (all : D.norig = D.types.length) (written : Block.parametersB D = true) (uniform : Block.RawUniform D)
    (hinst : EqInstalled ((blockInfos D false).foldl Env.extend Env.empty)) :
    TypedEnvExt false pg .standard (Env.empty, fun _ => False)
        ((blockInfos D false).foldl Env.extend Env.empty,
          fun df => (fun _ => False) df ∨ df ∈ blockEqns D false) ∧
      (∃ venv, IsErasure ((blockInfos D false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns D false) .safe venv) ∧
      ∀ venv, IsErasure ((blockInfos D false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns D false) .safe venv →
        EqKernelInstalled venv := by
  have h := TypedEnvExt.step (.refl _)
    (admit_from_empty false pg .standard D D.eraseV hv hwf hnd hq all written uniform)
  exact ⟨h, TypedEnvExt.erasure_safe_of_empty rfl h,
    fun venv he => eqKernelInstalled_of_history rfl h he hinst⟩

/-- The names of an `Eq` block with the constructor `c`, and the quotient's names avoided. -/
theorem eqBlock_names_ok (c : Name) (hc : [eqName, c, recName eqName].Nodup)
    (hq : isQuotFamily c = false) :
    ∀ n ∈ [eqName, c, recName eqName], isQuotFamily n = false := by
  intro n hn
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · simp [eqName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
  · exact hq
  · simp [eqName, recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

/-- `Eq` with a diagonal constructor over one parameter:
`inductive Eq.{u} {α : Sort u} : α → α → Prop | refl (a : α) : Eq a a`. -/
def diagEqDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0)]
  types := [{ name := eqName, type := canonicalEqType, indices := [.bvar 0, .bvar 1],
              level := .zero,
              ctors := [⟨eqReflName, [.sort (.param 0)],
                [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], [.bvar 0, .bvar 0]⟩] }]

/-- `Eq` with no parameter and three indices:
`inductive Eq.{u} : {α : Sort u} → α → α → Prop | refl {α : Sort u} (a : α) : Eq a a`. -/
def indexEqDecl : InductDecl where
  uvars := 1
  params := []
  types := [{ name := eqName, type := canonicalEqType,
              indices := [.sort (.param 0), .bvar 0, .bvar 1], level := .zero,
              ctors := [⟨eqReflName, [],
                [⟨.sort (.param 0), .sort (.param 0), .succ (.param 0), .nonrecursive⟩,
                 ⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], [.bvar 1, .bvar 0, .bvar 0]⟩] }]

/-- The constructor name of `renamedEqDecl`. -/
def eqSameName : Name := .str eqName "same"

/-- Lean's `Eq` with its constructor renamed:
`inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | same : Eq a a`. -/
def renamedEqDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0), .bvar 0]
  types := [{ name := eqName, type := canonicalEqType, indices := [.bvar 1], level := .zero,
              ctors := [⟨eqSameName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩] }]

/-- `Eq`'s type, read in lean4lean. -/
theorem eqType_typed {env : VEnv} : env.IsDefEq 1 []
    (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))))
    (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))))
    (.sort (.imax (.succ (.param 0)) (.imax (.param 0) (.imax (.param 0) (.succ .zero))))) :=
  .forallEDF (sortU_typed []) (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
    (.sortDF zero_wf1 zero_wf1 rfl)))

/-- `Eq.refl`'s type is a type, once `Eq` is declared. -/
theorem eqReflType_typed {envT : VEnv} (hE : envT.constants eqName = some ⟨1,
    .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩) :
    envT.IsType 1 [] (.forallE (.sort (.param 0)) (.forallE (.bvar 0)
      (.app (.app (.app (.const eqName [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))) := by
  have hc : envT.HasType 1 [.bvar 0, .sort (.param 0)] (.const eqName [.param 0])
      (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    .constDF hE (fun l hl => by simp at hl; subst hl; exact param0_wf)
      (fun l hl => by simp at hl; subst hl; exact param0_wf) rfl (.cons rfl .nil)
  exact ⟨_, .forallEDF (sortU_typed []) (.forallEDF (.bvar .zero)
    (.appDF (.appDF (.appDF hc (.bvar (.succ .zero))) (.bvar .zero)) (.bvar .zero)))⟩

theorem zero_equiv_zero : VLevel.zero ≈ VLevel.zero := VLevel.equiv_def.2 fun _ => rfl

theorem diagEqDecl_wf (venv : VEnv) : diagEqDecl.eraseV.WF venv := by
  simp only [diagEqDecl, canonicalEqType, InductDecl.eraseV, InductiveType.eraseV,
    Constructor.eraseV, Field.eraseV, FieldKind.eraseV, Expr.eraseV, List.map_cons,
    List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig], fun t ht => by simp [VInductDecl.norig] at ht,
    ⟨⟨_, sortU_typed []⟩, trivial⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨zero_wf1, zero_equiv_zero, ⟨⟨_, .bvar .zero⟩, ⟨_, .bvar (.succ .zero)⟩, trivial⟩,
      ⟨_, eqType_typed⟩⟩
  · intro envT hT dc hdc
    have hE : envT.constants eqName = some ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩ :=
      VEnv.addConstList_mem hT (eqName, ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩)
        (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    subst hdc
    unfold VConstructor.WF
    refine ⟨⟨⟨param0_wf, .bvar .zero, Or.inl zero_equiv_zero, ⟨_, .bvar .zero, rfl⟩⟩, trivial⟩,
      ⟨.bvar .zero, .bvar .zero, trivial⟩, fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at he
      subst he
      rfl
    · exact ⟨⟨⟨_, sortU_typed []⟩, trivial⟩, eqReflType_typed hE⟩

theorem indexEqDecl_wf (venv : VEnv) : indexEqDecl.eraseV.WF venv := by
  simp only [indexEqDecl, canonicalEqType, InductDecl.eraseV, InductiveType.eraseV,
    Constructor.eraseV, Field.eraseV, FieldKind.eraseV, Expr.eraseV, List.map_cons,
    List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig], fun t ht => by simp [VInductDecl.norig] at ht,
    trivial, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨zero_wf1, zero_equiv_zero,
      ⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, ⟨_, .bvar (.succ .zero)⟩, trivial⟩,
      ⟨_, eqType_typed⟩⟩
  · intro envT hT dc hdc
    have hE : envT.constants eqName = some ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩ :=
      VEnv.addConstList_mem hT (eqName, ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩)
        (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    subst hdc
    unfold VConstructor.WF
    refine ⟨⟨⟨by decide, sortU_typed [], Or.inl zero_equiv_zero, ⟨_, sortU_typed [], rfl⟩⟩,
      ⟨param0_wf, .bvar .zero, Or.inl zero_equiv_zero, ⟨_, .bvar .zero, rfl⟩⟩, trivial⟩,
      ⟨.bvar (.succ .zero), .bvar .zero, .bvar .zero, trivial⟩, fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
    · exact ⟨trivial, eqReflType_typed hE⟩

theorem renamedEqDecl_wf (venv : VEnv) : renamedEqDecl.eraseV.WF venv := by
  simp only [renamedEqDecl, canonicalEqType, InductDecl.eraseV, InductiveType.eraseV,
    Constructor.eraseV, Expr.eraseV, List.map_cons, List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig], fun t ht => by simp [VInductDecl.norig] at ht,
    ⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨zero_wf1, zero_equiv_zero, ⟨⟨_, .bvar (.succ .zero)⟩, trivial⟩, ⟨_, eqType_typed⟩⟩
  · intro envT hT dc hdc
    have hE : envT.constants eqName = some ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩ :=
      VEnv.addConstList_mem hT (eqName, ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩)
        (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    subst hdc
    unfold VConstructor.WF
    refine ⟨trivial, ⟨.bvar .zero, trivial⟩, fun e he => by simp at he; subst he; rfl, ?_⟩
    exact ⟨⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩, eqReflType_typed hE⟩

theorem eqReflName_ok : [eqName, eqReflName, recName eqName].Nodup ∧
    isQuotFamily eqReflName = false :=
  ⟨eq_names_nodup, by simp [eqReflName, isQuotFamily, quotName, quotMkName, quotLiftName,
    quotIndName]⟩

theorem eqSameName_ok : [eqName, eqSameName, recName eqName].Nodup ∧
    isQuotFamily eqSameName = false :=
  ⟨by simp [eqName, eqSameName, recName],
   by simp [eqSameName, eqName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]⟩

/-- **Lean's own `Eq`**: two parameters, one index. -/
theorem leanEq_positive (pg : ProjGuardPolicy) :
    EqInstalled eqEnvI ∧ (∃ venv, IsErasure eqEnvI eqEqs .safe venv) ∧
      ∀ venv, IsErasure eqEnvI eqEqs .safe venv → EqKernelInstalled venv := by
  obtain ⟨-, he, hk⟩ := eqKernel_of_admitted pg (D := eqDecl) rfl (eqDecl_wf _) eq_nodup
    (by rw [eq_names]; exact eqBlock_names_ok _ eqReflName_ok.1 eqReflName_ok.2)
    (by decide) (by decide) (by decide +kernel) eqEnvI_installed
  exact ⟨eqEnvI_installed, he, hk⟩

/-- **The diagonal constructor over one parameter.** -/
theorem diagEq_positive (pg : ProjGuardPolicy) :
    EqInstalled ((blockInfos diagEqDecl false).foldl Env.extend Env.empty) ∧
      (∃ venv, IsErasure ((blockInfos diagEqDecl false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns diagEqDecl false) .safe venv) ∧
      ∀ venv, IsErasure ((blockInfos diagEqDecl false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns diagEqDecl false) .safe venv →
        EqKernelInstalled venv := by
  have hnames : (blockInfos diagEqDecl false).map ConstInfo.name =
      [eqName, eqReflName, recName eqName] := rfl
  have hnd : ((blockInfos diagEqDecl false).map ConstInfo.name).Nodup := by
    rw [hnames]; exact eqReflName_ok.1
  have hinst := eqInstalled_of_eqBlock (D := diagEqDecl) rfl rfl rfl rfl rfl rfl rfl hnd
  obtain ⟨-, he, hk⟩ := eqKernel_of_admitted pg (D := diagEqDecl) rfl (diagEqDecl_wf _) hnd
    (by rw [hnames]; exact eqBlock_names_ok _ eqReflName_ok.1 eqReflName_ok.2) (by decide)
    (by decide) (by decide +kernel) hinst
  exact ⟨hinst, he, hk⟩

/-- **No parameter and three indices.** -/
theorem indexEq_positive (pg : ProjGuardPolicy) :
    EqInstalled ((blockInfos indexEqDecl false).foldl Env.extend Env.empty) ∧
      (∃ venv, IsErasure ((blockInfos indexEqDecl false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns indexEqDecl false) .safe venv) ∧
      ∀ venv, IsErasure ((blockInfos indexEqDecl false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns indexEqDecl false) .safe venv →
        EqKernelInstalled venv := by
  have hnames : (blockInfos indexEqDecl false).map ConstInfo.name =
      [eqName, eqReflName, recName eqName] := rfl
  have hnd : ((blockInfos indexEqDecl false).map ConstInfo.name).Nodup := by
    rw [hnames]; exact eqReflName_ok.1
  have hinst := eqInstalled_of_eqBlock (D := indexEqDecl) rfl rfl rfl rfl rfl rfl rfl hnd
  obtain ⟨-, he, hk⟩ := eqKernel_of_admitted pg (D := indexEqDecl) rfl (indexEqDecl_wf _) hnd
    (by rw [hnames]; exact eqBlock_names_ok _ eqReflName_ok.1 eqReflName_ok.2) (by decide)
    (by decide) (by decide +kernel) hinst
  exact ⟨hinst, he, hk⟩

/-- **The constructor renamed.** -/
theorem renamedEq_positive (pg : ProjGuardPolicy) :
    EqInstalled ((blockInfos renamedEqDecl false).foldl Env.extend Env.empty) ∧
      (∃ venv, IsErasure ((blockInfos renamedEqDecl false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns renamedEqDecl false) .safe venv) ∧
      ∀ venv, IsErasure ((blockInfos renamedEqDecl false).foldl Env.extend Env.empty)
        (fun df => (fun _ => False) df ∨ df ∈ blockEqns renamedEqDecl false) .safe venv →
        EqKernelInstalled venv := by
  have hnames : (blockInfos renamedEqDecl false).map ConstInfo.name =
      [eqName, eqSameName, recName eqName] := rfl
  have hnd : ((blockInfos renamedEqDecl false).map ConstInfo.name).Nodup := by
    rw [hnames]; exact eqSameName_ok.1
  have hinst := eqInstalled_of_eqBlock (D := renamedEqDecl) rfl rfl rfl rfl rfl rfl rfl hnd
  obtain ⟨-, he, hk⟩ := eqKernel_of_admitted pg (D := renamedEqDecl) rfl (renamedEqDecl_wf _) hnd
    (by rw [hnames]; exact eqBlock_names_ok _ eqSameName_ok.1 eqSameName_ok.2) (by decide)
    (by decide) (by decide +kernel) hinst
  exact ⟨hinst, he, hk⟩

end Positive

/-! ## Negative controls -/

section Negative

/-! ### The empty block named `Eq`

The kernel's condition on `Eq`'s type alone (lean4lean's `VEnv.QuotReady`) holds after it, yet no
model reads `Eq` as equality (`fakeEq_counterexample`); the kernel's condition excludes it. -/

variable {V : Type u} [SetTheory V]

/-- **An empty block named `Eq` with `Eq`'s type**: `inductive Eq.{u} : (α : Sort u) → α → α → Prop`
with no constructor. -/
def fakeEqDecl : VInductDecl where
  uvars := 1
  params := []
  types := [{ name := ``Eq, type := eqConst.type,
              indices := [.sort (.param 0), .bvar 0, .bvar 1], level := .zero, ctors := [] }]

theorem fakeEqDecl_wf : fakeEqDecl.WF VEnv.empty := by
  refine ⟨by decide, fun t ht => by simp [fakeEqDecl, VInductDecl.norig] at ht, trivial, ?_, ?_⟩
  · intro t ht
    simp only [fakeEqDecl, List.mem_singleton] at ht
    subst ht
    refine ⟨trivial, ?_, ?_, ?_⟩
    · show VLevel.zero ≈ VLevel.zero
      exact VLevel.equiv_def.2 fun _ => rfl
    · refine ⟨⟨_, .sortDF (l := .param 0) (l' := .param 0) (by decide) (by decide) rfl⟩,
        ⟨_, .bvar .zero⟩, ⟨_, .bvar (.succ .zero)⟩, trivial⟩
    · exact ⟨_, .forallEDF (.sortDF (l := .param 0) (l' := .param 0) (by decide) (by decide) rfl)
        (.forallEDF (.bvar .zero)
          (.forallEDF (.bvar (.succ .zero)) (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)))⟩
  · intro envT _ dc hdc
    simp [fakeEqDecl, VInductDecl.ctors] at hdc

theorem fakeEq_names : (``Eq : Lean.Name) ≠ ``Eq.rec := by simp

/-- The block installs. -/
theorem fakeEq_installs : ∃ env', VEnv.empty.addInduct fakeEqDecl = some env' :=
  addInduct_isSome
    (by simp [allConsts, VInductDecl.typeConstants, VInductDecl.ctorConstants,
      VInductDecl.recConstants, fakeEqDecl, VInductDecl.norig, VInductDecl.ntypes,
      VInductDecl.recNameOf, VInductDecl.typeName, recName, VInductDecl.ctors])
    (fun _ _ => rfl)

/-- The constants of the environment after the block: `Eq` and `Eq.rec`. -/
theorem fakeEq_constants {env' : VEnv} (h : VEnv.empty.addInduct fakeEqDecl = some env') :
    env'.constants ``Eq = some ⟨1, eqConst.type⟩ ∧
      env'.constants ``Eq.rec = some ⟨2, fakeEqDecl.recType 0⟩ ∧
      ∀ {c ci}, env'.constants c = some ci → (c = ``Eq ∧ ci = ⟨1, eqConst.type⟩) ∨
        (c = ``Eq.rec ∧ ci = ⟨2, fakeEqDecl.recType 0⟩) := by
  obtain ⟨hex, -⟩ := addInduct_exact h
  have h' := h
  unfold VEnv.addInduct at h'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at h'
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := h'
  have hle1 : envT ≤ List.foldl VEnv.addDefEq envR (fakeEqDecl.iotaRules ++ fakeEqDecl.etaRules) :=
    ((VEnv.addConstList_le hC).trans (VEnv.addConstList_le hR)).trans VEnv.foldl_addDefEq_le
  have hle2 : envR ≤ List.foldl VEnv.addDefEq envR (fakeEqDecl.iotaRules ++ fakeEqDecl.etaRules) :=
    VEnv.foldl_addDefEq_le
  refine ⟨hle1.constants (VEnv.addConstList_mem hT (``Eq, ⟨1, eqConst.type⟩) (by
      simp [VInductDecl.typeConstants, fakeEqDecl, VInductDecl.norig])),
    hle2.constants (VEnv.addConstList_mem hR (``Eq.rec, ⟨2, fakeEqDecl.recType 0⟩) (by
      simp [VInductDecl.recConstants, fakeEqDecl, VInductDecl.ntypes, VInductDecl.recNameOf,
        VInductDecl.norig, VInductDecl.typeName, recName, VInductDecl.recUvars,
        VInductDecl.largeElim])), fun {c ci} hc => ?_⟩
  rcases hex hc with h0 | hm
  · cases h0
  · simp [allConsts, VInductDecl.typeConstants, VInductDecl.ctorConstants,
      VInductDecl.recConstants, fakeEqDecl, VInductDecl.norig, VInductDecl.ntypes,
      VInductDecl.recNameOf, VInductDecl.typeName, recName, VInductDecl.recUvars,
      VInductDecl.largeElim, VInductDecl.ctors] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-- The environment after the block has no equation. -/
theorem fakeEq_defeqs {env' : VEnv} (h : VEnv.empty.addInduct fakeEqDecl = some env') {df : VDefEq} :
    ¬ env'.defeqs df := by
  intro hd
  rcases (addInduct_exact h).2 hd with h0 | hm
  · exact h0
  · have hr : fakeEqDecl.iotaRules ++ fakeEqDecl.etaRules = [] := rfl
    rw [hr] at hm
    cases hm

/-- **The counterexample**: after the empty block named `Eq`, the readiness keyed on `Eq`'s type
alone holds, yet no model of the environment reads `Eq` as equality. -/
theorem fakeEq_counterexample {env' : VEnv} (h : VEnv.empty.addInduct fakeEqDecl = some env') :
    env'.QuotReady ∧ ¬ ∃ M : VModel V, M.Models env' ∧ M.EqStandard env' := by
  obtain ⟨hEq, hRec, -⟩ := fakeEq_constants h
  refine ⟨hEq, ?_⟩
  rintro ⟨M, hm, hstd⟩
  have hE : M.const ``Eq [1] = eqVal [1] := hstd.2 1
  -- the recursor, at the motive's universe `0` and `Eq`'s universe `1`
  have hmem : M.const ``Eq.rec [0, 1] ∈ˢ
      piV (piV (univ 1) fun α => piV α fun a => piV α fun b =>
          piV (app (app (app (M.const ``Eq [1]) α) a) b) fun _ => univ 0)
        fun m => piV (univ 1) fun α => piV α fun a => piV α fun b =>
          piV (app (app (app (M.const ``Eq [1]) α) a) b) fun t =>
            app (app (app (app m α) a) b) t :=
    hm.const_mem hRec [0, 1] rfl
  -- the empty motive
  let m₀ : V := lamV (univ 1) fun α => lamV α fun a => lamV α fun b =>
    lamV (app (app (app (M.const ``Eq [1]) α) a) b) fun _ => (ConLeche.SetTheory.empty : V)
  have hm₀ : m₀ ∈ˢ piV (univ 1) fun α => piV α fun a => piV α fun b =>
      piV (app (app (app (M.const ``Eq [1]) α) a) b) fun _ => univ 0 :=
    lamV_mem (fun α _ => lamV_mem (fun a _ => lamV_mem (fun b _ =>
      lamV_mem (fun _ _ => empty_mem_univ 0) (fun _ _ => IsTy_univ 0))
      (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)
  have hα : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
  have ha : (ConLeche.SetTheory.empty : V) ∈ˢ univ 0 := empty_mem_univ 0
  have ht : (pt : V) ∈ˢ app (app (app (M.const ``Eq [1]) (univ 0)) ConLeche.SetTheory.empty)
      ConLeche.SetTheory.empty := by
    rw [hE, app3_eqVal hα ha ha]
    exact pt_mem_eqv_self _
  have h1 := app_mem_piV hmem hm₀
  have h2 := app_mem_piV h1 hα
  have h3 := app_mem_piV h2 ha
  have h4 := app_mem_piV h3 ha
  have h5 := app_mem_piV h4 ht
  have hzero : app (app (app (app m₀ (univ 0)) ConLeche.SetTheory.empty) ConLeche.SetTheory.empty) pt =
      (ConLeche.SetTheory.empty : V) := by
    simp only [m₀]
    rw [app_lamV hα, app_lamV ha, app_lamV ha, app_lamV ht]
  rw [hzero] at h5
  exact not_mem_empty _ h5

/-- **The kernel's condition excludes the empty block**: it declares no constructor of
`Eq.refl`'s type. -/
theorem fakeEq_not_eqKernelInstalled {env' : VEnv}
    (h : VEnv.empty.addInduct fakeEqDecl = some env') : ¬ EqKernelInstalled env' := by
  intro hk
  obtain ⟨-, ⟨n, hn⟩, -⟩ := hk.consts
  rcases (fakeEq_constants h).2.2 hn with ⟨-, he⟩ | ⟨-, he⟩
  · simp only [VConstant.mk.injEq, true_and] at he
    rw [eqReflConst_type] at he
    cases he
  · simp at he

/-- The empty relation, at every universe. -/
noncomputable def emptyEq : List Nat → V
  | [u] => lamV (univ u) fun α => lamV α fun _ => lamV α fun _ => ConLeche.SetTheory.empty
  | _ => ConLeche.SetTheory.empty

/-- The recursor of the empty relation: a function out of the empty set at every motive. -/
noncomputable def emptyEqRec : List Nat → V
  | [v, u] => lamV (piV (univ u) fun α => piV α fun a => piV α fun b =>
        piV (app (app (app (emptyEq [u]) α) a) b) fun _ => univ v)
      fun _ => lamV (univ u) fun α => lamV α fun a => lamV α fun b =>
        lamV (app (app (app (emptyEq [u]) α) a) b) fun _ => ConLeche.SetTheory.empty
  | _ => ConLeche.SetTheory.empty

/-- **The model of the empty block**: `Eq` the empty relation. -/
noncomputable def fakeEqModel : VModel V where
  const n ls := if n = ``Eq then emptyEq ls else if n = ``Eq.rec then emptyEqRec ls else
    ConLeche.SetTheory.empty

theorem app3_emptyEq {u : Nat} {α a b : V} (hα : α ∈ˢ (univ u : V)) (ha : a ∈ˢ α) (hb : b ∈ˢ α) :
    app (app (app (emptyEq [u]) α) a) b = ConLeche.SetTheory.empty := by
  simp only [emptyEq]
  rw [app_lamV hα, app_lamV ha, app_lamV hb]

theorem fakeEqModel_models {env' : VEnv} (h : VEnv.empty.addInduct fakeEqDecl = some env') :
    (fakeEqModel (V := V)).Models env' := by
  refine ⟨fun {c ci} hc ns hns => ?_, fun hd => absurd hd (fakeEq_defeqs h)⟩
  rcases (fakeEq_constants h).2.2 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · match ns, hns with
    | [k], _ =>
      have hEq : (fakeEqModel (V := V)).const ``Eq [k] = emptyEq [k] := by simp [fakeEqModel]
      show (fakeEqModel (V := V)).const ``Eq [k] ∈ˢ
        piV (univ k) fun α => piV α fun _ => piV α fun _ => univ 0
      rw [hEq]
      exact lamV_mem (fun α _ => lamV_mem (fun a _ => lamV_mem (fun _ _ => empty_mem_univ 0)
        (fun _ _ => IsTy_univ 0)) (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)
  · match ns, hns with
    | [l, k], _ =>
      have hEq : (fakeEqModel (V := V)).const ``Eq [k] = emptyEq [k] := by simp [fakeEqModel]
      have hR : (fakeEqModel (V := V)).const ``Eq.rec [l, k] = emptyEqRec [l, k] := by
        simp [fakeEqModel, fakeEq_names.symm]
      show (fakeEqModel (V := V)).const ``Eq.rec [l, k] ∈ˢ
        piV (piV (univ k) fun α => piV α fun a => piV α fun b =>
            piV (app (app (app ((fakeEqModel (V := V)).const ``Eq [k]) α) a) b) fun _ => univ l)
          fun m => piV (univ k) fun α => piV α fun a => piV α fun b =>
            piV (app (app (app ((fakeEqModel (V := V)).const ``Eq [k]) α) a) b) fun t =>
              app (app (app (app m α) a) b) t
      rw [hR, hEq]
      refine lamV_mem (fun m _ => lamV_mem (fun α hα => lamV_mem (fun a ha => lamV_mem (fun b hb =>
        lamV_mem (fun t ht => ?_) (fun t ht => ?_)) (fun _ _ => IsTy_piV))
        (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)
      · rw [app3_emptyEq hα ha hb] at ht; exact absurd ht (not_mem_empty _)
      · rw [app3_emptyEq hα ha hb] at ht; exact absurd ht (not_mem_empty _)

/-- **The admission admits the empty block named `Eq`**, with the model reading `Eq` as the empty
relation: its obligation asks for a model of the block only, since its environment holds no
quotient. -/
theorem fakeEq_safe {env' : VEnv} (h : VEnv.empty.addInduct fakeEqDecl = some env') :
    SafeVEnv V env' :=
  .induct_ .empty fakeEqDecl_wf h fun _ _ _ =>
    ⟨fakeEqModel, fakeEqModel_models h, fun hq => absurd hq.1 (fakeEq_not_eqKernelInstalled h)⟩

/-! ### A second constructor making `Eq` total -/

/-- The second constructor's name. -/
def eqAllName : Name := .str eqName "all"

/-- `Eq` with a second constructor relating every two values:
`inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a | all (b : α) : Eq a b`. -/
def totalEqDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0), .bvar 0]
  types := [{ name := eqName, type := canonicalEqType, indices := [.bvar 1], level := .zero,
              ctors := [⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩,
                ⟨eqAllName, [.sort (.param 0), .bvar 0],
                  [⟨.bvar 1, .bvar 1, .param 0, .nonrecursive⟩], [.bvar 0]⟩] }]

theorem totalEqDecl_wf (venv : VEnv) : totalEqDecl.eraseV.WF venv := by
  simp only [totalEqDecl, canonicalEqType, InductDecl.eraseV, InductiveType.eraseV,
    Constructor.eraseV, Field.eraseV, FieldKind.eraseV, Expr.eraseV, List.map_cons,
    List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig], fun t ht => by simp [VInductDecl.norig] at ht,
    ⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨zero_wf1, zero_equiv_zero, ⟨⟨_, .bvar (.succ .zero)⟩, trivial⟩, ⟨_, eqType_typed⟩⟩
  · intro envT hT dc hdc
    have hE : envT.constants eqName = some ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩ :=
      VEnv.addConstList_mem hT (eqName, ⟨1,
        .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩)
        (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    rcases hdc with rfl | rfl
    · unfold VConstructor.WF
      refine ⟨trivial, ⟨.bvar .zero, trivial⟩, fun e he => by simp at he; subst he; rfl, ?_⟩
      exact ⟨⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩, eqReflType_typed hE⟩
    · unfold VConstructor.WF
      have hc : envT.HasType 1 [.bvar 1, .bvar 0, .sort (.param 0)] (.const eqName [.param 0])
          (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
        .constDF hE (fun l hl => by simp at hl; subst hl; exact param0_wf)
          (fun l hl => by simp at hl; subst hl; exact param0_wf) rfl (.cons rfl .nil)
      refine ⟨⟨⟨param0_wf, .bvar (.succ .zero), Or.inl zero_equiv_zero,
          ⟨_, .bvar (.succ .zero), rfl⟩⟩, trivial⟩,
        ⟨.bvar .zero, trivial⟩, fun e he => by simp at he; subst he; rfl, ?_⟩
      exact ⟨⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩,
        ⟨_, .forallEDF (sortU_typed []) (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
          (.appDF (.appDF (.appDF hc (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero)))
            (.bvar .zero))))⟩⟩

theorem totalEq_names : (allConsts totalEqDecl.eraseV).map Prod.fst =
    [eqName, eqReflName, eqAllName, recName eqName] := rfl

/-- The block installs. -/
theorem totalEq_installs : ∃ env', VEnv.empty.addInduct totalEqDecl.eraseV = some env' :=
  addInduct_isSome (by rw [totalEq_names]; simp [eqName, eqReflName, eqAllName, recName])
    (fun _ _ => rfl)

/-- A recursor's type: over the parameters, motives, minor premises, indices and a value, the
motive at the indices and the value. -/
theorem recType_eq_forallTel (decl : VInductDecl) (d : Nat) :
    decl.recType d = VExpr.forallTel (decl.params.map decl.toRec ++ decl.motives ++ decl.minors ++
        VExpr.liftTel (decl.ntypes + decl.nminors) 0 ((decl.indicesOf d).map decl.toRec) ++
        [decl.toRec (decl.typeApp d
          (((decl.indicesOf d).map decl.toRec).length + decl.nminors + decl.ntypes)
          (VExpr.bvarsFrom 0 ((decl.indicesOf d).map decl.toRec).length))])
      (.app (VExpr.appN (.bvar (1 + ((decl.indicesOf d).map decl.toRec).length + decl.nminors +
          (decl.ntypes - 1 - d))) (VExpr.bvarsFrom 1 ((decl.indicesOf d).map decl.toRec).length))
        (.bvar 0)) := by
  simp only [VInductDecl.recType, VExpr.forallTel_append, VExpr.forallTel_cons,
    VExpr.forallTel_nil]

/-- No recursor of an auxiliary type former is named like a constant of the total block. -/
theorem rec_suffix_ne (x : String) : ∀ s ∈ ["Eq", "refl", "all", "rec"], "rec_" ++ x ≠ s := by
  intro s hs h
  have := congrArg String.toList h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp at this

/-- **The kernel's condition excludes the total `Eq`.** A block installing `Eq` as the kernel asks,
below the total block's environment, has only the total block's four constants, so no type former
beside `Eq` (an auxiliary one's recursor would be a fifth); its recursor, the total block's
`Eq.rec`, takes two minor premises where `Eq`'s one constructor gives it one. -/
theorem totalEq_not_eqKernelInstalled {env' : VEnv}
    (h : VEnv.empty.addInduct totalEqDecl.eraseV = some env') : ¬ EqKernelInstalled env' := by
  rintro ⟨env₀, decl, env₁, -, -, hadd, hle, d, t, c, hdn, ht, htn, hu, hty, htc, hct⟩
  obtain ⟨hnd, hconst, -, -⟩ := addInduct_spec hadd
  -- every constant of the block is one of the total block's
  have hnames : ∀ x ∈ allConsts decl, x.1 ∈ [eqName, eqReflName, eqAllName, recName eqName] := by
    intro x hx
    rcases (addInduct_exact h).1 (hle.constants (hconst x hx)) with h0 | hm
    · cases h0
    · rw [← totalEq_names]
      exact List.mem_map_of_mem (f := Prod.fst) hm
  have hlen : (allConsts decl).length ≤ 4 := by
    have hsub : (allConsts decl).map Prod.fst ⊆ [eqName, eqReflName, eqAllName, recName eqName] := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      exact hnames x hx
    simpa using List.Nodup.length_le_of_subset hnd hsub
  have hnorig_le : decl.norig ≤ decl.ntypes := by
    unfold VInductDecl.norig VInductDecl.ntypes
    exact (List.takeWhile_sublist _).length_le
  have hdc : (d, c) ∈ decl.ctors := by
    simp only [VInductDecl.ctors, List.mem_flatMap, List.mem_map]
    exact ⟨(t, d), List.mk_mem_zipIdx_iff_getElem?.2 ht, c, by simp [htc], rfl⟩
  have hcF : 1 ≤ (decl.ctors.filter (·.1 < decl.norig)).length :=
    List.length_pos_of_mem (List.mem_filter.2 ⟨hdc, decide_eq_true hdn⟩)
  have hlen' : decl.norig + (decl.ctors.filter (·.1 < decl.norig)).length + decl.ntypes ≤ 4 := by
    have : (allConsts decl).length = (decl.types.take decl.norig).length +
        (decl.ctors.filter (·.1 < decl.norig)).length + decl.ntypes := by
      simp only [allConsts, List.length_append, VInductDecl.typeConstants,
        VInductDecl.ctorConstants, VInductDecl.recConstants, List.length_map, List.length_range]
    rw [this, List.length_take, Nat.min_eq_left (show decl.norig ≤ decl.types.length from
      hnorig_le)] at hlen
    exact hlen
  -- `Eq`'s recursor is the total block's `Eq.rec`
  have hdt : d < decl.ntypes := by omega
  have hrecD : env'.constants ``Eq.rec = some ⟨decl.recUvars, decl.recType d⟩ := by
    have hm : (decl.recNameOf d, (⟨decl.recUvars, decl.recType d⟩ : VConstant)) ∈
        allConsts decl := by
      simp only [allConsts, List.mem_append]
      exact Or.inr (List.mem_map.2 ⟨d, List.mem_range.2 hdt, rfl⟩)
    have hname : decl.recNameOf d = ``Eq.rec := by
      simp [VInductDecl.recNameOf, hdn, VInductDecl.typeName, ht, htn, recName]
    have := hle.constants (hconst _ hm)
    rwa [hname] at this
  have hrecT : env'.constants ``Eq.rec =
      some ⟨totalEqDecl.eraseV.recUvars, totalEqDecl.eraseV.recType 0⟩ :=
    (addInduct_spec h).2.1 _ (by
      simp only [List.mem_append]
      exact Or.inr (List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩))
  rw [hrecT] at hrecD
  simp only [Option.some.injEq, VConstant.mk.injEq] at hrecD
  have hrt := hrecD.2
  rw [recType_eq_forallTel, recType_eq_forallTel] at hrt
  obtain ⟨-, hb⟩ := forallTel_inj (fun _ _ h => by cases h) (fun _ _ h => by cases h) hrt
  simp only [VExpr.app.injEq, and_true] at hb
  have hargs := congrArg List.length (congrArg appArgs hb)
  have hhead := congrArg VModel.appHead hb
  simp only [appArgs_appN, VModel.appHead_appN, appArgs, VModel.appHead, List.nil_append,
    VExpr.length_bvarsFrom, VExpr.bvar.injEq] at hargs hhead
  have h4 : ((totalEqDecl.eraseV.indicesOf 0).map totalEqDecl.eraseV.toRec).length = 1 ∧
      totalEqDecl.eraseV.nminors = 2 ∧ totalEqDecl.eraseV.ntypes = 1 := ⟨rfl, rfl, rfl⟩
  rw [h4.1, h4.2.1, h4.2.2] at hhead
  rw [h4.1] at hargs
  -- one type former: `Eq` has one constructor, so one minor premise
  rcases Nat.lt_or_ge decl.ntypes 2 with hn1 | hn2
  · have hnt : decl.ntypes = 1 := by omega
    have hd0 : d = 0 := by omega
    subst hd0
    have htypes : decl.types = [t] := by
      unfold VInductDecl.ntypes at hnt
      match hdt' : decl.types, hnt with
      | [t'], _ =>
        rw [hdt'] at ht
        simp at ht
        rw [ht]
    have hnm : decl.nminors = 1 := by
      simp [VInductDecl.nminors, VInductDecl.ctors, htypes, htc]
    rw [hnm, hnt] at hhead
    omega
  -- two type formers: the second is auxiliary, and its recursor is a fifth constant
  · have hno : decl.norig = 1 := by omega
    have hm : (decl.recNameOf 1, (⟨decl.recUvars, decl.recType 1⟩ : VConstant)) ∈
        allConsts decl := by
      simp only [allConsts, List.mem_append]
      exact Or.inr (List.mem_map.2 ⟨1, List.mem_range.2 (by omega), rfl⟩)
    have hn := hnames _ hm
    simp only [VInductDecl.recNameOf, hno, Nat.lt_irrefl, ↓reduceIte] at hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false, eqName, eqReflName, eqAllName,
      recName] at hn
    rcases hn with hn | hn | hn | hn <;>
      · have := (Lean.Name.str.inj hn).2
        exact rec_suffix_ne _ _ (by simp) this

/-! ### `Eq` by axioms -/

/-- **`Eq` and `Eq.refl` declared by axioms, at their types**, are admitted by lean4lean's axiom
rule. -/
theorem axiomEq_admitted : ∃ e₁ e₂, VEnv.empty.addConst ``Eq eqConst = some e₁ ∧
    e₁.addConst ``Eq.refl eqReflConst = some e₂ ∧ eqConst.WF VEnv.empty ∧ eqReflConst.WF e₁ := by
  obtain ⟨e₁, h₁⟩ : ∃ e₁, VEnv.empty.addConst ``Eq eqConst = some e₁ := ⟨_, rfl⟩
  have hc : e₁.constants ``Eq.refl = none := by
    unfold VEnv.addConst at h₁
    split at h₁
    · cases h₁
    · cases h₁
      simp
      rfl
  obtain ⟨e₂, h₂⟩ : ∃ e₂, e₁.addConst ``Eq.refl eqReflConst = some e₂ := by
    unfold VEnv.addConst
    rw [hc]
    exact ⟨_, rfl⟩
  exact ⟨e₁, e₂, h₁, h₂, ⟨_, eqType_typed⟩, eqReflType_typed (VEnv.addConst_self h₁)⟩

/-- **The kernel's condition excludes `Eq` by axioms**: they register no computation rule. -/
theorem axiomEq_not_eqKernelInstalled {e₁ e₂ : VEnv}
    (h₁ : VEnv.empty.addConst ``Eq eqConst = some e₁)
    (h₂ : e₁.addConst ``Eq.refl eqReflConst = some e₂) : ¬ EqKernelInstalled e₂ := by
  intro hk
  obtain ⟨-, -, df, hdf⟩ := hk.consts
  have hd : ∀ {env env' : VEnv} {n : Name} {ci : VConstant}, env.addConst n ci = some env' →
      env'.defeqs = env.defeqs := by
    intro env env' n ci h
    unfold VEnv.addConst at h
    split at h <;> cases h
    rfl
  rw [hd h₂, hd h₁] at hdf
  exact hdf

end Negative

/-! ## A model of Lean's `Eq`, and the quotient over it -/

section LeanEqModel

variable {V : Type u} [SetTheory V]

/-- `Eq.refl`'s value: the proof `pt` of `a = a`. -/
noncomputable def eqReflVal : List Nat → V
  | [u] => lamV (univ u) fun α => lamV α fun _ => pt
  | _ => SetTheory.empty

/-- `Eq.rec`'s value: the minor premise, at every index and proof. -/
noncomputable def eqRecVal : List Nat → V
  | [v, u] => lamV (univ u) fun α => lamV α fun a =>
      lamV (piV α fun b => piV (app (app (app (eqVal [u]) α) a) b) fun _ => univ v) fun m =>
        lamV (app (app m a) (app (app (eqReflVal [u]) α) a)) fun r =>
          lamV α fun b => lamV (app (app (app (eqVal [u]) α) a) b) fun _ => r
  | _ => SetTheory.empty

/-- **A model of Lean's `Eq`**: `Eq` equality, `Eq.refl` the proof, `Eq.rec` the minor premise. -/
noncomputable def leanEqModel : VModel V where
  const n ls := if n = ``Eq then eqVal ls else if n = ``Eq.refl then eqReflVal ls
    else if n = ``Eq.rec then eqRecVal ls else SetTheory.empty

theorem leanEqModel_eq (ls : List Nat) : (leanEqModel (V := V)).const ``Eq ls = eqVal ls := by
  simp [leanEqModel]

theorem leanEqModel_refl (ls : List Nat) :
    (leanEqModel (V := V)).const ``Eq.refl ls = eqReflVal ls := by
  simp [leanEqModel]

theorem leanEqModel_rec (ls : List Nat) :
    (leanEqModel (V := V)).const ``Eq.rec ls = eqRecVal ls := by
  simp [leanEqModel]

theorem app2_eqReflVal {u : Nat} {α a : V} (hα : α ∈ˢ (univ u : V)) (ha : a ∈ˢ α) :
    app (app (eqReflVal [u]) α) a = pt := by
  simp only [eqReflVal]
  rw [app_lamV hα, app_lamV ha]

theorem leanEq_installs : ∃ env', VEnv.empty.addInduct eqDecl.eraseV = some env' :=
  addInduct_isSome (by rw [← blockInfos_names_ofV _ false]; exact eq_nodup) (fun _ _ => rfl)

theorem leanEqModel_models {env' : VEnv} (h : VEnv.empty.addInduct eqDecl.eraseV = some env') :
    (leanEqModel (V := V)).Models env' := by
  refine models_addInduct .empty (eqDecl_wf _)
    { const_mem := (by intro c ci h; cases h), defeq_eq := (by intro df h; exact h.elim) } h
    (fun c hc ns hns => ?_)
    (fun df hdf ns hns => ?_)
  · have hall : eqDecl.eraseV.typeConstants ++ eqDecl.eraseV.ctorConstants ++
        eqDecl.eraseV.recConstants = [(``Eq, eqConst), (``Eq.refl, eqReflConst),
          (``Eq.rec, ⟨2, eqDecl.eraseV.recType 0⟩)] := rfl
    rw [hall] at hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · match ns, hns with
      | [k], _ =>
        rw [leanEqModel_eq]
        exact eqVal_mem k
    · match ns, hns with
      | [k], _ =>
        show (leanEqModel (V := V)).const ``Eq.refl [k] ∈ˢ piV (univ k) fun α =>
          piV α fun a => app (app (app ((leanEqModel (V := V)).const ``Eq [k]) α) a) a
        rw [leanEqModel_refl, leanEqModel_eq]
        simp only [eqReflVal]
        refine lamV_mem (fun α hα => lamV_mem (fun a ha => ?_) (fun a ha => ?_))
          (fun _ _ => IsTy_piV)
        · rw [app3_eqVal hα ha ha]
          exact pt_mem_eqv_self a
        · rw [app3_eqVal hα ha ha]
          exact Or.inl (eqv_mem_univZero a a)
    · match ns, hns with
      | [l, k], _ =>
        show (leanEqModel (V := V)).const ``Eq.rec [l, k] ∈ˢ piV (univ k) fun α => piV α fun a =>
          piV (piV α fun b => piV (app (app (app ((leanEqModel (V := V)).const ``Eq [k]) α) a) b)
            fun _ => univ l) fun m =>
          piV (app (app m a) (app (app ((leanEqModel (V := V)).const ``Eq.refl [k]) α) a)) fun _ =>
          piV α fun b => piV (app (app (app ((leanEqModel (V := V)).const ``Eq [k]) α) a) b)
            fun hh => app (app m b) hh
        rw [leanEqModel_rec, leanEqModel_eq, leanEqModel_refl]
        simp only [eqRecVal]
        refine lamV_mem (fun α hα => lamV_mem (fun a ha => lamV_mem (fun m hm =>
          lamV_mem (fun r hr => lamV_mem (fun b hb => lamV_mem (fun hh hhh => ?_)
            (fun hh hhh => ?_)) (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV))
          (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)
        · have hhh' := hhh
          rw [app3_eqVal hα ha hb] at hhh'
          have hpt : hh = pt := eq_pt_of_mem_univZero (eqv_mem_univZero a b) hhh'
          have hab : a = b := eq_of_mem_eqv hhh'
          subst hpt hab
          rw [app2_eqReflVal hα ha] at hr
          exact hr
        · have h1 := app_mem_piV hm hb
          have h2 := app_mem_piV h1 hhh
          exact IsTy_of_mem_univ h2
  · have hio : eqDecl.eraseV.iotaRules =
        [eqDecl.eraseV.iotaRule 0 0 ⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩] :=
      rfl
    rw [hio] at hdf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdf
    subst hdf
    match ns, hns with
    | [l, k], _ =>
      show (lamV (univ k) fun α => lamV α fun a =>
          lamV (piV α fun b => piV (app (app (app ((leanEqModel (V := V)).const ``Eq [k]) α) a) b)
            fun _ => univ l) fun m =>
          lamV (app (app m a) (app (app ((leanEqModel (V := V)).const ``Eq.refl [k]) α) a)) fun r =>
          app (app (app (app (app (app ((leanEqModel (V := V)).const ``Eq.rec [l, k]) α) a) m) r) a)
            (app (app ((leanEqModel (V := V)).const ``Eq.refl [k]) α) a)) =
        (lamV (univ k) fun α => lamV α fun a =>
          lamV (piV α fun b => piV (app (app (app ((leanEqModel (V := V)).const ``Eq [k]) α) a) b)
            fun _ => univ l) fun m =>
          lamV (app (app m a) (app (app ((leanEqModel (V := V)).const ``Eq.refl [k]) α) a)) fun r =>
          r)
      rw [leanEqModel_rec, leanEqModel_eq, leanEqModel_refl]
      apply lamV_congr
      intro α hα
      apply lamV_congr
      intro a ha
      apply lamV_congr
      intro m hm
      apply lamV_congr
      intro r hr
      have hrefl : app (app (eqReflVal [k]) α) a ∈ˢ app (app (app (eqVal [k]) α) a) a := by
        rw [app2_eqReflVal hα ha, app3_eqVal hα ha ha]
        exact pt_mem_eqv_self a
      simp only [eqRecVal]
      rw [app_lamV hα, app_lamV ha, app_lamV hm, app_lamV hr, app_lamV ha, app_lamV hrefl]

/-- **Lean's own `Eq`, admitted into the empty environment, is installed as the kernel asks.** -/
theorem leanEq_eqKernelInstalled {env' : VEnv}
    (h : VEnv.empty.addInduct eqDecl.eraseV = some env') : EqKernelInstalled env' :=
  ⟨VEnv.empty, eqDecl.eraseV, env', .empty, eqDecl_wf _, h, ⟨id, id⟩, 0, _, _, by decide, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The constants after Lean's `Eq` are `Eq`, `Eq.refl` and `Eq.rec`. -/
theorem leanEq_constants {env' : VEnv} (h : VEnv.empty.addInduct eqDecl.eraseV = some env')
    {n : Name} {vc : VConstant} (hc : env'.constants n = some vc) :
    n ∈ [eqName, eqReflName, recName eqName] := by
  rcases (addInduct_exact h).1 hc with h0 | hm
  · cases h0
  · rw [← show (allConsts eqDecl.eraseV).map Prod.fst = [eqName, eqReflName, recName eqName]
      from rfl]
    exact List.mem_map_of_mem (f := Prod.fst) hm

/-- **Lean's own `Eq` is safe**, with the model reading it as equality. -/
theorem leanEq_safe {env' : VEnv} (h : VEnv.empty.addInduct eqDecl.eraseV = some env') :
    SafeVEnv V env' :=
  .induct_ .empty (eqDecl_wf _) h fun _ _ _ =>
    ⟨leanEqModel, leanEqModel_models h, fun hq => by
      have := leanEq_constants h hq.2.1
      simp [eqName, eqReflName, recName] at this⟩

/-- **The quotient over Lean's own `Eq` is safe**: the admission declares it over `Eq` installed as
the kernel asks. -/
theorem leanEqQuot_safe {env' env'' : VEnv} (h : VEnv.empty.addInduct eqDecl.eraseV = some env')
    (hq : env'.addQuot = some env'') : SafeVEnv V env'' :=
  .quot_ (leanEq_safe h) (leanEq_eqKernelInstalled h) hq

/-- The quotient installs over Lean's own `Eq`. -/
theorem leanEqQuot_installs : ∃ env' env'', VEnv.empty.addInduct eqDecl.eraseV = some env' ∧
    env'.addQuot = some env'' := by
  obtain ⟨env', h⟩ := leanEq_installs
  have hfresh : ∀ n : Name, n ∉ [eqName, eqReflName, recName eqName] → env'.constants n = none := by
    intro n hn
    cases hc : env'.constants n with
    | none => rfl
    | some vc => exact absurd (leanEq_constants h hc) hn
  have hq : ∃ env'', env'.addQuot = some env'' := by
    simp [VEnv.addQuot, VEnv.addConst,
      hfresh ``Quot (by simp [eqName, eqReflName, recName]),
      hfresh ``Quot.mk (by simp [eqName, eqReflName, recName]),
      hfresh ``Quot.lift (by simp [eqName, eqReflName, recName]),
      hfresh ``Quot.ind (by simp [eqName, eqReflName, recName])]
  obtain ⟨env'', hq⟩ := hq
  exact ⟨env', env'', h, hq⟩

end LeanEqModel

end Mettapedia.Languages.Lean.ConLecheModel
