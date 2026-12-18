module

public import Mettapedia.Languages.Lean.ConLecheModel.SpecBlocks
public import Mettapedia.Languages.Lean.ConLecheModel.EqKernelControls

/-!
# Controls for the no-junk theorem's interface and its transfer to the specification's blocks

* **Literal expansion** (`litX`): a literal becomes its constructor form, `2` becomes
  `Nat.succ (Nat.succ Nat.zero)`, a different term with the same value (`evalS_litX`); a projection
  is kept, so it is no lean4lean term.
* **The condition on blocks** (`blockNoLetProj`): Lean's `Eq` meets it; a structure whose field's
  type is a projection does not.
* **The lean4lean counterpart** (`specToV`): for `Eq` it is the block's own erasure; for the
  block with a projection the round trip through lean4lean loses the projection, which is why
  the condition is asked.
* **A block read in a model** (`BlockInModel`): Lean's `Eq` in the model of its equality
  (`leanEqModel`) is one, and so is the specification's `Eq` in the same model
  (`SpecBlockInModel`); a model in which an empty type has a member is none, since the no-junk
  theorem would give that member a constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel VExpr VInductDecl VEnv)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

namespace SpecBlocksControls

/-! ## Literal expansion -/

/-- **Positive control:** `2` expands to `Nat.succ (Nat.succ Nat.zero)`. -/
theorem litX_two :
    litX (.lit (.natVal 2)) =
      .app (.const natSuccName []) (.app (.const natSuccName []) (.const natZeroName [])) :=
  rfl

/-- **Negative control:** the expansion is another term, though of the same value
(`evalS_litX`). -/
theorem litX_two_ne : litX (.lit (.natVal 2)) ≠ .lit (.natVal 2) := by decide

/-- **Negative control:** a projection is kept, and fails the condition. -/
theorem litX_proj :
    litX (.proj eqName 0 (.bvar 0)) = .proj eqName 0 (.bvar 0) ∧
      noLetProj (litX (.proj eqName 0 (.bvar 0))) = false :=
  ⟨rfl, rfl⟩

/-! ## The condition on blocks -/

/-- **Positive control:** Lean's `Eq` has no `let` and no raw projection. -/
theorem eqDecl_noLetProj : blockNoLetProj eqDecl = true := by decide

/-- A structure `S` with one field whose type is a projection of a parameter `p`. -/
def projDecl : InductDecl where
  uvars := 0
  params := [.sort (.succ .zero)]
  types := [{ name := `S, type := .forallE (.sort (.succ .zero)) (.sort (.succ .zero)),
              indices := [], level := .succ .zero,
              ctors := [⟨`S.mk, [.sort (.succ .zero)],
                [⟨.proj `P 0 (.bvar 0), .proj `P 0 (.bvar 0), .succ .zero, .nonrecursive⟩], []⟩] }]

/-- **Negative control:** a block whose field's type is a projection fails the condition. -/
theorem projDecl_not_noLetProj : blockNoLetProj projDecl = false := by decide

/-! ## The lean4lean counterpart -/

/-- **Positive control:** for `Eq`, the counterpart's embedding is the expanded block. -/
theorem eqDecl_ofV_specToV : InductDecl.ofV (specToV eqDecl) = litXBlock eqDecl :=
  ofV_specToV eqDecl_noLetProj

/-- The type of the first field of the first constructor of a block. -/
def firstFieldType (d : InductDecl) : Option Expr :=
  (d.types.head?.bind fun t => t.ctors.head?).bind fun c => c.fields.head?.map (·.type)

/-- **Negative control:** through lean4lean, the projection of `projDecl`'s field becomes `Sort 0`
applied to the projected term: the counterpart's embedding is not the block, so the condition is
needed. -/
theorem projDecl_round_trip :
    firstFieldType (InductDecl.ofV (specToV projDecl)) = some (.app (.sort .zero) (.bvar 0)) ∧
      firstFieldType (litXBlock projDecl) = some (.proj `P 0 (.bvar 0)) :=
  ⟨rfl, rfl⟩

/-! ## A block read in a model -/

section Model

variable {V : Type u} [SetTheory V]

/-- **Positive control:** Lean's `Eq`, in the model of its equality, is a block read in a model,
at every universe value. -/
theorem leanEq_blockInModel {env' : VEnv} (h : VEnv.empty.addInduct eqDecl.eraseV = some env')
    (u : Nat) : BlockInModel (leanEqModel (V := V)) [u] eqDecl.eraseV := by
  have hm := leanEqModel_models (V := V) h
  have hadd := h
  unfold VEnv.addInduct at hadd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hadd
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := hadd
  have hleI : iotaEnv eqDecl.eraseV envR ≤
      (eqDecl.eraseV.iotaRules ++ eqDecl.eraseV.etaRules).foldl VEnv.addDefEq envR := by
    rw [List.foldl_append]
    exact VEnv.foldl_addDefEq_le
  exact BlockInModel.of_models .empty (eqDecl_wf _) hT hC hR (hm.mono hleI) rfl

/-- The specification's model with the constants of `leanEqModel`. -/
noncomputable def leanEqSModel : SModel V := ⟨(leanEqModel (V := V)).const, fun _ _ x => x⟩

/-- **Positive control:** the specification's `Eq`, in the same model, is a block of the
specification read in a model. -/
theorem leanEq_specBlockInModel {env' : VEnv}
    (h : VEnv.empty.addInduct eqDecl.eraseV = some env') (u : Nat) :
    SpecBlockInModel (leanEqSModel (V := V)) [u] eqDecl :=
  SpecBlockInModel.ofV eqDecl_noLetProj (leanEq_blockInModel h u)

/-- The empty type `E : Type`, without constructors. -/
def emptyDecl : VInductDecl :=
  ⟨0, [], [⟨`E, .sort (.succ .zero), [], .succ .zero, [], none⟩]⟩

/-- A model in which the empty type is `Prop`, which has members. -/
noncomputable def junkModel : VModel V where
  const n _ := if n = `E then univ 0 else SetTheory.empty

/-- **Negative control:** a model in which the empty type has a member is no block read in a
model: the no-junk theorem would give the member a constructor, and there is none. -/
theorem junkModel_not_blockInModel : ¬ BlockInModel (junkModel (V := V)) [] emptyDecl := by
  intro hB
  have hx : (SetTheory.empty : V) ∈ˢ (junkModel (V := V)).eval [] ([].reverse ++ [].reverse)
      (emptyDecl.typeApp 0 ([] : List V).length (VExpr.bvarsFrom 0 ([] : List V).length)) := by
    show SetTheory.empty ∈ˢ (junkModel (V := V)).const `E _
    simp only [junkModel]
    exact empty_mem_univ 0
  obtain ⟨c, -, hc, -⟩ := constructed_of_blockInModel hB rfl (d := 0) (by decide)
    (ps := []) trivial (is := []) trivial hx
  simp [emptyDecl, VInductDecl.ctors] at hc

end Model

end SpecBlocksControls

end Mettapedia.Languages.Lean.ConLecheModel
