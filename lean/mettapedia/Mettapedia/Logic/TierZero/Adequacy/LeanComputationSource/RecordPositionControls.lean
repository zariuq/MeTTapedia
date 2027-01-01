module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordVariable
public import Mettapedia.Languages.Lean.Spec.CheckControls
import all Lean.Level

/-!
# Propositions and proofs as two positions of the same record

A checked one-parameter declaration gives an instance at propositions
and an instance at their proofs. Interchanging the former as open terms
would supply a proof of any proposition. The latter are interchangeable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions.Twin

open Mettapedia.Languages.Lean.Spec
open Check Block
open Lean4Lean (VLevel recName)
open RecordEta (typeOf)

def u := VLevel.param 0
def family := Expr.forallE (.sort u) (.sort (.succ u))
def decl : InductDecl where
  uvars := 1
  params := [.sort u]
  types := [{
    name := `Guard.Twin
    type := family
    indices := []
    level := .succ u
    ctors := [⟨`Guard.Twin.mk, [.sort u],
      [⟨.bvar 0, .bvar 0, u, .nonrecursive⟩,
       ⟨.bvar 1, .bvar 1, u, .nonrecursive⟩], []⟩]
  }]

def head : StructRec :=
  ⟨1, 1, 0, false, `Guard.Twin.mk, 1, 2, [.sort u], .succ u,
    [.sort u, .bvar 0, .bvar 1], .app (.const `Guard.Twin [u]) (.bvar 2)⟩

def table := (blockInfos decl false).foldl Env.extend Env.empty
def laws (df : Equation) := False ∨ df ∈ blockEqns decl false
def system := Revision.Theory.legacy .semEqZero table laws

theorem checked (pg : ProjGuardPolicy) :
    checkB true pg Env.empty ((typeInfos decl false).foldl Env.extend Env.empty)
      [] .safe 64 decl = true := by
  cases pg <;> rw [Env.foldl_extend_empty] <;> decide +kernel

theorem names : (blockInfos decl false).map ConstInfo.name =
    [`Guard.Twin,`Guard.Twin.mk,recName `Guard.Twin] := rfl

theorem admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False) (table,laws) := by
  apply admit_of_checkB (CheckControls.nil_eqs _) (checked pg) rfl (fun h => nomatch h)
  · intro ci hit
    have inside := List.mem_map_of_mem (f := ConstInfo.name) hit
    rw [names] at inside
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at inside
    rcases inside with h | h | h <;> rw [h] <;>
      simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
  · exact fun _ _ => rfl
  · rw [names]
    simp [recName]

theorem closed : EnvClosed system.visible system.equations := by
  unfold system
  rw [Revision.Theory.legacy_equations]
  exact (admitted .semEqZero .standard).envClosed envClosed_empty

theorem former :
    system.visible.lookup `Guard.Twin = some (.inductInfo `Guard.Twin 1 family 1 0 0
      [`Guard.Twin] [`Guard.Twin.mk] false false false) := by
  change table.lookup _ = _
  rw [table, Env.foldl_extend_empty]
  rfl

theorem maker :
    system.visible.lookup `Guard.Twin.mk =
      some (.ctorInfo `Guard.Twin.mk 1 head.ctorTy `Guard.Twin 0 1 2 false) := by
  change table.lookup _ = _
  rw [table, Env.foldl_extend_empty]
  rfl

variable {Γ : List LocalDecl} {U : Nat} {A : Expr} {v : VLevel}

local notation "J" => Revision.Derives system U _root_.Lean.DefinitionSafety.safe

theorem row (wf : v.WF U) (type : J Γ A A (.sort v)) :
    TypedProjection.Row system U .safe Γ `Guard.Twin head [v] [A] [] := by
  have scope : ∀ l ∈ [v], l.WF U := by simp [wf]
  refine ⟨.entries (v := .zero) former maker ⟨rfl,.inl rfl⟩ (fun h => ?_)
    (by decide), rfl, rfl, rfl, rfl, rfl, scope, by decide, ?_⟩
  · contradiction
  · have f : J Γ (.const `Guard.Twin [v]) (.const `Guard.Twin [v]) (family.instL [v]) :=
      .constDF former (by decide) (by decide) scope scope rfl (ReferenceConversion.reflexive _)
    exact .appDF (A := .sort v) (B := .sort (.succ v)) f type

theorem layout (wf : v.WF U) (type : J Γ A A (.sort v)) :
    Layout system U .safe Γ `Guard.Twin head [v] [A] [] A := by
  refine ⟨row wf type, rfl, .enter type ?_, ⟨v, wf, type, ?_⟩⟩
  · simp only [head, Expr.forallTel, Expr.inst, Expr.instL,
      Expr.instVar, Expr.liftN_zero, tail, typeOf, Expr.appN, Expr.lift, Expr.liftN,
      List.map_cons, List.map_nil, List.append_nil]
    rw [Expr.liftN_liftN_merge A 1 1 0 (0+1) (by decide) (by decide)]
    exact .stop
  · change projFieldAllowed .semEqZero (.succ v) v
    left
    intro h
    have := VLevel.equiv_def.mp h []
    simp [VLevel.eval] at this

def prop := Expr.sort .zero
def one := VLevel.succ .zero
def twin (v : VLevel) (A : Expr) := typeOf `Guard.Twin [v] [A]
def slot (i : Nat) := Expr.proj `Guard.Twin i (.bvar 0)
def identity (A : Expr) := Expr.lam A (.bvar 0)
def self (A : Expr) := Expr.forallE A A.lift

theorem formed : J Γ prop prop (.sort one) := .sortDF trivial trivial (by rfl)

theorem identity_domain (proof : J Γ A A prop) : J Γ (self A) (self A) prop := by
  have pi : J Γ (self A) (self A) (.sort (.imax .zero .zero)) :=
    .forallEDF proof (proof.weak closed _)
  exact .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero) ⟨trivial,trivial⟩ trivial
    (by rw [VLevel.equiv_def]; intro vs; rfl)) pi

theorem identity_proof (proof : J Γ A A prop) :
    J Γ (identity A) (identity A) (self A) :=
  .lamDF proof (.bvar .zeroC)

/-- At the higher instance the fields are propositions. A purported
uniform identification lets us transport the identity proof of
P → P to P for every proposition P, with no logical assumptions. -/
theorem arbitrary (proof : J Γ A A prop)
    (same : J (.cdecl (twin one prop) :: Γ) (slot 0) (slot 1) prop) :
    J Γ (identity A) (identity A) A := by
  have table := layout (U := U) (Γ := Γ) (v := one) (by trivial) formed
  have cast := on_variable table closed (i := 0) (j := 1) (by decide)
    (by decide) (by decide) same (identity_domain proof) proof
  exact .defeqDF cast (identity_proof proof)

/-- Trouble already occurs in a context containing just one
proposition and no proofs. Close that binder to get a closed term
of the impredicative empty type from the alleged equality. -/
theorem collapse (same : J [.cdecl (twin one prop), .cdecl prop] (slot 0) (slot 1) prop) :
    J [] (.lam prop (identity (.bvar 0))) (.lam prop (identity (.bvar 0)))
      (.forallE prop (.bvar 0)) :=
  .lamDF formed (arbitrary (A := .bvar 0) (.bvar .zeroC) same)

/-- At the smaller instance the two fields are proofs. They agree
even on an open variable, independently of structure eta. -/
theorem both_proofs (proof : J Γ A A prop) :
    J (.cdecl (twin .zero A) :: Γ) (slot 0) (slot 1) A.lift := by
  apply (variable_iff closed (layout (v := .zero) trivial proof)
    (i := 0) (j := 1) (by decide) (by decide)).mpr
  exact .inr fun _ _ => Revision.Derives.proofIrrel (proof.weak closed _)

/-- Distinct slot numbers are no reason to refuse a concrete value. -/
theorem diagonal (wf : v.WF U) (type : J Γ A A (.sort v)) {x : Expr} (a : J Γ x x A) :
    let p := typeOf `Guard.Twin.mk [v] [A,x,x]
    J Γ (.proj `Guard.Twin 0 p) (.proj `Guard.Twin 1 p) A := by
  have table := layout wf type
  have both : ∀ y ∈ [x,x], J Γ y y A := by
    intro y h
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
    exact h.symm ▸ a
  exact (compute table (vs := [x,x]) (i := 0) (x := x) rfl both rfl).trans
    (compute table (vs := [x,x]) (i := 1) (x := x) rfl both rfl).symm

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPositions.Twin
