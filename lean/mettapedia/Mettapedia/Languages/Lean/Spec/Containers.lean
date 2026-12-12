module

public import Mettapedia.Languages.Lean.Spec.Infer

/-!
# The containers of a nested block, decided

An auxiliary type former of a nested block stands for its container, a declared type former of a
block present in the environment (`Block.ContainerIn`, over `Block.InEnvOf`). The environment holds
records and equations, not blocks, so the block is supplied, as the reader reads it, and checked:

* **A block present in the environment** (`Block.inEnvOfB`): each of its declared type formers,
  constructors and recursors is an allowed record of the environment with its number of universe
  parameters and its type, and each of its computation rules is an allowed equation of the list
  `eqL`, but for its `unsafe` mark. Sound for any equations containing `eqL`
  (`Block.inEnvOf_of_B`).
* **A container** (`Block.containerInB`): one of the supplied blocks is present, and the container
  is one of its declared type formers, at its numbers of universe parameters and of parameters,
  with the given constructor names (`Block.containerIn_of_B`).

The comparisons are `nameEqB` and `Expr.eqB`, so the kernel decides a concrete block
(`ContainersControls`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Block

/-! ## 1. Records and equations -/

/-- The constant `c` (name, number of universe parameters, type) is an allowed record of `E`. -/
def constInB (E : Env) (s : DefinitionSafety) (c : Name × Nat × Expr) : Bool :=
  match E.lookup c.1 with
  | some ci => decide (constAllowed s ci) && ci.uvars == c.2.1 && ci.type.eqB c.2.2
  | none => false

theorem constIn_of_B {E : Env} {s : DefinitionSafety} {c : Name × Nat × Expr}
    (h : constInB E s c = true) :
    ∃ ci, E.lookup c.1 = some ci ∧ constAllowed s ci ∧ ci.uvars = c.2.1 ∧ ci.type = c.2.2 := by
  unfold constInB at h
  split at h
  · rename_i ci hci
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Expr.eqB_iff] at h
    exact ⟨ci, hci, h.1.1, h.1.2, h.2⟩
  · cases h

/-- Two equations agree but for their `unsafe` mark. -/
def Equation.sameB (df df' : Equation) : Bool :=
  df.uvars == df'.uvars && df.lhs.eqB df'.lhs && df.rhs.eqB df'.rhs && df.type.eqB df'.type

theorem Equation.eq_of_sameB {df df' : Equation} (h : Equation.sameB df df' = true) :
    df = { df' with isUnsafe := df.isUnsafe } := by
  obtain ⟨u, l, r, t, b⟩ := df
  obtain ⟨u', l', r', t', b'⟩ := df'
  simp only [Equation.sameB, Bool.and_eq_true, beq_iff_eq, Expr.eqB_iff] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- **The block `cdecl` is present in `E`** (`InEnvOf`), decided over the equations `eqL`. -/
def inEnvOfB (E : Env) (eqL : List Equation) (s : DefinitionSafety) (cdecl : InductDecl) :
    Bool :=
  (cdecl.typeConstants ++ cdecl.ctorConstants ++ cdecl.recConstants).all (constInB E s) &&
    cdecl.iotaRules.all fun df => eqL.any fun e => Equation.sameB e df && decide (eqAllowed s e)

theorem inEnvOf_of_B {E : Env} {eqL : List Equation} {eqs : Equation → Prop}
    {s : DefinitionSafety} {cdecl : InductDecl} (hL : ∀ df ∈ eqL, eqs df)
    (h : inEnvOfB E eqL s cdecl = true) : InEnvOf E eqs s cdecl := by
  simp only [inEnvOfB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  refine ⟨fun c hc => constIn_of_B (h.1 c hc), fun df hdf => ?_⟩
  obtain ⟨e, he, hsame, hallow⟩ := h.2 df hdf
  have hdf' := Equation.eq_of_sameB hsame
  exact ⟨e.isUnsafe, hdf' ▸ hL e he, hdf' ▸ hallow⟩

/-! ## 2. Containers -/

/-- Two lists of names, equal name by name. -/
theorem names_eq_of_zip {as bs : List Name} (hl : as.length = bs.length)
    (h : (as.zip bs).all (fun p => nameEqB p.1 p.2) = true) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => rfl
    | cons _ _ => cases hl
  | cons a as ih =>
    cases bs with
    | nil => cases hl
    | cons b bs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      rw [nameEqB_iff.mp h.1, ih (Nat.succ.inj hl) h.2]

/-- The declared type former `tk` is the container `C`, with the constructor names `ns`. -/
def isContainerB (C : Container) (ns : List Name) (tk : InductiveType) : Bool :=
  nameEqB tk.name C.name && (tk.ctors.length == ns.length &&
    ((tk.ctors.map (·.name)).zip ns).all (fun p => nameEqB p.1 p.2))

/-- **The container `C` with constructors `ns`** (`ContainerIn`), decided against the supplied
blocks, each present when `inEnvB` says so. -/
def containerInB (inEnvB : InductDecl → Bool) (cdecls : List InductDecl) (C : Container)
    (ns : List Name) : Bool :=
  cdecls.any fun cdecl =>
    inEnvB cdecl && C.levels.length == cdecl.uvars && C.args.length == cdecl.nparams &&
      (cdecl.types.take cdecl.norig).any (isContainerB C ns)

theorem containerIn_of_B {inEnvB : InductDecl → Bool} {inEnv : InductDecl → Prop}
    {cdecls : List InductDecl} (hI : ∀ cdecl, inEnvB cdecl = true → inEnv cdecl)
    {C : Container} {ns : List Name} (h : containerInB inEnvB cdecls C ns = true) :
    ContainerIn inEnv C ns := by
  simp only [containerInB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨cdecl, -, ⟨⟨⟨hin, hU⟩, hP⟩, tk, htk, hc⟩⟩ := h
  simp only [isContainerB, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hn, hl, hz⟩ := hc
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem htk
  rw [List.getElem_take] at hget
  rw [List.length_take] at hk
  refine ⟨cdecl, k, tk, hI _ hin, by omega, ?_, nameEqB_iff.mp hn, hU, hP,
    (names_eq_of_zip (by simpa using hl) hz).symm⟩
  rw [List.getElem?_eq_getElem (by omega), hget]

end Block

end Mettapedia.Languages.Lean.Spec
