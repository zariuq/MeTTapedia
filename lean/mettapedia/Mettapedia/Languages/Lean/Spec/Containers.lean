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
* **Whole groups** (`Block.groupsB`): the containers of a block split into groups, each with all
  declared type formers of a supplied block that is present, in their order. With the parameters
  written in the first type, no container twice and a declared type in the arguments of each, the
  block is laid out as the kernel's (`Block.laidOutB`, `Block.laidOut_of_B`).

The comparisons are `nameEqB` and `Expr.eqB`, so the kernel decides a concrete block
(`ContainersControls`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- Sharing is structural equality of the installed name, levels and the
whole lowered parameter vector. -/
def Nested.sameKey (C D : Container) : Bool :=
  nameEqB C.name D.name && decide (C.levels = D.levels) && decide (C.args = D.args)

theorem Nested.sameKey_iff {C D : Container} : sameKey C D = true ↔ C = D := by
  cases C
  cases D
  simp [sameKey, nameEqB_iff, and_assoc]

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

/-! ## 3. How a block is laid out -/

/-- Two lists of containers agree one by one, and no container is missing. -/
def sameContainersB : List (Option Container) → List (Option Container) → Bool
  | [], [] => true
  | some C :: cs, some D :: ds => Nested.sameKey C D && sameContainersB cs ds
  | _, _ => false

theorem eq_of_sameContainersB : ∀ {cs ds : List (Option Container)},
    sameContainersB cs ds = true → cs = ds
  | [], [], _ => rfl
  | some C :: cs, some D :: ds, h => by
    simp only [sameContainersB, Bool.and_eq_true] at h
    rw [Nested.sameKey_iff.mp h.1, eq_of_sameContainersB h.2]
  | [], _ :: _, h => by simp [sameContainersB] at h
  | none :: _, [], h => by simp [sameContainersB] at h
  | none :: _, _ :: _, h => by simp [sameContainersB] at h
  | some _ :: _, [], h => by simp [sameContainersB] at h
  | some _ :: _, none :: _, h => by simp [sameContainersB] at h

/-- **The containers `cs` come in whole groups** (`groupContainers`) of supplied blocks, each present
when `inEnvB` says so. The number bounds the groups that are tried. -/
def groupsB (inEnvB : InductDecl → Bool) (cdecls : List InductDecl) :
    Nat → List (Option Container) → Bool
  | _, [] => true
  | n + 1, some C :: cs =>
    cdecls.any fun c =>
      C.levels.length == c.uvars && C.args.length == c.nparams &&
        sameContainersB ((some C :: cs).take c.norig) (groupContainers (c, C.levels, C.args)) &&
        inEnvB c && groupsB inEnvB cdecls n ((some C :: cs).drop c.norig)
  | _, _ => false

theorem groups_of_B {inEnvB : InductDecl → Bool} {inEnv : InductDecl → Prop}
    {cdecls : List InductDecl} (hI : ∀ c, inEnvB c = true → inEnv c) :
    ∀ {n : Nat} {cs : List (Option Container)}, groupsB inEnvB cdecls n cs = true →
      ∃ gs : List (InductDecl × List VLevel × List Expr),
        (∀ g ∈ gs, inEnv g.1 ∧ g.2.1.length = g.1.uvars ∧ g.2.2.length = g.1.nparams) ∧
          cs = gs.flatMap groupContainers
  | _, [], _ => ⟨[], fun _ h => (nomatch h), rfl⟩
  | 0, _ :: _, h => by simp [groupsB] at h
  | _ + 1, none :: _, h => by simp [groupsB] at h
  | n + 1, some C :: cs, h => by
    simp only [groupsB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨c, _, ⟨⟨⟨hU, hP⟩, same⟩, present⟩, rest⟩ := h
    obtain ⟨gs, known, eq⟩ := groups_of_B hI rest
    refine ⟨(c, C.levels, C.args) :: gs, fun g hg => ?_, ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨hI _ present, hU, hP⟩
      · exact known g hg
    · rw [List.flatMap_cons, ← eq, ← eq_of_sameContainersB same, List.take_append_drop]

/-- No container twice. -/
def distinctB : List (Option Container) → Bool
  | [] => true
  | some C :: cs =>
    !(cs.any fun D => D.any (Nested.sameKey C)) && distinctB cs
  | none :: _ => false

theorem nodup_of_distinctB : ∀ {cs : List (Option Container)}, distinctB cs = true → cs.Nodup
  | [], _ => List.nodup_nil
  | none :: _, h => by simp [distinctB] at h
  | some C :: cs, h => by
    simp only [distinctB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨fun again => h.1 _ again ?_, nodup_of_distinctB h.2⟩
    exact Nested.sameKey_iff.mpr rfl

/-- **How a block is laid out** (`LaidOut`), decided against the supplied blocks. -/
def laidOutB (inEnvB : InductDecl → Bool) (cdecls : List InductDecl) (decl : InductDecl) : Bool :=
  let copies := (decl.types.drop decl.norig).map (·.container)
  (parametersB decl && decide (RawUniform decl)) && groupsB inEnvB cdecls copies.length copies && distinctB copies &&
    copies.all fun D => D.all fun C => C.args.any (·.mentions decl.typeNames)

theorem laidOut_of_B {inEnvB : InductDecl → Bool} {inEnv : InductDecl → Prop}
    {cdecls : List InductDecl} (hI : ∀ c, inEnvB c = true → inEnv c) {decl : InductDecl}
    (h : laidOutB inEnvB cdecls decl = true) : LaidOut inEnv decl := by
  simp only [laidOutB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨written, uniform⟩, whole⟩, once⟩, nested⟩ := h
  refine ⟨parametersB_iff.mp written, groups_of_B hI whole, nodup_of_distinctB once, ?_, of_decide_eq_true uniform⟩
  intro t ht C hC
  have found := nested _ (List.mem_map_of_mem ht)
  rw [Option.mem_def.mp hC] at found
  exact found

end Block

end Mettapedia.Languages.Lean.Spec
