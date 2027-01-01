module

public import Mettapedia.Languages.Lean.Spec.FieldPolicy

/-!
# Inductive blocks: the records and equations a block generates, and its check

A block of mutual inductive types is given as the specification's `InductDecl`, over the
specification's terms. The MeTTapedia extension of lean4lean supplies the block structure
`VInductDecl`, its predicate `WF` and the installation operation `VEnv.addInduct`.
Upstream at `23fd034` leaves the predicate and operation unspecified.

* **What a block installs** (`Block.blockInfos`, `Block.blockEqns`): the records of its declared
  type formers, of their constructors and of its recursors (with their computation rules), and
  its equations (the computation rules, then the η rules of its structure-like type formers,
  marked `unsafe` with an `unsafe` block), in the order of `VEnv.addInduct`. The records of
  the type formers alone are `Block.typeInfos`.
* **The block check over a judgment** (`Block.WF J inEnv JT decl`) uses `J` in the base
  environment, `JT` after adding the type formers and `inEnv` to identify containers
  for nested occurrences. The check is monotone in all three arguments (`Block.WF.mono`).
  With the default strict positivity check, the embedding `InductDecl.ofV` preserves and
  reflects lean4lean's block judgment (`Block.wf_ofV_iff`). Marked declarations use
  `Block.WF J inEnv JT decl true` and retain the recursive telescope and index checks.
* **How a block is laid out** (`Block.LaidOut inEnv decl`): the parameters are written in the type
  of the first type former, public constructor occurrences are uniform before reduction,
  and the auxiliary type formers come in whole groups. Admission requires this in both modes.
* **The check never reads the parts `strip` erases** (`Block.WF.strip_iff`), and neither do the
  records and equations a block installs (`Block.blockInfos_strip`, `Block.blockEqns_strip`).
* **Over judgments that agree with lean4lean's on lean4lean's terms** (`Block.WF.iff_image`): a
  block passes the check exactly when its stripped form is a block over `VExpr` that passes the check
  at lean4lean's judgments.
* **The block check makes what the block generates closed** (`Block.WF.scoped`,
  `InductDecl.Scoped.blockInfos_closed`, `InductDecl.Scoped.blockEqns_closed`), for judgments
  whose judged terms are closed over closed contexts.
* **A block present in an environment** (`Block.InEnvOf`): the specification's reading of
  the extension's `VInductDecl.InEnv`.
* **The check rests on finitely many judgments** (`Block.WF.finite`): a block that passes the
  check over a judgment passes it over a finite list of that judgment's instances, so the
  judgments can be sent as claims.
* **Constructors are listed by their type formers** (`Block.blockInfos_ctorsListed`): every
  constructor record of a block names a type former record of the block that lists it.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Expr

/-- Number of arguments of a Lean kernel type annotation (`src/kernel/expr.cpp`:
`consume_type_annotations`, invoked in `src/kernel/inductive.cpp`:
`add_inductive_fn::check_constructors` and `add_inductive_fn::mk_rec_infos`, mirrored in
`Lean4Lean/Inductive/Add.lean`: `consumeFieldAnnotations` and `deepWhnfField`). -/
def annotationArity (n : Name) : Nat :=
  if nameEqB n ``optParam || nameEqB n ``autoParam then 2
  else if nameEqB n ``outParam || nameEqB n ``semiOutParam then 1
  else 0

/-- Strip head kernel type annotations (`optParam`, `autoParam`, `outParam`, `semiOutParam`),
mirroring `consume_type_annotations` in `src/kernel/expr.cpp` / `src/kernel/inductive.cpp`. -/
def consumeTypeAnnotations : Expr → Expr
  | .app (.app (.const n ls) a) b =>
    if annotationArity n = 2 then consumeTypeAnnotations a else .app (.app (.const n ls) a) b
  | .app (.const n ls) a =>
    if annotationArity n = 1 then consumeTypeAnnotations a else .app (.const n ls) a
  | e => e

end Expr

namespace Block

/-! ## 1. The records and equations of a block -/

section Records

variable (decl : InductDecl) (isUnsafe : Bool)

/-- The block is recursive: a declared domain mentions a type former of the block, or a
constructor has a recursive field. -/
def isRecB : Bool :=
  decl.isRec || decl.ctors.any fun p => !(InductDecl.recFields p.2.fields).isEmpty

/-- The historical bit reads syntax before reduction. In particular,
a function mentioning the family in its domain can have no recursive call. -/
def isReflexiveB : Bool := writtenReflexive decl

/-- The recursors eliminate by the K-rule: one type former, in `Prop`, with one constructor
without fields. -/
def kTarget : Bool :=
  decide (decl.resultLevel ≈ .zero) &&
    match decl.types with
    | [t] => match t.ctors with
      | [c] => c.fields.isEmpty
      | _ => false
    | _ => false

/-- The record of a declared type former. -/
def typeInfo (t : InductiveType) : ConstInfo :=
  .inductInfo t.name decl.uvars t.type decl.nparams t.indices.length
    (decl.ntypes - decl.norig) decl.typeNames (t.ctors.map (·.name)) (isRecB decl)
    (isReflexiveB decl) isUnsafe

/-- The position of a constructor among its type former's constructors, names compared by
`nameEqB`, so that the kernel computes it in a module. -/
def ctorIdx (d : Nat) (c : Constructor) : Nat :=
  ((decl.types[d]?).map fun t => (t.ctors.map (·.name)).findIdx (nameEqB · c.name)).getD 0

/-- The record of a constructor of the `d`-th type former. -/
def ctorInfo (d : Nat) (c : Constructor) : ConstInfo :=
  .ctorInfo c.name decl.uvars (decl.ctorType d c) (decl.typeName d) (ctorIdx decl d c)
    decl.nparams c.fields.length isUnsafe

/-- The computation rules of the `d`-th recursor: for each constructor of the `d`-th type former,
its number of fields and the right side of its rule (a closed abstraction over the parameters,
motives, minor premises and fields). -/
def recRules (d : Nat) : List RecRule :=
  (decl.ctors.zipIdx.filter fun p => decide (p.1.1 = d)).map fun p =>
    ⟨p.1.2.name, p.1.2.fields.length, (decl.iotaRule p.2 d p.1.2).rhs⟩

/-- The record of the `d`-th recursor. -/
def recInfo (d : Nat) : ConstInfo :=
  .recInfo (decl.recNameOf d) decl.recUvars (decl.recType d) decl.typeNames decl.nparams
    (decl.indicesOf d).length decl.ntypes decl.nminors (recRules decl d) (kTarget decl) isUnsafe

/-- The records of the declared type formers. -/
def typeInfos : List ConstInfo := (decl.types.take decl.norig).map (typeInfo decl isUnsafe)

/-- **The records of a block**, in the order of `VEnv.addInduct`: the declared type formers,
their constructors, and the recursors of all type formers. -/
def blockInfos : List ConstInfo :=
  (decl.types.take decl.norig).map (typeInfo decl isUnsafe) ++
    (decl.ctors.filter (·.1 < decl.norig)).map (fun p => ctorInfo decl isUnsafe p.1 p.2) ++
    (List.range decl.ntypes).map (recInfo decl isUnsafe)

/-- **The equations of a block**: its computation rules, then the η rules of its structure-like
type formers, marked `unsafe` with an `unsafe` block. -/
def blockEqns : List Equation :=
  (decl.iotaRules ++ decl.etaRules).map fun df => { df with isUnsafe }

/-- The block's records begin with those of its type formers. -/
theorem blockInfos_eq_typeInfos_append :
    blockInfos decl isUnsafe = typeInfos decl isUnsafe ++
      ((decl.ctors.filter (·.1 < decl.norig)).map (fun p => ctorInfo decl isUnsafe p.1 p.2) ++
        (List.range decl.ntypes).map (recInfo decl isUnsafe)) :=
  List.append_assoc _ _ _

theorem typeInfos_sublist : ∀ ci ∈ typeInfos decl isUnsafe, ci ∈ blockInfos decl isUnsafe :=
  fun _ h => by rw [blockInfos_eq_typeInfos_append]; exact List.mem_append_left _ h

theorem blockInfos_names :
    (blockInfos decl isUnsafe).map ConstInfo.name =
      (decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants).map Prod.fst := by
  simp only [blockInfos, InductDecl.typeConstants, InductDecl.ctorConstants,
    InductDecl.recConstants, List.map_append, List.map_map]
  congr 2

theorem typeInfos_names :
    (typeInfos decl isUnsafe).map ConstInfo.name = decl.typeConstants.map Prod.fst := by
  simp only [typeInfos, InductDecl.typeConstants, List.map_map]
  rfl

theorem blockInfos_consts : ∀ ci ∈ blockInfos decl isUnsafe,
    (ci.name, ci.uvars, ci.type) ∈ decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants := by
  intro ci hci
  simp only [blockInfos, List.mem_append, List.mem_map] at hci
  rcases hci with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨d, hd, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

theorem typeInfos_consts : ∀ ci ∈ typeInfos decl isUnsafe,
    (ci.name, ci.uvars, ci.type) ∈ decl.typeConstants := by
  intro ci hci
  simp only [typeInfos, List.mem_map] at hci
  obtain ⟨t, ht, rfl⟩ := hci
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- Every constant of the block is one of its records, under its name, with its number of
universe parameters and its type. -/
theorem blockInfos_cover :
    ∀ c ∈ decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants,
      ∃ ci ∈ blockInfos decl isUnsafe, ci.name = c.1 ∧ ci.uvars = c.2.1 ∧
        ci.type = c.2.2 := by
  intro c hc
  simp only [InductDecl.typeConstants, InductDecl.ctorConstants,
    InductDecl.recConstants, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨d, hd, rfl⟩
  · exact ⟨typeInfo decl isUnsafe t, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem ht)), rfl, rfl, rfl⟩
  · exact ⟨ctorInfo decl isUnsafe p.1 p.2, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun p => ctorInfo decl isUnsafe p.1 p.2) hp)), rfl, rfl, rfl⟩
  · exact ⟨recInfo decl isUnsafe d, List.mem_append_right _ (List.mem_map_of_mem hd), rfl, rfl,
      rfl⟩

/-- Every type former of the block is one of the records of its type formers. -/
theorem typeInfos_cover : ∀ c ∈ decl.typeConstants,
    ∃ ci ∈ typeInfos decl isUnsafe, ci.name = c.1 ∧ ci.uvars = c.2.1 ∧
      ci.type = c.2.2 := by
  intro c hc
  simp only [InductDecl.typeConstants, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  exact ⟨typeInfo decl isUnsafe t, List.mem_map_of_mem ht, rfl, rfl, rfl⟩

theorem blockInfos_member : ∀ ci ∈ blockInfos decl isUnsafe, isInductiveBlockMember ci := by
  intro ci hci
  simp only [blockInfos, List.mem_append, List.mem_map] at hci
  rcases hci with (⟨t, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨d, _, rfl⟩ <;> trivial

theorem blockInfos_allowed :
    ∀ ci ∈ blockInfos decl isUnsafe,
      constAllowed (if isUnsafe then .unsafe else .safe) ci := by
  intro ci hci
  simp only [blockInfos, List.mem_append, List.mem_map] at hci
  rcases hci with (⟨t, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨d, _, rfl⟩ <;>
    exact ⟨fun h => by cases isUnsafe <;> simp_all [typeInfo, ctorInfo, recInfo, ConstInfo.isUnsafe],
      fun h => by simp [typeInfo, ctorInfo, recInfo, ConstInfo.isPartial] at h⟩

theorem blockInfos_noDelta : ∀ ci ∈ blockInfos decl isUnsafe, ci.deltaValue? = none := by
  intro ci hci
  simp only [blockInfos, List.mem_append, List.mem_map] at hci
  rcases hci with (⟨t, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨d, _, rfl⟩ <;> rfl

theorem blockInfos_ne_nil (hpos : 0 < decl.norig) : blockInfos decl isUnsafe ≠ [] := by
  intro h
  have h1 : (decl.types.take decl.norig).map (typeInfo decl isUnsafe) = [] := by
    simp only [blockInfos, List.append_eq_nil_iff] at h
    exact h.1.1
  have hle : decl.norig ≤ decl.types.length := by
    unfold InductDecl.norig
    exact (List.takeWhile_sublist _).length_le
  have hlen := congrArg List.length h1
  simp only [List.length_map, List.length_take, List.length_nil] at hlen
  omega

/-! ### What a block installs does not read the parts `strip` erases -/

theorem isRecB_strip : isRecB decl.strip = isRecB decl := by
  unfold isRecB
  rw [InductDecl.isRec_strip, InductDecl.any_ctors_strip decl
    (fun p => !(InductDecl.recFields p.2.fields).isEmpty) fun _ _ => rfl]

theorem isReflexiveB_strip : isReflexiveB decl.strip = isReflexiveB decl := by
  simp only [isReflexiveB, writtenReflexive, InductDecl.typeNames_strip]
  refine decl.any_ctors_strip _ fun _ c => ?_
  simp only [Constructor.erase, List.any_map, Function.comp_def, writtenFunction_strip]

theorem kTarget_strip : kTarget decl.strip = kTarget decl := by
  unfold kTarget
  rw [InductDecl.resultLevel_strip]
  congr 1
  obtain ⟨u, ps, ts⟩ := decl
  rcases ts with _ | ⟨⟨n, ty, is, l, cs, _ | C⟩, _ | ⟨t', ts⟩⟩ <;> try rfl
  all_goals rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rfl

theorem typeInfo_strip : typeInfo decl.strip isUnsafe = typeInfo decl isUnsafe := by
  funext t
  simp only [typeInfo, InductDecl.uvars_strip, InductDecl.nparams_strip, InductDecl.ntypes_strip,
    InductDecl.norig_strip, InductDecl.typeNames_strip, isRecB_strip, isReflexiveB_strip]

theorem ctorIdx_strip : ctorIdx decl.strip = ctorIdx decl := by
  funext d c
  simp only [ctorIdx, InductDecl.types_strip, List.getElem?_map, Option.map_map]
  congr 1
  cases decl.types[d]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Function.comp_apply]
    rw [InductiveType.map_ctors_strip t (·.name) fun _ => rfl]

theorem ctorInfo_strip : ctorInfo decl.strip isUnsafe = ctorInfo decl isUnsafe := by
  funext d c
  simp only [ctorInfo, InductDecl.uvars_strip, InductDecl.ctorType_strip,
    InductDecl.typeName_strip, ctorIdx_strip, InductDecl.nparams_strip]

theorem recRules_strip : recRules decl.strip = recRules decl := by
  funext d
  have h (l : List (Nat × Constructor)) :
      (l.zipIdx.filter fun p => decide (p.1.1 = d)).map (fun p =>
        (⟨p.1.2.name, p.1.2.fields.length, (decl.iotaRule p.2 d p.1.2).rhs⟩ : RecRule)) =
      ((l.map fun p => (p.1, p.2.erase)).zipIdx.filter fun p => decide (p.1.1 = d)).map
        (fun p => (⟨p.1.2.name, p.1.2.fields.length, (decl.iotaRule p.2 d p.1.2).rhs⟩ : RecRule)) := by
    rw [List.zipIdx_map, List.filter_map, List.map_map]
    rfl
  simp only [recRules, InductDecl.iotaRule_strip]
  rw [h, InductDecl.ctors_strip_erase, ← h]

theorem recInfo_strip : recInfo decl.strip isUnsafe = recInfo decl isUnsafe := by
  funext d
  simp only [recInfo, InductDecl.recNameOf_strip, InductDecl.recUvars_strip,
    InductDecl.recType_strip, InductDecl.typeNames_strip, InductDecl.nparams_strip,
    InductDecl.indicesOf_strip, InductDecl.ntypes_strip, InductDecl.nminors_strip, recRules_strip,
    kTarget_strip]

theorem typeInfos_strip : typeInfos decl.strip isUnsafe = typeInfos decl isUnsafe := by
  unfold typeInfos
  rw [InductDecl.take_norig_strip, typeInfo_strip]

/-- **The records a block installs depend only on the stripped block.** -/
theorem blockInfos_strip : blockInfos decl.strip isUnsafe = blockInfos decl isUnsafe := by
  unfold blockInfos
  rw [InductDecl.take_norig_strip, typeInfo_strip, InductDecl.norig_strip,
    InductDecl.filter_ctors_strip, ctorInfo_strip, InductDecl.ntypes_strip, recInfo_strip]

/-- **The equations a block installs depend only on the stripped block.** -/
theorem blockEqns_strip : blockEqns decl.strip isUnsafe = blockEqns decl isUnsafe := by
  simp only [blockEqns, InductDecl.iotaRules_strip, InductDecl.etaRules_strip]

/-- The equations of a block carry its mark. -/
theorem blockEqns_isUnsafe : ∀ df ∈ blockEqns decl isUnsafe, df.isUnsafe = isUnsafe := by
  intro df hdf
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hdf
  rfl

/-- The equations of a block are allowed at the block's safety. -/
theorem blockEqns_allowed :
    ∀ df ∈ blockEqns decl isUnsafe, eqAllowed (if isUnsafe then .unsafe else .safe) df := by
  intro df hdf h
  rw [blockEqns_isUnsafe decl isUnsafe df hdf] at h
  simp [h]

/-- The equations of a safe block are its computation and η rules, unmarked. -/
theorem blockEqns_false : blockEqns decl false = decl.iotaRules ++ decl.etaRules := by
  refine (List.map_congr_left fun d hd => ?_).trans (List.map_id _)
  obtain ⟨u, l, r, t, b⟩ := d
  cases (InductDecl.rules_isUnsafe decl _ hd : b = false)
  rfl

end Records


/-! ## 2. The block check over a judgment -/

/-- A judgment `Γ ⊢ e ≡ e' : A` at `U` universe parameters, on the specification's terms: what
the block check asks of a type theory. -/
abbrev Judgment := Nat → List Expr → Expr → Expr → Expr → Prop

namespace Judgment

variable (J : Judgment)

/-- Typing, the diagonal of the judgment. -/
def HasType (U : Nat) (Γ : List Expr) (e A : Expr) : Prop := J U Γ e e A

/-- `A` is a type: it has some sort. -/
def IsType (U : Nat) (Γ : List Expr) (A : Expr) : Prop := ∃ u, HasType J U Γ A (.sort u)

/-- A telescope is well formed in a context: each of its types is a type in the context extended
by the binders before it. -/
def TelWF (U : Nat) : List Expr → List Expr → Prop
  | _, [] => True
  | Γ, A :: Δ => IsType J U Γ A ∧ TelWF U (A :: Γ) Δ

/-- Two telescopes are equal binder by binder, each pair in the context extended by the binders of
the second telescope before it. -/
def TelDefEq (U : Nat) : List Expr → List Expr → List Expr → Prop
  | _, [], [] => True
  | Γ, A :: Δ, A' :: Δ' => (∃ u, J U Γ A A' (.sort u)) ∧ TelDefEq U (A' :: Γ) Δ Δ'
  | _, _, _ => False

/-- Arguments typed against a telescope, each with the earlier arguments substituted. -/
def ArgsWF (U : Nat) (Γ : List Expr) : List Expr → List Expr → Prop
  | [], [] => True
  | a :: as, A :: Δ => HasType J U Γ a A ∧ ArgsWF U Γ as (Expr.instTel a 0 Δ)
  | _, _ => False

end Judgment

open Expr in
/-- A field's type is its declared domain, lies in a sort no larger than the block's (unless the
block is a proposition), and is read in the context of earlier fields and parameters.
The ordinary reading is strictly positive. A marked one retains uniform applications
and the check of the telescope and its terminal. -/
def FieldWF (J : Judgment) (decl : InductDecl) (Γ : List Expr) (f : Field)
    (marked : Bool := false) : Prop :=
  let U := decl.uvars
  f.level.WF U ∧
  J U Γ f.type f.dom (.sort f.level) ∧
  (decl.resultLevel ≈ .zero ∨ f.level ≤ decl.resultLevel) ∧
  match f.kind with
  | .nonrecursive =>
    ∃ A, J U Γ f.type A (.sort f.level) ∧ conflict marked decl Γ.length f.dom f.type A = false
  | .recursive xs j is =>
    j < decl.ntypes ∧
    Judgment.TelWF J U Γ xs ∧
    Judgment.ArgsWF J U (xs.reverse ++ Γ) is
      (liftTel (Γ.length - decl.nparams + xs.length) 0 (decl.indicesOf j)) ∧
    Inputs marked decl Γ.length f xs j is ∧
    (∀ e ∈ is, e.mentions decl.typeNames = false) ∧
    J U Γ f.type (forallTel xs (decl.typeApp j (Γ.length - decl.nparams + xs.length) is))
      (.sort f.level)

/-- The fields of a constructor, each in the context of the parameters and the fields before
it. -/
def FieldsWF (J : Judgment) (decl : InductDecl) : List Expr → List Field → optParam Bool false → Prop
  | _, [], _ => True
  | Γ, f :: fs, marked =>
    FieldWF J decl Γ f marked ∧ FieldsWF J decl (f.type :: Γ) fs marked

/-- The container `C` is a declared type former of a block that `inEnv` reads as present, at
that block's numbers of universe parameters and of parameters, with constructors named `ns`. -/
def ContainerIn (inEnv : InductDecl → Prop) (C : Container) (ns : List Name) : Prop :=
  ∃ (cdecl : InductDecl) (k : Nat) (tk : InductiveType),
    inEnv cdecl ∧ k < cdecl.norig ∧ cdecl.types[k]? = some tk ∧ tk.name = C.name ∧
    C.levels.length = cdecl.uvars ∧ C.args.length = cdecl.nparams ∧ ns = tk.ctors.map (·.name)

theorem ContainerIn.mono {inEnv inEnv' : InductDecl → Prop} (hI : ∀ c, inEnv c → inEnv' c)
    {C : Container} {ns : List Name} (h : ContainerIn inEnv C ns) : ContainerIn inEnv' C ns := by
  obtain ⟨cdecl, k, tk, hc, rest⟩ := h
  exact ⟨cdecl, k, tk, hI _ hc, rest⟩
open Expr in
/-- A type former's type is `∀ params indices, Sort level`, at the block's level; an auxiliary
type former's container is a declared type former of a block present in the environment
(`inEnv`), with the same constructors. -/
def TypeWF (J : Judgment) (inEnv : InductDecl → Prop) (decl : InductDecl)
    (t : InductiveType) : Prop :=
  t.level.WF decl.uvars ∧ t.level ≈ decl.resultLevel ∧
  Judgment.TelWF J decl.uvars decl.params.reverse t.indices ∧
  match t.container with
  | none =>
    ∃ v, J decl.uvars [] t.type (forallTel (decl.params ++ t.indices) (.sort t.level)) (.sort v)
  | some C =>
    (∀ l ∈ C.levels, l.WF decl.uvars) ∧
    Judgment.HasType J decl.uvars decl.params.reverse (appN (.const C.name C.levels) C.args)
      (forallTel t.indices (.sort t.level)) ∧
    ContainerIn inEnv C (t.ctors.map (·.name))

open Expr in
/-- A constructor of the `d`-th type former: well-formed fields, result indices typed against the
type former's indices and not mentioning the block, and either parameter binders equal to the
block's and a type, or, for an auxiliary type former, its container's constructor at the
parameters taking these fields to this result. -/
def CtorWF (J : Judgment) (decl : InductDecl) (d : Nat) (c : Constructor)
    (marked : Bool := false) : Prop :=
  FieldsWF J decl decl.params.reverse c.fields marked ∧
  Judgment.ArgsWF J decl.uvars ((c.fields.map (·.type)).reverse ++ decl.params.reverse) c.ret
    (liftTel c.fields.length 0 (decl.indicesOf d)) ∧
  ResultIndices marked decl d c ∧
  match decl.containerOf d with
  | none =>
    Judgment.TelDefEq J decl.uvars [] c.params decl.params ∧
      Judgment.IsType J decl.uvars [] (decl.ctorType d c)
  | some _ =>
    Judgment.HasType J decl.uvars decl.params.reverse (decl.ctorApp d c 0 [])
      (forallTel (c.fields.map (·.type)) (decl.typeApp d c.fields.length c.ret))

/-- **The well-formedness of a block over a judgment**: `J` is the judgment of the environment,
`inEnv` reads the blocks present there, and `JT` is the judgment of the environment extended by
the block's type formers. A parameter telescope, well-formed type formers, and well-formed
constructors once the type formers are declared. -/
def WF (J : Judgment) (inEnv : InductDecl → Prop) (JT : Judgment) (decl : InductDecl)
    (marked : Bool := false) : Prop :=
  0 < decl.norig ∧ (∀ t ∈ decl.types.drop decl.norig, t.container.isSome) ∧
  Judgment.TelWF J decl.uvars [] decl.params ∧
  (∀ t ∈ decl.types, TypeWF J inEnv decl t) ∧
  ∀ dc ∈ decl.ctors, CtorWF JT decl dc.1 dc.2 marked

/-- The containers of one group of auxiliary type formers: all declared type formers of a block, in
their order, at the same levels and arguments. -/
def groupContainers (g : InductDecl × List VLevel × List Expr) : List (Option Container) :=
  (g.1.types.take g.1.norig).map fun t => some ⟨t.name, g.2.1, g.2.2⟩

/-- A block parameter domain `A` matches a written binder domain `A'` when they are equal
either literally or after stripping head kernel type annotations (`optParam`, `autoParam`,
`outParam`, `semiOutParam`), mirroring `consume_type_annotations` in Lean's kernel. -/
def ParamMatches (A A' : Expr) : Prop :=
  A = A' ∨ A = Expr.consumeTypeAnnotations A'

/-- Every written occurrence in a public constructor has the shared
universe and parameter prefix. This test precedes any erasure by
reduction or specialization, independently of positivity. -/
def RawUniform (decl : InductDecl) : Prop :=
  ∀ dc ∈ decl.ctors, dc.1 < decl.norig →
    Nested.uniform decl 0 (decl.ctorType dc.1 dc.2) = true

instance {decl : InductDecl} : Decidable (RawUniform decl) := by
  unfold RawUniform
  infer_instance

/-- **How a block is laid out**, apart from its typing.

The type of the first type former is written with the block's parameters (literally or up to head
kernel type annotations). Lean's kernel reads the parameters there, without unfolding a definition.
The parameters of the other type formers, and the indices and the sort of every type former, may
stand behind definitions.

The auxiliary type formers come in whole groups. An occurrence of `C As`, for a type former `C` of
a block present in the environment (`inEnv`), brings with it the applications to `As` of all type
formers declared together with `C`. Each application is taken once, and has a type of the
declaration among its arguments. A block with a part of a group has recursors with fewer motives:
instances of the recursors of the whole block, at constant motives for the types left out. Such a
block is not wrong, but it is not the one that the declaration stands for.

Whether each application occurs in a constructor, and the order of the groups, is not said here:
that depends on the source declaration (`Nested.expand`). -/
structure LaidOut (inEnv : InductDecl → Prop) (decl : InductDecl) : Prop where
  parameters : ∃ t ∈ decl.types.head?, ∃ Δ B,
    List.Forall₂ ParamMatches decl.params Δ ∧ t.type = Expr.forallTel Δ B
  groups : ∃ gs : List (InductDecl × List VLevel × List Expr),
    (∀ g ∈ gs, inEnv g.1 ∧ g.2.1.length = g.1.uvars ∧ g.2.2.length = g.1.nparams) ∧
      (decl.types.drop decl.norig).map (·.container) = gs.flatMap groupContainers
  once : ((decl.types.drop decl.norig).map (·.container)).Nodup
  nested : ∀ t ∈ decl.types.drop decl.norig, ∀ C ∈ t.container,
    C.args.any (·.mentions decl.typeNames) = true
  uniform : RawUniform decl

/-- `T` is written as products whose binder domains match `Δ` (literally or after stripping head
kernel type annotations). -/
def _root_.Mettapedia.Languages.Lean.Spec.Expr.leadsB : List Expr → Expr → Bool
  | [], _ => true
  | A :: Δ, .forallE A' B =>
    (A.eqB A' || A.eqB (Expr.consumeTypeAnnotations A')) && leadsB Δ B
  | _ :: _, _ => false

theorem leadsB_iff : ∀ {Δ : List Expr} {T : Expr},
    Expr.leadsB Δ T = true ↔
      ∃ Δ' B, List.Forall₂ ParamMatches Δ Δ' ∧ T = Expr.forallTel Δ' B
  | [], T => by
    simp only [Expr.leadsB, true_iff]
    exact ⟨[], T, .nil, rfl⟩
  | A :: Δ, T => by
    cases T with
    | forallE A' B =>
      simp only [Expr.leadsB, Bool.and_eq_true, Bool.or_eq_true, Expr.eqB_iff,
        leadsB_iff (Δ := Δ) (T := B)]
      constructor
      · rintro ⟨hA, Δ', B', hΔ, rfl⟩
        exact ⟨A' :: Δ', B', .cons hA hΔ, rfl⟩
      · rintro ⟨Δ', B', hMatch, hEq⟩
        cases hMatch with
        | cons hA hΔ =>
          simp only [Expr.forallTel_cons, Expr.forallE.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ⟨hA, _, B', hΔ, rfl⟩
    | _ =>
      simp only [Expr.leadsB, Bool.false_eq_true, false_iff]
      rintro ⟨Δ', B', hMatch, hEq⟩
      cases hMatch with
      | cons _ _ => cases hEq

/-- The parameters are written in the type of the first type former: the decision. -/
def parametersB (decl : InductDecl) : Bool :=
  match decl.types with
  | t :: _ => t.type.leadsB decl.params
  | [] => false

theorem parametersB_iff {decl : InductDecl} : parametersB decl = true ↔
    ∃ t ∈ decl.types.head?, ∃ Δ B,
      List.Forall₂ ParamMatches decl.params Δ ∧ t.type = Expr.forallTel Δ B := by
  unfold parametersB
  split
  · next t _ h => simp [h, leadsB_iff]
  · next h => simp [h]

/-- A block without auxiliary type formers is laid out when its parameters are written in the type
of its first type former and the written constructor applications are uniform. -/
theorem LaidOut.ordinary {inEnv : InductDecl → Prop} {decl : InductDecl}
    (all : decl.norig = decl.types.length) (parameters : parametersB decl = true)
    (uniform : RawUniform decl) :
    LaidOut inEnv decl := by
  have none : decl.types.drop decl.norig = [] := by rw [all, List.drop_length]
  refine ⟨parametersB_iff.mp parameters, ⟨[], fun _ h => (nomatch h), ?_⟩, ?_, ?_, uniform⟩ <;>
    simp [none]

theorem LaidOut.mono {inEnv inEnv' : InductDecl → Prop} (hI : ∀ c, inEnv c → inEnv' c)
    {decl : InductDecl} (h : LaidOut inEnv decl) : LaidOut inEnv' decl :=
  let ⟨gs, present, same⟩ := h.groups
  ⟨h.parameters, ⟨gs, fun g hg => ⟨hI _ (present g hg).1, (present g hg).2⟩, same⟩,
    h.once, h.nested, h.uniform⟩

/-- **What was declared together is there together**: a block with a container `C` has, for every type
former declared together with that of `C`, its application at the same levels and arguments. -/
theorem LaidOut.together {inEnv : InductDecl → Prop} {decl : InductDecl} (h : LaidOut inEnv decl)
    {C : Container} (hC : some C ∈ (decl.types.drop decl.norig).map (·.container)) :
    ∃ c, inEnv c ∧ C.name ∈ c.typeNames ∧ ∀ n ∈ c.typeNames,
      some ⟨n, C.levels, C.args⟩ ∈ (decl.types.drop decl.norig).map (·.container) := by
  obtain ⟨gs, present, same⟩ := h.groups
  rw [same] at hC ⊢
  obtain ⟨g, hg, inGroup⟩ := List.mem_flatMap.mp hC
  obtain ⟨t, ht, eq⟩ := List.mem_map.mp inGroup
  obtain rfl := Option.some.inj eq
  refine ⟨g.1, (present g hg).1, List.mem_map_of_mem ht, fun n hn => ?_⟩
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hn
  exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨t', ht', rfl⟩⟩

/-! ## 3. Monotonicity -/

section Mono

variable {J J' : Judgment} (hJ : ∀ U Γ e e' A, J U Γ e e' A → J' U Γ e e' A)
include hJ

theorem Judgment.TelWF.mono {U : Nat} : ∀ {Γ Δ}, J.TelWF U Γ Δ → J'.TelWF U Γ Δ
  | _, [], _ => trivial
  | _, _ :: _, ⟨⟨u, h⟩, h'⟩ => ⟨⟨u, hJ _ _ _ _ _ h⟩, Judgment.TelWF.mono h'⟩

theorem Judgment.TelDefEq.mono {U : Nat} : ∀ {Γ Δ Δ'}, J.TelDefEq U Γ Δ Δ' → J'.TelDefEq U Γ Δ Δ'
  | _, [], [], _ => trivial
  | _, _ :: _, _ :: _, ⟨⟨u, h⟩, h'⟩ => ⟨⟨u, hJ _ _ _ _ _ h⟩, Judgment.TelDefEq.mono h'⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

theorem Judgment.ArgsWF.mono {U : Nat} {Γ : List Expr} :
    ∀ {as Δ}, J.ArgsWF U Γ as Δ → J'.ArgsWF U Γ as Δ
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, h'⟩ => ⟨hJ _ _ _ _ _ h, Judgment.ArgsWF.mono h'⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FieldWF.mono {marked : Bool} {decl : InductDecl} {Γ : List Expr} {f : Field} :
    FieldWF J decl Γ f marked → FieldWF J' decl Γ f marked := by
  unfold FieldWF
  intro ⟨h1, h2, h3, h4⟩
  refine ⟨h1, hJ _ _ _ _ _ h2, h3, ?_⟩
  split at h4
  · obtain ⟨A, hA, hm⟩ := h4; exact ⟨A, hJ _ _ _ _ _ hA, hm⟩
  · obtain ⟨a, b, c, d, e, g⟩ := h4
    exact ⟨a, b.mono hJ, c.mono hJ, d, e, hJ _ _ _ _ _ g⟩

theorem FieldsWF.mono {marked : Bool} {decl : InductDecl} : ∀ {Γ fs}, FieldsWF J decl Γ fs marked → FieldsWF J' decl Γ fs marked
  | _, [], _ => trivial
  | _, _ :: _, ⟨h, h'⟩ => ⟨h.mono hJ, FieldsWF.mono h'⟩

theorem CtorWF.mono {marked : Bool} {decl : InductDecl} {d : Nat} {c : Constructor} :
    CtorWF J decl d c marked → CtorWF J' decl d c marked := by
  unfold CtorWF
  intro ⟨h1, h2, h3, h4⟩
  refine ⟨h1.mono hJ, h2.mono hJ, h3, ?_⟩
  split at h4
  · obtain ⟨a, u, b⟩ := h4; exact ⟨a.mono hJ, u, hJ _ _ _ _ _ b⟩
  · exact hJ _ _ _ _ _ h4

omit hJ in
theorem TypeWF.mono {inEnv inEnv' : InductDecl → Prop} (hJ : ∀ U Γ e e' A, J U Γ e e' A → J' U Γ e e' A)
    (hI : ∀ c, inEnv c → inEnv' c) {decl : InductDecl} {t : InductiveType} :
    TypeWF J inEnv decl t → TypeWF J' inEnv' decl t := by
  unfold TypeWF
  intro ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3.mono hJ, ?_⟩
  split at h4
  · obtain ⟨v, h⟩ := h4; exact ⟨v, hJ _ _ _ _ _ h⟩
  · obtain ⟨a, b, hc⟩ := h4
    exact ⟨a, hJ _ _ _ _ _ b, hc.mono hI⟩

end Mono

/-- **The block check is monotone** in the judgments and in the reading of the environment. -/
theorem WF.mono {marked : Bool} {J J' JT JT' : Judgment} {inEnv inEnv' : InductDecl → Prop}
    (hJ : ∀ U Γ e e' A, J U Γ e e' A → J' U Γ e e' A) (hI : ∀ c, inEnv c → inEnv' c)
    (hT : ∀ U Γ e e' A, JT U Γ e e' A → JT' U Γ e e' A) {decl : InductDecl} :
    WF J inEnv JT decl marked → WF J' inEnv' JT' decl marked :=
  fun ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h3.mono hJ, fun t ht => (h4 t ht).mono hJ hI, fun dc hdc => (h5 dc hdc).mono hT⟩

/-- The block check depends on its arguments only pointwise. -/
theorem WF.congr {marked : Bool} {J J' JT JT' : Judgment} {inEnv inEnv' : InductDecl → Prop}
    (hJ : ∀ U Γ e e' A, J U Γ e e' A ↔ J' U Γ e e' A) (hI : ∀ c, inEnv c ↔ inEnv' c)
    (hT : ∀ U Γ e e' A, JT U Γ e e' A ↔ JT' U Γ e e' A) {decl : InductDecl} :
    WF J inEnv JT decl marked ↔ WF J' inEnv' JT' decl marked :=
  ⟨WF.mono (fun _ _ _ _ _ => (hJ _ _ _ _ _).mp) (fun _ => (hI _).mp)
      (fun _ _ _ _ _ => (hT _ _ _ _ _).mp),
    WF.mono (fun _ _ _ _ _ => (hJ _ _ _ _ _).mpr) (fun _ => (hI _).mpr)
      (fun _ _ _ _ _ => (hT _ _ _ _ _).mpr)⟩

/-! ## 4. Well-formedness under the block embedding -/

section BlockEmbedding

/-- A judgment of lean4lean's, on the specification's terms: it relates the images of the terms
it relates, in the image of its context. -/
def Judgment.image (J₀ : Nat → List VExpr → VExpr → VExpr → VExpr → Prop) : Judgment :=
  fun U Γ e e' A => ∃ vΓ ve ve' vA, Γ = vΓ.map ofV ∧ e = ofV ve ∧ e' = ofV ve' ∧ A = ofV vA ∧
    J₀ U vΓ ve ve' vA

/-- The extension's reading of the blocks present in an environment, on the specification's blocks:
the images of the blocks present. -/
def InEnvImage (env : VEnv) (cdecl : InductDecl) : Prop :=
  ∃ vc, cdecl = InductDecl.ofV vc ∧ vc.InEnv env

variable {J₀ : Nat → List VExpr → VExpr → VExpr → VExpr → Prop}

theorem Judgment.image_images {U : Nat} {Γ : List Expr} {e e' A : Expr}
    (h : Judgment.image J₀ U Γ e e' A) : (∃ v, e = ofV v) ∧ (∃ v, e' = ofV v) ∧ ∃ v, A = ofV v :=
  let ⟨_, ve, ve', vA, _, h1, h2, h3, _⟩ := h
  ⟨⟨ve, h1⟩, ⟨ve', h2⟩, ⟨vA, h3⟩⟩

theorem Judgment.image_map_ofV {U : Nat} {vΓ : List VExpr} {e e' A : Expr} :
    Judgment.image J₀ U (vΓ.map ofV) e e' A ↔
      ∃ ve ve' vA, e = ofV ve ∧ e' = ofV ve' ∧ A = ofV vA ∧ J₀ U vΓ ve ve' vA := by
  constructor
  · rintro ⟨vΓ', ve, ve', vA, h, rest⟩
    obtain rfl := (List.map_inj_right fun _ _ => ofV_injective).mp h
    exact ⟨ve, ve', vA, rest⟩
  · rintro ⟨ve, ve', vA, rest⟩
    exact ⟨vΓ, ve, ve', vA, rfl, rest⟩

theorem Judgment.image_ofV {U : Nat} {vΓ : List VExpr} {e e' A : VExpr} :
    Judgment.image J₀ U (vΓ.map ofV) (ofV e) (ofV e') (ofV A) ↔ J₀ U vΓ e e' A := by
  rw [Judgment.image_map_ofV]
  constructor
  · rintro ⟨ve, ve', vA, h1, h2, h3, h⟩
    rw [ofV_injective h1, ofV_injective h2, ofV_injective h3]
    exact h
  · exact fun h => ⟨e, e', A, rfl, rfl, rfl, h⟩

variable (env : VEnv)

theorem telWF_ofV {U : Nat} : ∀ {vΓ vΔ : List VExpr},
    Judgment.TelWF (Judgment.image env.IsDefEq) U (vΓ.map ofV) (vΔ.map ofV) ↔ env.TelWF U vΓ vΔ
  | _, [] => Iff.rfl
  | vΓ, A :: _ => and_congr (exists_congr fun u => Judgment.image_ofV (A := .sort u))
      (telWF_ofV (vΓ := A :: vΓ))

theorem telDefEq_ofV {U : Nat} : ∀ {vΓ vΔ vΔ' : List VExpr},
    Judgment.TelDefEq (Judgment.image env.IsDefEq) U (vΓ.map ofV) (vΔ.map ofV) (vΔ'.map ofV) ↔
      env.TelDefEq U vΓ vΔ vΔ'
  | _, [], [] => Iff.rfl
  | vΓ, _ :: _, A' :: _ => and_congr (exists_congr fun u => Judgment.image_ofV (A := .sort u))
      (telDefEq_ofV (vΓ := A' :: vΓ))
  | _, [], _ :: _ | _, _ :: _, [] => Iff.rfl

theorem argsWF_ofV {U : Nat} {vΓ : List VExpr} : ∀ {vas vΔ : List VExpr},
    Judgment.ArgsWF (Judgment.image env.IsDefEq) U (vΓ.map ofV) (vas.map ofV) (vΔ.map ofV) ↔
      env.ArgsWF U vΓ vas vΔ
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr Judgment.image_ofV (by
      rw [← map_ofV_instTel]
      exact argsWF_ofV)
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem fieldWF_ofV {decl : VInductDecl} {vΓ : List VExpr} {f : VField} :
    FieldWF (Judgment.image env.IsDefEq) (InductDecl.ofV decl) (vΓ.map ofV) (Field.ofV f) ↔
      f.WF env decl vΓ := by
  obtain ⟨dom, type, level, kind⟩ := f
  unfold FieldWF VField.WF
  refine and_congr Iff.rfl (and_congr (Judgment.image_ofV (A := .sort level))
    (and_congr (by rw [InductDecl.resultLevel_ofV]; exact Iff.rfl) ?_))
  cases kind with
  | nonrecursive =>
    simp only [conflict, Bool.false_eq_true, ↓reduceIte, Field.ofV, FieldKind.ofV, InductDecl.typeNames_ofV]
    constructor
    · rintro ⟨A, hA, hm⟩
      obtain ⟨ve, vA, vs, he, rfl, hs, h⟩ := Judgment.image_map_ofV.mp hA
      obtain rfl := ofV_injective he
      obtain rfl := ofV_injective (v := .sort level) hs
      exact ⟨vA, h, by rwa [mentions_ofV] at hm⟩
    · rintro ⟨A, hA, hm⟩
      exact ⟨ofV A, (Judgment.image_ofV (A := .sort level)).mpr hA, by rwa [mentions_ofV]⟩
  | recursive xs j is =>
    simp only [Inputs, Bool.false_eq_true, ↓reduceIte, Field.ofV, FieldKind.ofV, InductDecl.ntypes_ofV, InductDecl.nparams_ofV,
      InductDecl.typeNames_ofV, InductDecl.indicesOf_ofV, List.length_map, ← List.map_reverse,
      ← List.map_append, ← map_ofV_liftTel, List.forall_mem_map, mentions_ofV,
      InductDecl.typeApp_ofV, ← ofV_forallTel]
    exact and_congr Iff.rfl (and_congr (telWF_ofV env) (and_congr (argsWF_ofV env)
      (and_congr Iff.rfl (and_congr Iff.rfl (Judgment.image_ofV (A := .sort level))))))

theorem fieldsWF_ofV {decl : VInductDecl} : ∀ {vΓ : List VExpr} {fs : List VField},
    FieldsWF (Judgment.image env.IsDefEq) (InductDecl.ofV decl) (vΓ.map ofV) (fs.map Field.ofV) ↔
      env.FieldsWF decl vΓ fs
  | _, [] => Iff.rfl
  | vΓ, f :: _ => and_congr (fieldWF_ofV env) (fieldsWF_ofV (vΓ := f.type :: vΓ))

theorem containerIn_ofV {C : VContainer} {ns : List Name} :
    ContainerIn (InEnvImage env) (Container.ofV C) ns ↔
      ∃ (cdecl : VInductDecl) (k : Nat) (tk : VInductiveType), cdecl.InEnv env ∧
        k < cdecl.norig ∧ cdecl.types[k]? = some tk ∧ tk.name = C.name ∧
        C.levels.length = cdecl.uvars ∧ C.args.length = cdecl.nparams ∧
        ns = tk.ctors.map (·.name) := by
  unfold ContainerIn InEnvImage
  have hns : ∀ tk : VInductiveType,
      (InductiveType.ofV tk).ctors.map (·.name) = tk.ctors.map (·.name) := fun tk => by
    simp [InductiveType.ofV, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨_, k, tk, ⟨vc, rfl, hc⟩, hk, ht, hn, hl, ha, h⟩
    rw [InductDecl.types_ofV, List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨vtk, hvt, rfl⟩ := ht
    refine ⟨vc, k, vtk, hc, by rwa [InductDecl.norig_ofV] at hk, hvt, hn, hl, ?_, ?_⟩
    · simpa [Container.ofV, InductDecl.nparams_ofV] using ha
    · rw [h, hns]
  · rintro ⟨vc, k, vtk, hc, hk, hvt, hn, hl, ha, h⟩
    refine ⟨InductDecl.ofV vc, k, InductiveType.ofV vtk, ⟨vc, rfl, hc⟩,
      by rwa [InductDecl.norig_ofV], by simp [InductDecl.types_ofV, hvt], hn, hl, ?_, ?_⟩
    · simpa [Container.ofV, InductDecl.nparams_ofV] using ha
    · rw [h, hns]

theorem typeWF_ofV {decl : VInductDecl} {t : VInductiveType} :
    TypeWF (Judgment.image env.IsDefEq) (InEnvImage env) (InductDecl.ofV decl)
      (InductiveType.ofV t) ↔ t.WF env decl := by
  obtain ⟨name, type, indices, level, ctors, container⟩ := t
  unfold TypeWF VInductiveType.WF
  refine and_congr Iff.rfl (and_congr (by rw [InductDecl.resultLevel_ofV]; exact Iff.rfl)
    (and_congr ?_ ?_))
  · simp only [InductiveType.ofV, InductDecl.params_ofV, ← List.map_reverse]
    exact telWF_ofV env
  · cases container with
    | none =>
      simp only [InductiveType.ofV, Option.map_none, InductDecl.params_ofV, ← List.map_append,
        ← ofV_sort, ← ofV_forallTel]
      exact exists_congr fun _ => Judgment.image_ofV (vΓ := [])
    | some C =>
      have hC := containerIn_ofV env (C := C)
        (ns := (ctors.map Constructor.ofV).map (·.name))
      simp only [InductiveType.ofV, Option.map_some, InductDecl.params_ofV, ← List.map_reverse,
        Container.ofV, ← ofV_sort, ← ofV_const, ← ofV_appN, ← ofV_forallTel, List.map_map,
        Function.comp_def, Constructor.name_ofV] at hC ⊢
      exact and_congr Iff.rfl (and_congr Judgment.image_ofV hC)

theorem ctorWF_ofV {decl : VInductDecl} {d : Nat} {c : VConstructor} :
    CtorWF (Judgment.image env.IsDefEq) (InductDecl.ofV decl) d (Constructor.ofV c) ↔
      c.WF env decl d := by
  have hft : (Constructor.ofV c).fields.map (·.type) = (c.fields.map (·.type)).map ofV := by
    simp [Constructor.ofV, Field.ofV, Function.comp_def]
  have hca : (InductDecl.ofV decl).ctorApp d (.ofV c) 0 [] = ofV (decl.ctorApp d c 0 []) :=
    InductDecl.ctorApp_ofV decl d c 0 []
  unfold CtorWF VConstructor.WF
  rw [hft]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [InductDecl.params_ofV, ← List.map_reverse]
    exact fieldsWF_ofV env
  · simp only [InductDecl.params_ofV, InductDecl.indicesOf_ofV, Constructor.fields_ofV,
      Constructor.ret_ofV, List.length_map, ← List.map_reverse, ← List.map_append,
      ← map_ofV_liftTel]
    exact argsWF_ofV env
  · simp only [ResultIndices, Bool.false_eq_true, ↓reduceIte,
      Constructor.ret_ofV, List.forall_mem_map, mentions_ofV, InductDecl.typeNames_ofV]
  · rw [InductDecl.containerOf_ofV]
    cases decl.containerOf d with
    | none =>
      simp only [Option.map_none]
      rw [InductDecl.ctorType_ofV]
      exact and_congr (telDefEq_ofV env (vΓ := []))
        (exists_congr fun u => Judgment.image_ofV (vΓ := []) (A := .sort u))
    | some _ =>
      simp only [Option.map_some]
      rw [hca]
      simp only [InductDecl.params_ofV, ← List.map_reverse, Constructor.fields_ofV,
        Constructor.ret_ofV, List.length_map, InductDecl.typeApp_ofV, ← ofV_forallTel]
      exact Judgment.image_ofV

/-- The embedding preserves and reflects well-formedness of a block over `VExpr` when
the type formers extend `env` to `envT`. Both predicates belong to MeTTapedia. -/
theorem wf_ofV_iff {envT : VEnv} {decl : VInductDecl}
    (hT : env.addConstList decl.typeConstants = some envT) :
    WF (Judgment.image env.IsDefEq) (InEnvImage env) (Judgment.image envT.IsDefEq)
      (InductDecl.ofV decl) ↔ decl.WF env := by
  have hcs : ∀ t : VInductiveType, (InductiveType.ofV t).container.isSome = t.container.isSome :=
    fun _ => Option.isSome_map
  unfold WF VInductDecl.WF
  simp only [InductDecl.norig_ofV, InductDecl.types_ofV, InductDecl.ctors_ofV, ← List.map_drop,
    List.forall_mem_map, hcs]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (telWF_ofV env (vΓ := []))
    (and_congr (forall₂_congr fun _ _ => typeWF_ofV env) ?_)))
  constructor
  · intro h envT' hT' dc hdc
    rw [hT] at hT'
    cases hT'
    exact (ctorWF_ofV envT).mp (h dc hdc)
  · intro h dc hdc
    exact (ctorWF_ofV envT).mpr (h envT hT dc hdc)

end BlockEmbedding

/-! ## 5. The check never reads the parts `strip` erases -/

section Strip

variable {J : Judgment}

theorem FieldWF.strip_iff {decl : InductDecl} {Γ : List Expr} {f : Field} :
    FieldWF J decl.strip Γ f ↔ FieldWF J decl Γ f := by
  simp only [FieldWF, conflict, Inputs, Bool.false_eq_true, ↓reduceIte,
    InductDecl.uvars_strip, InductDecl.resultLevel_strip,
    InductDecl.typeNames_strip, InductDecl.ntypes_strip, InductDecl.nparams_strip,
    InductDecl.indicesOf_strip, InductDecl.typeApp_strip]

theorem FieldsWF.strip_iff {decl : InductDecl} : ∀ {Γ : List Expr} {fs : List Field},
    FieldsWF J decl.strip Γ fs ↔ FieldsWF J decl Γ fs
  | _, [] => Iff.rfl
  | _, _ :: _ => and_congr FieldWF.strip_iff FieldsWF.strip_iff

theorem TypeWF.strip_iff {inEnv : InductDecl → Prop} {decl : InductDecl} {t : InductiveType} :
    TypeWF J inEnv decl.strip t.strip ↔ TypeWF J inEnv decl t := by
  unfold TypeWF
  simp only [InductiveType.level_strip, InductiveType.indices_strip, InductiveType.container_strip,
    InductDecl.uvars_strip, InductDecl.resultLevel_strip, InductDecl.params_strip]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  cases hC : t.container with
  | none => rw [InductiveType.strip_of_container hC]
  | some C => rw [InductiveType.map_ctors_strip t (·.name) fun _ => rfl]

theorem CtorWF.strip_iff {decl : InductDecl} {d : Nat} {c : Constructor} :
    CtorWF J decl.strip d c ↔ CtorWF J decl d c := by
  unfold CtorWF
  simp only [FieldsWF.strip_iff, ResultIndices, Bool.false_eq_true, ↓reduceIte,
    InductDecl.uvars_strip, InductDecl.params_strip,
    InductDecl.indicesOf_strip, InductDecl.typeNames_strip, InductDecl.containerOf_strip,
    InductDecl.ctorType_strip, InductDecl.ctorApp_strip, InductDecl.typeApp_strip]

/-- The constructors of an auxiliary type former are checked without their parameter binders. -/
theorem CtorWF.erase_iff {decl : InductDecl} {d : Nat} {c : Constructor}
    (h : (decl.containerOf d).isSome) : CtorWF J decl d c.erase ↔ CtorWF J decl d c := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp h
  unfold CtorWF
  rw [hC]
  exact Iff.rfl

/-- **The check never reads the parts `strip` erases**: the declared types of auxiliary type
formers and the parameter binders of their constructors. -/
theorem WF.strip_iff {JT : Judgment} {inEnv : InductDecl → Prop} {decl : InductDecl} :
    WF J inEnv JT decl.strip ↔ WF J inEnv JT decl := by
  unfold WF
  rw [InductDecl.norig_strip, InductDecl.types_strip, ← List.map_drop]
  simp only [List.forall_mem_map, InductiveType.container_strip]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (forall₂_congr fun _ _ => TypeWF.strip_iff) ?_)))
  rw [show (∀ dc ∈ decl.strip.ctors, CtorWF JT decl.strip dc.1 dc.2) ↔
      ∀ dc ∈ decl.strip.ctors, CtorWF JT decl dc.1 dc.2 from
    forall₂_congr fun _ _ => CtorWF.strip_iff]
  exact decl.forall_ctors_strip _ fun _ _ h => CtorWF.erase_iff h

end Strip

/-! ## 6. Judgments that agree with lean4lean's on lean4lean's terms -/

section Agree

variable {J J' : Judgment}

section Images

variable (hJ : ∀ U (vΓ : List VExpr) e e' A, J U (vΓ.map ofV) e e' A →
  (∃ v, e = ofV v) ∧ (∃ v, e' = ofV v) ∧ ∃ v, A = ofV v)
include hJ

theorem Judgment.TelWF.images {U : Nat} : ∀ {vΓ : List VExpr} {Δ : List Expr},
    J.TelWF U (vΓ.map ofV) Δ → ∃ vΔ : List VExpr, Δ = vΔ.map ofV
  | _, [], _ => ⟨[], rfl⟩
  | vΓ, _ :: _, ⟨⟨_, hA⟩, hΔ⟩ => by
    obtain ⟨⟨vA, rfl⟩, -⟩ := hJ _ _ _ _ _ hA
    obtain ⟨vΔ, rfl⟩ := Judgment.TelWF.images (vΓ := vA :: vΓ) hΔ
    exact ⟨vA :: vΔ, rfl⟩

theorem Judgment.TelDefEq.images {U : Nat} : ∀ {vΓ : List VExpr} {Δ Δ' : List Expr},
    J.TelDefEq U (vΓ.map ofV) Δ Δ' →
      (∃ vΔ : List VExpr, Δ = vΔ.map ofV) ∧ ∃ vΔ' : List VExpr, Δ' = vΔ'.map ofV
  | _, [], [], _ => ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | vΓ, _ :: _, _ :: _, ⟨⟨_, hA⟩, hs⟩ => by
    obtain ⟨⟨vA, rfl⟩, ⟨vA', rfl⟩, -⟩ := hJ _ _ _ _ _ hA
    obtain ⟨⟨vΔ, rfl⟩, ⟨vΔ', rfl⟩⟩ := Judgment.TelDefEq.images (vΓ := vA' :: vΓ) hs
    exact ⟨⟨vA :: vΔ, rfl⟩, ⟨vA' :: vΔ', rfl⟩⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

theorem Judgment.ArgsWF.images {U : Nat} {vΓ : List VExpr} : ∀ {as Δ : List Expr},
    J.ArgsWF U (vΓ.map ofV) as Δ → ∃ vas : List VExpr, as = vas.map ofV
  | [], [], _ => ⟨[], rfl⟩
  | _ :: _, _ :: _, ⟨ha, hs⟩ => by
    obtain ⟨⟨va, rfl⟩, -⟩ := hJ _ _ _ _ _ ha
    obtain ⟨vas, rfl⟩ := Judgment.ArgsWF.images hs
    exact ⟨va :: vas, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FieldsWF.images {decl : InductDecl} : ∀ {vΓ : List VExpr} {fs : List Field},
    FieldsWF J decl (vΓ.map ofV) fs → ∀ f ∈ fs, Field.ofV f.eraseV = f
  | _, [], _ => fun _ h => nomatch h
  | vΓ, f :: _, ⟨⟨_, hty, _, hk⟩, hs⟩ => by
    obtain ⟨⟨vty, hvty⟩, ⟨vdom, hvdom⟩, -⟩ := hJ _ _ _ _ _ hty
    have hf : Field.ofV f.eraseV = f := by
      refine Field.ofV_eraseV ⟨vdom, hvdom⟩ ⟨vty, hvty⟩ fun xs j is hkd => ?_
      rw [hkd] at hk
      obtain ⟨-, hxs, his, -⟩ := hk
      obtain ⟨vxs, rfl⟩ := hxs.images hJ
      rw [← List.map_reverse, ← List.map_append] at his
      obtain ⟨vis, rfl⟩ := his.images hJ
      exact ⟨forall_eq_ofV_iff.mpr ⟨_, rfl⟩, forall_eq_ofV_iff.mpr ⟨_, rfl⟩⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · rw [hvty] at hs
      exact FieldsWF.images (vΓ := vty :: vΓ) hs g hg

/-- **A block checked over judgments of lean4lean's terms lies in the image of `ofV` once stripped.** -/
theorem WF.ofV_eraseV_strip {JT : Judgment}
    (hT : ∀ U (vΓ : List VExpr) e e' A, JT U (vΓ.map ofV) e e' A →
      (∃ v, e = ofV v) ∧ (∃ v, e' = ofV v) ∧ ∃ v, A = ofV v)
    {inEnv : InductDecl → Prop} {decl : InductDecl} (h : WF J inEnv JT decl) :
    InductDecl.ofV decl.strip.eraseV = decl.strip := by
  obtain ⟨-, -, hpar, htypes, hctors⟩ := h
  obtain ⟨vps, hvps⟩ := hpar.images hJ (vΓ := [])
  have hpr : decl.params.reverse = vps.reverse.map ofV := by rw [hvps, List.map_reverse]
  have img : ∀ {l : List Expr} {vl : List VExpr}, l = vl.map ofV → ∀ e ∈ l, ∃ v, e = ofV v :=
    fun h => forall_eq_ofV_iff.mpr ⟨_, h⟩
  refine InductDecl.ofV_eraseV_strip (img hvps) (fun t ht hc => ?_) (fun t ht => ?_)
    (fun t ht C hC => ?_) (fun dc hdc hnone => ?_) (fun dc hdc => ?_) (fun dc hdc => ?_)
  · have hk := (htypes t ht).2.2.2
    rw [hc] at hk
    obtain ⟨v, hv⟩ := hk
    exact (hJ _ [] _ _ _ hv).1
  · have hi := (htypes t ht).2.2.1
    rw [hpr] at hi
    obtain ⟨vis, hvis⟩ := hi.images hJ
    exact img hvis
  · have hk := (htypes t ht).2.2.2
    rw [hC] at hk
    obtain ⟨-, happ, -⟩ := hk
    rw [hpr] at happ
    obtain ⟨⟨v, hv⟩, -⟩ := hJ _ _ _ _ _ happ
    exact (appN_eq_ofV hv).2
  · have hk := (hctors dc hdc).2.2.2
    rw [hnone] at hk
    obtain ⟨hpd, -⟩ := hk
    obtain ⟨⟨vcp, hvcp⟩, -⟩ := hpd.images hT (vΓ := [])
    exact img hvcp
  · have hf := (hctors dc hdc).1
    rw [hpr] at hf
    exact hf.images hT
  · obtain ⟨hf, hr, -⟩ := hctors dc hdc
    rw [hpr] at hf
    have hfs := hf.images hT
    have hty : ∀ e ∈ dc.2.fields.map (·.type), ∃ v, e = ofV v := by
      intro e he
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp he
      rw [← hfs f hf']
      exact ⟨_, rfl⟩
    obtain ⟨vft, hvft⟩ := forall_eq_ofV_iff.mp hty
    rw [hvft, hpr, ← List.map_reverse, ← List.map_append] at hr
    obtain ⟨vr, hvr⟩ := hr.images hT
    exact img hvr

end Images

section Congr

variable (hJ : ∀ U (vΓ : List VExpr) e e' A, J U (vΓ.map ofV) e e' A ↔ J' U (vΓ.map ofV) e e' A)
include hJ

theorem Judgment.TelWF.congr_ofV {U : Nat} : ∀ {vΓ vΔ : List VExpr},
    J.TelWF U (vΓ.map ofV) (vΔ.map ofV) ↔ J'.TelWF U (vΓ.map ofV) (vΔ.map ofV)
  | _, [] => Iff.rfl
  | vΓ, A :: _ => and_congr (exists_congr fun _ => hJ _ _ _ _ _)
      (Judgment.TelWF.congr_ofV (vΓ := A :: vΓ))

theorem Judgment.TelDefEq.congr_ofV {U : Nat} : ∀ {vΓ vΔ vΔ' : List VExpr},
    J.TelDefEq U (vΓ.map ofV) (vΔ.map ofV) (vΔ'.map ofV) ↔
      J'.TelDefEq U (vΓ.map ofV) (vΔ.map ofV) (vΔ'.map ofV)
  | _, [], [] => Iff.rfl
  | vΓ, _ :: _, A' :: _ => and_congr (exists_congr fun _ => hJ _ _ _ _ _)
      (Judgment.TelDefEq.congr_ofV (vΓ := A' :: vΓ))
  | _, [], _ :: _ | _, _ :: _, [] => Iff.rfl

theorem Judgment.ArgsWF.congr_ofV {U : Nat} {vΓ : List VExpr} : ∀ {as Δ : List Expr},
    J.ArgsWF U (vΓ.map ofV) as Δ ↔ J'.ArgsWF U (vΓ.map ofV) as Δ
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr (hJ _ _ _ _ _) Judgment.ArgsWF.congr_ofV
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem FieldWF.congr_ofV {decl : InductDecl} {vΓ : List VExpr} {f : VField} :
    FieldWF J decl (vΓ.map ofV) (Field.ofV f) ↔ FieldWF J' decl (vΓ.map ofV) (Field.ofV f) := by
  obtain ⟨dom, type, level, kind⟩ := f
  unfold FieldWF
  refine and_congr Iff.rfl (and_congr (hJ _ _ _ _ _) (and_congr Iff.rfl ?_))
  cases kind with
  | nonrecursive => exact exists_congr fun _ => and_congr (hJ _ _ _ _ _) Iff.rfl
  | recursive xs j is =>
    simp only [Field.ofV, FieldKind.ofV, ← List.map_reverse, ← List.map_append]
    exact and_congr Iff.rfl (and_congr (Judgment.TelWF.congr_ofV hJ)
      (and_congr (Judgment.ArgsWF.congr_ofV hJ) (and_congr Iff.rfl (and_congr Iff.rfl
        (hJ _ _ _ _ _)))))

theorem FieldsWF.congr_ofV {decl : InductDecl} : ∀ {vΓ : List VExpr} {fs : List VField},
    FieldsWF J decl (vΓ.map ofV) (fs.map Field.ofV) ↔
      FieldsWF J' decl (vΓ.map ofV) (fs.map Field.ofV)
  | _, [] => Iff.rfl
  | vΓ, f :: _ => and_congr (FieldWF.congr_ofV hJ) (FieldsWF.congr_ofV (vΓ := f.type :: vΓ))

theorem TypeWF.congr_ofV {inEnv inEnv' : InductDecl → Prop}
    (hI : ∀ C ns, ContainerIn inEnv C ns ↔ ContainerIn inEnv' C ns) {decl : VInductDecl}
    {t : VInductiveType} :
    TypeWF J inEnv (InductDecl.ofV decl) (InductiveType.ofV t) ↔
      TypeWF J' inEnv' (InductDecl.ofV decl) (InductiveType.ofV t) := by
  unfold TypeWF
  simp only [InductDecl.params_ofV, ← List.map_reverse]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (Judgment.TelWF.congr_ofV hJ) ?_))
  cases (InductiveType.ofV t).container with
  | none => exact exists_congr fun _ => hJ _ [] _ _ _
  | some C => exact and_congr Iff.rfl (and_congr (hJ _ _ _ _ _) (hI _ _))

theorem CtorWF.congr_ofV {decl : VInductDecl} {d : Nat} {c : VConstructor} :
    CtorWF J (InductDecl.ofV decl) d (Constructor.ofV c) ↔
      CtorWF J' (InductDecl.ofV decl) d (Constructor.ofV c) := by
  have hft : (Constructor.ofV c).fields.map (·.type) = (c.fields.map (·.type)).map ofV := by
    simp [Constructor.ofV, Field.ofV, Function.comp_def]
  unfold CtorWF
  rw [hft]
  simp only [InductDecl.params_ofV, ← List.map_reverse, ← List.map_append]
  refine and_congr (FieldsWF.congr_ofV hJ) (and_congr (Judgment.ArgsWF.congr_ofV hJ)
    (and_congr Iff.rfl ?_))
  cases (InductDecl.ofV decl).containerOf d with
  | none =>
    exact and_congr (Judgment.TelDefEq.congr_ofV hJ (vΓ := []))
      (exists_congr fun _ => hJ _ [] _ _ _)
  | some _ => exact hJ _ _ _ _ _

/-- **Judgments that agree on lean4lean's contexts check blocks over `VExpr` alike.** -/
theorem WF.congr_ofV {JT JT' : Judgment} {inEnv inEnv' : InductDecl → Prop}
    (hI : ∀ C ns, ContainerIn inEnv C ns ↔ ContainerIn inEnv' C ns)
    (hT : ∀ U (vΓ : List VExpr) e e' A, JT U (vΓ.map ofV) e e' A ↔ JT' U (vΓ.map ofV) e e' A)
    {decl : VInductDecl} :
    WF J inEnv JT (InductDecl.ofV decl) ↔ WF J' inEnv' JT' (InductDecl.ofV decl) := by
  unfold WF
  simp only [InductDecl.types_ofV, InductDecl.ctors_ofV, List.forall_mem_map]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (Judgment.TelWF.congr_ofV hJ (vΓ := []))
    (and_congr (forall₂_congr fun _ _ => TypeWF.congr_ofV hJ hI)
      (forall₂_congr fun _ _ => CtorWF.congr_ofV hT))))

end Congr

/-- **Over judgments that agree with lean4lean's on lean4lean's terms, a block passes the check
exactly when its stripped form is a block over `VExpr` that passes the check at lean4lean's
judgments.** -/
theorem WF.iff_image {J₀ JT₀ : Nat → List VExpr → VExpr → VExpr → VExpr → Prop} {JT : Judgment}
    {inEnv inEnv' : InductDecl → Prop}
    (hJ : ∀ U (vΓ : List VExpr) e e' A,
      J U (vΓ.map ofV) e e' A ↔ Judgment.image J₀ U (vΓ.map ofV) e e' A)
    (hT : ∀ U (vΓ : List VExpr) e e' A,
      JT U (vΓ.map ofV) e e' A ↔ Judgment.image JT₀ U (vΓ.map ofV) e e' A)
    (hI : ∀ C ns, ContainerIn inEnv C ns ↔ ContainerIn inEnv' C ns) {decl : InductDecl} :
    WF J inEnv JT decl ↔ ∃ v, decl.strip = InductDecl.ofV v ∧
      WF (Judgment.image J₀) inEnv' (Judgment.image JT₀) (InductDecl.ofV v) := by
  have img : ∀ {K : Judgment} {K₀ : Nat → List VExpr → VExpr → VExpr → VExpr → Prop},
      (∀ U (vΓ : List VExpr) e e' A,
        K U (vΓ.map ofV) e e' A ↔ Judgment.image K₀ U (vΓ.map ofV) e e' A) →
      ∀ U (vΓ : List VExpr) e e' A, K U (vΓ.map ofV) e e' A →
        (∃ v, e = ofV v) ∧ (∃ v, e' = ofV v) ∧ ∃ v, A = ofV v :=
    fun hK U vΓ e e' A h => Judgment.image_images ((hK U vΓ e e' A).mp h)
  constructor
  · intro h
    have he := WF.ofV_eraseV_strip (img hJ) (img hT) h
    have hs := WF.strip_iff.mpr h
    rw [← he] at hs
    exact ⟨decl.strip.eraseV, he.symm, (WF.congr_ofV hJ hI hT).mp hs⟩
  · rintro ⟨v, hv, h⟩
    refine WF.strip_iff.mp ?_
    rw [hv]
    exact (WF.congr_ofV hJ hI hT).mpr h

end Agree

/-! ## 7. What a block generates is closed -/

section Scope

/-- A judgment whose judged terms are closed over its context, when the context is closed. -/
def Judgment.Closed (J : Judgment) : Prop :=
  ∀ {U : Nat} {Γ : List Expr} {e e' A : Expr}, TelClosed 0 Γ.reverse → J U Γ e e' A →
    e.ClosedN Γ.length ∧ e'.ClosedN Γ.length ∧ A.ClosedN Γ.length

theorem telClosed_reverse_cons {Γ : List Expr} {A : Expr} (hΓ : TelClosed 0 Γ.reverse)
    (hA : A.ClosedN Γ.length) : TelClosed 0 (A :: Γ).reverse := by
  rw [List.reverse_cons]
  exact hΓ.append ⟨by simpa using hA, trivial⟩

theorem telClosed_reverse_append {Γ Δ : List Expr} (hΓ : TelClosed 0 Γ.reverse)
    (hΔ : TelClosed Γ.length Δ) : TelClosed 0 (Δ.reverse ++ Γ).reverse := by
  rw [List.reverse_append, List.reverse_reverse]
  exact hΓ.append (by simpa using hΔ)

variable {J : Judgment} (hJ : J.Closed)
include hJ

theorem Judgment.TelWF.telClosed {U : Nat} : ∀ {Γ Δ : List Expr}, TelClosed 0 Γ.reverse →
    Judgment.TelWF J U Γ Δ → TelClosed Γ.length Δ
  | _, [], _, _ => trivial
  | Γ, A :: _, hΓ, ⟨⟨_, hA⟩, hΔ⟩ =>
    have hAc := (hJ hΓ hA).1
    And.intro hAc (Judgment.TelWF.telClosed (Γ := A :: Γ) (telClosed_reverse_cons hΓ hAc) hΔ)

theorem Judgment.ArgsWF.closed {U : Nat} {Γ : List Expr} (hΓ : TelClosed 0 Γ.reverse) :
    ∀ {as Δ : List Expr}, Judgment.ArgsWF J U Γ as Δ → ∀ a ∈ as, a.ClosedN Γ.length
  | [], [], _ => fun _ h => nomatch h
  | a :: _, _ :: _, ⟨ha, hs⟩ => fun a' h' => by
    rcases List.mem_cons.mp h' with rfl | h'
    · exact (hJ hΓ ha).1
    · exact Judgment.ArgsWF.closed hΓ hs a' h'
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FieldsWF.scoped {marked : Bool} {decl : InductDecl} : ∀ {Γ : List Expr} {fs : List Field},
    TelClosed 0 Γ.reverse → FieldsWF J decl Γ fs marked →
      InductDecl.FieldsScoped decl Γ.length fs ∧ TelClosed 0 ((fs.map (·.type)).reverse ++ Γ).reverse
  | _, [], hΓ, _ => ⟨trivial, by simpa using hΓ⟩
  | Γ, f :: fs, hΓ, ⟨⟨_, hty, _, hk⟩, hs⟩ => by
    have hf := (hJ hΓ hty).1
    obtain ⟨h1, h2⟩ := FieldsWF.scoped (Γ := f.type :: Γ) (telClosed_reverse_cons hΓ hf) hs
    refine ⟨⟨⟨hf, fun xs j is hkd => ?_⟩, h1⟩, ?_⟩
    · rw [hkd] at hk
      obtain ⟨hj, hxs, his, -, -, -⟩ := hk
      have hxc := hxs.telClosed hJ hΓ
      refine ⟨hj, hxc, fun e he => ?_⟩
      have := his.closed hJ (telClosed_reverse_append hΓ hxc) e he
      simpa [Nat.add_comm] using this
    · simpa [List.map_cons, List.reverse_cons, List.append_assoc] using h2

omit hJ in
/-- **The block check over judgments whose judged terms are closed makes the data scoped.** -/
theorem WF.scoped {marked : Bool} {J JT : Judgment} (hJ : J.Closed) (hT : JT.Closed) {inEnv : InductDecl → Prop}
    {decl : InductDecl} (h : WF J inEnv JT decl marked) : InductDecl.Scoped decl := by
  obtain ⟨-, -, hpar, htypes, hctors⟩ := h
  have hp : TelClosed 0 decl.params := hpar.telClosed hJ (Γ := []) trivial
  have hpc : TelClosed 0 decl.params.reverse.reverse := by simpa using hp
  have hplen : decl.params.reverse.length = decl.nparams := by simp [InductDecl.nparams]
  refine ⟨hp, fun t ht => ?_, fun t ht => ?_, fun t ht C hC => ?_, fun dc hdc hnone => ?_,
    fun dc hdc => ?_, fun dc hdc => ?_⟩
  · have := (htypes t ht).2.2.1.telClosed hJ hpc
    rwa [hplen] at this
  · have h4 := (htypes t (List.mem_of_mem_take ht)).2.2.2
    rw [InductDecl.container_of_take ht] at h4
    obtain ⟨v, hv⟩ := h4
    exact (hJ (Γ := []) trivial hv).1
  · have h4 := (htypes t ht).2.2.2
    rw [hC] at h4
    obtain ⟨-, happ, -⟩ := h4
    have := (closedN_appN_inv (hJ hpc happ).1).2
    rwa [hplen] at this
  · have h4 := (hctors dc hdc).2.2.2
    rw [hnone] at h4
    obtain ⟨-, u, hu⟩ := h4
    exact (hT (Γ := []) trivial hu).1
  · have := ((hctors dc hdc).1.scoped hT hpc).1
    rwa [hplen] at this
  · intro e he
    obtain ⟨h1, h2, -⟩ := hctors dc hdc
    have hc := (h1.scoped hT hpc).2
    have := h2.closed hT hc e he
    simpa [hplen, InductDecl.nparams, Nat.add_comm] using this

omit hJ in
/-- The check over a judgment whose judged terms are closed makes the types of the type formers'
records closed; it reads only the judgment of the environment. -/
theorem WF.typeInfos_closed {marked : Bool} {J JT : Judgment} (hJ : J.Closed) {inEnv : InductDecl → Prop}
    {decl : InductDecl} (h : WF J inEnv JT decl marked) (isUnsafe : Bool) :
    ∀ ci ∈ typeInfos decl isUnsafe, ci.type.ClosedN 0 := by
  intro ci hci
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hci
  have h4 := (h.2.2.2.1 t (List.mem_of_mem_take ht)).2.2.2
  rw [InductDecl.container_of_take ht] at h4
  obtain ⟨v, hv⟩ := h4
  exact (hJ (Γ := []) trivial hv).1

end Scope

end Block

/-- **The records a scoped block generates have closed types.** -/
theorem InductDecl.Scoped.blockInfos_closed {decl : InductDecl} (h : decl.Scoped)
    (isUnsafe : Bool) : ∀ ci ∈ Block.blockInfos decl isUnsafe, ci.type.ClosedN 0 :=
  fun ci hci => h.constants_closed _ (Block.blockInfos_consts decl isUnsafe ci hci)

/-- **The equations a scoped block generates are closed.** -/
theorem InductDecl.Scoped.blockEqns_closed {decl : InductDecl} (h : decl.Scoped)
    (isUnsafe : Bool) :
    ∀ df ∈ Block.blockEqns decl isUnsafe, df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0 :=
  fun _ hdf => let ⟨d, hd, e⟩ := List.mem_map.mp hdf; e ▸ h.equations_closed d hd

namespace Block

/-! ## 8. A block present in an environment -/

/-- **The block `cdecl` is present in `E`**, as a declaration at safety `s` reads it: each of its
constants is an allowed record of `E` with its number of universe parameters and its type, and
each of its computation rules is an allowed equation, under the mark of the block that registered
it. This specializes the extension's
`VInductDecl.InEnv`; the block check consults it only for the containers of nested blocks. -/
def InEnvOf (E : Env) (eqs : Equation → Prop) (s : DefinitionSafety) (cdecl : InductDecl) :
    Prop :=
  (∀ c ∈ cdecl.typeConstants ++ cdecl.ctorConstants ++ cdecl.recConstants,
    ∃ ci, E.lookup c.1 = some ci ∧ constAllowed s ci ∧ ci.uvars = c.2.1 ∧ ci.type = c.2.2) ∧
  ∀ df ∈ cdecl.iotaRules, ∃ b, eqs { df with isUnsafe := b } ∧ eqAllowed s { df with isUnsafe := b }

theorem InEnvOf.mono {E E' : Env} {eqs eqs' : Equation → Prop} {s : DefinitionSafety}
    (hle : E.LE E') (heqs : ∀ df, eqs df → eqs' df) {cdecl : InductDecl} :
    InEnvOf E eqs s cdecl → InEnvOf E' eqs' s cdecl :=
  fun ⟨hc, hd⟩ => ⟨fun c hm => let ⟨ci, h1, h2⟩ := hc c hm; ⟨ci, hle.lookup h1, h2⟩,
    fun df hm => let ⟨b, h1, h2⟩ := hd df hm; ⟨b, heqs _ h1, h2⟩⟩

/-! ## 9. The check rests on finitely many judgments -/

section Claims

/-- A judgment as data: `(U, Γ, e, e', A)` stands for `Γ ⊢ e ≡ e' : A` at `U` universe
parameters. -/
abbrev Claim := Nat × List Expr × Expr × Expr × Expr

/-- The judgment that holds exactly at the listed claims. -/
def Judgment.ofList (cs : List Claim) : Judgment := fun U Γ e e' A => (U, Γ, e, e', A) ∈ cs

/-- A judgment holds at a claim. -/
def Judgment.At (J : Judgment) (c : Claim) : Prop := J c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2

/-- `P J` follows from finitely many instances of `J`. -/
def FinSupp (P : Judgment → Prop) (J : Judgment) : Prop :=
  ∃ cs : List Claim, (∀ c ∈ cs, J.At c) ∧ P (Judgment.ofList cs)

theorem ofList_le_append_left {cs cs' : List Claim} :
    ∀ U Γ e e' A, Judgment.ofList cs U Γ e e' A → Judgment.ofList (cs ++ cs') U Γ e e' A :=
  fun _ _ _ _ _ h => List.mem_append_left _ h

theorem ofList_le_append_right {cs cs' : List Claim} :
    ∀ U Γ e e' A, Judgment.ofList cs' U Γ e e' A → Judgment.ofList (cs ++ cs') U Γ e e' A :=
  fun _ _ _ _ _ h => List.mem_append_right _ h

theorem ofList_le_cons {c : Claim} {cs : List Claim} :
    ∀ U Γ e e' A, Judgment.ofList cs U Γ e e' A → Judgment.ofList (c :: cs) U Γ e e' A :=
  fun _ _ _ _ _ h => List.mem_cons_of_mem _ h

theorem at_append {J : Judgment} {cs cs' : List Claim} (h : ∀ c ∈ cs, J.At c)
    (h' : ∀ c ∈ cs', J.At c) : ∀ c ∈ cs ++ cs', J.At c :=
  fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)

theorem at_cons {J : Judgment} {c : Claim} {cs : List Claim} (h : J.At c) (h' : ∀ c ∈ cs, J.At c) :
    ∀ c' ∈ c :: cs, J.At c' :=
  fun c' hc => (List.mem_cons.mp hc).elim (fun e => e ▸ h) (h' c')

/-- The instances of a judgment: the judgment is the union of its finite parts. -/
theorem of_ofList {J : Judgment} {cs : List Claim} (h : ∀ c ∈ cs, J.At c) :
    ∀ U Γ e e' A, Judgment.ofList cs U Γ e e' A → J U Γ e e' A :=
  fun U Γ e e' A hm => h (U, Γ, e, e', A) hm

variable {J : Judgment}

theorem Judgment.TelWF.finite {U : Nat} : ∀ {Γ Δ : List Expr}, Judgment.TelWF J U Γ Δ →
    FinSupp (fun J => Judgment.TelWF J U Γ Δ) J
  | _, [], _ => ⟨[], (fun _ h => nomatch h), trivial⟩
  | Γ, A :: _, ⟨⟨u, h⟩, h'⟩ =>
    let ⟨cs, hcs, hw⟩ := Judgment.TelWF.finite h'
    ⟨(U, Γ, A, A, .sort u) :: cs, at_cons h hcs,
      ⟨u, List.mem_cons_self ..⟩, hw.mono ofList_le_cons⟩

theorem Judgment.TelDefEq.finite {U : Nat} : ∀ {Γ Δ Δ' : List Expr},
    Judgment.TelDefEq J U Γ Δ Δ' → FinSupp (fun J => Judgment.TelDefEq J U Γ Δ Δ') J
  | _, [], [], _ => ⟨[], (fun _ h => nomatch h), trivial⟩
  | Γ, A :: _, A' :: _, ⟨⟨u, h⟩, h'⟩ =>
    let ⟨cs, hcs, hw⟩ := Judgment.TelDefEq.finite h'
    ⟨(U, Γ, A, A', .sort u) :: cs, at_cons h hcs,
      ⟨u, List.mem_cons_self ..⟩, hw.mono ofList_le_cons⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

theorem Judgment.ArgsWF.finite {U : Nat} {Γ : List Expr} : ∀ {as Δ : List Expr},
    Judgment.ArgsWF J U Γ as Δ → FinSupp (fun J => Judgment.ArgsWF J U Γ as Δ) J
  | [], [], _ => ⟨[], (fun _ h => nomatch h), trivial⟩
  | a :: _, A :: _, ⟨h, h'⟩ =>
    let ⟨cs, hcs, hw⟩ := Judgment.ArgsWF.finite h'
    ⟨(U, Γ, a, a, A) :: cs, at_cons h hcs, List.mem_cons_self .., hw.mono ofList_le_cons⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FieldWF.finite {marked : Bool} {decl : InductDecl} {Γ : List Expr} {f : Field}
    (h : FieldWF J decl Γ f marked) : FinSupp (fun J => FieldWF J decl Γ f marked) J := by
  obtain ⟨dom, type, level, kind⟩ := f
  cases kind with
  | nonrecursive =>
    obtain ⟨h1, h2, h3, A, hA, hm⟩ := h
    refine ⟨[(decl.uvars, Γ, type, dom, .sort level), (decl.uvars, Γ, type, A, .sort level)],
      at_cons h2 (at_cons hA fun _ h => nomatch h), ?_⟩
    exact ⟨h1, List.mem_cons_self .., h3, A, List.mem_cons_of_mem _ (List.mem_cons_self ..), hm⟩
  | recursive xs j is =>
    obtain ⟨h1, h2, h3, hj, hxs, his, hmx, hmi, hty⟩ := h
    obtain ⟨cs₁, hcs₁, hw₁⟩ := hxs.finite
    obtain ⟨cs₂, hcs₂, hw₂⟩ := his.finite
    refine ⟨(decl.uvars, Γ, type, dom, .sort level) ::
        (decl.uvars, Γ, type, Expr.forallTel xs (decl.typeApp j (Γ.length - decl.nparams + xs.length) is),
          .sort level) :: (cs₁ ++ cs₂),
      at_cons h2 (at_cons hty (at_append hcs₁ hcs₂)), ?_⟩
    exact ⟨h1, List.mem_cons_self .., h3, hj,
      hw₁.mono fun _ _ _ _ _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ h)),
      hw₂.mono fun _ _ _ _ _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ h)),
      hmx, hmi, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem FieldsWF.finite {marked : Bool} {decl : InductDecl} : ∀ {Γ : List Expr} {fs : List Field},
    FieldsWF J decl Γ fs marked → FinSupp (fun J => FieldsWF J decl Γ fs marked) J
  | _, [], _ => ⟨[], (fun _ h => nomatch h), trivial⟩
  | _, _ :: _, ⟨h, h'⟩ =>
    let ⟨cs₁, hcs₁, hw₁⟩ := FieldWF.finite h
    let ⟨cs₂, hcs₂, hw₂⟩ := FieldsWF.finite h'
    ⟨cs₁ ++ cs₂, at_append hcs₁ hcs₂, hw₁.mono ofList_le_append_left,
      hw₂.mono ofList_le_append_right⟩

theorem TypeWF.finite {inEnv : InductDecl → Prop} {decl : InductDecl} {t : InductiveType}
    (h : TypeWF J inEnv decl t) : FinSupp (fun J => TypeWF J inEnv decl t) J := by
  obtain ⟨name, type, indices, level, ctors, container⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨cs₁, hcs₁, hw₁⟩ := h3.finite
  cases container with
  | none =>
    obtain ⟨v, hv⟩ := h4
    exact ⟨(decl.uvars, [], type, Expr.forallTel (decl.params ++ indices) (.sort level), .sort v) ::
        cs₁, at_cons hv hcs₁,
      h1, h2, hw₁.mono ofList_le_cons, v, List.mem_cons_self ..⟩
  | some C =>
    obtain ⟨hl, happ, rest⟩ := h4
    exact ⟨(decl.uvars, decl.params.reverse, Expr.appN (.const C.name C.levels) C.args,
        Expr.appN (.const C.name C.levels) C.args, Expr.forallTel indices (.sort level)) :: cs₁,
      at_cons happ hcs₁, h1, h2, hw₁.mono ofList_le_cons, hl, List.mem_cons_self .., rest⟩

theorem CtorWF.finite {marked : Bool} {decl : InductDecl} {d : Nat} {c : Constructor}
    (h : CtorWF J decl d c marked) : FinSupp (fun J => CtorWF J decl d c marked) J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨cs₁, hcs₁, hw₁⟩ := h1.finite
  obtain ⟨cs₂, hcs₂, hw₂⟩ := h2.finite
  have l₁ : ∀ {cs : List Claim}, ∀ U Γ e e' A, Judgment.ofList cs₁ U Γ e e' A →
      Judgment.ofList (cs ++ (cs₁ ++ cs₂)) U Γ e e' A :=
    fun _ _ _ _ _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have l₂ : ∀ {cs : List Claim}, ∀ U Γ e e' A, Judgment.ofList cs₂ U Γ e e' A →
      Judgment.ofList (cs ++ (cs₁ ++ cs₂)) U Γ e e' A :=
    fun _ _ _ _ _ h => List.mem_append_right _ (List.mem_append_right _ h)
  unfold CtorWF
  revert h4
  cases decl.containerOf d with
  | none =>
    rintro ⟨hp, u, hu⟩
    obtain ⟨cs₃, hcs₃, hw₃⟩ := hp.finite
    exact ⟨(decl.uvars, [], decl.ctorType d c, decl.ctorType d c, .sort u) :: cs₃ ++ (cs₁ ++ cs₂),
      at_append (at_cons hu hcs₃) (at_append hcs₁ hcs₂), hw₁.mono l₁, hw₂.mono l₂, h3,
      hw₃.mono fun _ _ _ _ _ h => List.mem_append_left _ (List.mem_cons_of_mem _ h),
      u, List.mem_append_left _ (List.mem_cons_self ..)⟩
  | some _ =>
    intro hh
    exact ⟨[(decl.uvars, decl.params.reverse, decl.ctorApp d c 0 [], decl.ctorApp d c 0 [],
        Expr.forallTel (c.fields.map (·.type)) (decl.typeApp d c.fields.length c.ret))] ++
        (cs₁ ++ cs₂),
      at_append (at_cons hh fun _ h => nomatch h) (at_append hcs₁ hcs₂), hw₁.mono l₁, hw₂.mono l₂,
      h3, List.mem_append_left _ (List.mem_singleton_self _)⟩

omit J in
/-- **The block check rests on finitely many judgments**: a block that passes the check over `J`
and `JT` passes it over finite lists of instances of `J` and of `JT`. -/
theorem WF.finite {marked : Bool} {J JT : Judgment} {inEnv : InductDecl → Prop} {decl : InductDecl}
    (h : WF J inEnv JT decl marked) :
    ∃ cs csT : List Claim, (∀ c ∈ cs, J.At c) ∧ (∀ c ∈ csT, JT.At c) ∧
      WF (Judgment.ofList cs) inEnv (Judgment.ofList csT) decl marked := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have forall_finite : ∀ {α : Type} {K : Judgment} {P : Judgment → α → Prop}
      (mono : ∀ {K K' : Judgment}, (∀ U Γ e e' A, K U Γ e e' A → K' U Γ e e' A) →
        ∀ a, P K a → P K' a) (l : List α), (∀ a ∈ l, FinSupp (fun K => P K a) K) →
      FinSupp (fun K => ∀ a ∈ l, P K a) K := by
    intro α K P mono l hl
    induction l with
    | nil => exact ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | cons a l ih =>
      obtain ⟨cs, hcs, ha⟩ := hl a (List.mem_cons_self ..)
      obtain ⟨cs', hcs', hl'⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      refine ⟨cs ++ cs', at_append hcs hcs', fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact mono ofList_le_append_left _ ha
      · exact mono ofList_le_append_right _ (hl' b hb)
  obtain ⟨cs₁, hcs₁, hw₁⟩ := h3.finite
  obtain ⟨cs₂, hcs₂, hw₂⟩ := forall_finite (P := fun K t => TypeWF K inEnv decl t)
    (fun hK _ h => h.mono hK fun _ h => h) decl.types fun t ht => (h4 t ht).finite
  obtain ⟨csT, hcsT, hwT⟩ := forall_finite (P := fun K (dc : Nat × Constructor) =>
    CtorWF K decl dc.1 dc.2 marked) (fun hK _ h => h.mono hK) decl.ctors fun dc hdc => (h5 dc hdc).finite
  exact ⟨cs₁ ++ cs₂, csT, at_append hcs₁ hcs₂, hcsT, h1, h2, hw₁.mono ofList_le_append_left,
    fun t ht => (hw₂ t ht).mono ofList_le_append_right fun _ h => h, hwT⟩

/-- **The check over finitely many claims**, each an instance of the judgment, is the check over
the judgment. -/
theorem WF.of_claims {marked : Bool} {J JT : Judgment} {inEnv : InductDecl → Prop} {decl : InductDecl}
    {cs csT : List Claim} (hcs : ∀ c ∈ cs, J.At c) (hcsT : ∀ c ∈ csT, JT.At c)
    (h : WF (Judgment.ofList cs) inEnv (Judgment.ofList csT) decl marked) : WF J inEnv JT decl marked :=
  h.mono (of_ofList hcs) (fun _ h => h) (of_ofList hcsT)

end Claims

end Block

/-! ## 10. Constructors are listed by their type formers -/

/-- The constructors a type former's record lists. -/
def ConstInfo.ctorsOf : ConstInfo → List Name
  | .inductInfo _ _ _ _ _ _ _ cs _ _ _ => cs
  | _ => []

/-- The type former a constructor's record names. -/
def ConstInfo.inductOf? : ConstInfo → Option Name
  | .ctorInfo _ _ _ I _ _ _ _ => some I
  | _ => none

/-- **Every constructor record of a block names a type former record of the block that lists
it.** -/
theorem Block.blockInfos_ctorsListed (decl : InductDecl) (isUnsafe : Bool) {ci : ConstInfo}
    (hci : ci ∈ Block.blockInfos decl isUnsafe) {I : Name} (hI : ci.inductOf? = some I) :
    ∃ ti ∈ Block.typeInfos decl isUnsafe, ti.name = I ∧ ci.name ∈ ti.ctorsOf := by
  simp only [Block.blockInfos, List.mem_append, List.mem_map] at hci
  rcases hci with (⟨t, _, rfl⟩ | ⟨⟨d, c⟩, hdc, rfl⟩) | ⟨j, _, rfl⟩
  · cases hI
  · obtain ⟨hdc, hlt⟩ := List.mem_filter.mp hdc
    simp only [decide_eq_true_eq] at hlt
    cases hI
    obtain ⟨t, ht, hc⟩ := InductDecl.mem_ctors.mp hdc
    have hlt' : d < (decl.types.take decl.norig).length := by
      simp only [List.length_take]
      exact Nat.lt_min.mpr ⟨hlt, (List.getElem?_eq_some_iff.1 ht).1⟩
    have htake : (decl.types.take decl.norig)[d]? = some t := by
      rw [List.getElem?_take]; simp [hlt, ht]
    refine ⟨Block.typeInfo decl isUnsafe t, List.mem_map_of_mem (List.mem_of_getElem? htake), ?_,
      ?_⟩
    · simp [Block.typeInfo, ConstInfo.name, InductDecl.typeName, ht]
    · simp only [Block.typeInfo, Block.ctorInfo, ConstInfo.ctorsOf, ConstInfo.name]
      exact List.mem_map_of_mem hc
  · cases hI

end Mettapedia.Languages.Lean.Spec
