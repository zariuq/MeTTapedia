module

public import Mettapedia.Languages.Lean.Spec.AdmissionErasure
public import Mettapedia.Languages.Lean.Spec.Literals

/-!
# Controls: inductive blocks admitted

* `admit_of_erasure`: a block in the image of `ofV`, laid out as the kernel's, with distinct names,
  none of the quotient's and all fresh, is admitted wherever its erasure passes the extension's
  check in an erasure (`TypedDeclStep.addInductive_ofV`); `admit_from_empty` is the case of the
  empty environment.
* `Nat` (`natDecl`, `admit_nat`): a recursive block. Once admitted, its type former's record is the
  Prelude's `Nat` that the literal rules ask for (`natEnvI_lookup`).
* A structure `Pt` with one field of type `Bool` (`ptDecl`, `admit_pt`), admitted after `Bool`,
  checked in the lean4lean environment that `Bool`'s declaration grows the erasure of the empty
  environment into (`boolEnv_erasure`, `IsErasure.addInductive`), where `Bool` is present
  (`boolEnv_inEnvOf`). Its records are those of a structure
  (`ptEnv_lookup_Pt`, `ptEnv_lookup_mk`), which the projection and structure eta generators read,
  and `Pt`'s eta rule is among its equations (`pt_eta_eqn`). `Bool`'s record has two
  constructors (`boolEnv_lookup_Bool`).
* `And` (`andDecl`, `admit_and`), a structure in `Prop` with two parameters (`andEnv_lookup_And`).
* `Eq` (`eqDecl`, `admit_eq`), with an index and a universe parameter; the admitted `Eq` is the one
  the quotient asks for (`eqEnvI_installed`).
* **The quotient declared after `Eq`** (`QuotEnv`): its declaration is admitted and installs it
  (`QuotEnv.declare`); then `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β` is derivable
  in the core (`QuotEnv.quot_beta`), while in `Eq`'s environment before the declaration it holds at
  no type, with or without the extensions (`QuotEnv.quot_beta_not_before`). Before `Eq` no
  admission initializes the quotient (`QuotEnv.before_eq_refused`,
  `QuotEnv.declaration_before_eq_refused`). A second declaration is not an admission step, and the
  state it would produce is the one already there, reached by the empty history, as the kernel
  returns the environment unchanged (`QuotEnv.second_declaration`).
* **The standard axioms under a whitelist** (`StdAxioms`): `Iff` admitted after `Eq`
  (`StdAxioms.iffDecl`, `StdAxioms.admit_iff`), installed as the whitelist asks
  (`StdAxioms.iffInstalled`); then `propext` with its canonical type is admitted under
  `AxiomPolicy.standard` (`StdAxioms.admit_propext`), and `propext : False` is not
  (`StdAxioms.propext_false_refused`).
* **A block after a definition with no lean4lean erasure**: with the extensions,
  `def letType : Type := let x : Type := Prop; x` is admitted from the empty environment
  (`admit_let_def`), `def zero : Nat := 0`, by the literal `0`, after `Nat` (`admit_lit_def`), and
  `def ptx : Pt → Bool := fun p => p.1`, by a projection, after `Pt` (`admit_ptx`). None of these
  environments has a lean4lean erasure (`letEnv_unerasable`, `zeroEnv_unerasable`,
  `ptxEnv_unerasable`); `Bool` is admitted after the first two and `inductive Two | a | b` after
  the third, each block check taken over the specification's judgment (`let_then_bool`,
  `lit_then_bool`, `proj_then_block`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open Block


/-! ## Admission of a block in the image of `ofV` -/

/-- **A block in the image of `ofV` is admitted** when the extension can install it: its
names distinct, none of the quotient's and all fresh, its erasure well formed in the erasure, and
the block laid out as the kernel's. -/
theorem admit_of_erasure {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Env}
    {eqs : Equation → Prop} {venv : VEnv} (he : IsErasure E eqs .safe venv) (decl : InductDecl)
    (vdecl : VInductDecl) (hv : decl = InductDecl.ofV vdecl) (hwf : vdecl.WF venv)
    (hnd : ((blockInfos decl false).map ConstInfo.name).Nodup)
    (hq : ∀ n ∈ (blockInfos decl false).map ConstInfo.name, isQuotFamily n = false)
    (hfresh : ∀ ci ∈ blockInfos decl false, E.lookup ci.name = none)
    (hlaid : LaidOut (InEnvOf E eqs .safe) decl) :
    TypedDeclStep ext pg policy (E, eqs)
      ((blockInfos decl false).foldl Env.extend E,
        fun df => eqs df ∨ df ∈ blockEqns decl false) := by
  subst hv
  obtain ⟨venv', hadd⟩ := addInduct_isSome (venv := venv) (decl := vdecl)
    (by rw [← blockInfos_names_ofV _ false]; exact hnd) (fun c hc => by
      obtain ⟨ci, hci, hn, -, -⟩ := blockInfos_cover_ofV vdecl false c hc
      rw [← hn]; exact he.constants_none (hfresh ci hci))
  exact TypedDeclStep.addInductive_ofV (isUnsafe := false) (fun h => nomatch h)
    (fun ci hci => hq _ (List.mem_map_of_mem hci)) hfresh he hwf hadd hlaid (fun h => nomatch h)

/-- A block in the image of `ofV`, without auxiliary type formers, with its parameters written in
the type of its first type former and distinct names, none of the quotient's, whose erasure is
well formed in the empty lean4lean environment, is admitted from the empty environment. -/
theorem admit_from_empty (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy)
    (decl : InductDecl) (vdecl : VInductDecl) (hv : decl = InductDecl.ofV vdecl)
    (hwf : vdecl.WF VEnv.empty)
    (hnd : ((blockInfos decl false).map ConstInfo.name).Nodup)
    (hq : ∀ n ∈ (blockInfos decl false).map ConstInfo.name, isQuotFamily n = false)
    (all : decl.norig = decl.types.length) (written : parametersB decl = true)
    (uniform : RawUniform decl) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False)
      ((blockInfos decl false).foldl Env.extend Env.empty,
        fun df => (fun _ => False) df ∨ df ∈ blockEqns decl false) :=
  admit_of_erasure (IsErasure.empty _) decl vdecl hv hwf hnd hq (fun _ _ => rfl)
    (.ordinary all written uniform)


/-! ## `Nat` -/

/-- Lean's `Nat`. -/
def natDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := natName, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨natZeroName, [], [], []⟩,
                ⟨natSuccName, [], [⟨.const natName [], .const natName [], .succ .zero,
                  .recursive [] 0 []⟩], []⟩] }]

theorem natDecl_wf (venv : VEnv) : natDecl.eraseV.WF venv := by
  simp only [natDecl, InductDecl.eraseV, InductiveType.eraseV, Constructor.eraseV, Field.eraseV,
    FieldKind.eraseV, Expr.eraseV, List.map_cons, List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig],
    fun t ht => by simp [VInductDecl.norig] at ht, trivial, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨succ_zero_wf, succ_zero_equiv, trivial,
      ⟨_, .sortDF succ_zero_wf succ_zero_wf succ_zero_equiv⟩⟩
  · intro envT hT dc hdc
    have hN : envT.constants natName = some ⟨0, .sort (.succ .zero)⟩ :=
      VEnv.addConstList_mem hT (natName, ⟨0, .sort (.succ .zero)⟩) (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    have hNty : ∀ Γ : List VExpr, envT.HasType 0 Γ (.const natName []) (.sort (.succ .zero)) :=
      fun _ => .constDF (ls := []) (ls' := []) hN (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    rcases hdc with rfl | rfl
    · unfold VConstructor.WF
      exact ⟨trivial, trivial, fun _ h => by simp at h, trivial, ⟨_, hNty []⟩⟩
    · unfold VConstructor.WF
      refine ⟨⟨⟨succ_zero_wf, hNty [], Or.inr (by decide), by decide, trivial, trivial,
        fun _ h => by simp at h, fun _ h => by simp at h, hNty []⟩, trivial⟩, trivial,
        fun _ h => by simp at h, trivial, ⟨_, .forallEDF (hNty []) (hNty _)⟩⟩

theorem nat_names_nodup : [natName, natZeroName, natSuccName, recName natName].Nodup := by
  simp [natName, natZeroName, natSuccName, recName]

theorem nat_names : (blockInfos natDecl false).map ConstInfo.name =
    [natName, natZeroName, natSuccName, recName natName] := rfl

def natEnvI : Env := (blockInfos natDecl false).foldl Env.extend Env.empty
def natEqs : Equation → Prop := fun df => (fun _ => False) df ∨ df ∈ blockEqns natDecl false


/-- **`Nat` is admitted** from the empty environment. -/
theorem admit_nat (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (natEnvI, natEqs) :=
  admit_from_empty ext pg policy natDecl natDecl.eraseV rfl (natDecl_wf _) (by rw [nat_names]; exact nat_names_nodup)
    (by
      rw [nat_names]
      intro n hn
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;>
        simp [natName, natZeroName, natSuccName, recName, isQuotFamily, quotName, quotMkName,
          quotLiftName, quotIndName]) rfl rfl (by decide +kernel)


/-- **The admitted `Nat` is the Prelude's `Nat`** that the literal rules ask for. -/
theorem nat_nodup : ((blockInfos natDecl false).map ConstInfo.name).Nodup := by
  rw [nat_names]; exact nat_names_nodup

theorem natEnvI_lookup : natEnvI.lookup natName = some natInductInfo := by
  refine (Env.lookup_foldl_extend_of_mem (E := Env.empty) nat_nodup
    (ci := typeInfo natDecl false (natDecl.types.head (by simp [natDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  simp [typeInfo, natInductInfo, natDecl, isRecB, isReflexiveB, writtenReflexive,
    writtenFunction, InductDecl.isRec,
    InductDecl.ctors, InductDecl.typeNames, InductDecl.norig, InductDecl.recFields,
    InductDecl.nparams, InductDecl.ntypes, Expr.mentions]

/-! ## A structure after `Bool` -/

/-- `structure Pt where x : Bool`. -/
def ptDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `Pt, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨`Pt.mk, [], [⟨.const `Bool [], .const `Bool [], .succ .zero, .nonrecursive⟩],
                []⟩] }]

theorem ptDecl_wf {venv : VEnv} (hB : venv.constants `Bool = some ⟨0, .sort (.succ .zero)⟩) :
    ptDecl.eraseV.WF venv := by
  simp only [ptDecl, InductDecl.eraseV, InductiveType.eraseV, Constructor.eraseV, Field.eraseV,
    FieldKind.eraseV, Expr.eraseV, List.map_cons, List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig],
    fun t ht => by simp [VInductDecl.norig] at ht, trivial, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨succ_zero_wf, succ_zero_equiv, trivial,
      ⟨_, .sortDF succ_zero_wf succ_zero_wf succ_zero_equiv⟩⟩
  · intro envT hT dc hdc
    have hP : envT.constants `Pt = some ⟨0, .sort (.succ .zero)⟩ :=
      VEnv.addConstList_mem hT (`Pt, ⟨0, .sort (.succ .zero)⟩) (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    have hB' : envT.constants `Bool = some ⟨0, .sort (.succ .zero)⟩ :=
      (VEnv.addConstList_le hT).constants hB
    have hBty : ∀ Γ : List VExpr, envT.HasType 0 Γ (.const `Bool []) (.sort (.succ .zero)) :=
      fun _ => .constDF (ls := []) (ls' := []) hB' (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
    have hPty : ∀ Γ : List VExpr, envT.HasType 0 Γ (.const `Pt []) (.sort (.succ .zero)) :=
      fun _ => .constDF (ls := []) (ls' := []) hP (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    subst hdc
    unfold VConstructor.WF
    exact ⟨⟨⟨succ_zero_wf, hBty [], Or.inr (VLevel.le_refl _), ⟨_, hBty [], by
        simp [VExpr.mentions, VInductDecl.typeNames, VInductDecl.norig]⟩⟩, trivial⟩, trivial,
      fun _ h => by simp at h, trivial, ⟨_, .forallEDF (hBty []) (hPty _)⟩⟩


theorem pt_names : (blockInfos ptDecl false).map ConstInfo.name = [`Pt, `Pt.mk, recName `Pt] := rfl

theorem pt_nodup : ((blockInfos ptDecl false).map ConstInfo.name).Nodup := by
  rw [pt_names]; simp [recName]

def ptEnv : Env := (blockInfos ptDecl false).foldl Env.extend boolEnv
def ptEqs : Equation → Prop := fun df => boolEqs df ∨ df ∈ blockEqns ptDecl false

/-- **`Bool`'s environment has an erasure**, the lean4lean environment that `Bool`'s declaration
grows the erasure of the empty environment into, where lean4lean's `Bool` is present. -/
theorem boolEnv_erasure :
    ∃ venv, IsErasure boolEnv boolEqs .safe venv ∧ boolDecl.eraseV.InEnv venv := by
  obtain ⟨venvB, haddB⟩ := twoCtor_installed (venv := VEnv.empty) bool_names_nodup (fun _ _ => rfl)
  obtain ⟨-, hc, -, hd⟩ := addInduct_spec haddB
  exact ⟨venvB, IsErasure.addInductive (E := Env.empty) (eqs := fun _ => False) (isUnsafe := false)
      (vdecl := boolDecl.eraseV) (IsErasure.empty _) (fun _ _ => rfl) (twoCtorDecl_wf _ _ _ _) haddB,
    hc, fun df hdf => hd df (List.mem_append_left _ hdf)⟩

/-- **`Bool` is present in its environment.** -/
theorem boolEnv_inEnvOf : InEnvOf boolEnv boolEqs .safe boolDecl :=
  let ⟨_, he, hin⟩ := boolEnv_erasure
  (inEnvOf_iff_inEnv he boolDecl.eraseV).mpr hin

/-- **A structure is admitted after `Bool`**, checked in the lean4lean environment that `Bool`'s
declaration grows the erasure of the empty environment into. -/
theorem admit_pt (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (boolEnv, boolEqs) (ptEnv, ptEqs) := by
  obtain ⟨venvB, he, hin⟩ := boolEnv_erasure
  have hB : venvB.constants `Bool = some ⟨0, .sort (.succ .zero)⟩ :=
    hin.1 (`Bool, ⟨0, .sort (.succ .zero)⟩)
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have hnew : ∀ n ∈ [`Pt, `Pt.mk, recName `Pt], n ∉ [`Bool, `Bool.false, `Bool.true, recName `Bool] := by
    simp [recName]
  refine admit_of_erasure he ptDecl ptDecl.eraseV rfl (ptDecl_wf hB) pt_nodup (fun n hn => ?_)
    (fun ci hci => ?_) (.ordinary rfl rfl (by decide +kernel))
  · rw [pt_names] at hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with h | h | h <;>
      simp [h, recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
  · have hn : ci.name ∈ [`Pt, `Pt.mk, recName `Pt] := by
      rw [← pt_names]; exact List.mem_map_of_mem hci
    rw [boolEnv, Env.lookup_foldl_extend_of_not_mem]
    · rfl
    · rw [twoCtor_names]; exact hnew _ hn

/-- `Pt`'s record is a structure's: one constructor, no indices, not recursive. -/
theorem ptEnv_lookup_Pt : ptEnv.lookup `Pt =
    some (.inductInfo `Pt 0 (.sort (.succ .zero)) 0 0 0 [`Pt] [`Pt.mk] false false false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := boolEnv) pt_nodup
    (ci := typeInfo ptDecl false (ptDecl.types.head (by simp [ptDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  simp [typeInfo, ptDecl, isRecB, isReflexiveB, writtenReflexive,
    writtenFunction, InductDecl.isRec, InductDecl.ctors,
    InductDecl.typeNames, InductDecl.norig, InductDecl.recFields, InductDecl.nparams,
    InductDecl.ntypes, Expr.mentions, nameEqB]

/-- `Pt.mk`'s record: the constructor `Bool → Pt`, of index `0`, with one field. -/
theorem ptEnv_lookup_mk : ptEnv.lookup `Pt.mk =
    some (.ctorInfo `Pt.mk 0 (.forallE (.const `Bool []) (.const `Pt [])) `Pt 0 0 1 false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := boolEnv) pt_nodup
    (ci := ctorInfo ptDecl false 0
      ⟨`Pt.mk, [], [⟨.const `Bool [], .const `Bool [], .succ .zero, .nonrecursive⟩], []⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Constructor => ctorInfo ptDecl false p.1 p.2)
        (a := (0, ⟨`Pt.mk, [], [⟨.const `Bool [], .const `Bool [], .succ .zero, .nonrecursive⟩], []⟩))
        (by simp [ptDecl, InductDecl.ctors,
        InductDecl.norig]))))).trans ?_
  simp [ctorInfo, ctorIdx, nameEqB_iff, List.findIdx_cons,
    ptDecl, InductDecl.ctorType, InductDecl.typeName,
    InductDecl.nparams, Expr.forallTel, VLevel.params]

/-- **`Pt`'s η rule is among its equations.** -/
theorem pt_eta_eqn : ∃ c, ptDecl.etaRule 0 c ∈ blockEqns ptDecl false := by
  rw [blockEqns_false]
  refine ⟨⟨`Pt.mk, [], [⟨.const `Bool [], .const `Bool [], .succ .zero, .nonrecursive⟩], []⟩,
    List.mem_append_right _ ?_⟩
  simp [InductDecl.etaRules, InductDecl.largeElim, InductDecl.structCtor,
    InductDecl.structLike, InductDecl.isRec, InductDecl.recFields, InductDecl.ctors,
    InductDecl.typeNames, InductDecl.norig, InductDecl.resultLevel, Expr.mentions, nameEqB, ptDecl]
  exact Or.inl (by decide)

/-! ## `And` -/

/-- Lean's `And`: `structure And (a b : Prop) : Prop where intro :: left : a, right : b`. -/
def andDecl : InductDecl where
  uvars := 0
  params := [.sort .zero, .sort .zero]
  types := [{ name := `And, type := .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)),
              indices := [], level := .zero,
              ctors := [⟨`And.intro, [.sort .zero, .sort .zero],
                [⟨.bvar 1, .bvar 1, .zero, .nonrecursive⟩, ⟨.bvar 1, .bvar 1, .zero, .nonrecursive⟩],
                []⟩] }]

theorem prop_typed {env : VEnv} (Γ : List VExpr) :
    env.HasType 0 Γ (.sort .zero) (.sort (.succ .zero)) :=
  .sortDF trivial trivial rfl

theorem andDecl_wf (venv : VEnv) : andDecl.eraseV.WF venv := by
  simp only [andDecl, InductDecl.eraseV, InductiveType.eraseV, Constructor.eraseV, Field.eraseV,
    FieldKind.eraseV, Expr.eraseV, List.map_cons, List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig],
    fun t ht => by simp [VInductDecl.norig] at ht,
    ⟨⟨_, prop_typed []⟩, ⟨_, prop_typed _⟩, trivial⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨trivial, rfl, trivial, ⟨_, .forallEDF (prop_typed []) (.forallEDF (prop_typed _)
      (prop_typed _))⟩⟩
  · intro envT hT dc hdc
    have hA : envT.constants `And = some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩ :=
      VEnv.addConstList_mem hT (`And, ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩)
        (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    have hc : envT.HasType 0 [.bvar 1, .bvar 1, .sort .zero, .sort .zero] (.const `And [])
        (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
      .constDF (ls := []) (ls' := []) hA (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    subst hdc
    unfold VConstructor.WF
    refine ⟨⟨⟨trivial, .bvar (.succ .zero), Or.inl rfl, ⟨_, .bvar (.succ .zero), rfl⟩⟩,
      ⟨trivial, .bvar (.succ .zero), Or.inl rfl, ⟨_, .bvar (.succ .zero), rfl⟩⟩, trivial⟩,
      trivial, fun _ h => by simp at h, ?_⟩
    exact ⟨⟨⟨_, prop_typed []⟩, ⟨_, prop_typed _⟩, trivial⟩,
      ⟨_, .forallEDF (prop_typed []) (.forallEDF (prop_typed _) (.forallEDF (.bvar (.succ .zero))
        (.forallEDF (.bvar (.succ .zero))
          (.appDF (.appDF hc (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero)))))))⟩⟩

theorem and_names : (blockInfos andDecl false).map ConstInfo.name =
    [`And, `And.intro, recName `And] := rfl

def andEnv : Env := (blockInfos andDecl false).foldl Env.extend Env.empty
def andEqs : Equation → Prop := fun df => (fun _ => False) df ∨ df ∈ blockEqns andDecl false

/-- **`And` is admitted** from the empty environment. -/
theorem admit_and (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (andEnv, andEqs) :=
  admit_from_empty ext pg policy andDecl andDecl.eraseV rfl (andDecl_wf _) (by rw [and_names]; simp [recName])
    (by rw [and_names]; simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName,
      quotIndName]) rfl rfl (by decide +kernel)

theorem and_nodup : ((blockInfos andDecl false).map ConstInfo.name).Nodup := by
  rw [and_names]; simp [recName]

/-- `And`'s record is a structure's: one constructor, no indices, not recursive. -/
theorem andEnv_lookup_And : andEnv.lookup `And =
    some (.inductInfo `And 0 (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) 2 0 0
      [`And] [`And.intro] false false false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := Env.empty) and_nodup
    (ci := typeInfo andDecl false (andDecl.types.head (by simp [andDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  simp [typeInfo, andDecl, isRecB, isReflexiveB, writtenReflexive,
    writtenFunction, InductDecl.isRec, InductDecl.ctors,
    InductDecl.typeNames, InductDecl.norig, InductDecl.recFields, InductDecl.nparams,
    InductDecl.ntypes, Expr.mentions]

/-- `Bool`'s record: two constructors, so neither projections nor structure eta. -/
theorem boolEnv_lookup_Bool : boolEnv.lookup `Bool =
    some (.inductInfo `Bool 0 (.sort (.succ .zero)) 0 0 0 [`Bool] [`Bool.false, `Bool.true]
      false false false) := by
  have hnd : ((blockInfos boolDecl false).map ConstInfo.name).Nodup := by
    rw [twoCtor_names]; exact bool_names_nodup
  refine (Env.lookup_foldl_extend_of_mem (E := Env.empty) hnd
    (ci := typeInfo boolDecl false (boolDecl.types.head (by simp [twoCtorDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  simp [typeInfo, twoCtorDecl, isRecB, isReflexiveB, writtenReflexive,
    writtenFunction, InductDecl.isRec, InductDecl.ctors,
    InductDecl.typeNames, InductDecl.norig, InductDecl.recFields, InductDecl.nparams,
    InductDecl.ntypes]

/-! ## `Eq`, and the quotient installed after it -/

/-- Lean's `Eq`: `inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a`. -/
def eqDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0), .bvar 0]
  types := [{ name := eqName,
              type := .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))),
              indices := [.bvar 1], level := .zero,
              ctors := [⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩] }]

theorem param0_wf : VLevel.WF 1 (.param 0) := by decide
theorem zero_wf1 : VLevel.WF 1 .zero := by decide

theorem sortU_typed {env : VEnv} (Γ : List VExpr) :
    env.HasType 1 Γ (.sort (.param 0)) (.sort (.succ (.param 0))) :=
  .sortDF param0_wf param0_wf rfl

theorem eqDecl_wf (venv : VEnv) : eqDecl.eraseV.WF venv := by
  simp only [eqDecl, InductDecl.eraseV, InductiveType.eraseV, Constructor.eraseV, Expr.eraseV,
    List.map_cons, List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig],
    fun t ht => by simp [VInductDecl.norig] at ht,
    ⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨zero_wf1, by decide, ⟨⟨_, .bvar (.succ .zero)⟩, trivial⟩,
      ⟨_, .forallEDF (sortU_typed []) (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
        (.sortDF zero_wf1 zero_wf1 rfl)))⟩⟩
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
    have hc : envT.HasType 1 [.bvar 0, .sort (.param 0)] (.const eqName [.param 0])
        (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
      .constDF hE (fun l hl => by simp at hl; subst hl; exact param0_wf)
        (fun l hl => by simp at hl; subst hl; exact param0_wf) rfl (.cons rfl .nil)
    refine ⟨trivial, ⟨.bvar .zero, trivial⟩, fun e he => by simp at he; subst he; rfl, ?_⟩
    exact ⟨⟨⟨_, sortU_typed []⟩, ⟨_, .bvar .zero⟩, trivial⟩,
      ⟨_, .forallEDF (sortU_typed []) (.forallEDF (.bvar .zero)
        (.appDF (.appDF (.appDF hc (.bvar (.succ .zero))) (.bvar .zero)) (.bvar .zero)))⟩⟩

theorem eq_names : (blockInfos eqDecl false).map ConstInfo.name =
    [eqName, eqReflName, recName eqName] := rfl

theorem eq_names_nodup : [eqName, eqReflName, recName eqName].Nodup := by
  simp [eqName, eqReflName, recName]

def eqEnvI : Env := (blockInfos eqDecl false).foldl Env.extend Env.empty
def eqEqs : Equation → Prop := fun df => (fun _ => False) df ∨ df ∈ blockEqns eqDecl false

/-- **`Eq` is admitted** from the empty environment. -/
theorem admit_eq (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (eqEnvI, eqEqs) :=
  admit_from_empty ext pg policy eqDecl eqDecl.eraseV rfl (eqDecl_wf _) (by rw [eq_names]; exact eq_names_nodup)
    (by rw [eq_names]; simp [eqName, eqReflName, recName, isQuotFamily, quotName, quotMkName,
      quotLiftName, quotIndName]) rfl rfl (by decide +kernel)

theorem eqEnvI_lookup_quot {n : Name} (hn : isQuotFamily n = true) : eqEnvI.lookup n = none := by
  rw [eqEnvI, Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [eq_names]
    simp only [isQuotFamily, Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with ((rfl | rfl) | rfl) | rfl <;>
      simp [eqName, eqReflName, recName, quotName, quotMkName, quotLiftName, quotIndName]

theorem eq_nodup : ((blockInfos eqDecl false).map ConstInfo.name).Nodup := by
  rw [eq_names]; exact eq_names_nodup

/-- `Eq`'s record: one universe parameter, two parameters, one index, the constructor `Eq.refl`. -/
theorem eqEnvI_lookup_eq : eqEnvI.lookup eqName =
    some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := Env.empty) eq_nodup
    (ci := typeInfo eqDecl false (eqDecl.types.head (by simp [eqDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  simp [typeInfo, eqDecl, isRecB, isReflexiveB, writtenReflexive,
    writtenFunction, InductDecl.isRec, InductDecl.ctors,
    InductDecl.typeNames, InductDecl.norig, InductDecl.recFields, InductDecl.nparams,
    InductDecl.ntypes, Expr.mentions, canonicalEqType]

/-- `Eq.refl`'s record. -/
theorem eqEnvI_lookup_refl : eqEnvI.lookup eqReflName =
    some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := Env.empty) eq_nodup
    (ci := ctorInfo eqDecl false 0 ⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Constructor => ctorInfo eqDecl false p.1 p.2)
      (a := (0, ⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩))
      (by simp [eqDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
  simp [ctorInfo, ctorIdx, nameEqB_iff, List.findIdx_cons,
    eqDecl, InductDecl.ctorType, InductDecl.typeName,
    InductDecl.nparams, canonicalEqReflType, Expr.forallTel, Expr.appN,
    Expr.bvarsFrom, VLevel.params]

/-- The motive `(b : α) → Eq.{u} α a b → Sort v` of `Eq.rec`, below `α, a`. -/
def eqMotiveTy : Expr :=
  .forallE (.bvar 1)
    (.forallE (.app (.app (.app (.const eqName [.param 1]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.sort (.param 0)))

/-- The minor premise `motive a (Eq.refl a)` of `Eq.rec`, below `α, a, motive`. -/
def eqMinorTy : Expr :=
  .app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const eqReflName [.param 1]) (.bvar 2)) (.bvar 1))

/-- `Eq.rec.{v, u} : {α : Sort u} → {a : α} → {motive : (b : α) → a = b → Sort v} →
motive a (Eq.refl a) → {b : α} → (t : a = b) → motive b t`. -/
def eqRecType : Expr :=
  .forallE (.sort (.param 1)) (.forallE (.bvar 0) (.forallE eqMotiveTy (.forallE eqMinorTy
    (.forallE (.bvar 3)
      (.forallE (.app (.app (.app (.const eqName [.param 1]) (.bvar 4)) (.bvar 3)) (.bvar 0))
        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

/-- `Eq`'s computation rule: `Eq.rec m (Eq.refl a) ≡ m`. -/
def eqIotaEqn : Equation where
  uvars := 2
  lhs := .lam (.sort (.param 1)) (.lam (.bvar 0) (.lam eqMotiveTy (.lam eqMinorTy
    (.app (.app (.app (.app (.app (.app (.const (recName eqName) [.param 0, .param 1]) (.bvar 3))
      (.bvar 2)) (.bvar 1)) (.bvar 0)) (.bvar 2))
      (.app (.app (.const eqReflName [.param 1]) (.bvar 3)) (.bvar 2))))))
  rhs := .lam (.sort (.param 1)) (.lam (.bvar 0) (.lam eqMotiveTy (.lam eqMinorTy (.bvar 0))))
  type := .forallE (.sort (.param 1)) (.forallE (.bvar 0) (.forallE eqMotiveTy (.forallE eqMinorTy
    (.app (.app (.bvar 1) (.bvar 2)) (.app (.app (.const eqReflName [.param 1]) (.bvar 3)) (.bvar 2))))))

/-- **The admitted `Eq` has Lean's types**: `Eq`, `Eq.refl` and the recursor `Eq.rec`. -/
theorem eq_types : (blockInfos eqDecl false).map ConstInfo.type =
    [canonicalEqType, canonicalEqReflType, eqRecType] := by
  rfl

/-- **Its one equation is `Eq.rec`'s computation rule.** -/
theorem eq_eqns : blockEqns eqDecl false = [eqIotaEqn] := by
  rfl

/-- **The admitted `Eq` is installed** as the quotient asks. -/
theorem eqEnvI_installed : EqInstalled eqEnvI :=
  ⟨_, _, _, _, _, _, _, _, eqEnvI_lookup_eq, _, eqEnvI_lookup_refl, by decide, rfl⟩

/-! ### The quotient, declared after `Eq` -/

namespace QuotEnv

/-- `Eq` admitted, then the quotient declared. -/
def env : Env := eqEnvI.addQuot
def eqs : Equation → Prop := fun df => eqEqs df ∨ df = quotEqn

theorem eqEnvI_quotInit : eqEnvI.quotInit = false := by
  rw [eqEnvI, Env.quotInit_foldl_extend]; rfl

theorem eqEnvI_history (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedEnvExt ext pg policy (Env.empty, fun _ => False) (eqEnvI, eqEqs) :=
  .step (.refl _) (admit_eq ext pg policy)

/-- **The quotient is declared after `Eq`**: before the declaration it is not installed; the
declaration is admitted and installs it. -/
theorem declare (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    ¬ QuotInstalled eqEnvI ∧ TypedDeclStep ext pg policy (eqEnvI, eqEqs) (env, eqs) ∧
      QuotInstalled env :=
  TypedDeclStep.addQuot_installs ((eqEnvI_history ext pg policy).quotInv QuotInv.empty)
    eqEnvI_installed eqEnvI_quotInit

theorem history (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedEnvExt ext pg policy (Env.empty, fun _ => False) (env, eqs) :=
  .step (eqEnvI_history ext pg policy) (declare ext pg policy).2.1

/-- **After the declaration the quotient computes**, in the core:
`Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β` in the context `α, r, β, f, h, a`. -/
theorem quot_beta (pg : ProjGuardPolicy) :
    TypedDefEq false pg env eqs 2 .safe quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) (.bvar 3) :=
  TypedEnvExt.quot_beta (policy := {}) rfl (history false pg {}) (declare false pg {}).2.2 pg

theorem eq_types_zOk : ∀ ci ∈ blockInfos eqDecl false, ci.type.zOk quotLiftName = true := by
  intro ci hci
  have h := List.mem_map_of_mem (f := ConstInfo.type) hci
  rw [eq_types] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h <;> rw [h] <;>
    simp [canonicalEqType, canonicalEqReflType, eqRecType, eqMotiveTy, eqMinorTy, Expr.zOk,
      Expr.isConstAt, eqName, eqReflName, quotLiftName]

theorem eq_eqns_zOk : ∀ df ∈ blockEqns eqDecl false,
    df.lhs.zOk quotLiftName = true ∧ df.rhs.zOk quotLiftName = true ∧
      df.type.zOk quotLiftName = true := by
  rw [eq_eqns]
  intro df hdf
  simp only [List.mem_singleton] at hdf
  subst hdf
  simp [eqIotaEqn, eqMotiveTy, eqMinorTy, Expr.zOk, Expr.isConstAt, eqName, eqReflName, recName,
    quotLiftName]

/-- `Quot.lift` occurs in no record of `Eq`'s environment, nor in the literals' expansions. -/
theorem zOkEnv_eqEnvI : ZOkEnv quotLiftName eqEnvI where
  decl {c ci} h := by
    rintro rfl
    rw [eqEnvI_lookup_quot isQuotFamily_lift] at h
    cases h
  type {c ci} h := by
    rcases Env.lookup_foldl_extend (E := Env.empty) h with ⟨hm, -⟩ | h
    · exact eq_types_zOk ci hm
    · cases h
  value {c ci v} h hv := by
    rcases Env.lookup_foldl_extend (E := Env.empty) h with ⟨hm, -⟩ | h
    · rw [blockInfos_noDelta eqDecl false ci hm] at hv; cases hv
    · cases h
  natLit n := by
    cases n <;> simp [natLitToConstructor, Expr.zOk, quotLiftName, natZeroName, natSuccName, natName]
  strLit s := by
    have h : ∀ cs : List Char, (charListToConstructor cs).zOk quotLiftName = true := by
      intro cs
      induction cs with
      | nil => simp [charListToConstructor, Expr.zOk, quotLiftName, listNilName, charName]
      | cons c cs ih =>
        simp only [charListToConstructor, List.foldr_cons] at ih ⊢
        simp only [Expr.zOk, ih, Bool.and_true]
        simp [quotLiftName, listConsName, charName, charOfNatName]
    simp only [strLitToConstructor, Expr.zOk, h, Bool.and_true]
    simp [quotLiftName, stringOfListName, stringName]

/-- **Before the declaration the quotient does not compute**: in `Eq`'s environment,
`Quot.lift α r β f h (Quot.mk α r a) ≡ f a` holds at no type, with or without the extensions, at
any safety. -/
theorem quot_beta_not_before (ext : Bool) (pg : ProjGuardPolicy) (U : Nat)
    (safety : Lean.DefinitionSafety) (A : Expr) :
    ¬ TypedDefEq ext pg eqEnvI eqEqs U safety quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) A :=
  fun h => by
    have heqs : ∀ {df : Equation}, eqEqs df →
        df.lhs.zOk quotLiftName = true ∧ df.rhs.zOk quotLiftName = true ∧
          df.type.zOk quotLiftName = true := by
      rintro df (h | h)
      · exact h.elim
      · exact eq_eqns_zOk df h
    have := (zOk_of_typedDefEq zOkEnv_eqEnvI heqs h (by
      simp [quotCtx, quotTel, LocalDecl.zOk, Expr.zOk, Expr.isConstAt, eqName, quotLiftName])).1
    simp [quotLiftRedex, Expr.zOk, quotLiftName, quotMkName] at this

/-- **Before `Eq` no admission initializes the quotient**: the kernel refuses the quotient's
declaration before `Eq`. -/
theorem before_eq_refused (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) {E' : Env}
    {eqs' : Equation → Prop} (h : TypedDeclStep ext pg policy (Env.empty, fun _ => False) (E', eqs')) :
    E'.quotInit = false :=
  h.quotInit_of_not_eqInstalled (fun ⟨_, _, _, _, _, _, _, _, h, _⟩ => by cases h) rfl

theorem declaration_before_eq_refused (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    ¬ TypedDeclStep ext pg policy (Env.empty, fun _ => False)
      (Env.empty.addQuot, fun df => False ∨ df = quotEqn) :=
  fun h => Bool.noConfusion (before_eq_refused ext pg policy h)

/-- **A second declaration of the quotient changes nothing**: its premise that the quotient is not
initialized fails, so it is not an admission step; the environment and equations it would produce
are the ones already there, reached by the empty history, as the kernel's `add_quot` returns the
environment unchanged. -/
theorem second_declaration (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    env.quotInit = true ∧ env.addQuot = env ∧ (fun df => eqs df ∨ df = quotEqn) = eqs ∧
      TypedEnvExt ext pg policy (env, eqs) (env.addQuot, fun df => eqs df ∨ df = quotEqn) := by
  have h1 := (declare ext pg policy).2.2.addQuot_eq
  have h2 : (fun df => eqs df ∨ df = quotEqn) = eqs :=
    funext fun df => propext ⟨fun h => h.elim id (fun e => e ▸ Or.inr rfl), Or.inl⟩
  refine ⟨rfl, h1, h2, ?_⟩
  rw [h1, h2]
  exact .refl _

end QuotEnv

/-! ## The standard axioms under a whitelist -/

namespace StdAxioms

/-- Lean's `Iff`: `structure Iff (a b : Prop) : Prop where intro :: mp : a → b, mpr : b → a`. -/
def iffDecl : InductDecl where
  uvars := 0
  params := [.sort .zero, .sort .zero]
  types := [{ name := iffName, type := .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)),
              indices := [], level := .zero,
              ctors := [⟨iffIntroName, [.sort .zero, .sort .zero],
                [⟨.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 1), .zero, .nonrecursive⟩,
                 ⟨.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 3), .zero, .nonrecursive⟩],
                []⟩] }]

/-- An implication between propositions is a proposition. -/
theorem arrow_prop {env : VEnv} {Γ : List VExpr} {A B : VExpr}
    (hA : env.HasType 0 Γ A (.sort .zero)) (hB : env.HasType 0 (A :: Γ) B (.sort .zero)) :
    env.HasType 0 Γ (.forallE A B) (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero) ⟨trivial, trivial⟩ trivial
    VLevel.imax_zero) (.forallEDF hA hB)

theorem iffDecl_wf (venv : VEnv) : iffDecl.eraseV.WF venv := by
  simp only [iffDecl, InductDecl.eraseV, InductiveType.eraseV, Constructor.eraseV, Field.eraseV,
    FieldKind.eraseV, Expr.eraseV, List.map_cons, List.map_nil, Option.map]
  refine ⟨by simp [VInductDecl.norig],
    fun t ht => by simp [VInductDecl.norig] at ht,
    ⟨⟨_, prop_typed []⟩, ⟨_, prop_typed _⟩, trivial⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨trivial, rfl, trivial, ⟨_, .forallEDF (prop_typed []) (.forallEDF (prop_typed _)
      (prop_typed _))⟩⟩
  · intro envT hT dc hdc
    have hI : envT.constants iffName =
        some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩ :=
      VEnv.addConstList_mem hT (iffName, ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩)
        (by simp [VInductDecl.typeConstants, VInductDecl.norig])
    have hc : envT.HasType 0 [.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 1), .sort .zero,
        .sort .zero] (.const iffName [])
        (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
      .constDF (ls := []) (ls' := []) hI (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    subst hdc
    unfold VConstructor.WF
    have f1 : envT.HasType 0 [.sort .zero, .sort .zero] (.forallE (.bvar 1) (.bvar 1)) (.sort .zero) :=
      arrow_prop (.bvar (.succ .zero)) (.bvar (.succ .zero))
    have f2 : envT.HasType 0 [.forallE (.bvar 1) (.bvar 1), .sort .zero, .sort .zero]
        (.forallE (.bvar 1) (.bvar 3)) (.sort .zero) :=
      arrow_prop (.bvar (.succ .zero)) (.bvar (.succ (.succ (.succ .zero))))
    refine ⟨⟨⟨trivial, f1, Or.inl rfl, ⟨_, f1, rfl⟩⟩, ⟨trivial, f2, Or.inl rfl, ⟨_, f2, rfl⟩⟩,
      trivial⟩, trivial, fun _ h => by simp at h, ?_⟩
    exact ⟨⟨⟨_, prop_typed []⟩, ⟨_, prop_typed _⟩, trivial⟩,
      ⟨_, .forallEDF (prop_typed []) (.forallEDF (prop_typed _) (.forallEDF f1 (.forallEDF f2
        (.appDF (.appDF hc (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero)))))))⟩⟩

theorem iff_names : (blockInfos iffDecl false).map ConstInfo.name =
    [iffName, iffIntroName, recName iffName] := rfl

theorem iff_nodup : ((blockInfos iffDecl false).map ConstInfo.name).Nodup := by
  rw [iff_names]; simp [iffName, iffIntroName, recName]

/-- `Eq` and `Iff`. -/
def env : Env := (blockInfos iffDecl false).foldl Env.extend eqEnvI
def eqs : Equation → Prop := fun df => eqEqs df ∨ df ∈ blockEqns iffDecl false

theorem iff_fresh : ∀ ci ∈ blockInfos iffDecl false, eqEnvI.lookup ci.name = none := by
  intro ci hci
  have hn : ci.name ∈ [iffName, iffIntroName, recName iffName] := by
    rw [← iff_names]; exact List.mem_map_of_mem hci
  rw [eqEnvI, Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [eq_names]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with h | h | h <;> rw [h] <;> simp [eqName, eqReflName, iffName, iffIntroName, recName]

/-- `Eq`'s environment erases to lean4lean's `Eq`, and `Iff` declared there is the erasure of
`env`. -/
theorem erasure : ∃ venv, IsErasure env eqs .safe venv := by
  obtain ⟨venvE, haddE⟩ := addInduct_isSome (venv := VEnv.empty) (decl := eqDecl.eraseV)
    (by rw [← blockInfos_names_ofV _ false]; exact eq_nodup) (fun _ _ => rfl)
  have heE : IsErasure eqEnvI eqEqs (if false then .unsafe else .safe) venvE :=
    IsErasure.addInductive (E := Env.empty) (eqs := fun _ => False) (isUnsafe := false)
      (vdecl := eqDecl.eraseV) (IsErasure.empty _) (fun _ _ => rfl) (eqDecl_wf _) haddE
  obtain ⟨venvI, haddI⟩ := addInduct_isSome (venv := venvE) (decl := iffDecl.eraseV)
    (by rw [← blockInfos_names_ofV _ false]; exact iff_nodup)
    (fun c hc => by
      obtain ⟨ci, hci, hname, -⟩ := blockInfos_cover_ofV iffDecl.eraseV false c hc
      rw [← hname]
      exact heE.constants_none (iff_fresh ci hci))
  exact ⟨venvI, IsErasure.addInductive (isUnsafe := false) (vdecl := iffDecl.eraseV) heE iff_fresh
    (iffDecl_wf _) haddI⟩

/-- **`Iff` is admitted after `Eq`.** -/
theorem admit_iff (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (eqEnvI, eqEqs) (env, eqs) := by
  obtain ⟨venvE, haddE⟩ := addInduct_isSome (venv := VEnv.empty) (decl := eqDecl.eraseV)
    (by rw [← blockInfos_names_ofV _ false]; exact eq_nodup) (fun _ _ => rfl)
  have heE : IsErasure eqEnvI eqEqs (if false then .unsafe else .safe) venvE :=
    IsErasure.addInductive (E := Env.empty) (eqs := fun _ => False) (isUnsafe := false)
      (vdecl := eqDecl.eraseV) (IsErasure.empty _) (fun _ _ => rfl) (eqDecl_wf _) haddE
  refine admit_of_erasure heE iffDecl iffDecl.eraseV rfl (iffDecl_wf _) iff_nodup
    (fun n hn => ?_) iff_fresh (.ordinary rfl rfl (by decide +kernel))
  rw [iff_names] at hn
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with h | h | h <;>
    simp [h, iffName, iffIntroName, recName, isQuotFamily, quotName, quotMkName, quotLiftName,
      quotIndName]

/-- `Iff`'s record is a structure's: one constructor, no indices, not recursive. -/
theorem env_lookup_iff : env.lookup iffName =
    some (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := eqEnvI) iff_nodup
    (ci := typeInfo iffDecl false (iffDecl.types.head (by simp [iffDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  simp [typeInfo, iffDecl, isRecB, isReflexiveB, writtenReflexive,
    writtenFunction, InductDecl.isRec, InductDecl.ctors,
    InductDecl.typeNames, InductDecl.norig, InductDecl.recFields, InductDecl.nparams,
    InductDecl.ntypes, Expr.mentions, canonicalIffType, iffName]

/-- `Iff.intro`'s record: of index `0`, with two parameters and two fields. -/
theorem env_lookup_intro : env.lookup iffIntroName =
    some (.ctorInfo iffIntroName 0 canonicalIffIntroType iffName 0 2 2 false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := eqEnvI) iff_nodup
    (ci := ctorInfo iffDecl false 0 ⟨iffIntroName, [.sort .zero, .sort .zero],
      [⟨.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 1), .zero, .nonrecursive⟩,
       ⟨.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 3), .zero, .nonrecursive⟩], []⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Constructor => ctorInfo iffDecl false p.1 p.2)
      (a := (0, ⟨iffIntroName, [.sort .zero, .sort .zero],
        [⟨.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 1), .zero, .nonrecursive⟩,
         ⟨.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 3), .zero, .nonrecursive⟩], []⟩))
      (by simp [iffDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
  simp [ctorInfo, ctorIdx, nameEqB_iff, List.findIdx_cons,
    iffDecl, InductDecl.ctorType, InductDecl.typeName,
    InductDecl.nparams, canonicalIffIntroType, Expr.forallTel, Expr.appN,
    Expr.bvarsFrom, VLevel.params]

theorem env_lookup_propext : env.lookup propextName = none := by
  rw [env, Env.lookup_foldl_extend_of_not_mem, eqEnvI, Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [eq_names]; simp [propextName, eqName, eqReflName, recName]
  · rw [iff_names]; simp [propextName, iffName, iffIntroName, recName]

/-- **The admitted `Iff` is installed** as the whitelist asks. -/
theorem iffInstalled : IffInstalled env := ⟨env_lookup_iff, env_lookup_intro⟩

theorem eqInstalled : EqInstalled env :=
  eqEnvI_installed.mono (Env.LE.foldl_extend iff_fresh iff_nodup)

/-- `propext`, erased. -/
def propextV : VExpr :=
  .forallE (.sort .zero) (.forallE (.sort .zero)
    (.forallE (.app (.app (.const ``Iff []) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.const ``Eq [.succ .zero]) (.sort .zero)) (.bvar 2)) (.bvar 1))))

theorem env_lookup_eq : env.lookup eqName =
    some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) :=
  (Env.LE.foldl_extend iff_fresh iff_nodup).lookup eqEnvI_lookup_eq

/-- **`propext`'s canonical type is typed** after `Eq` and `Iff`, at a sort. -/
theorem propext_typed (pg : ProjGuardPolicy) :
    ∃ u, TypedHasType false pg env eqs 0 .safe [] canonicalPropextType (.sort u) := by
  obtain ⟨venv, hord, hsim, hback⟩ := erasure
  have hEq : venv.constants ``Eq = some eqConst :=
    hsim.const_eq env_lookup_eq ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ toV_canonicalEqType rfl
  have hIff : venv.constants ``Iff =
      some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩ :=
    hsim.const_eq env_lookup_iff ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl rfl
  have hv : ∃ u, venv.HasType 0 [] propextV (.sort u) := ⟨_, by type_tac⟩
  obtain ⟨u, hv⟩ := hv
  exact ⟨u, (typedDefEq_core_iff (pg := pg) (U := 0) (Γ := []) (e₁ := propextV) (e₂ := propextV)
    (A := .sort u) hord hsim hback).mpr hv⟩

/-- **`propext` with its canonical type is admitted** under the whitelist of the standard axioms,
after `Eq` and `Iff`. -/
theorem admit_propext (ext : Bool) (pg : ProjGuardPolicy) :
    TypedDeclStep ext pg .standard (env, eqs)
      (env.extend (.axiomInfo propextName 0 canonicalPropextType false), eqs) := by
  obtain ⟨u, hty⟩ := propext_typed pg
  refine .addAxiom propextName 0 canonicalPropextType false u env_lookup_propext
    ⟨by simp [isQuotFamily, propextName, quotName, quotMkName, quotLiftName, quotIndName],
      fun h => (nomatch h), by simp [AxiomPolicy.standard]⟩
    (fun _ => ⟨fun _ => ⟨rfl, rfl, eqInstalled, iffInstalled⟩,
      fun h => absurd h (by simp [propextName, choiceName]),
      fun h => absurd h (by simp [propextName, quotSoundName])⟩) (by decide) ?_
  cases ext
  · exact hty
  · exact TypedDefEq.toExt hty

/-- **`propext : False` is not admitted** under the whitelist of the standard axioms. -/
theorem propext_false_refused (ext : Bool) (pg : ProjGuardPolicy) {E' : Env}
    {eqs' : Equation → Prop} (h : TypedDeclStep ext pg .standard (env, eqs) (E', eqs')) :
    E'.lookup propextName ≠ some (.axiomInfo propextName 0 falseExpr false) :=
  negative_control_forged_propext_std ext pg env_lookup_propext h

end StdAxioms

/-! ## A block after a definition with no lean4lean erasure -/

section Unerasable

variable (pg : ProjGuardPolicy) (policy : AxiomPolicy)

/-- `def letType : Type := let x : Type := Prop; x`. -/
def letDefInfo : ConstInfo :=
  .defnInfo `letType 0 (.sort (.succ .zero)) (.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0))
    .safe

def letEnv : Env := Env.empty.extend letDefInfo

/-- **A definition whose value is a `let` is admitted**, with the extensions. -/
theorem admit_let_def :
    TypedDeclStep true pg policy (Env.empty, fun _ => False) (letEnv, fun _ => False) :=
  .addDef `letType 0 (.sort (.succ .zero)) (.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0))
    .safe (.succ (.succ .zero)) rfl
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    (fun h => nomatch h) (fun h => nomatch h) succ_zero_wf ⟨succ_zero_wf, trivial, trivial⟩
    (.sortDF succ_zero_wf succ_zero_wf succ_zero_equiv)
    (.letDF rfl (.sortDF succ_zero_wf succ_zero_wf succ_zero_equiv)
      (.sortDF (by decide) (by decide) rfl) (.bvar .zeroL))

/-- The environment with `letType` has no lean4lean erasure. -/
theorem letEnv_unerasable (venv : VEnv) : ¬ EnvSim letEnv (fun _ => False) .safe venv :=
  no_envSim_of_unerasable (c := `letType) (ci := letDefInfo) (Env.lookup_extend_self _ _)
    ⟨(fun h => by cases h), fun h => by cases h⟩ rfl rfl

theorem letEnv_lookup {n : Name} (hn : n ≠ `letType) : letEnv.lookup n = none :=
  Env.lookup_extend_ne Env.empty letDefInfo hn

/-- **`Bool` is admitted after `letType`**, its block check taken over the specification's
judgment in an environment that has no lean4lean erasure. -/
theorem let_then_bool :
    TypedEnvExt true pg policy (Env.empty, fun _ => False)
      ((blockInfos boolDecl false).foldl Env.extend letEnv,
        fun df => (fun _ => False) df ∨ df ∈ blockEqns boolDecl false) :=
  .step (.step (.refl _) (admit_let_def pg policy))
    (.addInductive false boolDecl (fun h => nomatch h) bool_notQuot
      (bool_fresh fun n hn => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> exact letEnv_lookup (by simp [recName]))
      (by rw [twoCtor_names]; exact bool_names_nodup)
      (twoCtorDecl_typedWF true pg letEnv (fun _ => False) _ _ _ false) (.ordinary rfl rfl (by decide +kernel)))

/-- `Nat.zero`'s record, as `Nat` installs it. -/
theorem natEnvI_lookup_zero : natEnvI.lookup natZeroName =
    some (.ctorInfo natZeroName 0 (.const natName []) natName 0 0 0 false) := by
  refine (Env.lookup_foldl_extend_of_mem (E := Env.empty) nat_nodup
    (ci := ctorInfo natDecl false 0 ⟨natZeroName, [], [], []⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Constructor => ctorInfo natDecl false p.1 p.2)
        (a := (0, ⟨natZeroName, [], [], []⟩))
        (by simp [natDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
  simp [ctorInfo, ctorIdx, nameEqB_iff, List.findIdx_cons,
    natDecl, InductDecl.ctorType, InductDecl.typeName,
    InductDecl.nparams, VLevel.params]

/-- **The literal `0` has type `Nat`** once `Nat` is admitted. -/
theorem zero_lit_typed :
    TypedHasType true pg natEnvI natEqs 0 .safe [] (.lit (.natVal 0)) (.const natName []) := by
  have h0 : TypedHasType true pg natEnvI natEqs 0 .safe [] (natLitToConstructor 0)
      (.const natName []) :=
    DeclaredAs.typed ⟨_, natEnvI_lookup_zero, allowed_ctor, rfl, rfl⟩ (fun _ h => nomatch h)
  have h := TypedDefEq.natLitDF rfl natEnvI_lookup h0
  exact .trans h (.symm h)

/-- `def zero : Nat := 0`, by the literal `0`. -/
def zeroDefInfo : ConstInfo := .defnInfo `zero 0 (.const natName []) (.lit (.natVal 0)) .safe

def zeroEnv : Env := natEnvI.extend zeroDefInfo

theorem natEnvI_fresh_zero : natEnvI.lookup `zero = none := by
  rw [natEnvI, Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [nat_names]; simp [natName, natZeroName, natSuccName, recName]

/-- **A definition whose value is a literal is admitted** after `Nat`, with the extensions. -/
theorem admit_lit_def : TypedDeclStep true pg policy (natEnvI, natEqs) (zeroEnv, natEqs) :=
  .addDef `zero 0 (.const natName []) (.lit (.natVal 0)) .safe (.succ .zero) natEnvI_fresh_zero
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    (fun h => nomatch h) (fun h => nomatch h) (fun _ h => nomatch h) trivial
    (DeclaredAs.typed ⟨_, natEnvI_lookup, ⟨(fun h => by cases h), fun h => by cases h⟩, rfl, rfl⟩
      succ_zero_wf)
    (zero_lit_typed pg)

/-- The environment with `zero` has no lean4lean erasure. -/
theorem zeroEnv_unerasable (venv : VEnv) : ¬ EnvSim zeroEnv natEqs .safe venv :=
  no_envSim_of_unerasable (c := `zero) (ci := zeroDefInfo) (Env.lookup_extend_self _ _)
    ⟨(fun h => by cases h), fun h => by cases h⟩ rfl rfl

theorem zeroEnv_lookup {n : Name} (h1 : n ≠ `zero)
    (h2 : n ∉ [natName, natZeroName, natSuccName, recName natName]) : zeroEnv.lookup n = none := by
  rw [zeroEnv, Env.lookup_extend_ne natEnvI zeroDefInfo h1, natEnvI,
    Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [nat_names]; exact h2

/-- **`Bool` is admitted after `zero`**, its block check taken over the specification's judgment
in an environment that has no lean4lean erasure. -/
theorem lit_then_bool :
    TypedEnvExt true pg policy (Env.empty, fun _ => False)
      ((blockInfos boolDecl false).foldl Env.extend zeroEnv,
        fun df => natEqs df ∨ df ∈ blockEqns boolDecl false) :=
  .step (.step (.step (.refl _) (admit_nat true pg policy)) (admit_lit_def pg policy))
    (.addInductive false boolDecl (fun h => nomatch h) bool_notQuot
      (bool_fresh fun n hn => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;>
          exact zeroEnv_lookup (by simp [recName]) (by simp [natName, natZeroName, natSuccName,
            recName]))
      (by rw [twoCtor_names]; exact bool_names_nodup)
      (twoCtorDecl_typedWF true pg zeroEnv natEqs _ _ _ false) (.ordinary rfl rfl (by decide +kernel)))

/-- `Bool`'s record, after `Pt`. -/
theorem ptEnv_lookup_Bool : ptEnv.lookup `Bool =
    some (.inductInfo `Bool 0 (.sort (.succ .zero)) 0 0 0 [`Bool] [`Bool.false, `Bool.true]
      false false false) := by
  have e : ptEnv.lookup `Bool = boolEnv.lookup `Bool :=
    Env.lookup_foldl_extend_of_not_mem (by rw [pt_names]; simp [recName])
  rw [e, boolEnv_lookup_Bool]

theorem ptEnv_lookup_none {n : Name} (h1 : n ∉ [`Pt, `Pt.mk, recName `Pt])
    (h2 : n ∉ [`Bool, `Bool.false, `Bool.true, recName `Bool]) : ptEnv.lookup n = none := by
  have e1 : ptEnv.lookup n = boolEnv.lookup n :=
    Env.lookup_foldl_extend_of_not_mem (by rw [pt_names]; exact h1)
  have e2 : boolEnv.lookup n = Env.empty.lookup n :=
    Env.lookup_foldl_extend_of_not_mem (by rw [twoCtor_names]; exact h2)
  rw [e1, e2]
  rfl

/-- `Pt` is a type after `Pt`, in every context. -/
theorem pt_typed {Γ : List LocalDecl} :
    TypedHasType true pg ptEnv ptEqs 0 .safe Γ (.const `Pt []) (.sort (.succ .zero)) :=
  .constDF (ls := []) (ls' := []) ptEnv_lookup_Pt ⟨(fun h => by cases h), fun h => by cases h⟩
    succ_zero_wf (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil

/-- `Bool` is a type after `Pt`, in every context. -/
theorem bool_typed_pt {Γ : List LocalDecl} :
    TypedHasType true pg ptEnv ptEqs 0 .safe Γ (.const `Bool []) (.sort (.succ .zero)) :=
  .constDF (ls := []) (ls' := []) ptEnv_lookup_Bool ⟨(fun h => by cases h), fun h => by cases h⟩
    succ_zero_wf (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil

/-- **`p.1 : Bool` for `p : Pt`**, derived with `projDF` from `Pt`'s records. -/
theorem ptx_body_typed :
    TypedHasType true pg ptEnv ptEqs 0 .safe [.cdecl (.const `Pt [])] (.proj `Pt 0 (.bvar 0))
      (.const `Bool []) :=
  TypedDefEq.projLiteral (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.const `Bool []]) (BC := .const `Pt [])
    (fieldLvl := .succ .zero) (rTys := [.forallE (.const `Bool []) (.const `Pt [])])
    (stepDoms := []) (stepBodies := []) (finalBody := .const `Pt [])
    rfl ptEnv_lookup_Pt ptEnv_lookup_mk rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ h => by cases h) (by decide) (pt_typed pg) (.bvar .zeroC) rfl rfl rfl rfl
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl (bool_typed_pt pg)
    (Or.inl (ProjControl.succ_zero_allowed pg))

/-- `def ptx : Pt → Bool := fun p => p.1`, by a projection. -/
def ptxInfo : ConstInfo :=
  .defnInfo `ptx 0 (.forallE (.const `Pt []) (.const `Bool []))
    (.lam (.const `Pt []) (.proj `Pt 0 (.bvar 0))) .safe

def ptxEnv : Env := ptEnv.extend ptxInfo

/-- **A definition whose value is a projection is admitted** after `Bool` and `Pt`, with the
extensions. -/
theorem admit_ptx : TypedDeclStep true pg policy (ptEnv, ptEqs) (ptxEnv, ptEqs) :=
  .addDef `ptx 0 (.forallE (.const `Pt []) (.const `Bool []))
    (.lam (.const `Pt []) (.proj `Pt 0 (.bvar 0))) .safe (.imax (.succ .zero) (.succ .zero))
    (ptEnv_lookup_none (by simp [recName]) (by simp [recName]))
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    (fun h => nomatch h) (fun h => nomatch h) (by decide) (by decide)
    (.forallEDF (pt_typed pg) (bool_typed_pt pg))
    (.lamDF (pt_typed pg) (ptx_body_typed pg))

/-- The environment with `ptx` has no lean4lean erasure. -/
theorem ptxEnv_unerasable (venv : VEnv) : ¬ EnvSim ptxEnv ptEqs .safe venv :=
  no_envSim_of_unerasable (c := `ptx) (ci := ptxInfo) (Env.lookup_extend_self _ _)
    ⟨(fun h => by cases h), fun h => by cases h⟩ rfl rfl

theorem two_names_notQuot : ∀ n ∈ [`Two, `Two.a, `Two.b, recName `Two], isQuotFamily n = false := by
  simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

theorem ptxEnv_lookup_none {n : Name} (h0 : n ≠ `ptx) (h1 : n ∉ [`Pt, `Pt.mk, recName `Pt])
    (h2 : n ∉ [`Bool, `Bool.false, `Bool.true, recName `Bool]) : ptxEnv.lookup n = none := by
  rw [ptxEnv, Env.lookup_extend_ne ptEnv ptxInfo h0]
  exact ptEnv_lookup_none h1 h2

/-- **A block is admitted after `ptx`**: `inductive Two | a | b`, its block check taken over the
specification's judgment in an environment that has no lean4lean erasure. -/
theorem proj_then_block :
    TypedEnvExt true pg policy (Env.empty, fun _ => False)
      ((blockInfos (twoCtorDecl `Two `Two.a `Two.b) false).foldl Env.extend ptxEnv,
        fun df => ptEqs df ∨ df ∈ blockEqns (twoCtorDecl `Two `Two.a `Two.b) false) :=
  .step (.step (.step (.step (.refl _) (admit_bool true pg policy)) (admit_pt true pg policy))
      (admit_ptx pg policy))
    (.addInductive false (twoCtorDecl `Two `Two.a `Two.b) (fun h => nomatch h)
      (fun ci hci => two_names_notQuot _ (by
        rw [← twoCtor_names _ _ _ false]; exact List.mem_map_of_mem hci))
      (fun ci hci => by
        have hm : ci.name ∈ [`Two, `Two.a, `Two.b, recName `Two] := by
          rw [← twoCtor_names _ _ _ false]; exact List.mem_map_of_mem hci
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with h | h | h | h <;> rw [h] <;>
          exact ptxEnv_lookup_none (by simp [recName]) (by simp [recName]) (by simp [recName]))
      (by rw [twoCtor_names]; simp [recName])
      (twoCtorDecl_typedWF true pg ptxEnv ptEqs _ _ _ false) (.ordinary rfl rfl (by decide +kernel)))

end Unerasable

end Mettapedia.Languages.Lean.Spec
