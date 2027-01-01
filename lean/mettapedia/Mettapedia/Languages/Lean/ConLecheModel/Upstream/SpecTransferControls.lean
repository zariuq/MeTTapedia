module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.SpecTransfer
public import Mettapedia.Languages.Lean.ConLecheModel.CheckedHistory
public import Mettapedia.Languages.Lean.ConLecheModel.EqKernelControls
public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.FieldLawConLeche
public import Mettapedia.Languages.Lean.ConLecheModel.ProjSoundness

/-!
# Controls for the transfer from con-leche

* The premise of `specModel_of_upstream` is met: con-leche's verified check accepts the empty
  stream, as the kernel computes (`empty_accepted`), so the theorem applies to it
  (`empty_specModel`).
* The standard prelude is admitted (`CheckedHistory.standard_checked`), every declaration of its
  translation passes the conditions con-leche's check sets on names (`ConLeche.basisNamesOk`:
  `stdPrelude_basisNamesOk`; its `Eq` block is con-leche's pinned one), and the hole names none of
  its records (`stdPrelude_noHole`). Given con-leche's acceptance of its translation, it has a
  model in the set semantics, and no closed term of the core proves `False` over it
  (`stdPrelude_specModel_of_upstream`, `stdPrelude_specConsistent_of_upstream`). The acceptance
  itself is a run of con-leche's checker: the kernel does not evaluate the checker's `partial`
  functions, so no theorem here states it.
* The premise that the hole names no record does not follow from admission: the checker admits a
  definition under every name outside the quotient's family (`checkDecls_defn_any_name`).
  (con-leche refuses such a stream itself: a declaration other than an axiom may not take the
  hole's name.)
* con-leche's basis pins Lean's own `Eq`: its translation passes `ConLeche.basisNamesOk`, while
  the translations of the kernel-admitted variants with a renamed constructor, with a diagonal
  constructor over one parameter and with three indices fail it (`eq_basis_pins`;
  `renamedEq_positive`, `diagEq_positive`, `indexEq_positive` admit them).
* A model is a real condition. Over the environment with axioms `T : Type` and `t : T`, the reading
  with every constant `T`'s universe of propositions and `t` the empty proposition's proof is a
  model (`twoAxiom_model`), while con-leche's empty reading, every constant `∅`, is none
  (`emptyReading_not_model`): it makes `T` empty. An environment with an axiom proving `False` has
  no model at all (`no_model_of_false_axiom`).
* A string literal reaches con-leche as the specification expands it (`strLitDF`'s right side,
  `String.ofList` of `Char.ofNat` codes: `strLit_translated_as_expansion`), and both readings of
  it agree (`strLit_readings_agree`). con-leche never reads a string-literal node
  (`strLit_not_literal_node`): it would read one through `String.ofByteArray` and the literal's
  UTF-8 bytes, a constant other than the specification's `String.ofList`
  (`stringOfByteArray_ne_ofList`).
* The constructor-field and projection typing laws transfer too, with the points constructed: the
  empty history has a model with them (`empty_laws`), and the standard prelude, given con-leche's
  acceptance of its translation, has a model with the whole laws (`stdPrelude_laws_of_upstream`):
  its families
  without indices, `Iff` and `Nonempty`, by con-leche's projection tables, and its indexed
  single-constructor family, `Eq`, has a constructor without fields
  (`stdPrelude_indexedFieldless`, the kernel computing it over the prelude's records:
  `stdRecords_indexedFieldless`).
* Every model of the standard prelude, con-leche's or not, has its points constructed
  (`stdPrelude_pointConstructed`).
* The law's projection guard cannot be dropped: in every model of the standard prelude, the law
  without it fails at `Nonempty`, a proposition whose field is not a proof
  (`stdPrelude_unguarded_fails`). `Nonempty.intro` applied to two different propositions gives
  members of one proposition, both the point, so no reading of the field returns both. The guard
  at that use refuses the field (`nonempty_use_refused`): the structure's sort, `Prop` instantiated
  at `u := 1`, is zero, and the field's, `1`, is not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.ConLecheModel

universe u

/-! ## The theorem applies -/

/-- **con-leche's verified check accepts the empty stream**, as the kernel computes. -/
theorem empty_accepted : (ConLeche.Cached.checkDecls .verified [] 0 (decls [])).isOk := by
  decide +kernel

/-- **The empty history has a model** in the set semantics, from con-leche's main theorem. -/
theorem empty_specModel (V : Type u) [ConLeche.SetTheory V] :
    ∃ M : SModel V, M.Models (admitted []).1 (admitted []).2 .safe ∧
      EnvClosed (admitted []).1 (admitted []).2 :=
  specModel_of_upstream (pg := .semEqZero) (fuel := 0) rfl (fun _ h => nomatch h) empty_accepted

/-- **The standard prelude meets con-leche's basis conditions**: every declaration of its
translation passes `ConLeche.basisNamesOk`; its `Eq` block is the pinned one. -/
theorem stdPrelude_basisNamesOk :
    (CheckDeclControls.stdPrelude.flatMap decl).all ConLeche.basisNamesOk = true := by
  decide +kernel

/-- The hole names no record of the standard prelude. -/
theorem stdPrelude_noHole :
    ∀ d ∈ CheckDeclControls.stdPrelude, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name) := by
  decide +kernel

/-- **The standard prelude has a model in the set semantics**, given con-leche's verified
acceptance of its translation. -/
theorem stdPrelude_specModel_of_upstream (V : Type u) [ConLeche.SetTheory V] (pg : ProjGuardPolicy)
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize
      (decls CheckDeclControls.stdPrelude)).isOk) :
    ∃ M : SModel V, M.Models (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 .safe ∧
        EnvClosed (admitted CheckDeclControls.stdPrelude).1
          (admitted CheckDeclControls.stdPrelude).2 :=
  specModel_of_upstream (CheckedHistory.standard_checked pg) stdPrelude_noHole accepted

/-- **No closed term of the core proves `False` over the standard prelude**, with ω inaccessible
cardinals, given con-leche's verified acceptance of its translation. -/
theorem stdPrelude_specConsistent_of_upstream (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy)
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize
      (decls CheckDeclControls.stdPrelude)).isOk) (U : Nat) :
    ¬ ∃ e, TypedHasType false pg (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 U .safe [] e falseExpr :=
  specConsistent_of_upstream hω (CheckedHistory.standard_checked pg) stdPrelude_noHole accepted U

/-- **The checker admits a definition under every name outside the quotient's family**, so it
does not refuse con-leche's hole as a name: the premise of `specModel_of_upstream` that the hole
names no record does not follow from the checker's admission. (con-leche refuses such a stream
itself: a declaration other than an axiom may not take the hole's name.) -/
theorem checkDecls_defn_any_name (pg : ProjGuardPolicy) (n : Lean.Name)
    (hq : isQuotFamily n = false) :
    Check.checkDecls false pg .standard 4 [] false []
      [.defnDecl n 0 (.sort (.succ .zero)) (.sort .zero) .safe] = true := by
  have hq' : Check.quotNameB n = false := (Check.isQuotFamily_eq n) ▸ hq
  have hl : (Check.envOf [] false).lookup n = none := rfl
  simp only [Check.checkDecls, Check.checkDecl, Check.Decl.parametersB, hl, hq',
    Option.isNone_none, Bool.not_false, Bool.true_and, Bool.and_true, reduceCtorEq, ite_false]
  cases pg <;> decide +kernel

/-- **con-leche's basis pins Lean's own `Eq`**: the translation of `Eq` as Lean declares it passes
`ConLeche.basisNamesOk`, and the translations of the kernel-admitted variants with a renamed
constructor, a diagonal constructor over one parameter, and three indices fail it. -/
theorem eq_basis_pins :
    (decl (.inductDecl false eqDecl)).all ConLeche.basisNamesOk = true ∧
      (decl (.inductDecl false renamedEqDecl)).all ConLeche.basisNamesOk = false ∧
      (decl (.inductDecl false diagEqDecl)).all ConLeche.basisNamesOk = false ∧
      (decl (.inductDecl false indexEqDecl)).all ConLeche.basisNamesOk = false := by
  decide +kernel

/-! ## A model is a condition -/

/-- The environment with the axioms `T : Type` and `t : T`. -/
def twoAxiomEnv : Spec.Env :=
  (Spec.Env.empty.extend (.axiomInfo `T 0 (.sort (.succ .zero)) false)).extend
    (.axiomInfo `t 0 (.const `T []) false)

theorem twoAxiomEnv_lookup (c : Lean.Name) : twoAxiomEnv.lookup c =
    if c = `t then some (.axiomInfo `t 0 (.const `T []) false)
    else if c = `T then some (.axiomInfo `T 0 (.sort (.succ .zero)) false) else none := rfl

theorem twoAxiomEnv_t : twoAxiomEnv.lookup `t = some (.axiomInfo `t 0 (.const `T []) false) :=
  Spec.Env.lookup_extend_self _ _

/-- The reading with `T` the universe of propositions and every other constant the empty
proposition's proof. -/
noncomputable def twoAxiomModel (V : Type u) [ConLeche.SetTheory V] : SModel V where
  const c _ := if c = `T then univ 0 else ConLeche.SetTheory.empty
  proj _ _ x := x

/-- **Positive control: the environment `T : Type`, `t : T` has a model.** -/
theorem twoAxiom_model (V : Type u) [ConLeche.SetTheory V] :
    (twoAxiomModel V).Models twoAxiomEnv (fun _ => False) .safe where
  const {c ci} hc _ ns hns := by
    rw [twoAxiomEnv_lookup] at hc
    split_ifs at hc with h1 h2
    · cases hc
      subst h1
      refine ⟨trivial, ?_, ?_⟩
      · show IsTy (if (`T : Lean.Name) = `T then univ 0 else ConLeche.SetTheory.empty)
        rw [ite_eq_left rfl]
        exact IsTy_univ 0
      · show (if (`t : Lean.Name) = `T then univ 0 else ConLeche.SetTheory.empty) ∈ˢ
          (if (`T : Lean.Name) = `T then univ 0 else ConLeche.SetTheory.empty)
        rw [ite_eq_right (by simp), ite_eq_left rfl]
        exact empty_mem_univ 0
    · cases hc
      subst h2
      refine ⟨trivial, IsTy_univ _, ?_⟩
      show (if (`T : Lean.Name) = `T then univ 0 else ConLeche.SetTheory.empty) ∈ˢ
        (univ (VLevel.eval ns (.succ .zero)) : V)
      rw [ite_eq_left rfl]
      exact univ_mem_univ 0
  delta {c ci val} hc _ hv := by
    rw [twoAxiomEnv_lookup] at hc
    split_ifs at hc <;> cases hc <;> cases hv
  eqn h := h.elim

/-- con-leche's empty reading: every constant `∅`. -/
noncomputable def emptyReading (V : Type u) [ConLeche.SetTheory V] : ConLeche.Name → List Nat → V :=
  fun _ _ => ConLeche.SetTheory.empty

/-- **Negative control: con-leche's empty reading models no environment with `t : T`**: it makes
`T` empty. -/
theorem emptyReading_not_model (V : Type u) [ConLeche.SetTheory V] :
    ¬ (toSModel (emptyReading V)).Models twoAxiomEnv (fun _ => False) .safe := fun hM => by
  obtain ⟨-, -, hm⟩ := hM.const twoAxiomEnv_t ⟨(fun h => by cases h), (fun h => by cases h)⟩ [] rfl
  change _ ∈ˢ (ConLeche.SetTheory.empty : V) at hm
  exact not_mem_empty _ hm

/-- **Negative control: an environment with an axiom proving `False` has no model.** -/
theorem no_model_of_false_axiom (V : Type u) [ConLeche.SetTheory V] (M : SModel V) :
    ¬ M.Models (Spec.Env.empty.extend (.axiomInfo `bad 0 falseExpr false)) (fun _ => False) .safe :=
  fun hM => by
    obtain ⟨-, -, hm⟩ := hM.const (Spec.Env.lookup_extend_self _ _)
      ⟨(fun h => by cases h), (fun h => by cases h)⟩ [] rfl
    change _ ∈ˢ M.evalS [] [] falseExpr at hm
    rw [SModel.evalS_falseExpr] at hm
    exact not_mem_empty _ hm

/-! ## String literals -/

/-- **Positive control: con-leche checks a string literal as the specification expands it**: the
translation of `"ab"` is the translation of its expansion, `strLitDF`'s right side. -/
theorem strLit_translated_as_expansion (k : Nat) :
    exprAt k (.lit (.strVal "ab")) = exprAt k (strLitToConstructor "ab") :=
  (exprAt_strLitToConstructor k "ab").symm

/-- **Positive control: both readings of a string literal agree**, in every con-leche model. -/
theorem strLit_readings_agree {V : Type u} [ConLeche.SetTheory V]
    (model : ConLeche.Name → List Nat → V) (ns : List Nat) (σ : Nat → V) (ρ : List V) :
    ConLeche.Expr.eval model (assign ns.length ns) σ (env ρ) (expr (.lit (.strVal "ab"))) =
      (toSModel model).evalS ns ρ (.lit (.strVal "ab")) :=
  eval_expr_evalS model rfl σ _ ρ

/-- **Negative control: con-leche never reads a string-literal node**: the translation of a
string literal is an application. -/
theorem strLit_not_literal_node (k : Nat) (s : String) :
    exprAt k (.lit (.strVal s)) ≠ .lit (.strVal s) := by
  simp [exprAt, strExpr]

/-- **Negative control: a raw string-literal node would be read through another constant**:
con-leche reads one as `String.ofByteArray` of its UTF-8 bytes, not the specification's
`String.ofList` of its characters. -/
theorem stringOfByteArray_ne_ofList : ConLeche.stringOfByteArrayName ≠ name stringOfListName := by
  decide +kernel

/-! ## The constructor-field law -/

/-- **The empty history has a model with the whole projection laws**, from con-leche's
acceptance, as the kernel computes it. -/
theorem empty_laws (V : Type u) [ConLeche.SetTheory V] (pg : ProjGuardPolicy) :
    ∃ M : SModel V, M.Models (admitted []).1 (admitted []).2 .safe ∧
      EnvClosed (admitted []).1 (admitted []).2 ∧ ProjLaws M pg (admitted []).1 :=
  FieldLawConLeche.specModel_laws_of_upstream (fuel := 0) rfl (fun _ h => nomatch h)
    (fun _ _ h => nomatch h) (fun h _ _ => nomatch h) empty_accepted

/-- The records of the standard prelude. -/
def stdRecords : List ConstInfo := CheckDeclControls.stdPrelude.flatMap Check.Decl.infos

/-- **Every indexed single-constructor family of the standard prelude has a constructor without
fields**, over its records, as the kernel computes. -/
theorem stdRecords_indexedFieldless : stdRecords.all (fun ti => stdRecords.all fun ci =>
    match ti, ci with
    | .inductInfo _ _ _ _ nI _ _ [cn] _ _ _, .ctorInfo n _ _ _ _ _ nF _ =>
      !(nameEqB n cn && nI != 0) || nF == 0
    | _, _ => true) = true := by
  decide +kernel

theorem mem_stdRecords {n : Lean.Name} {ci : ConstInfo}
    (h : (admitted CheckDeclControls.stdPrelude).1.lookup n = some ci) : ci ∈ stdRecords := by
  rcases envs_lookup_mem h with h | ⟨d, hd, hci⟩
  · exact nomatch h
  · exact List.mem_flatMap.mpr ⟨d, hd, hci⟩

/-- **The indexed single-constructor family of the standard prelude has no field**: the premise
of `specModel_laws_of_upstream` holds there. -/
theorem stdPrelude_indexedFieldless {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Expr}
    {tn : Lean.Name} {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Expr} {nI nN : Nat}
    {allNms : List Lean.Name} {isRec isRefl uInd : Bool}
    (h1 : (admitted CheckDeclControls.stdPrelude).1.lookup tn =
      some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : (admitted CheckDeclControls.stdPrelude).1.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor))
    (hnI : nI ≠ 0) : nF = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp stdRecords_indexedFieldless _
    (mem_stdRecords h1)) _ (mem_stdRecords h2)
  have hn : nameEqB ctorNm ctorNm = true := nameEqB_iff.mpr rfl
  have hi : (nI != 0) = true := by simpa using hnI
  simp only [hn, hi, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

/-- **The structure of the standard prelude that is declared in `Prop` and has a field, `Nonempty`,
shows its sort**, as the kernel computes: the premise of `specModel_laws_of_upstream` under the
semantic policy holds there. -/
theorem stdPrelude_propStructuresWritten :
    FieldLawConLeche.PropStructuresWritten CheckDeclControls.stdPrelude := by
  intro D hD t ht hti _ _ _ _
  have h : (CheckDeclControls.stdPrelude.all fun d => match d with
      | .inductDecl false D => (D.types.take D.norig).all fun t =>
        !t.indices.isEmpty || (t.type.arity? D.nparams).isSome
      | _ => true) = true := by
    decide +kernel
  have hd : (D.types.take D.norig).all (fun t =>
      !t.indices.isEmpty || (t.type.arity? D.nparams).isSome) = true :=
    List.all_eq_true.mp h _ hD
  have hshown := List.all_eq_true.mp hd t ht
  rw [hti] at hshown
  simpa using hshown

/-- **Negative control: a structure declared in `Prop` with a field that does not show its sort does
not meet the premise**: its type is a constant, which may be defined to be `Prop`. -/
theorem hiddenProp_not_written :
    ¬ FieldLawConLeche.PropStructuresWritten [.inductDecl false
      ⟨0, [], [⟨`P, .const `MyProp [], [], .zero, [⟨`P.mk, [],
        [⟨.sort .zero, .sort .zero, .succ .zero, .nonrecursive⟩], []⟩], none⟩]⟩] := fun h => by
  have := h _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) rfl _ rfl
    (List.cons_ne_nil _ _) (VLevel.equiv_def.mpr fun _ => rfl)
  exact absurd this (by decide)

/-- **The standard prelude has a model in the set semantics with the whole projection laws**,
given con-leche's verified acceptance of its translation. -/
theorem stdPrelude_laws_of_upstream (V : Type u) [ConLeche.SetTheory V] (pg : ProjGuardPolicy)
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize
      (decls CheckDeclControls.stdPrelude)).isOk) :
    ∃ M : SModel V, M.Models (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 .safe ∧
        EnvClosed (admitted CheckDeclControls.stdPrelude).1
          (admitted CheckDeclControls.stdPrelude).2 ∧
        ProjLaws M pg (admitted CheckDeclControls.stdPrelude).1 :=
  FieldLawConLeche.specModel_laws_of_upstream (CheckedHistory.standard_checked pg)
    stdPrelude_noHole (fun _ => stdPrelude_propStructuresWritten) stdPrelude_indexedFieldless
    accepted

/-- **The standard prelude's model makes every judgment of the specification with its extensions
hold**, given con-leche's verified acceptance of its translation: the indexed premise of
`specModel_of_upstream_ext` holds there (`stdPrelude_indexedFieldless`). -/
theorem stdPrelude_model_ext (V : Type u) [ConLeche.SetTheory V] (pg : ProjGuardPolicy)
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize
      (decls CheckDeclControls.stdPrelude)).isOk) :
    ∃ M : SModel V, M.Models (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 .safe ∧
      ∀ {ext : Bool} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr},
        TypedDefEq ext pg (admitted CheckDeclControls.stdPrelude).1
          (admitted CheckDeclControls.stdPrelude).2 U .safe Γ e₁ e₂ A →
        ∀ ns : List Nat, M.Holds ns Γ e₁ e₂ A :=
  FieldLawConLeche.specModel_of_upstream_ext (CheckedHistory.standard_checked pg)
    stdPrelude_noHole (fun _ => stdPrelude_propStructuresWritten) stdPrelude_indexedFieldless
    accepted

/-- **The standard prelude proves no `False` with the extensions on**, given con-leche's verified
acceptance of its translation and ω strongly inaccessible cardinals. -/
theorem stdPrelude_consistent_ext (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy)
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize
      (decls CheckDeclControls.stdPrelude)).isOk) (ext : Bool) (U : Nat) :
    ¬ ∃ e, TypedHasType ext pg (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 U .safe [] e falseExpr :=
  FieldLawConLeche.specConsistent_of_upstream_ext hω (CheckedHistory.standard_checked pg)
    stdPrelude_noHole (fun _ => stdPrelude_propStructuresWritten) stdPrelude_indexedFieldless
    accepted ext U

/-- **Every model of the standard prelude has its points constructed**, with no reference to
con-leche: the structure-like families by `pointConstructedAt_of_admitted`, the indexed one,
`Eq`, having no field. -/
theorem stdPrelude_pointConstructed (V : Type u) [ConLeche.SetTheory V] (pg : ProjGuardPolicy)
    {M : SModel V} (hM : M.Models (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 .safe) :
    PointConstructed M (admitted CheckDeclControls.stdPrelude).1 :=
  ⟨pointConstructedAt_of_admitted (CheckedHistory.standard_checked pg) hM,
    pointConstructedAt_indexed_of_noFields stdPrelude_indexedFieldless⟩

/-- **The guard at the use refuses `Nonempty`'s field at `u := 1`**: the structure's sort, the
declared `Prop` instantiated, is zero, and the field's sort is `1`. -/
theorem nonempty_use_refused (pg : ProjGuardPolicy) :
    ¬ projFieldAllowed pg (VLevel.zero.inst [.succ .zero]) (.succ .zero) := by
  rintro (h | h)
  · exact not_equiv_zero_of_neverProp h (VLevel.equiv_def.mpr fun _ => rfl)
  · have := VLevel.equiv_def.mp h []
    simp [VLevel.eval] at this

/-- `Nonempty.intro`'s binders: `{α : Sort u} (val : α)`. -/
def nonemptyIntroTel : List Expr := [.sort (.param 0), .bvar 0]

/-- **The projection guard cannot be dropped**: in every model of the standard prelude, whatever
it reads a projection as, the law without the guard fails at `Nonempty`. At `u := 1`, with `α` the
universe of propositions, `Nonempty.intro` applied to `∅` and to `{pt}`, two different
propositions, gives members of the proposition `Nonempty α`, both the point; a reading of the
field would return both. -/
theorem stdPrelude_unguarded_fails {V : Type u} [ConLeche.SetTheory V] (M : SModel V)
    (hM : M.Models (admitted CheckDeclControls.stdPrelude).1
      (admitted CheckDeclControls.stdPrelude).2 .safe) :
    ¬ ∀ args : List V, ConLeche.SetTheory.Tower.FitsS (teleS M [1] nonemptyIntroTel []) args →
        M.proj nonemptyName 0 (appList (M.const nonemptyIntroName [1]) args) =
          args.getD 1 ConLeche.SetTheory.empty := by
  intro h
  obtain ⟨-, -, -, -, hfound⟩ := admitted_blocks (fun _ h => nomatch h)
    (CheckedHistory.standard_checked .semEqZero) false CheckDeclControls.nonemptyDecl
    (by simp [CheckDeclControls.stdPrelude])
  -- the family and its constructor are members of their types
  have hmT := typeInfo_mem_blockInfos (D := CheckDeclControls.nonemptyDecl)
    (j := 0) (by decide) rfl
  have hmC := ctorInfo_mem_blockInfos (D := CheckDeclControls.nonemptyDecl)
    (j := 0) (by decide) rfl rfl
  have hT : M.const nonemptyName [1] ∈ˢ piV (univ 1) (fun _ => (univ 0 : V)) :=
    (hM.const (hfound _ hmT) (Block.blockInfos_allowed _ _ _ hmT) [1] rfl).2.2
  have hC : M.const nonemptyIntroName [1] ∈ˢ piV (univ 1)
      (fun α => piV α (fun _ => ConLeche.SetTheory.app (M.const nonemptyName [1]) α)) :=
    (hM.const (hfound _ hmC) (Block.blockInfos_allowed _ _ _ hmC) [1] rfl).2.2
  -- `Nonempty α` at the universe of propositions is a proposition, holding the two values
  have hα : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
  have hP : ConLeche.SetTheory.app (M.const nonemptyName [1]) (univ 0) ∈ˢ (univZero : V) := by
    rw [← univ_zero]
    exact app_mem_piV hT hα
  have hv1 : ConLeche.SetTheory.app (M.const nonemptyIntroName [1]) (univ 0) ∈ˢ
      piV (univ 0) (fun _ => ConLeche.SetTheory.app (M.const nonemptyName [1]) (univ 0)) :=
    app_mem_piV hC hα
  have hval : ∀ v : V, v ∈ˢ (univ 0 : V) →
      appList (M.const nonemptyIntroName [1]) [univ 0, v] = pt := fun v hv =>
    eq_pt_of_mem_univZero hP (app_mem_piV hv1 hv)
  have he : (empty : V) ∈ˢ univ 0 := by rw [univ_zero, mem_univZero]; exact empty_subset _
  have hu : (unitSet : V) ∈ˢ univ 0 := by rw [univ_zero, mem_univZero]; exact Subset.refl _
  have h1 := h [univ 0, empty] ⟨hα, he, trivial⟩
  have h2 := h [univ 0, unitSet] ⟨hα, hu, trivial⟩
  rw [hval _ he] at h1
  rw [hval _ hu] at h2
  have heq : (empty : V) = unitSet := h1.symm.trans h2
  exact not_mem_empty (pt : V) (heq ▸ mem_unitSet_iff.mpr rfl)

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
