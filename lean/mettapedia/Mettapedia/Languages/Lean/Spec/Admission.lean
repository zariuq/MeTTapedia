module

public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Languages.Lean.Spec.Invariants
public import Lean4Lean.Theory.Typing.InductiveLemmas

/-!
# Admission of declarations: growth, closedness, what the records say, the quotient

What admitting a declaration (`TypedDeclStep`) does to an environment.

* **Growth** (`TypedDeclStep.le`, `TypedEnvExt.le`, `TypedEnvExt.eqs_mono`): every admission keeps
  every constant of the environment, unchanged, keeps every equation, and keeps the quotient
  initialized.
* **Closedness** (`TypedDeclStep.envClosed`, `TypedEnvExt.envClosed_of_empty`): every admission
  keeps the stored terms closed. The records and equations of an inductive block are closed by its
  block check, whose judgment judges closed terms over closed contexts (`typedJ_closed`).
* **Constructors are listed** (`CtorsListed`, `TypedEnvExt.ctorsListed_of_empty`): in every
  environment admitted from the empty one, every constructor record names a type former record
  that lists it. Conversely every listed constructor has its record (`CtorsPresent`).
* **Parameters are written in the first type** (`ParametersWritten`,
  `TypedEnvExt.parametersWritten_of_empty`): in every environment admitted from the empty one, the
  type of the first type former of a declaration is written with a binder for each parameter. The
  types of the other type formers may hide them behind a definition.
* **Type formers belong to installed blocks** (`BlocksInstalled`,
  `TypedEnvExt.blocksInstalled_of_empty`): in every environment admitted from the empty one, the
  record of a safe type former lists the declared type formers of a block that is present there.
* **Blocks over `VExpr`** (`addInduct_spec`): what MeTTapedia's extension adds to a `VEnv`.
* **The quotient** (`QuotInv`, `TypedEnvExt.quotInstalled_iff`, `TypedEnvExt.quotEqn_iff`,
  `TypedDeclStep.addQuot_installs`, `TypedDeclStep.quotInit_of_not_eqInstalled`): along an
  admission history from the empty environment, the quotient is installed exactly when it is
  initialized, and its computation rule is registered exactly then (no block generates it,
  `quotEqn_not_mem_blockEqns`); after `Eq` and before the quotient, its declaration is admitted
  and installs it; without `Eq` no admission initializes it.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-! ## 1. Growth -/

/-- **Admission keeps every constant**, unchanged, and keeps the quotient initialized. -/
theorem TypedDeclStep.le {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st') :
    st.1.LE st'.1 := by
  cases h with
  | addAxiom _ _ _ _ _ hfresh => exact Env.LE.extend hfresh
  | addDef _ _ _ _ _ _ hfresh => exact Env.LE.extend hfresh
  | addThm _ _ _ _ _ hfresh => exact Env.LE.extend hfresh
  | addOpaque _ _ _ _ _ _ hfresh => exact Env.LE.extend hfresh
  | addQuot _ _ hfresh => exact Env.LE.addQuot hfresh
  | addInductive _ _ _ _ hfresh hnodup => exact Env.LE.foldl_extend hfresh hnodup
  | addMutual _ _ _ _ _ _ _ hfresh hnodup => exact Env.LE.foldl_extend hfresh hnodup

theorem TypedEnvExt.le {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedEnvExt ext pg policy st st') : st.1.LE st'.1 := by
  induction h with
  | refl => exact Env.LE.refl _
  | step _ hs ih => exact ih.trans hs.le

/-- **Admission keeps every equation.** -/
theorem TypedDeclStep.eqs_mono {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st') {df : Equation}
    (hdf : st.2 df) : st'.2 df := by
  cases h <;> first | exact hdf | exact Or.inl hdf

theorem TypedEnvExt.eqs_mono {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedEnvExt ext pg policy st st') {df : Equation}
    (hdf : st.2 df) : st'.2 df := by
  induction h with
  | refl => exact hdf
  | step _ hs ih => exact hs.eqs_mono ih

/-! ## 2. Closedness -/

theorem quotInfos_closed : ∀ ci ∈ quotInfos, ci.type.ClosedN 0 := by
  simp [quotInfos, ConstInfo.type, canonicalQuotType, canonicalQuotMkType, canonicalQuotLiftType,
    canonicalQuotIndType, Expr.ClosedN]

theorem quotEqn_closed : quotEqn.lhs.ClosedN 0 ∧ quotEqn.rhs.ClosedN 0 ∧ quotEqn.type.ClosedN 0 := by
  simp [quotEqn, quotTel, quotLiftRedex, Expr.lamTel, Expr.forallTel, Expr.ClosedN]

/-- The type (and value) of a declaration typed in the empty context are closed. -/
theorem closed_of_typed {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) {e A : Expr}
    (h : TypedHasType ext pg E eqs U safety [] e A) : e.ClosedN 0 ∧ A.ClosedN 0 :=
  let ⟨h1, _, h3⟩ := TypedDefEq.closedN henv h trivial
  ⟨h1, h3⟩

/-- A context of hypotheses, innermost first, whose types read outermost first form a closed
telescope is closed. -/
theorem ctxClosed_map_cdecl : ∀ {Γ : List Expr}, TelClosed 0 Γ.reverse → CtxClosed (Γ.map .cdecl)
  | [], _ => trivial
  | A :: Γ, h => by
    rw [List.reverse_cons] at h
    obtain ⟨h₁, h₂, -⟩ := TelClosed.of_append h
    exact ⟨ctxClosed_map_cdecl h₁, by simpa [DeclClosed] using h₂⟩

/-- **The judgment a block is checked over judges closed terms** over closed contexts, in a closed
environment. -/
theorem typedJ_closed {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {s : DefinitionSafety} (hE : EnvClosed E eqs) : Block.Judgment.Closed (typedJ ext pg E eqs s) := by
  intro U Γ e e' A hΓ h
  simpa using TypedDefEq.closedN hE h (ctxClosed_map_cdecl hΓ)

/-- Records with closed types and without unfoldings keep an environment closed. -/
theorem EnvClosed.foldl_extend {eqs : Equation → Prop} : ∀ {E : Env} {added : List ConstInfo},
    EnvClosed E eqs → (∀ ci ∈ added, ci.type.ClosedN 0) → (∀ ci ∈ added, ci.deltaValue? = none) →
    EnvClosed (added.foldl Env.extend E) eqs
  | _, [], h, _, _ => h
  | E, a :: as, h, ht, hd => EnvClosed.foldl_extend (E := E.extend a) (added := as)
      (h.extend (ht a List.mem_cons_self) (fun v hv => by rw [hd a List.mem_cons_self] at hv; cases hv))
      (fun ci hci => ht ci (List.mem_cons_of_mem _ hci))
      (fun ci hci => hd ci (List.mem_cons_of_mem _ hci))

/-- The records of a block's type formers have distinct names when the block's records do. -/
theorem Block.typeInfos_nodup {decl : InductDecl} {isUnsafe : Bool}
    (h : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.typeInfos decl isUnsafe).map ConstInfo.name).Nodup := by
  rw [Block.blockInfos_eq_typeInfos_append, List.map_append] at h
  exact (List.nodup_append.mp h).1

/-- Records with closed types and closed unfoldings keep an environment closed. -/
theorem EnvClosed.foldl_extend_delta {eqs : Equation → Prop} :
    ∀ {E : Env} {added : List ConstInfo}, EnvClosed E eqs → (∀ ci ∈ added, ci.type.ClosedN 0) →
      (∀ ci ∈ added, ∀ v, ci.deltaValue? = some v → v.ClosedN 0) →
      EnvClosed (added.foldl Env.extend E) eqs
  | _, [], h, _, _ => h
  | E, a :: as, h, ht, hd => EnvClosed.foldl_extend_delta (E := E.extend a) (added := as)
      (h.extend (ht a List.mem_cons_self) (hd a List.mem_cons_self))
      (fun ci hci => ht ci (List.mem_cons_of_mem _ hci))
      (fun ci hci => hd ci (List.mem_cons_of_mem _ hci))

/-- **Admission keeps the stored terms closed**, for every declaration kind. The records of a
block's type formers are closed by its check in `E`; with them declared, its other records and its
equations are closed by its check in `E` extended by its type formers. -/
theorem TypedDeclStep.envClosed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E E' : Env} {eqs eqs' : Equation → Prop} (hE : EnvClosed E eqs)
    (h : TypedDeclStep ext pg policy (E, eqs) (E', eqs')) : EnvClosed E' eqs' := by
  cases h with
  | addInductive isUnsafe decl _ _ _ _ hwf =>
    have hT := hE.foldl_extend (hwf.typeInfos_closed (typedJ_closed hE) isUnsafe)
      (fun ci hci => Block.blockInfos_noDelta decl isUnsafe ci
        (Block.typeInfos_sublist decl isUnsafe ci hci))
    have hS := hwf.scoped (typedJ_closed hE) (typedJ_closed hT)
    have hB := hE.foldl_extend (hS.blockInfos_closed isUnsafe)
      (Block.blockInfos_noDelta decl isUnsafe)
    exact ⟨hB.type_closed, hB.value_closed, fun {df} hdf =>
      Or.elim hdf (fun h => hE.eqn_closed h) (fun h => hS.blockEqns_closed isUnsafe df h)⟩
  | addAxiom _ _ _ _ _ _ _ _ _ hty =>
    exact hE.extend (closed_of_typed hE hty).1 (fun _ h => by cases h)
  | addDef _ _ _ _ _ _ _ _ _ _ _ _ hty hval =>
    exact hE.extend (closed_of_typed hE hty).1
      (fun v h => by cases h; exact (closed_of_typed hE hval).1)
  | addThm _ _ _ _ _ _ _ _ _ hty _ hval =>
    exact hE.extend (closed_of_typed hE hty).1
      (fun v h => by cases h; exact (closed_of_typed hE hval).1)
  | addOpaque _ _ _ _ _ _ _ _ _ _ hty _ =>
    exact hE.extend (closed_of_typed hE hty).1 (fun _ h => by cases h)
  | addMutual _ _ defs _ _ _ _ _ _ _ _ hclosedV hty _ =>
    refine EnvClosed.foldl_extend_delta hE (fun ci hci => ?_) (fun ci hci v hv => ?_)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hci
      exact (closed_of_typed hE (hty d hd)).1
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hci
      cases hv
      exact hclosedV d hd
  | addQuot =>
    have h := hE.foldl_extend quotInfos_closed (fun ci hci => by
      simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
      rcases hci with rfl | rfl | rfl | rfl <;> rfl)
    exact ⟨h.type_closed, h.value_closed, fun {df} hdf =>
      Or.elim hdf (fun h => hE.eqn_closed h) (fun h => h ▸ quotEqn_closed)⟩

/-- **Every admitted environment is closed**: admission from a closed environment, for instance
the empty one, keeps the stored terms closed. -/
theorem TypedEnvExt.envClosed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (hE : EnvClosed st.1 st.2)
    (h : TypedEnvExt ext pg policy st st') : EnvClosed st'.1 st'.2 := by
  induction h with
  | refl => exact hE
  | step _ hstep ih => exact TypedDeclStep.envClosed ih hstep

theorem TypedEnvExt.envClosed_of_empty {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E : Env} {eqs : Equation → Prop}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) : EnvClosed E eqs :=
  h.envClosed (st := (Env.empty, fun _ => False)) envClosed_empty

/-! ## 3. Constructors are listed by their type formers -/

/-- **Every constructor record names a type former record that lists it.** -/
def CtorsListed (E : Env) : Prop :=
  ∀ ⦃n : Name⦄ ⦃ci : ConstInfo⦄ ⦃I : Name⦄, E.lookup n = some ci → ci.inductOf? = some I →
    ∃ ti, E.lookup I = some ti ∧ n ∈ ti.ctorsOf

theorem CtorsListed.empty : CtorsListed Env.empty := fun _ _ _ h => by cases h

theorem CtorsListed.extend {E : Env} (h : CtorsListed E) {ci : ConstInfo}
    (hfresh : E.lookup ci.name = none) (hc : ci.inductOf? = none) : CtorsListed (E.extend ci) := by
  intro n ci' I hl hI
  rcases Env.lookup_extend_cases hl with rfl | hl
  · rw [hc] at hI; cases hI
  · obtain ⟨ti, h1, h2⟩ := h hl hI
    exact ⟨ti, (Env.LE.extend hfresh).lookup h1, h2⟩

/-- A block keeps constructors listed: its constructor records name its type former records, which
list them. -/
theorem CtorsListed.addBlock {E : Env} (h : CtorsListed E) {decl : InductDecl} {isUnsafe : Bool}
    (hfresh : ∀ ci ∈ Block.blockInfos decl isUnsafe, E.lookup ci.name = none)
    (hnodup : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    CtorsListed ((Block.blockInfos decl isUnsafe).foldl Env.extend E) := by
  intro n ci I hl hI
  rcases Env.lookup_foldl_extend hl with ⟨hm, rfl⟩ | hl
  · obtain ⟨ti, hti, rfl, hn⟩ := Block.blockInfos_ctorsListed decl isUnsafe hm hI
    exact ⟨ti, Env.lookup_foldl_extend_of_mem hnodup
      (Block.typeInfos_sublist decl isUnsafe ti hti), hn⟩
  · obtain ⟨ti, h1, h2⟩ := h hl hI
    exact ⟨ti, (Env.LE.foldl_extend hfresh hnodup).lookup h1, h2⟩

/-- **Admission keeps constructors listed.** -/
theorem TypedDeclStep.ctorsListed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st')
    (hc : CtorsListed st.1) : CtorsListed st'.1 := by
  cases h with
  | addAxiom _ _ _ _ _ hfresh => exact hc.extend hfresh rfl
  | addDef _ _ _ _ _ _ hfresh => exact hc.extend hfresh rfl
  | addThm _ _ _ _ _ hfresh => exact hc.extend hfresh rfl
  | addOpaque _ _ _ _ _ _ hfresh => exact hc.extend hfresh rfl
  | addQuot _ _ hfresh =>
    intro n ci I hl hI
    rcases Env.addQuot_lookup_cases hl with ⟨hm, -⟩ | hl
    · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> cases hI
    · obtain ⟨ti, h1, h2⟩ := hc hl hI
      exact ⟨ti, (Env.LE.addQuot hfresh).lookup h1, h2⟩
  | addInductive _ _ _ _ hfresh hnodup => exact hc.addBlock hfresh hnodup
  | addMutual _ _ _ _ _ _ _ hfresh hnodup =>
    intro n ci I hl hI
    rcases Env.lookup_foldl_extend hl with ⟨hm, -⟩ | hl
    · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hm
      cases hI
    · obtain ⟨ti, h1, h2⟩ := hc hl hI
      exact ⟨ti, (Env.LE.foldl_extend hfresh hnodup).lookup h1, h2⟩

theorem TypedEnvExt.ctorsListed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedEnvExt ext pg policy st st')
    (hc : CtorsListed st.1) : CtorsListed st'.1 := by
  induction h with
  | refl => exact hc
  | step _ hs ih => exact hs.ctorsListed ih

/-- **In every environment admitted from the empty one, constructors are listed.** -/
theorem TypedEnvExt.ctorsListed_of_empty {ext : Bool} {pg : ProjGuardPolicy}
    {policy : AxiomPolicy} {E : Env} {eqs : Equation → Prop}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) : CtorsListed E :=
  h.ctorsListed (st := (Env.empty, fun _ => False)) CtorsListed.empty

/-- Every name listed as a constructor has an installed constructor record
pointing back to the type former. A later addition cannot complete a
partially installed block. -/
def CtorsPresent (E : Env) : Prop :=
  ∀ ⦃n : Name⦄ ⦃ci : ConstInfo⦄, E.lookup n = some ci →
    ∀ c ∈ ci.ctorsOf, ∃ cj, E.lookup c = some cj ∧ cj.inductOf? = some n

theorem Block.blockInfos_ctorPresent (decl : InductDecl) (unsafeFlag : Bool)
    {ci : ConstInfo} (h : ci ∈ blockInfos decl unsafeFlag) {c : Name} (hc : c ∈ ci.ctorsOf) :
    ∃ cj ∈ blockInfos decl unsafeFlag, cj.name = c ∧ cj.inductOf? = some ci.name := by
  simp only [blockInfos, List.mem_append, List.mem_map] at h
  rcases h with (⟨t, ht, rfl⟩ | ⟨⟨d,k⟩, _, rfl⟩) | ⟨d, _, rfl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    rw [List.getElem?_take] at hi
    split at hi
    · rename_i lt
      change c ∈ t.ctors.map (·.name) at hc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      refine ⟨ctorInfo decl unsafeFlag i k, ?_, rfl, ?_⟩
      · apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨(i,k),List.mem_filter.mpr
          ⟨InductDecl.mem_ctors.mpr ⟨t,hi,hk⟩,decide_eq_true lt⟩,rfl⟩
      · simp [ctorInfo, typeInfo, ConstInfo.inductOf?, ConstInfo.name, InductDecl.typeName, hi]
    · cases hi
  · cases hc
  · cases hc

theorem TypedDeclStep.ctorsPresent {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st')
    (hc : CtorsPresent st.1) : CtorsPresent st'.1 := by
  intro n ci look c mem
  have old (prev : st.1.lookup n = some ci) :
      ∃ cj, st'.1.lookup c = some cj ∧ cj.inductOf? = some n := by
    obtain ⟨cj,hl,hi⟩ := hc prev c mem
    exact ⟨cj,h.le.lookup hl,hi⟩
  cases h with
  | addAxiom | addDef | addThm | addOpaque =>
    rcases Env.lookup_extend_cases look with rfl | hl
    · cases mem
    exact old hl
  | addQuot =>
    rcases Env.addQuot_lookup_cases look with ⟨hm,_⟩ | hl
    · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> cases mem
    exact old hl
  | addMutual =>
    rcases Env.lookup_foldl_extend look with ⟨hm,_⟩ | hl
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
      cases mem
    exact old hl
  | addInductive x decl _ _ _ nd =>
    rcases Env.lookup_foldl_extend look with ⟨hm,rfl⟩ | hl
    · obtain ⟨cj,hj,rfl,back⟩ := Block.blockInfos_ctorPresent decl x hm mem
      exact ⟨cj, Env.lookup_foldl_extend_of_mem nd hj, back⟩
    exact old hl

theorem TypedEnvExt.ctorsPresent_of_empty {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st : Env × (Equation → Prop)}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) st) : CtorsPresent st.1 := by
  induction h with
  | refl => exact fun _ _ he => nomatch he
  | step _ hs ih => exact hs.ctorsPresent ih

/-! ## 4. Parameters are written in the type of the first type former -/

/-- **The parameters are written in the first type**: the type of the first type former of a
declaration with `p` parameters is written as a product over `p` binders. -/
def ParametersWritten (E : Env) : Prop :=
  ∀ ⦃n nm : Name⦄ ⦃U p i k : Nat⦄ ⦃T : Expr⦄ ⦃all ctors : List Name⦄ ⦃r f u : Bool⦄,
    E.lookup n = some (.inductInfo nm U T p i k all ctors r f u) → all.head? = some n →
      ∃ Δ B, Δ.length = p ∧ T = Expr.forallTel Δ B

/-- The record of a type former in a block belongs to one of its declared type formers. -/
theorem Block.mem_blockInfos_inductInfo {decl : InductDecl} {isUnsafe : Bool}
    {nm : Name} {U p i k : Nat} {T : Expr} {all ctors : List Name} {r f u : Bool}
    (mem : ConstInfo.inductInfo nm U T p i k all ctors r f u ∈ blockInfos decl isUnsafe) :
    ∃ t ∈ decl.types.take decl.norig,
      typeInfo decl isUnsafe t = .inductInfo nm U T p i k all ctors r f u := by
  simp only [blockInfos, List.mem_append, List.mem_map] at mem
  rcases mem with (⟨t, ht, record⟩ | ⟨_, _, record⟩) | ⟨_, _, record⟩
  · exact ⟨t, ht, record⟩
  · cases record
  · cases record

/-- A block that is laid out has the parameters written in the record of its first type former. -/
theorem Block.blockInfos_parametersWritten {inEnv : InductDecl → Prop} {decl : InductDecl}
    {isUnsafe : Bool} (laid : LaidOut inEnv decl)
    (distinct : ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
    {nm : Name} {U p i k : Nat} {T : Expr} {all ctors : List Name} {r f u : Bool}
    (mem : ConstInfo.inductInfo nm U T p i k all ctors r f u ∈ blockInfos decl isUnsafe)
    (first : all.head? = some nm) : ∃ Δ B, Δ.length = p ∧ T = Expr.forallTel Δ B := by
  obtain ⟨t, ht, record⟩ := mem_blockInfos_inductInfo mem
  simp only [typeInfo, ConstInfo.inductInfo.injEq] at record
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := record
  obtain ⟨s, hs, Δ, B, hmatch, written⟩ := laid.parameters
  have same : t = s := by
    have names := typeInfos_nodup distinct
    rw [typeInfos, List.map_map] at names
    unfold InductDecl.typeNames at first
    cases front : decl.types.take decl.norig with
    | nil => rw [front] at ht; cases ht
    | cons a rest =>
      have head := congrArg List.head? front
      rw [List.head?_take] at head
      split at head
      · cases head
      rw [front] at ht first names
      obtain rfl : s = a := Option.some.inj ((Option.mem_def.mp hs).symm.trans head)
      rcases List.mem_cons.mp ht with here | later
      · exact here
      · rw [List.map_cons, List.nodup_cons] at names
        have said : s.name = t.name := Option.some.inj first
        refine absurd ?_ names.1
        change s.name ∈ _
        rw [said]
        exact List.mem_map_of_mem (f := ConstInfo.name ∘ typeInfo decl isUnsafe) later
  exact ⟨Δ, B, hmatch.length_eq.symm, same ▸ written⟩

/-- **Admission keeps the parameters written.** -/
theorem TypedDeclStep.parametersWritten {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st')
    (hc : ParametersWritten st.1) : ParametersWritten st'.1 := by
  intro n nm U p i k T all ctors r f u look first
  cases h with
  | addAxiom | addDef | addThm | addOpaque =>
    rcases Env.lookup_extend_cases look with same | old
    · cases same
    · exact hc old first
  | addQuot =>
    rcases Env.addQuot_lookup_cases look with ⟨mem, -⟩ | old
    · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with same | same | same | same <;> cases same
    · exact hc old first
  | addMutual =>
    rcases Env.lookup_foldl_extend look with ⟨mem, -⟩ | old
    · obtain ⟨d, -, same⟩ := List.mem_map.mp mem
      cases same
    · exact hc old first
  | addInductive _ _ _ _ _ nd _ laid =>
    rcases Env.lookup_foldl_extend look with ⟨mem, rfl⟩ | old
    · exact Block.blockInfos_parametersWritten laid nd mem first
    · exact hc old first

/-- **In every environment admitted from the empty one, the parameters are written in the type of
the first type former of their declaration.** -/
theorem TypedEnvExt.parametersWritten_of_empty {ext : Bool} {pg : ProjGuardPolicy}
    {policy : AxiomPolicy} {st : Env × (Equation → Prop)}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) st) : ParametersWritten st.1 := by
  induction h with
  | refl => exact fun _ _ _ _ _ _ _ _ _ _ _ _ found => nomatch found
  | step _ hs ih => exact hs.parametersWritten ih

/-! ## 5. Type formers belong to installed blocks -/

/-- **Every safe type former belongs to a block that is present in the environment**: the declared
type formers of that block are the ones that the record lists, in the same order, and the record
has the block's numbers of universe parameters and of parameters. -/
def BlocksInstalled (E : Env) (eqs : Equation → Prop) : Prop :=
  ∀ ⦃n nm : Name⦄ ⦃U p i k : Nat⦄ ⦃T : Expr⦄ ⦃all ctors : List Name⦄ ⦃r f : Bool⦄,
    E.lookup n = some (.inductInfo nm U T p i k all ctors r f false) →
      ∃ d, Block.InEnvOf E eqs .safe d ∧ d.uvars = U ∧ d.nparams = p ∧ d.typeNames = all

/-- A safe block is present once its records and its equations are added. -/
theorem Block.inEnvOf_installed {E : Env} (eqs : Equation → Prop) {decl : InductDecl}
    (distinct : ((blockInfos decl false).map ConstInfo.name).Nodup) :
    InEnvOf ((blockInfos decl false).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns decl false) .safe decl := by
  constructor
  · intro c member
    obtain ⟨ci, hi, name, arity, type⟩ := blockInfos_cover decl false c member
    exact ⟨ci, name ▸ Env.lookup_foldl_extend_of_mem distinct hi,
      blockInfos_allowed decl false ci hi, arity, type⟩
  · intro df member
    have mem : { df with isUnsafe := false } ∈ blockEqns decl false :=
      List.mem_map.mpr ⟨df, List.mem_append_left _ member, rfl⟩
    exact ⟨false, .inr mem, blockEqns_allowed decl false _ mem⟩

/-- A block's records and equations keep every safe type former in an installed block. -/
theorem BlocksInstalled.addBlock {E : Env} {eqs : Equation → Prop} {decl : InductDecl}
    {isUnsafe : Bool} (hc : BlocksInstalled E eqs)
    (fresh : ∀ ci ∈ Block.blockInfos decl isUnsafe, E.lookup ci.name = none)
    (distinct : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    BlocksInstalled ((Block.blockInfos decl isUnsafe).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ Block.blockEqns decl isUnsafe) := by
  intro n nm U p i k T all ctors r f look
  rcases Env.lookup_foldl_extend look with ⟨mem, -⟩ | old
  · obtain ⟨t, -, record⟩ := Block.mem_blockInfos_inductInfo mem
    simp only [Block.typeInfo, ConstInfo.inductInfo.injEq] at record
    obtain ⟨-, rfl, -, rfl, -, -, rfl, -, -, -, rfl⟩ := record
    exact ⟨decl, Block.inEnvOf_installed eqs distinct, rfl, rfl, rfl⟩
  · obtain ⟨d, present, rest⟩ := hc old
    exact ⟨d, present.mono (Env.LE.foldl_extend fresh distinct) (fun _ => .inl), rest⟩

/-- **Admission keeps every safe type former in an installed block.** -/
theorem TypedDeclStep.blocksInstalled {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st')
    (hc : BlocksInstalled st.1 st.2) : BlocksInstalled st'.1 st'.2 := by
  have le := h.le
  have eqs : ∀ df, st.2 df → st'.2 df := fun _ => h.eqs_mono
  intro n nm U p i k T all ctors r f look
  have keep : st.1.lookup n = some (.inductInfo nm U T p i k all ctors r f false) →
      ∃ d, Block.InEnvOf st'.1 st'.2 .safe d ∧ d.uvars = U ∧ d.nparams = p ∧ d.typeNames = all :=
    fun old =>
      let ⟨d, present, rest⟩ := hc old
      ⟨d, present.mono le eqs, rest⟩
  cases h with
  | addAxiom | addDef | addThm | addOpaque =>
    rcases Env.lookup_extend_cases look with same | old
    · cases same
    · exact keep old
  | addQuot =>
    rcases Env.addQuot_lookup_cases look with ⟨mem, -⟩ | old
    · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with same | same | same | same <;> cases same
    · exact keep old
  | addMutual =>
    rcases Env.lookup_foldl_extend look with ⟨mem, -⟩ | old
    · obtain ⟨d, -, same⟩ := List.mem_map.mp mem
      cases same
    · exact keep old
  | addInductive _ _ _ _ fresh nd => exact hc.addBlock fresh nd look

/-- **In every environment admitted from the empty one, a safe type former belongs to a block that
is present there.** -/
theorem TypedEnvExt.blocksInstalled_of_empty {ext : Bool} {pg : ProjGuardPolicy}
    {policy : AxiomPolicy} {st : Env × (Equation → Prop)}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) st) :
    BlocksInstalled st.1 st.2 := by
  induction h with
  | refl => exact fun _ _ _ _ _ _ _ _ _ _ _ found => nomatch found
  | step _ hs ih => exact hs.blocksInstalled ih

/-! ## 6. Blocks over `VExpr` -/

theorem addConstList_fresh : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' →
      (cs.map Prod.fst).Nodup ∧ ∀ c ∈ cs, env.constants c.1 = none
  | _, _, [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | env, env', c :: cs, h => by
    simp only [VEnv.addConstList, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨env1, h1, h2⟩ := h
    obtain ⟨hnd, hfr⟩ := addConstList_fresh (cs := cs) h2
    unfold VEnv.addConst at h1
    split at h1
    · cases h1
    · next hc =>
      cases h1
      have hne : ∀ c' ∈ cs, c'.1 ≠ c.1 := fun c' hm e => by
        have := hfr c' hm
        simp [e] at this
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun c' hm => ?_⟩
      · obtain ⟨c', hc', e⟩ := List.mem_map.mp hm
        exact hne c' hc' e
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hc
        · have := hfr c' hm
          simpa [Ne.symm (hne c' hm)] using this

/-- What `VEnv.addInduct` installs: the names of its constants are distinct, every
constant and every equation of the block is in the new environment, and the environment grows. -/
theorem addInduct_spec {venv venv' : VEnv} {decl : VInductDecl}
    (h : venv.addInduct decl = some venv') :
    ((decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants).map Prod.fst).Nodup ∧
    (∀ c ∈ decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants,
      venv'.constants c.1 = some c.2) ∧
    venv ≤ venv' ∧ ∀ df ∈ decl.iotaRules ++ decl.etaRules, venv'.defeqs df := by
  unfold VEnv.addInduct at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at h
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := h
  have leT := VEnv.addConstList_le hT
  have leC := VEnv.addConstList_le hC
  have leR := VEnv.addConstList_le hR
  have leF : envR ≤ (decl.iotaRules ++ decl.etaRules).foldl VEnv.addDefEq envR :=
    VEnv.foldl_addDefEq_le
  obtain ⟨ndT, -⟩ := addConstList_fresh hT
  obtain ⟨ndC, frC⟩ := addConstList_fresh hC
  obtain ⟨ndR, frR⟩ := addConstList_fresh hR
  have memT := VEnv.addConstList_mem hT
  have memC := VEnv.addConstList_mem hC
  have memR := VEnv.addConstList_mem hR
  refine ⟨?_, ?_, VEnv.LE.trans leT (VEnv.LE.trans leC (VEnv.LE.trans leR leF)), fun df hdf => VEnv.foldl_addDefEq_mem hdf⟩
  · rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨ndT, ndC, ?_⟩, ndR, ?_⟩
    · intro a ha b hb hab
      subst hab
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨c', hc', e⟩ := List.mem_map.mp hb
      have h1 := frC c' hc'
      rw [e, memT c hc] at h1
      cases h1
    · intro a ha b hb hab
      subst hab
      obtain ⟨c', hc', e⟩ := List.mem_map.mp hb
      have h1 := frR c' hc'
      rw [e] at h1
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        rw [leC.constants (memT c hc)] at h1
        cases h1
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        rw [memC c hc] at h1
        cases h1
  · intro c hc
    apply leF.constants
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact leR.constants (leC.constants (memT c hc))
      · exact leR.constants (memC c hc)
    · exact memR c hc

/-! ## 7. The quotient -/

theorem isQuotFamily_quot : isQuotFamily quotName = true := by simp [isQuotFamily]
theorem isQuotFamily_mk : isQuotFamily quotMkName = true := by simp [isQuotFamily]
theorem isQuotFamily_lift : isQuotFamily quotLiftName = true := by simp [isQuotFamily]
theorem isQuotFamily_ind : isQuotFamily quotIndName = true := by simp [isQuotFamily]

/-- The constant at the head of an application spine, if any. -/
def Expr.appHead : Expr → Option Name
  | .app f _ => f.appHead
  | .const c _ => some c
  | _ => none

/-- The constant at the head of the body of a term under its abstractions, if any. -/
def Expr.bodyHead : Expr → Option Name
  | .lam _ b => b.bodyHead
  | e => e.appHead

theorem Expr.appHead_appN : ∀ (as : List Expr) (e : Expr), (e.appN as).appHead = e.appHead
  | [], _ => rfl
  | _ :: as, e => (Expr.appHead_appN as (e.app _)).trans rfl

theorem Expr.bodyHead_lamTel (b : Expr) : ∀ bs : List Expr,
    (Expr.lamTel bs b).bodyHead = b.bodyHead
  | [] => rfl
  | _ :: bs => Expr.bodyHead_lamTel b bs

/-- **A block's equations are headed by its recursors**: the body of a computation rule's left
side is a recursor of the block applied, that of an η rule a variable. -/
theorem Block.blockEqns_bodyHead {decl : InductDecl} (isUnsafe : Bool) {df : Equation}
    (hdf : df ∈ Block.blockEqns decl isUnsafe) {n : Name} (hn : df.lhs.bodyHead = some n) :
    ∃ ci ∈ Block.blockInfos decl isUnsafe, ci.name = n := by
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hdf
  change d₀.lhs.bodyHead = some n at hn
  rcases List.mem_append.mp hd₀ with hv | hv
  · obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.mp hv
    have hd := InductDecl.lt_ntypes_of_mem_ctors (List.getElem_mem hm)
    simp only [InductDecl.iotaRule, Expr.bodyHead_lamTel] at hn
    change ((decl.recHead _ 0 _).appN _).appHead = some n at hn
    rw [Expr.appHead_appN, InductDecl.recHead, Expr.appHead_appN] at hn
    cases hn
    exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hd, rfl⟩), rfl⟩
  · unfold InductDecl.etaRules at hv
    split at hv
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hv
      obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [InductDecl.etaRule, Expr.bodyHead_lamTel] at hn
      cases hn
    · cases hv

theorem quotEqn_bodyHead : quotEqn.lhs.bodyHead = some quotLiftName := rfl

/-- **No block generates the quotient's computation rule**: its left side is headed by
`Quot.lift`, which no block declares. -/
theorem quotEqn_not_mem_blockEqns {decl : InductDecl} {isUnsafe : Bool}
    (hnotq : ∀ ci ∈ Block.blockInfos decl isUnsafe, isQuotFamily ci.name = false) :
    quotEqn ∉ Block.blockEqns decl isUnsafe := fun h => by
  obtain ⟨ci, hci, hn⟩ := Block.blockEqns_bodyHead isUnsafe h quotEqn_bodyHead
  have := hnotq ci hci
  rw [hn, isQuotFamily_lift] at this
  cases this

/-- **The quotient's invariant**: before the quotient is initialized none of its names is
declared; once it is, it is installed and its computation rule is registered; and its
computation rule is registered only once it is initialized. -/
def QuotInv (st : Env × (Equation → Prop)) : Prop :=
  (st.1.quotInit = false → ∀ n, isQuotFamily n = true → st.1.lookup n = none) ∧
  (st.1.quotInit = true → QuotInstalled st.1 ∧ st.2 quotEqn) ∧
  (st.1.quotInit = false → ¬ st.2 quotEqn)

theorem QuotInv.empty : QuotInv (Env.empty, fun _ => False) :=
  ⟨fun _ _ _ => rfl, fun h => Bool.noConfusion h, fun _ h => h⟩

theorem quotNames_ne :
    quotName ≠ quotMkName ∧ quotName ≠ quotLiftName ∧ quotName ≠ quotIndName ∧
    quotMkName ≠ quotLiftName ∧ quotMkName ≠ quotIndName ∧ quotLiftName ≠ quotIndName := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [quotName, quotMkName, quotLiftName, quotIndName]

/-- The invariant survives growth that adds no name of the quotient, keeps the flag and keeps the
equations. -/
theorem QuotInv.transfer {E E' : Env} {eqs eqs' : Equation → Prop} (h : QuotInv (E, eqs))
    (hle : E.LE E') (hq : ∀ n, isQuotFamily n = true → E'.lookup n = E.lookup n)
    (hi : E'.quotInit = E.quotInit) (heqs : ∀ df, eqs df → eqs' df)
    (hback : eqs' quotEqn → eqs quotEqn) : QuotInv (E', eqs') :=
  ⟨fun h0 n hn => by rw [hq n hn]; exact h.1 (hi ▸ h0) n hn,
   fun h1 => let ⟨hI, he⟩ := h.2.1 (hi ▸ h1); ⟨hI.mono hle, heqs _ he⟩,
   fun h0 he => h.2.2 (hi ▸ h0) (hback he)⟩

theorem lookup_extend_quot {E : Env} {ci : ConstInfo} (hci : isQuotFamily ci.name = false)
    (n : Name) (hn : isQuotFamily n = true) : (E.extend ci).lookup n = E.lookup n := by
  apply Env.lookup_extend_ne
  rintro rfl
  rw [hci] at hn
  cases hn

theorem QuotInv.extend {E : Env} {eqs : Equation → Prop} (h : QuotInv (E, eqs)) {ci : ConstInfo}
    (hfresh : E.lookup ci.name = none) (hci : isQuotFamily ci.name = false) :
    QuotInv (E.extend ci, eqs) :=
  h.transfer (Env.LE.extend hfresh) (lookup_extend_quot hci) rfl (fun _ h => h) id

/-- The quotient's declaration establishes the invariant. -/
theorem QuotInv.addQuot {E : Env} {eqs : Equation → Prop} (heq : EqInstalled E)
    (hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none) :
    QuotInv (E.addQuot, fun df => eqs df ∨ df = quotEqn) :=
  ⟨fun h => Bool.noConfusion h, fun _ => ⟨QuotInstalled.addQuot heq hfresh, Or.inr rfl⟩,
   fun h => Bool.noConfusion h⟩

section Quot

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}

theorem TypedDeclStep.quotInv {st st' : Env × (Equation → Prop)}
    (h : TypedDeclStep ext pg policy st st') (hq : QuotInv st) : QuotInv st' := by
  cases h with
  | addAxiom _ _ _ _ _ hfresh hpol => exact hq.extend hfresh hpol.1
  | addDef _ _ _ _ _ _ hfresh hnotq => exact hq.extend hfresh hnotq
  | addThm _ _ _ _ _ hfresh hnotq => exact hq.extend hfresh hnotq
  | addOpaque _ _ _ _ _ _ hfresh hnotq => exact hq.extend hfresh hnotq
  | addQuot _ heq hfresh => exact QuotInv.addQuot heq hfresh
  | addInductive isUnsafe decl _ hnotq hfresh hnodup =>
    have hnm : ∀ n, isQuotFamily n = true →
        n ∉ (Block.blockInfos decl isUnsafe).map ConstInfo.name := by
      intro n hn hm
      obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hm
      rw [hnotq ci hci] at hn
      cases hn
    exact hq.transfer (Env.LE.foldl_extend hfresh hnodup)
      (fun n hn => Env.lookup_foldl_extend_of_not_mem (hnm n hn)) (Env.quotInit_foldl_extend _ _)
      (fun _ h => Or.inl h) (fun h => h.resolve_right (quotEqn_not_mem_blockEqns hnotq))
  | addMutual U s defs _ _ _ hnotq hfresh hnodup =>
    have hnm : ∀ n, isQuotFamily n = true → n ∉ (mutualInfos U s defs).map ConstInfo.name := by
      intro n hn hm
      obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hm
      rw [hnotq ci hci] at hn
      cases hn
    exact hq.transfer (Env.LE.foldl_extend hfresh hnodup)
      (fun n hn => Env.lookup_foldl_extend_of_not_mem (hnm n hn)) (Env.quotInit_foldl_extend _ _)
      (fun _ h => h) id

theorem TypedEnvExt.quotInv {st st' : Env × (Equation → Prop)}
    (h : TypedEnvExt ext pg policy st st') (hq : QuotInv st) : QuotInv st' := by
  induction h with
  | refl => exact hq
  | step _ hs ih => exact hs.quotInv ih

/-- **Along an admission history from the empty environment, the quotient is installed exactly
when it is initialized.** -/
theorem TypedEnvExt.quotInstalled_iff {E : Env} {eqs : Equation → Prop}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) :
    QuotInstalled E ↔ E.quotInit = true :=
  ⟨fun hI => hI.1, fun hi => ((h.quotInv QuotInv.empty).2.1 hi).1⟩

/-- **The quotient's computation rule is registered exactly once the quotient is initialized**,
along an admission history from the empty environment: the core rule `extra` computes with it. -/
theorem TypedEnvExt.quotEqn_iff {E : Env} {eqs : Equation → Prop}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) :
    eqs quotEqn ↔ E.quotInit = true := by
  have hq := h.quotInv QuotInv.empty
  refine ⟨fun he => ?_, fun hi => (hq.2.1 hi).2⟩
  cases hi : E.quotInit
  · exact absurd he (hq.2.2 hi)
  · rfl

/-- **After `Eq` and before the quotient, its declaration is admitted and installs it**, with its
computation rule registered. -/
theorem TypedDeclStep.addQuot_installs {E : Env} {eqs : Equation → Prop} (hq : QuotInv (E, eqs))
    (heq : EqInstalled E) (hinit : E.quotInit = false) :
    ¬ QuotInstalled E ∧
      TypedDeclStep ext pg policy (E, eqs) (E.addQuot, fun df => eqs df ∨ df = quotEqn) ∧
      QuotInstalled E.addQuot := by
  have hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none :=
    fun ci hci => hq.1 hinit _ (isQuotFamily_of_mem_quotInfos hci)
  exact ⟨fun hI => (by rw [hI.1] at hinit; cases hinit), .addQuot hinit heq hfresh,
    QuotInstalled.addQuot heq hfresh⟩

/-- **Without `Eq`, no admission initializes the quotient**: the kernel refuses the quotient's
declaration before `Eq` (`check_eq_type`). -/
theorem TypedDeclStep.quotInit_of_not_eqInstalled {E E' : Env} {eqs eqs' : Equation → Prop}
    (h : TypedDeclStep ext pg policy (E, eqs) (E', eqs')) (hnoeq : ¬ EqInstalled E)
    (hinit : E.quotInit = false) : E'.quotInit = false := by
  cases h with
  | addQuot _ heq => exact absurd heq hnoeq
  | addInductive => rw [Env.quotInit_foldl_extend]; exact hinit
  | addMutual => rw [Env.quotInit_foldl_extend]; exact hinit
  | _ => exact hinit

end Quot

end Mettapedia.Languages.Lean.Spec
