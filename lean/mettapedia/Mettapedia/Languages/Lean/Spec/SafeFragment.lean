module

public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# The safe fragment of Lean's typed definitional equality

What a safe declaration can derive depends only on the part of the environment a safe declaration
may use: the constants allowed at `safe` and the equations allowed at `safe`.

* **Blocks keep to their names** (`InductDecl.TermData`, `Block.WF.termData`): the computation
  and η rules of a block mention, outside type positions, only its own constructors and
  recursors, its containers' constructors, and the constants at term positions of the terms its
  block check judges.
* **The safe part is closed** (`SafeClosed`, `TypedEnvExt.safeClosed_of_empty`): in every
  environment admitted from the empty one, the unfoldings of the safe constants and both sides of
  the safe equations mention, at term positions, only safe constants, and a constructor has the
  safety of its type former. Proved for every admission, not assumed.
* **Conservativity** (`TypedDefEq.safePart`): a judgment derived in a safe declaration, over a
  context whose `let` values keep to the safe constants, is derived in the safe part of the
  environment (`Env.safePart`) with the safe equations. Every constant a safe derivation looks
  up stands at a term position of one of its judgments (`termConsts_of_typedDefEq`), or is the
  type former of such a constructor. Types are not tracked: the invariant constrains terms at
  term positions only.
* **Unsafe and partial declarations change no safe derivation** (`TypedDefEq.of_safe_le`,
  `TypedDefEq.of_mutual`, `TypedDefEq.of_extend_not_allowed`): what is derived in a safe
  declaration after a block of `partial` or `unsafe` definitions, or after one constant a safe
  declaration may not use, is derived before it.
* **From `safe` to every safety** (`TypedDefEq.safeMono`, `TypedDefEq.inBlock`): a derivation at
  `safe` is one at every safety, also once a block of fresh records is declared. A value Lean's
  kernel types for a `partial` definition received alone, at `safe` before the definition is
  declared, is thus typed when the definition is read as its block, at `partial` with the block
  declared: reading a `partial` definition as the block its `all` names refuses no definition
  the kernel admits.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-! ## 1. Telescopes -/

namespace Expr

variable {P : Name → Prop}

/-- The domains of a `λ` telescope are type positions. -/
theorem termConsts_lamTel : ∀ (bs : List Expr) {b : Expr},
    (lamTel bs b).TermConsts P ↔ b.TermConsts P
  | [], _ => Iff.rfl
  | _ :: bs, _ => termConsts_lamTel bs

theorem termConsts_bvarsFrom (k : Nat) : ∀ n, ∀ a ∈ bvarsFrom k n, a.TermConsts P
  | 0 => fun _ h => nomatch h
  | n + 1 => by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · trivial
    · exact termConsts_bvarsFrom k n a ha

theorem termConsts_substArgs : ∀ {B : Expr} {as : List Expr}, B.TermConsts P →
    (∀ a ∈ as, a.TermConsts P) → (substArgs B as).TermConsts P
  | _, [], hB, _ => hB
  | B, a :: as, hB, has =>
    termConsts_substArgs (B := B.inst a as.length) (as := as)
      (TermConsts.inst (has a List.mem_cons_self) B _ hB)
      (fun x hx => has x (List.mem_cons_of_mem _ hx))

end Expr

/-! ## 2. What a block generates keeps to its names -/

namespace InductDecl

open Expr

variable {P : Name → Prop} {decl : InductDecl}

/-- **The terms of a block keep to `P` at term positions**: its constructors and recursors
satisfy `P`, and so do the constants at term positions of its containers' arguments, of its
constructors' result indices and field types, and of the indices of its recursive fields; a
recursive field names a type former of the block. -/
structure TermData (P : Name → Prop) (decl : InductDecl) : Prop where
  ctorName : ∀ dc ∈ decl.ctors, P dc.2.name
  recursor : ∀ j < decl.ntypes, P (decl.recNameOf j)
  container : ∀ {j : Nat} {C : Container}, decl.containerOf j = some C →
    ∀ a ∈ C.args, a.TermConsts P
  ret : ∀ dc ∈ decl.ctors, ∀ e ∈ dc.2.ret, e.TermConsts P
  fieldType : ∀ dc ∈ decl.ctors, ∀ f ∈ dc.2.fields, f.type.TermConsts P
  recField : ∀ dc ∈ decl.ctors, ∀ f ∈ dc.2.fields, ∀ {xs : List Expr} {j : Nat}
    {is : List Expr}, f.kind = .recursive xs j is → j < decl.ntypes ∧ ∀ e ∈ is, e.TermConsts P

theorem termConsts_toRec {e : Expr} : (decl.toRec e).TermConsts P ↔ e.TermConsts P :=
  termConsts_instL _ _

theorem TermData.ctorApp (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) {k : Nat} {fs : List Expr} (hfs : ∀ e ∈ fs, e.TermConsts P) :
    (decl.ctorApp d c k fs).TermConsts P := by
  unfold InductDecl.ctorApp
  split
  · next C hC =>
    refine termConsts_appN.2 ⟨h.ctorName _ hdc, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact (termConsts_liftN _ _ _).2 (h.container hC a' ha')
    · exact hfs a ha
  · refine termConsts_appN.2 ⟨h.ctorName _ hdc, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact termConsts_bvarsFrom _ _ a ha
    · exact hfs a ha

theorem TermData.recHead (h : TermData P decl) {j : Nat} (hj : j < decl.ntypes) (nf n : Nat) :
    (decl.recHead nf n j).TermConsts P := by
  unfold InductDecl.recHead
  refine termConsts_appN.2 ⟨h.recursor j hj, fun a ha => ?_⟩
  simp only [List.mem_append] at ha
  rcases ha with (ha | ha) | ha <;> exact termConsts_bvarsFrom _ _ a ha

theorem TermData.ihValue (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) {rf : Nat × List Expr × Nat × List Expr}
    (hrf : rf ∈ recFields c.fields) : (decl.ihValue c.fields.length rf).TermConsts P := by
  obtain ⟨hp, hk⟩ := mem_recFields hrf
  obtain ⟨hj, his⟩ := h.recField _ hdc _ (List.getElem_mem hp) hk
  obtain ⟨p, xs, j, is⟩ := rf
  unfold InductDecl.ihValue
  refine (termConsts_lamTel _).2 ⟨termConsts_appN.2 ⟨h.recHead hj _ _, fun a ha => ?_⟩,
    termConsts_appN.2 ⟨trivial, termConsts_bvarsFrom _ _⟩⟩
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha'
  exact (termConsts_liftN _ _ _).2 ((termConsts_liftN _ _ _).2 (termConsts_toRec.2 (his e he)))

theorem TermData.ruleRet (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) : ∀ e ∈ decl.ruleRet c, e.TermConsts P := by
  intro a ha
  unfold InductDecl.ruleRet at ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact (termConsts_liftN _ _ _).2 (termConsts_toRec.2 (h.ret _ hdc e he))

theorem TermData.ruleCtorApp (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) : (decl.ruleCtorApp d c).TermConsts P := by
  unfold InductDecl.ruleCtorApp
  exact termConsts_toRec.2 (h.ctorApp hdc (termConsts_bvarsFrom _ _))

/-- A computation rule keeps to the block's names. -/
theorem TermData.iotaRule (h : TermData P decl) {m d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) :
    (decl.iotaRule m d c).lhs.TermConsts P ∧ (decl.iotaRule m d c).rhs.TermConsts P := by
  have hd := lt_ntypes_of_mem_ctors hdc
  unfold InductDecl.iotaRule
  refine ⟨(termConsts_lamTel _).2
      ⟨termConsts_appN.2 ⟨h.recHead hd _ _, h.ruleRet hdc⟩, h.ruleCtorApp hdc⟩,
    (termConsts_lamTel _).2 (termConsts_appN.2 ⟨trivial, fun a ha => ?_⟩)⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact termConsts_bvarsFrom _ _ a ha
  · obtain ⟨rf, hrf, rfl⟩ := List.mem_map.mp ha
    exact h.ihValue hdc hrf

theorem TermData.projection (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) (hrec : P (recName (decl.typeName d))) {prev : List Expr}
    {i : Nat} (hprev : ∀ e ∈ prev, e.TermConsts P) :
    (decl.projection d c prev i).TermConsts P := by
  have hf : (c.fields.getD i default).type.TermConsts P := by
    rw [List.getD_eq_getElem?_getD]
    cases hi : c.fields[i]? with
    | none => trivial
    | some f =>
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      exact h.fieldType _ hdc _ (List.getElem_mem hlt)
  have hT : (substArgs (((c.fields.getD i default).type).liftN 1 i) prev).TermConsts P :=
    termConsts_substArgs ((termConsts_liftN _ _ _).2 hf) hprev
  have hm : ∀ j, (decl.projMotive d
      (substArgs (((c.fields.getD i default).type).liftN 1 i) prev) j).TermConsts P := by
    intro j
    unfold InductDecl.projMotive
    split
    · exact (termConsts_liftN _ _ _).2 hT
    · exact (termConsts_lamTel _).2 ⟨(termConsts_liftN _ _ _).2 hT, (termConsts_liftN _ _ _).2 hT⟩
  unfold InductDecl.projection
  refine termConsts_appN.2 ⟨hrec, fun a ha => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ((ha | ha) | ha) | rfl
  · exact termConsts_bvarsFrom _ _ a ha
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    exact hm j
  · obtain ⟨⟨j, c'⟩, -, rfl⟩ := List.mem_map.mp ha
    refine (termConsts_lamTel _).2 ?_
    split <;> trivial
  · trivial

theorem TermData.projectionsUpTo (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) (hrec : P (recName (decl.typeName d))) :
    ∀ n, ∀ e ∈ decl.projectionsUpTo d c n, e.TermConsts P
  | 0 => fun _ hm => nomatch hm
  | n + 1 => by
    intro e he
    simp only [InductDecl.projectionsUpTo, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h.projectionsUpTo hdc hrec n e he
    · exact h.projection hdc hrec (h.projectionsUpTo hdc hrec n)

/-- An η rule keeps to the block's names. -/
theorem TermData.etaRule (h : TermData P decl) {d : Nat} {c : Constructor}
    (hdc : (d, c) ∈ decl.ctors) (hrec : P (recName (decl.typeName d))) :
    (decl.etaRule d c).lhs.TermConsts P ∧ (decl.etaRule d c).rhs.TermConsts P :=
  ⟨(termConsts_lamTel _).2 trivial,
    (termConsts_lamTel _).2 (h.ctorApp hdc (h.projectionsUpTo hdc hrec _))⟩

/-- **The equations of a block keep to its names.** -/
theorem TermData.equations (h : TermData P decl) :
    ∀ df ∈ decl.iotaRules ++ decl.etaRules, df.lhs.TermConsts P ∧ df.rhs.TermConsts P := by
  intro df hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.mp hv
    exact h.iotaRule (List.getElem_mem hm)
  · unfold InductDecl.etaRules at hv
    split at hv
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hv
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨hs, -⟩ := structCtor_spec hc
      obtain ⟨hlt, t, ht, -, htc⟩ := structLike_spec hs
      have hrec : P (recName (decl.typeName d)) := by
        have := h.recursor d (Nat.lt_of_lt_of_le hlt norig_le_ntypes)
        unfold InductDecl.recNameOf at this
        rwa [ite_eq_left hlt] at this
      exact h.etaRule (mem_ctors.mpr ⟨t, ht, by rw [htc]; exact List.mem_singleton_self _⟩) hrec
    · cases hv

end InductDecl

namespace Block

open Expr

variable {P : Name → Prop}

/-- A judgment whose first judged term keeps to `P` at term positions. -/
def Judgment.TermConsts (J : Judgment) (P : Name → Prop) : Prop :=
  ∀ U Γ e e' A, J U Γ e e' A → e.TermConsts P

theorem Judgment.ArgsWF.termConsts {J : Judgment} (hJ : J.TermConsts P) {U : Nat}
    {Γ : List Expr} : ∀ {as Δ : List Expr}, J.ArgsWF U Γ as Δ → ∀ a ∈ as, a.TermConsts P
  | [], _, _ => fun _ hm => nomatch hm
  | _ :: _, _ :: _, ⟨ha, has⟩ => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hJ _ _ _ _ _ ha
    · exact Judgment.ArgsWF.termConsts hJ has x hx
  | _ :: _, [], h => False.elim h

theorem FieldsWF.termConsts {J : Judgment} (hJ : J.TermConsts P) {decl : InductDecl} :
    ∀ {Γ : List Expr} {fs : List Field}, FieldsWF J decl Γ fs → ∀ f ∈ fs,
      f.type.TermConsts P ∧ ∀ {xs : List Expr} {j : Nat} {is : List Expr},
        f.kind = .recursive xs j is → j < decl.ntypes ∧ ∀ e ∈ is, e.TermConsts P
  | _, [], _ => fun _ hm => nomatch hm
  | _, _ :: _, ⟨hf, hfs⟩ => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨-, hty, -, hk⟩ := hf
      refine ⟨hJ _ _ _ _ _ hty, fun {xs j is} hkind => ?_⟩
      rw [hkind] at hk
      obtain ⟨hj, -, his, -⟩ := hk
      exact ⟨hj, Judgment.ArgsWF.termConsts hJ his⟩
    · exact FieldsWF.termConsts hJ hfs x hx

/-- **The block check over judgments that keep to `P` makes the block keep to `P`**, once its
declared constructors and its recursors satisfy `P`; an auxiliary constructor is its container's,
typed by the check. -/
theorem WF.termData {J JT : Judgment} (hJ : J.TermConsts P) (hT : JT.TermConsts P)
    {inEnv : InductDecl → Prop} {decl : InductDecl} (h : WF J inEnv JT decl)
    (hctor : ∀ dc ∈ decl.ctors, dc.1 < decl.norig → P dc.2.name)
    (hrec : ∀ j < decl.ntypes, P (decl.recNameOf j)) : InductDecl.TermData P decl := by
  obtain ⟨-, haux, -, htypes, hctors⟩ := h
  have hcont : ∀ {j : Nat} {C : Container}, decl.containerOf j = some C →
      ∀ a ∈ C.args, a.TermConsts P := by
    intro j C hC a ha
    unfold InductDecl.containerOf at hC
    cases ht : decl.types[j]? with
    | none => simp [ht] at hC
    | some t =>
      simp only [ht, Option.bind_some] at hC
      have h4 := (htypes t (List.mem_of_getElem? ht)).2.2.2
      rw [hC] at h4
      obtain ⟨-, happ, -⟩ := h4
      exact (termConsts_appN.1 (hJ _ _ _ _ _ happ)).2 a ha
  refine ⟨fun dc hdc => ?_, hrec, hcont,
    fun dc hdc => Judgment.ArgsWF.termConsts hT (hctors dc hdc).2.1,
    fun dc hdc f hf => (FieldsWF.termConsts hT (hctors dc hdc).1 f hf).1,
    fun dc hdc f hf => (FieldsWF.termConsts hT (hctors dc hdc).1 f hf).2⟩
  obtain ⟨d, c⟩ := dc
  by_cases hd : d < decl.norig
  · exact hctor _ hdc hd
  · obtain ⟨t, ht, -⟩ := InductDecl.mem_ctors.mp hdc
    have hmem : t ∈ decl.types.drop decl.norig := by
      apply List.mem_of_getElem? (i := d - decl.norig)
      rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt hd)]
      exact ht
    obtain ⟨C, hC'⟩ := Option.isSome_iff_exists.1 (haux t hmem)
    have hC : decl.containerOf d = some C := by simp [InductDecl.containerOf, ht, hC']
    have h4 := (hctors _ hdc).2.2.2
    rw [hC] at h4
    have h5 : (decl.ctorApp d c 0 []).TermConsts P := hT _ _ _ _ _ h4
    unfold InductDecl.ctorApp at h5
    rw [hC] at h5
    exact (termConsts_appN.1 h5).1

end Block

/-! ## 3. The safe part of an environment -/

/-- A constant a safe declaration may use: declared, and neither `unsafe` nor `partial`. -/
def Env.SafeConst (E : Env) (c : Name) : Prop :=
  ∃ ci, E.lookup c = some ci ∧ constAllowed .safe ci

theorem Env.SafeConst.mono {E E' : Env}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci) {c : Name}
    (h : E.SafeConst c) : E'.SafeConst c :=
  let ⟨ci, h1, h2⟩ := h
  ⟨ci, hlk h1, h2⟩

theorem Env.SafeConst.allowed {E : Env} {c : Name} {ci : ConstInfo} (h : E.SafeConst c)
    (hc : E.lookup c = some ci) : constAllowed .safe ci := by
  obtain ⟨ci', h1, h2⟩ := h
  rw [hc] at h1
  cases h1
  exact h2

theorem constAllowed_safe_iff {ci : ConstInfo} :
    constAllowed .safe ci ↔ ci.isUnsafe = false ∧ ci.isPartial = false := by
  simp [constAllowed]

theorem constAllowed_defnInfo {nm : Name} {U : Nat} {ty v : Expr} {s : DefinitionSafety}
    (h : constAllowed .safe (.defnInfo nm U ty v s)) : s = .safe := by
  cases s <;> simp_all [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]

theorem ConstInfo.isPartial_of_inductOf {ci : ConstInfo} {I : Name}
    (h : ci.inductOf? = some I) : ci.isPartial = false := by
  cases ci <;> first | rfl | cases h

theorem natInductInfo_allowed : constAllowed .safe natInductInfo :=
  constAllowed_safe_iff.2 ⟨rfl, rfl⟩

/-- **The safe part of an environment**: the constants a safe declaration may use. -/
def Env.safePart (E : Env) : Env where
  lookup n := (E.lookup n).filter fun ci => !ci.isUnsafe && !ci.isPartial
  quotInit := E.quotInit

theorem Env.safePart_lookup {E : Env} {n : Name} {ci : ConstInfo} :
    E.safePart.lookup n = some ci ↔ E.lookup n = some ci ∧ constAllowed .safe ci := by
  simp [Env.safePart, constAllowed_safe_iff]

/-- **The safe part is closed**: the unfoldings of the constants a safe declaration may use and
both sides of the equations it may use keep to those constants at term positions, and a
constructor has the safety of its type former. -/
structure SafeClosed (E : Env) (eqs : Equation → Prop) : Prop where
  value : ∀ {c ci v}, E.lookup c = some ci → constAllowed .safe ci → ci.deltaValue? = some v →
    v.TermConsts E.SafeConst
  eqn : ∀ {df}, eqs df → eqAllowed .safe df →
    df.lhs.TermConsts E.SafeConst ∧ df.rhs.TermConsts E.SafeConst
  ctor : ∀ {n ci I}, E.lookup n = some ci → ci.inductOf? = some I →
    ∃ ti, E.lookup I = some ti ∧ ti.isUnsafe = ci.isUnsafe

namespace SafeClosed

variable {E : Env} {eqs : Equation → Prop}

/-- The invariant of `termConsts_of_typedDefEq`, in a larger environment. -/
theorem termConstsEnv_of_le (h : SafeClosed E eqs) {E' : Env}
    (hle : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci) :
    TermConstsEnv E'.SafeConst E eqs .safe where
  allowed hc hall := ⟨_, hle hc, hall⟩
  value hc hall hv := (h.value hc hall hv).mono fun _ hs => hs.mono hle
  eqn hdf hal := ⟨(h.eqn hdf hal).1.mono fun _ hs => hs.mono hle,
    (h.eqn hdf hal).2.mono fun _ hs => hs.mono hle⟩

theorem terms (h : SafeClosed E eqs) : TermConstsEnv E.SafeConst E eqs .safe :=
  h.termConstsEnv_of_le id

/-- A constructor whose type former a safe declaration may use may be used too. -/
theorem ctorAllowed (h : SafeClosed E eqs) {n I : Name} {ci : ConstInfo}
    (hn : E.lookup n = some ci) (hI : ci.inductOf? = some I) (hI' : E.SafeConst I) :
    constAllowed .safe ci := by
  obtain ⟨ti, h1, h2⟩ := h.ctor hn hI
  exact constAllowed_safe_iff.2 ⟨h2.symm.trans (constAllowed_safe_iff.1 (hI'.allowed h1)).1,
    ConstInfo.isPartial_of_inductOf hI⟩

/-- The type former of a constructor a safe declaration may use may be used too. -/
theorem inductAllowed (h : SafeClosed E eqs) {n I : Name} {ci ti : ConstInfo}
    (hn : E.lookup n = some ci) (hI : ci.inductOf? = some I) (hall : constAllowed .safe ci)
    (hti : E.lookup I = some ti) (hp : ti.isPartial = false) : constAllowed .safe ti := by
  obtain ⟨ti', h1, h2⟩ := h.ctor hn hI
  rw [hti] at h1
  cases h1
  exact constAllowed_safe_iff.2 ⟨h2.trans (constAllowed_safe_iff.1 hall).1, hp⟩

/-- **Extending a closed safe part**: the new records' unfoldings and the new equations keep to
the safe constants, and the new constructors have the safety of their type formers. -/
theorem extend (h : SafeClosed E eqs) {E' : Env} {eqs' : Equation → Prop}
    (hle : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    {New : ConstInfo → Prop}
    (hcases : ∀ {c ci}, E'.lookup c = some ci → E.lookup c = some ci ∨ New ci)
    (hval : ∀ {ci v}, New ci → constAllowed .safe ci → ci.deltaValue? = some v →
      v.TermConsts E'.SafeConst)
    (hctor : ∀ {ci I}, New ci → ci.inductOf? = some I →
      ∃ ti, E'.lookup I = some ti ∧ ti.isUnsafe = ci.isUnsafe)
    (heqs : ∀ {df}, eqs' df → eqAllowed .safe df →
      eqs df ∨ (df.lhs.TermConsts E'.SafeConst ∧ df.rhs.TermConsts E'.SafeConst)) :
    SafeClosed E' eqs' where
  value hc hall hv := by
    rcases hcases hc with hc | hn
    · exact (h.termConstsEnv_of_le hle).value hc hall hv
    · exact hval hn hall hv
  eqn hdf hal := by
    rcases heqs hdf hal with hdf | h'
    · exact (h.termConstsEnv_of_le hle).eqn hdf hal
    · exact h'
  ctor hc hI := by
    rcases hcases hc with hc | hn
    · obtain ⟨ti, h1, h2⟩ := h.ctor hc hI
      exact ⟨ti, hle h1, h2⟩
    · exact hctor hn hI

end SafeClosed

theorem SafeClosed.empty : SafeClosed Env.empty (fun _ => False) where
  value h := by cases h
  eqn h := h.elim
  ctor h := by cases h

/-- Every record of a block has the block's safety. -/
theorem Block.blockInfos_isUnsafe {decl : InductDecl} {isUnsafe : Bool} {ci : ConstInfo}
    (h : ci ∈ Block.blockInfos decl isUnsafe) : ci.isUnsafe = isUnsafe := by
  simp only [Block.blockInfos, List.mem_append, List.mem_map] at h
  rcases h with (⟨t, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨d, _, rfl⟩ <;> rfl

theorem quotInfos_safeConst {E : Env} : ∀ ci ∈ quotInfos, E.addQuot.SafeConst ci.name := by
  intro ci hci
  refine ⟨ci, Env.addQuot_lookup_quot E hci, ?_⟩
  simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
  rcases hci with rfl | rfl | rfl | rfl <;> exact constAllowed_safe_iff.2 ⟨rfl, rfl⟩

/-! ## 4. Every admission keeps the safe part closed -/

/-- **Admission keeps the safe part closed.** -/
theorem TypedDeclStep.safeClosed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st')
    (hS : SafeClosed st.1 st.2) : SafeClosed st'.1 st'.2 := by
  have hnil : ∀ {P : Name → Prop}, ∀ d ∈ ([] : List LocalDecl), d.TermConsts P :=
    fun _ h => nomatch h
  cases h with
  | addAxiom nm U ty isUnsafe u hfresh =>
    exact hS.extend (Env.LE.extend hfresh).lookup (New := (· = .axiomInfo nm U ty isUnsafe))
      (fun hc => (Env.lookup_extend_cases hc).symm) (by rintro _ _ rfl _ hv; cases hv)
      (by rintro _ _ rfl hI; cases hI) (fun hdf _ => .inl hdf)
  | addDef nm U ty val s u hfresh _ _ _ _ _ _ hval =>
    have hLE := Env.LE.extend (ci := .defnInfo nm U ty val s) hfresh
    exact hS.extend hLE.lookup (New := (· = .defnInfo nm U ty val s))
      (fun hc => (Env.lookup_extend_cases hc).symm)
      (by
        rintro _ _ rfl _ hv
        cases hv
        exact (termConsts_of_typedDefEq (hS.termConstsEnv_of_le hLE.lookup) hval hnil).1)
      (by rintro _ _ rfl hI; cases hI) (fun hdf _ => .inl hdf)
  | addThm nm U ty val u hfresh _ _ _ _ _ hval =>
    have hLE := Env.LE.extend (ci := .thmInfo nm U ty val) hfresh
    exact hS.extend hLE.lookup (New := (· = .thmInfo nm U ty val))
      (fun hc => (Env.lookup_extend_cases hc).symm)
      (by
        rintro _ _ rfl _ hv
        cases hv
        exact (termConsts_of_typedDefEq (hS.termConstsEnv_of_le hLE.lookup) hval hnil).1)
      (by rintro _ _ rfl hI; cases hI) (fun hdf _ => .inl hdf)
  | addOpaque nm U ty val isUnsafe u hfresh =>
    exact hS.extend (Env.LE.extend hfresh).lookup (New := (· = .opaqueInfo nm U ty val isUnsafe))
      (fun hc => (Env.lookup_extend_cases hc).symm) (by rintro _ _ rfl _ hv; cases hv)
      (by rintro _ _ rfl hI; cases hI) (fun hdf _ => .inl hdf)
  | addMutual U s defs _ hs _ _ hfresh hnodup =>
    refine hS.extend (Env.LE.foldl_extend hfresh hnodup).lookup
      (New := (· ∈ mutualInfos U s defs)) ?_ ?_ ?_ (fun hdf _ => .inl hdf)
    · intro c ci hc
      rcases Env.lookup_foldl_extend hc with ⟨hm, -⟩ | hc
      · exact .inr hm
      · exact .inl hc
    · intro ci v hn hall _
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hn
      exact absurd (constAllowed_defnInfo hall) hs
    · intro ci I hn hI
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hn
      cases hI
  | @addQuot E _ _ _ hfresh =>
    refine hS.extend (Env.LE.addQuot hfresh).lookup (New := (· ∈ quotInfos)) ?_ ?_ ?_ ?_
    · intro c ci hc
      rcases Env.addQuot_lookup_cases hc with ⟨hm, -⟩ | hc
      · exact .inr hm
      · exact .inl hc
    · intro ci v hn _ hv
      simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> cases hv
    · intro ci I hn hI
      simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> cases hI
    · intro df hdf _
      rcases hdf with hdf | rfl
      · exact .inl hdf
      · refine .inr ⟨(Expr.termConsts_lamTel _).2 ?_,
          (Expr.termConsts_lamTel _).2 ⟨trivial, trivial⟩⟩
        have hL := quotInfos_safeConst (E := E)
          (.quotInfo quotLiftName 2 canonicalQuotLiftType .lift) (by simp [quotInfos])
        have hM := quotInfos_safeConst (E := E)
          (.quotInfo quotMkName 1 canonicalQuotMkType .ctor) (by simp [quotInfos])
        simp only [quotLiftRedex, Expr.TermConsts, and_true]
        exact ⟨hL, hM⟩
  | @addInductive E eqs isUnsafe decl _ _ hfresh hnodup hwf =>
    have hLE := Env.LE.foldl_extend hfresh hnodup
    refine hS.extend hLE.lookup (New := (· ∈ Block.blockInfos decl isUnsafe)) ?_ ?_ ?_ ?_
    · intro c ci hc
      rcases Env.lookup_foldl_extend hc with ⟨hm, -⟩ | hc
      · exact .inr hm
      · exact .inl hc
    · intro ci v hn _ hv
      rw [Block.blockInfos_noDelta decl isUnsafe ci hn] at hv
      cases hv
    · intro ci I hn hI
      obtain ⟨ti, hti, rfl, -⟩ := Block.blockInfos_ctorsListed decl isUnsafe hn hI
      have hti' := Block.typeInfos_sublist decl isUnsafe ti hti
      exact ⟨ti, Env.lookup_foldl_extend_of_mem hnodup hti',
        (Block.blockInfos_isUnsafe hti').trans (Block.blockInfos_isUnsafe hn).symm⟩
    · intro df hdf hal
      rcases hdf with hdf | hdf
      · exact .inl hdf
      right
      obtain ⟨df₀, hdf₀, rfl⟩ := List.mem_map.mp hdf
      cases isUnsafe
      · rw [ite_eq_right Bool.false_ne_true] at hwf
        -- the type formers' environment, in which the constructors are checked
        have hTS : SafeClosed ((Block.typeInfos decl false).foldl Env.extend E) eqs := by
          refine hS.extend (Env.LE.foldl_extend (fun ci hci => hfresh ci
              (Block.typeInfos_sublist decl false ci hci)) (Block.typeInfos_nodup hnodup)).lookup
            (New := (· ∈ Block.typeInfos decl false)) ?_ ?_ ?_ (fun hdf _ => .inl hdf)
          · intro c ci hc
            rcases Env.lookup_foldl_extend hc with ⟨hm, -⟩ | hc
            · exact .inr hm
            · exact .inl hc
          · intro ci v hn _ hv
            rw [Block.blockInfos_noDelta decl false ci (Block.typeInfos_sublist decl false ci hn)]
              at hv
            cases hv
          · intro ci I hn hI
            obtain ⟨t, -, rfl⟩ := List.mem_map.mp hn
            cases hI
        have hTle : ∀ {c ci},
            ((Block.typeInfos decl false).foldl Env.extend E).lookup c = some ci →
              ((Block.blockInfos decl false).foldl Env.extend E).lookup c = some ci := by
          intro c ci hc
          rcases Env.lookup_foldl_extend hc with ⟨hm, rfl⟩ | hc
          · exact Env.lookup_foldl_extend_of_mem hnodup (Block.typeInfos_sublist decl false ci hm)
          · exact hLE.lookup hc
        have hcd : ∀ (Γ : List Expr), ∀ d ∈ Γ.map LocalDecl.cdecl,
            d.TermConsts ((Block.blockInfos decl false).foldl Env.extend E).SafeConst := by
          intro Γ d hd
          obtain ⟨A, -, rfl⟩ := List.mem_map.mp hd
          trivial
        have hTD := Block.WF.termData
          (fun U Γ e e' A hJ =>
            (termConsts_of_typedDefEq (hS.termConstsEnv_of_le hLE.lookup) hJ (hcd Γ)).1)
          (fun U Γ e e' A hJ =>
            (termConsts_of_typedDefEq (hTS.termConstsEnv_of_le hTle) hJ (hcd Γ)).1)
          hwf
          (fun dc hdc hlt => by
            have hmem : Block.ctorInfo decl false dc.1 dc.2 ∈ Block.blockInfos decl false :=
              List.mem_append_left _ (List.mem_append_right _
                (List.mem_map_of_mem (List.mem_filter.mpr ⟨hdc, decide_eq_true hlt⟩)))
            exact ⟨_, Env.lookup_foldl_extend_of_mem hnodup hmem,
              Block.blockInfos_allowed decl false _ hmem⟩)
          (fun j hj => by
            have hmem : Block.recInfo decl false j ∈ Block.blockInfos decl false :=
              List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hj))
            exact ⟨_, Env.lookup_foldl_extend_of_mem hnodup hmem,
              Block.blockInfos_allowed decl false _ hmem⟩)
        exact hTD.equations df₀ hdf₀
      · exact nomatch hal rfl

theorem TypedEnvExt.safeClosed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {st st' : Env × (Equation → Prop)} (h : TypedEnvExt ext pg policy st st')
    (hS : SafeClosed st.1 st.2) : SafeClosed st'.1 st'.2 := by
  induction h with
  | refl => exact hS
  | step _ hs ih => exact hs.safeClosed ih

/-- **In every environment admitted from the empty one, the safe part is closed.** -/
theorem TypedEnvExt.safeClosed_of_empty {ext : Bool} {pg : ProjGuardPolicy}
    {policy : AxiomPolicy} {E : Env} {eqs : Equation → Prop}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) : SafeClosed E eqs :=
  h.safeClosed (st := (Env.empty, fun _ => False)) SafeClosed.empty

/-! ## 5. Conservativity -/

/-- **A safe derivation stays in the safe part**: over a context whose `let` values keep to the
safe constants, a judgment derived at `safe` is derived in the safe part of the environment with
the safe equations. -/
theorem TypedDefEq.safePart {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (hS : SafeClosed E eqs) (H : TypedDefEq ext pg E eqs U .safe Γ e₁ e₂ A) :
    (∀ d ∈ Γ, d.TermConsts E.SafeConst) →
      TypedDefEq ext pg E.safePart (fun df => eqs df ∧ eqAllowed .safe df) U .safe Γ
        e₁ e₂ A := by
  have hT := hS.terms
  induction H with
  | bvar h => intro _; exact .bvar h
  | symm _ ih => intro hΓ; exact .symm (ih hΓ)
  | trans _ _ ih1 ih2 => intro hΓ; exact .trans (ih1 hΓ) (ih2 hΓ)
  | sortDF h1 h2 h3 => intro _; exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 =>
    intro _; exact .constDF (Env.safePart_lookup.2 ⟨h1, h2⟩) h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => intro hΓ; exact .appDF (ihf hΓ) (iha hΓ)
  | lamDF _ _ ihA ihb =>
    intro hΓ; exact .lamDF (ihA hΓ) (ihb (List.forall_mem_cons.2 ⟨trivial, hΓ⟩))
  | forallEDF _ _ ihA ihB =>
    intro hΓ; exact .forallEDF (ihA hΓ) (ihB (List.forall_mem_cons.2 ⟨trivial, hΓ⟩))
  | defeqDF _ _ ihAB ihe => intro hΓ; exact .defeqDF (ihAB hΓ) (ihe hΓ)
  | beta _ _ ihe iha =>
    intro hΓ; exact .beta (ihe (List.forall_mem_cons.2 ⟨trivial, hΓ⟩)) (iha hΓ)
  | eta _ ihe => intro hΓ; exact .eta (ihe hΓ)
  | proofIrrel _ _ _ ihp ih1 ih2 => intro hΓ; exact .proofIrrel (ihp hΓ) (ih1 hΓ) (ih2 hΓ)
  | delta h1 h2 h3 h4 h5 h6 h7 =>
    intro _; exact .delta (Env.safePart_lookup.2 ⟨h1, h2⟩) h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => intro _; exact .extra ⟨h1, h2⟩ h2 h3 h4 h5 h6 h7
  | bvarZeta h1 h2 => intro _; exact .bvarZeta h1 h2
  | letDF h _ hv _ ihA ihv ihb =>
    intro hΓ
    exact .letDF h (ihA hΓ) (ihv hΓ)
      (ihb (List.forall_mem_cons.2 ⟨(termConsts_of_typedDefEq hT hv hΓ).1, hΓ⟩))
  | zeta h hv _ ihv ihb =>
    intro hΓ
    exact .zeta h (ihv hΓ)
      (ihb (List.forall_mem_cons.2 ⟨(termConsts_of_typedDefEq hT hv hΓ).1, hΓ⟩))
  | natLitDF h hn _ ih =>
    intro hΓ; exact .natLitDF h (Env.safePart_lookup.2 ⟨hn, natInductInfo_allowed⟩) (ih hΓ)
  | strLitDF h hs _ ih =>
    intro hΓ
    obtain ⟨ci, h1, h2⟩ := hs
    exact .strLitDF h ⟨ci, Env.safePart_lookup.2 ⟨h1, h2⟩, h2⟩ (ih hΓ)
  | projDF hext hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope hsort _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    intro hΓ
    have htn : E.SafeConst _ :=
      (Expr.termConsts_appN.1 (termConsts_of_typedDefEq hT hsort hΓ).1).1
    have hall := htn.allowed hl
    exact .projDF hext (Env.safePart_lookup.2 ⟨hl, hall⟩)
      (Env.safePart_lookup.2 ⟨hlc, hS.ctorAllowed hlc rfl htn⟩) hΓT (fun hidden => ihT hidden hΓ)
      hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope (ihsort hΓ) (ihs hΓ) hrTys hstepDoms
      hstepBodies hr0
      hsteps hrnext (fun k h1 h2 h3 => ihdep k h1 h2 h3 hΓ) hfinal (ihfield hΓ) hallowed
  | projBeta hext hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ h1 _ ihargs ih1 ih2 =>
    intro hΓ
    have hp := (termConsts_of_typedDefEq hT h1 hΓ).1
    have hc : E.SafeConst _ := (Expr.termConsts_appN.1 hp.2).1
    exact .projBeta hext (Env.safePart_lookup.2 ⟨hl, hp.1.allowed hl⟩)
      (Env.safePart_lookup.2 ⟨hlc, hc.allowed hlc⟩) hΔC hls hi hargs hval haTys haDoms
      haBodies ha0 hasteps hanext (fun k => ihargs k hΓ) (ih1 hΓ) (ih2 hΓ)
  | structEta hext hl hlc hΔC hls hparams _ h2 ihe ihs =>
    intro hΓ
    have hc : E.SafeConst _ :=
      (Expr.termConsts_appN.1 (termConsts_of_typedDefEq hT h2 hΓ).1).1
    have hcall := hc.allowed hlc
    exact .structEta hext (Env.safePart_lookup.2 ⟨hl, hS.inductAllowed hlc rfl hcall hl rfl⟩)
      (Env.safePart_lookup.2 ⟨hlc, hcall⟩) hΔC hls hparams (ihe hΓ) (ihs hΓ)

/-- **What a safe declaration derives depends only on the safe part**: a safe derivation in
`E'` is one in `E` once `E` declares every constant of `E'` a safe declaration may use and has
every equation of `E'` it may use. -/
theorem TypedDefEq.of_safe_le {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (hS : SafeClosed E' eqs')
    (hlk : ∀ {c ci}, E'.lookup c = some ci → constAllowed .safe ci → E.lookup c = some ci)
    (heqs : ∀ {df}, eqs' df → eqAllowed .safe df → eqs df)
    (H : TypedDefEq ext pg E' eqs' U .safe Γ e₁ e₂ A)
    (hΓ : ∀ d ∈ Γ, d.TermConsts E'.SafeConst) : TypedDefEq ext pg E eqs U .safe Γ e₁ e₂ A :=
  (H.safePart hS hΓ).envMono (fun hc => (Env.safePart_lookup.1 hc).elim hlk)
    (fun _ h => heqs h.1 h.2)

/-- **A constant a safe declaration may not use changes no safe derivation.** -/
theorem TypedDefEq.of_extend_not_allowed {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr} {ci : ConstInfo}
    (hci : ¬ constAllowed .safe ci) (hS : SafeClosed (E.extend ci) eqs)
    (H : TypedDefEq ext pg (E.extend ci) eqs U .safe Γ e₁ e₂ A)
    (hΓ : ∀ d ∈ Γ, d.TermConsts (E.extend ci).SafeConst) :
    TypedDefEq ext pg E eqs U .safe Γ e₁ e₂ A :=
  H.of_safe_le hS
    (fun hc hall => (Env.lookup_extend_cases hc).resolve_left fun h => hci (h ▸ hall))
    (fun h _ => h) hΓ

/-- **A block of `partial` or `unsafe` definitions changes no safe derivation.** -/
theorem TypedDefEq.of_mutual {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U U' : Nat} {s : DefinitionSafety} {defs : List MutualDef}
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (hs : s ≠ .safe)
    (hS : SafeClosed ((mutualInfos U' s defs).foldl Env.extend E) eqs)
    (H : TypedDefEq ext pg ((mutualInfos U' s defs).foldl Env.extend E) eqs U .safe Γ
      e₁ e₂ A)
    (hΓ : ∀ d ∈ Γ, d.TermConsts ((mutualInfos U' s defs).foldl Env.extend E).SafeConst) :
    TypedDefEq ext pg E eqs U .safe Γ e₁ e₂ A :=
  H.of_safe_le hS
    (fun hc hall => (Env.lookup_foldl_extend hc).resolve_left fun ⟨hm, _⟩ => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hm
      exact hs (constAllowed_defnInfo hall))
    (fun h _ => h) hΓ

/-! ## 6. From `safe` to every safety -/

/-- **A derivation at `safe` is one at every safety**: a constant or an equation a safe
declaration may use may be used at every safety. -/
theorem TypedDefEq.safeMono {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} (s : DefinitionSafety) {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U .safe Γ e₁ e₂ A) :
    TypedDefEq ext pg E eqs U s Γ e₁ e₂ A := by
  have hc : ∀ {ci : ConstInfo}, constAllowed .safe ci → constAllowed s ci := fun h =>
    ⟨fun hu => (nomatch h.1 hu), fun hp => absurd rfl (h.2 hp)⟩
  have he : ∀ {df : Equation}, eqAllowed .safe df → eqAllowed s df := fun h hu => nomatch h hu
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 (hc h2) h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 (hc h2) h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra h1 (he h2) h3 h4 h5 h6 h7
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2
  | letDF h _ _ _ ihA ihv ihb => exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => exact .zeta h ihv ihb
  | natLitDF h hn _ ih => exact .natLitDF h hn ih
  | strLitDF h hs _ ih =>
      obtain ⟨ci, h1, h2⟩ := hs
      exact .strLitDF h ⟨ci, h1, hc h2⟩ ih
  | projDF hext hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
      exact .projDF hext hl hlc hΓT ihT hΔC hi hparams hindices hls1 hls2 hlsScope
        hctorScope ihsort ihs hrTys hstepDoms hstepBodies hr0 hsteps
        hrnext ihdep hfinal ihfield hallowed
  | projBeta hext hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
      exact .projBeta hext hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps
        hanext ihargs ih1 ih2
  | structEta hext hl hlc hΔC hls hparams _ _ ihe ihs =>
      exact .structEta hext hl hlc hΔC hls hparams ihe ihs

/-- **A derivation at `safe` is one at every safety in the environment extended by a block of
fresh records**: what the kernel derives for a definition checked on its own, at `safe` before it
is declared, it derives for the definition checked in its block, at the block's safety with the
block declared. -/
theorem TypedDefEq.inBlock {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} (s : DefinitionSafety) {cis : List ConstInfo}
    (hfresh : ∀ ci ∈ cis, E.lookup ci.name = none) (hnodup : (cis.map ConstInfo.name).Nodup)
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U .safe Γ e₁ e₂ A) :
    TypedDefEq ext pg (cis.foldl Env.extend E) eqs U s Γ e₁ e₂ A :=
  (H.safeMono s).envMono (Env.LE.foldl_extend hfresh hnodup).lookup fun _ h => h

end Mettapedia.Languages.Lean.Spec
