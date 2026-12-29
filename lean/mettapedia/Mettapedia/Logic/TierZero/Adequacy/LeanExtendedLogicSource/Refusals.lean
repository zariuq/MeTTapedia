module

public import Mettapedia.Languages.Lean.Spec.Admission
public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.Literals
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Values

/-!
# What the page refuses

The environment `env false` is what Lean's declaration `inductive Witness : Prop where | mk : Type → Witness` builds
(`env_admitted`): the proposition `Witness`, its constructor, its recursor and the rule of the recursor. In `env true`
the witness is declared at a name for `Prop`: `def MyProp : Type := Prop` and `inductive Witness : MyProp`. In both:

* **The witness cannot be projected out of a proof** (`no_witness`): with `x : Witness`, the term `x.0` has no type.
  What counts is the sort for which the declared type stands, so a name for `Prop` opens no way to the witness.
* **A `let` is not an application** (`no_function`, `no_application`): the term
  `let A : Type 1 := Type; fun (P : A) (y : P) => y` has a type (`let_typed`), since `P` is a type when `A` is `Type`.
  Read as an abstraction, `fun (A : Type 1) (P : A) (y : P) => y` has none, and neither has its application to `Type`.
* **A literal needs the declaration of its type** (`no_literal`). An axiom `Nat : Type` is not such a declaration
  (`no_literal_for_axiom`).

The three refusals have one reason (`sound`): in every typed equality of this environment, both sides and the type are
`Formed`, at all values that fit the context. The domains of their abstractions are types, and they have no projection
and no literal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Refusals

open Lean (DefinitionSafety)
open Lean4Lean (VLevel recName)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
open Sorts (apply graph push IsClosure apply_graph)

/-! ## The environment -/

/-- The type at which the witness is declared: `Prop`, or the name `MyProp` for it. -/
def declared : Bool → Expr
  | false => .sort .zero
  | true => .const `MyProp []

/-- The definition `def MyProp : Type := Prop`. -/
def myProp : ConstInfo := .defnInfo `MyProp 0 (.sort (.succ .zero)) (.sort .zero) .safe

/-- The environment with `MyProp` alone. -/
def start : Env := [myProp].foldl Env.extend Env.empty

/-- The declaration `inductive Witness : Prop where | mk : Type → Witness`, or the same with `MyProp` for `Prop`. -/
def witnessDecl (hidden : Bool) : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `Witness, type := declared hidden, indices := [], level := .zero,
              ctors := [⟨`Witness.mk, [],
                [⟨.sort (.succ .zero), .sort (.succ .zero), .succ (.succ .zero), .nonrecursive⟩], []⟩] }]

/-- The environment that the declaration builds. -/
def env (hidden : Bool) : Env := (Block.blockInfos (witnessDecl hidden) false).foldl Env.extend start

/-- Its equations. -/
def eqs (hidden : Bool) : Equation → Prop :=
  fun q => (fun _ => False) q ∨ q ∈ Block.blockEqns (witnessDecl hidden) false

/-- The definition is admitted from the empty environment. -/
theorem start_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False) (start, fun _ => False) :=
  .addDef `MyProp 0 (.sort (.succ .zero)) (.sort .zero) .safe (.succ (.succ .zero)) rfl
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]) nofun nofun trivial trivial
    (.sortDF trivial trivial rfl) (.sortDF trivial trivial rfl)

/-- **The declaration is admitted**, with `Prop` and with `MyProp`. -/
theorem env_admitted (hidden : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (start, fun _ => False) (env hidden, eqs hidden) := by
  have names : (Block.blockInfos (witnessDecl hidden) false).map ConstInfo.name =
      [`Witness, `Witness.mk, recName `Witness] := rfl
  refine Check.admit_of_checkB (eqL := []) (fuel := 24) nofun
    (by simp only [start, ← Check.extendN_eq]; cases hidden <;> cases pg <;> decide +kernel)
    (by cases hidden <;> decide +kernel) nofun ?_ (fun ci member => ?_) ?_
  · rw [← List.forall_mem_map (f := ConstInfo.name) (P := fun n => isQuotFamily n = false), names]
    simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
  · have named := List.mem_map_of_mem (f := ConstInfo.name) member
    rw [names] at named
    refine (Env.lookup_extend_ne Env.empty myProp fun same => ?_).trans rfl
    rw [same] at named
    simp [recName, myProp, ConstInfo.name] at named
  · rw [names]
    simp [recName]

theorem env_closed (hidden : Bool) : EnvClosed (env hidden) (eqs hidden) :=
  (env_admitted hidden .strictNeverZero {}).envClosed ((start_admitted .strictNeverZero {}).envClosed envClosed_empty)

/-- The record of `Witness`. -/
def witness (hidden : Bool) : ConstInfo :=
  .inductInfo `Witness 0 (declared hidden) 0 0 0 [`Witness] [`Witness.mk] false false false

/-- The record of `Witness.mk : Type → Witness`. -/
def witnessMk : ConstInfo :=
  .ctorInfo `Witness.mk 0 (.forallE (.sort (.succ .zero)) (.const `Witness [])) `Witness 0 0 1 false

/-- The record of the recursor. It does not depend on the declared type. -/
def witnessRec : ConstInfo := Block.recInfo (witnessDecl false) false 0

/-- `Witness → Prop`. -/
def family : Expr := .forallE (.const `Witness []) (.sort .zero)

/-- `(x : Type) → C (Witness.mk x)`, where `C` is the variable. -/
def minor : Expr := .forallE (.sort (.succ .zero)) (.app (.bvar 1) (.app (.const `Witness.mk []) (.bvar 0)))

/-- `(C : Witness → Prop) → ((x : Type) → C (Witness.mk x)) → (t : Witness) → C t`, the type of the recursor. -/
def recursorType : Expr := .forallE family (.forallE minor (.forallE (.const `Witness []) (.app (.bvar 2) (.bvar 0))))

/-- `Witness.rec C m (Witness.mk x) ≡ m x : C (Witness.mk x)`, for all `C`, `m` and `x`: the rule of the recursor. -/
def recursorRule : Equation where
  uvars := 0
  lhs := .lam family (.lam minor (.lam (.sort (.succ .zero))
    (.app (.app (.app (.const `Witness.rec []) (.bvar 2)) (.bvar 1)) (.app (.const `Witness.mk []) (.bvar 0)))))
  rhs := .lam family (.lam minor (.lam (.sort (.succ .zero)) (.app (.bvar 1) (.bvar 0))))
  type := .forallE family (.forallE minor (.forallE (.sort (.succ .zero))
    (.app (.bvar 2) (.app (.const `Witness.mk []) (.bvar 0)))))
  isUnsafe := false

theorem recursor_typed : witnessRec.type = recursorType := rfl

theorem equation_is_rule {hidden : Bool} {q : Equation} (h : eqs hidden q) : q = recursorRule :=
  h.elim False.elim fun member => List.mem_singleton.mp (show q ∈ [recursorRule] by cases hidden <;> exact member)

theorem lookup_env {hidden : Bool} {c : Lean.Name} {ci : ConstInfo} (h : (env hidden).lookup c = some ci) :
    c = `Witness ∧ ci = witness hidden ∨ c = `Witness.mk ∧ ci = witnessMk ∨ c = `Witness.rec ∧ ci = witnessRec ∨
      c = `MyProp ∧ ci = myProp := by
  have whole : env hidden = [myProp, witness hidden, witnessMk, witnessRec].foldl Env.extend Env.empty := by
    cases hidden <;> rfl
  rw [whole, Env.lookup_foldl_extend_find, show Env.empty.lookup c = none from rfl, Option.or_none] at h
  have name : ci.name = c := nameEqB_iff.mp (List.find?_some (p := fun ci : ConstInfo => nameEqB ci.name c) h)
  have member := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
  subst name
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))

/-! ## Its constants and its equation hold for the values -/

section Constants

variable {ρ : ℕ → Set ℕ} {ls : List VLevel}

theorem witness_holds : Holds (.const `Witness ls) (.const `Witness ls) (.sort .zero) ρ := .const (.sort rfl)

/-- The definition holds: `MyProp` has the value of `Prop`, which has a single element. -/
theorem unfolding_holds : Holds (.const `MyProp ls) (.sort .zero) (.sort (.succ .zero)) ρ :=
  ⟨trivial, trivial, trivial, sort_closed _, (sortValue_zero rfl).symm, (sort_closed _).inhabited⟩

/-- The witness is declared at a type. -/
theorem declared_holds (hidden : Bool) : Holds (declared hidden) (declared hidden) (.sort (.succ .zero)) ρ := by
  cases hidden
  · exact .sort rfl
  · exact unfolding_holds.trans unfolding_holds.symm

theorem mk_type : Holds (.forallE (.sort (.succ .zero)) (.const `Witness ls))
    (.forallE (.sort (.succ .zero)) (.const `Witness ls)) (.sort (.imax (.succ (.succ .zero)) .zero)) ρ :=
  .pi (fits_nil ρ) (.sort rfl) fun _ => witness_holds

theorem family_type : Holds family family (.sort (.imax .zero (.succ .zero))) ρ :=
  .pi (fits_nil ρ) witness_holds fun _ => .sort rfl

/-- `C (Witness.mk x)` is a proposition. -/
theorem instance_type {Γ : List LocalDecl} (fits : Fits Γ ρ) {i j : ℕ} (C : LocalTyLookup Γ i family)
    (x : LocalTyLookup Γ j (.sort (.succ .zero))) : Holds (.app (.bvar i) (.app (.const `Witness.mk []) (.bvar j)))
      (.app (.bvar i) (.app (.const `Witness.mk []) (.bvar j))) (.sort .zero) ρ :=
  .app (B := .sort .zero) (.var fits C) (.app (B := .const `Witness []) (.const mk_type) (.var fits x))

theorem minor_type (fits : Fits [.cdecl family] ρ) :
    Holds minor minor (.sort (.imax (.succ (.succ .zero)) .zero)) ρ :=
  .pi fits (.sort rfl) fun two => instance_type two (.succ .zeroC) .zeroC

theorem recursor_type : ∃ u, Holds recursorType recursorType (.sort u) ρ :=
  ⟨_, .pi (fits_nil ρ) family_type fun one => .pi one (minor_type one) fun two => .pi two witness_holds fun three =>
    .app (B := .sort .zero) (.var three (.succ (.succ .zeroC))) (.var three .zeroC)⟩

/-- Both sides of the rule are proofs of one proposition. -/
theorem rule_holds : Holds recursorRule.lhs recursorRule.rhs recursorRule.type ρ :=
  .lam (fits_nil ρ) family_type fun one => .lam one (minor_type one) fun two => .lam two (.sort rfl) fun three =>
    .irrelevant (instance_type three (.succ (.succ .zeroC)) .zeroC)
      (.app (a := .app (.const `Witness.mk []) (.bvar 0)) (.app (a := .bvar 1) (.app (a := .bvar 2)
        (.const recursor_type.choose_spec) (.var three (.succ (.succ .zeroC)))) (.var three (.succ .zeroC)))
        (.app (.const mk_type) (.var three .zeroC)))
      (.app (.var three (.succ .zeroC)) (.var three .zeroC))

/-- The value of a constant is an element of its type. -/
theorem constant_holds {hidden : Bool} {c : Lean.Name} {ci : ConstInfo} (found : (env hidden).lookup c = some ci)
    (ls ls' : List VLevel) : Holds (.const c ls) (.const c ls') (ci.type.instL ls) ρ := by
  rcases lookup_env found with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [show (witness hidden).type.instL ls = declared hidden by cases hidden <;> rfl]
    exact .const (declared_holds hidden)
  · exact .const mk_type
  · exact .const recursor_type.choose_spec
  · exact .const (A := .sort (.succ .zero)) (.sort rfl)

end Constants

/-- **The witness has no projection**: `Type`, the type of its field, would have to be a proposition. If the witness is
declared at `MyProp`, then the sort of the rule is equal to `MyProp`, so it has a single element and is `Prop`. -/
theorem no_projection {hidden : Bool} {pg : ProjGuardPolicy} {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF i : ℕ}
    {T : Expr} {allNms : List Lean.Name} {isRec isRefl uInd uCtor : Bool} {ΓT ΔC rTys : List Expr}
    {lT vT fieldLvl : VLevel} {BC fieldTy finalBody : Expr} {ls : List VLevel} {ρ : ℕ → Set ℕ}
    (former : (env hidden).lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (ctor : (env hidden).lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (arity : T.ArityForm indU (nP + nI) ΓT lT)
    (behind : T.arity? (nP + nI) = none →
      Holds (T.instL ls) ((Expr.forallTel ΓT (.sort lT)).instL ls) (.sort vT) ρ) (inside : i < nF)
    (start : rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (last : rTys[nP + i]? = some (.forallE fieldTy finalBody))
    (field : Holds fieldTy fieldTy (.sort fieldLvl) ρ) : ¬ projFieldAllowed pg (lT.inst ls) fieldLvl := by
  rcases lookup_env former with ⟨rfl, same⟩ | ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩
  rotate_left
  · cases same
  · cases same
  · cases same
  simp only [witness, ConstInfo.inductInfo.injEq, List.cons.injEq, and_true, true_and] at same
  obtain ⟨-, rfl, rfl, rfl, -, -, rfl, -⟩ := same
  rcases lookup_env ctor with ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩
  rotate_left
  rotate_left
  · cases same
  · cases same
  · cases same
  simp only [witnessMk, ConstInfo.ctorInfo.injEq, true_and] at same
  obtain ⟨-, type, rfl, -⟩ := same
  obtain rfl : i = 0 := by omega
  rw [type] at start
  obtain ⟨rfl, -⟩ : Expr.sort (.succ .zero) = fieldTy ∧ _ := Expr.forallE.inj (Option.some.inj (start.symm.trans last))
  obtain rfl : ΓT = [] := List.eq_nil_of_length_eq_zero arity.length
  have small : lT.inst ls ≈ .zero := by
    cases hidden with
    | false =>
      obtain rfl : lT = .zero := by
        rcases arity.form with same | ⟨impossible, -⟩
        · exact (Expr.sort.inj same).symm
        · cases impossible
      rfl
    | true => exact sortValue_univ (behind rfl).same.symm
  rintro (never | zero)
  · cases pg with
    | strictNeverZero => exact never [] (VLevel.equiv_def.mp small [])
    | semEqZero => exact never small
  · have single : value (.sort (.succ .zero)) ρ = Set.univ := eq_univ_of_sort zero field.member
    exact absurd (sortValue_univ single) (succ_not_zero _)

variable {hidden : Bool} {pg : ProjGuardPolicy} {U : ℕ} {safety : DefinitionSafety}

/-- **Typed equality holds for all values that fit the context.** -/
theorem sound {Γ : List LocalDecl} {e e' A : Expr}
    (equal : TypedDefEq true pg (env hidden) (eqs hidden) U safety Γ e e' A) :
    ∀ {ρ : ℕ → Set ℕ}, Fits Γ ρ → Holds e e' A ρ := by
  induction equal with
  | bvar lookup => exact fun fits => .var fits lookup
  | symm _ ih => exact fun fits => (ih fits).symm
  | trans _ _ ih ih' => exact fun fits => (ih fits).trans (ih' fits)
  | sortDF _ _ same => exact fun _ => .sort same
  | constDF found => exact fun _ => constant_holds found _ _
  | appDF _ _ function argument => exact fun fits => (function fits).app (argument fits)
  | lamDF _ _ domain body => exact fun fits => .lam fits (domain fits) body
  | forallEDF _ _ domain body => exact fun fits => .pi fits (domain fits) body
  | defeqDF _ _ types term => exact fun fits => (types fits).conv (term fits)
  | beta _ _ body argument => exact fun fits => .beta fits body (argument fits)
  | eta _ function => exact fun fits => (function fits).eta
  | proofIrrel _ _ _ proposition first second =>
    exact fun fits => (proposition fits).irrelevant (first fits) (second fits)
  | delta found _ unfolds =>
    rcases lookup_env found with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> cases unfolds
    exact fun _ => unfolding_holds
  | extra rule =>
    obtain rfl := equation_is_rule rule
    exact fun _ => rule_holds
  | bvarZeta _ lookup => exact fun fits => .varZeta fits lookup
  | letDF _ _ _ _ types bound body => exact fun fits => .letE fits (types fits) (bound fits) body
  | zeta _ _ _ bound body => exact fun fits => .zeta fits (bound fits) body
  | natLitDF _ found =>
    rcases lookup_env found with ⟨impossible, -⟩ | ⟨impossible, -⟩ | ⟨impossible, -⟩ | ⟨impossible, -⟩ <;>
      simp [natName] at impossible
  | strLitDF _ declared =>
    obtain ⟨_, found, _⟩ := declared
    rcases lookup_env found with ⟨impossible, -⟩ | ⟨impossible, -⟩ | ⟨impossible, -⟩ | ⟨impossible, -⟩ <;>
      simp [stringName] at impossible
  | projDF _ former ctor arity _ _ inside _ _ _ _ _ _ _ _ _ _ _ start _ _ _ last _ allowed behind _ _ _ field =>
    exact fun fits =>
      absurd allowed (no_projection former ctor arity (fun none => behind none fits) inside start last (field fits))
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ projection => exact fun fits => (projection fits).left.elim
  | structEta _ _ ctor _ _ none _ _ _ made =>
    intro ρ fits
    have formed := (made fits).left
    rcases lookup_env ctor with ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩
    · cases same
    · simp only [witnessMk, ConstInfo.ctorInfo.injEq, true_and] at same
      obtain ⟨-, -, -, -, rfl, rfl, -⟩ := same
      obtain rfl := List.eq_nil_of_length_eq_zero none
      exact formed.2.elim
    · cases same
    · cases same

/-! ## The refusals -/

/-- Every type has the set of all numbers as an element, which fits each variable. -/
theorem Fits.univ {Γ : List LocalDecl} {A : Expr} (fits : Fits Γ fun _ => Set.univ)
    (closed : IsClosure (value A fun _ => Set.univ)) (formed : Formed A fun _ => Set.univ) :
    Fits (.cdecl A :: Γ) fun _ => Set.univ := by
  have same : (fun _ => Set.univ) = push Set.univ fun _ => Set.univ := funext fun | 0 => rfl | _ + 1 => rfl
  rw [same]
  exact fits.cdecl closed formed closed.inhabited

/-- **A term that is not formed has no type on the page.** -/
theorem no_type {Γ : List LocalDecl} {ρ : ℕ → Set ℕ} (fits : Fits Γ ρ) {e : Expr} (not : ¬ Formed e ρ) (T : Expr) :
    ¬ derives pg (env hidden) (eqs hidden) U safety source ⟨Γ.length, hyps Γ, typed e T⟩ :=
  fun h => not (sound (means_of_derivable (derives_source.mp h)) fits).left

/-- The context `x : Witness`. -/
def proof : List LocalDecl := [.cdecl (.const `Witness [])]

/-- **The witness cannot be projected out of a proof**: with `x : Witness`, the term `x.0` has no type, whether the
witness is declared at `Prop` or at `MyProp`. -/
theorem no_witness (T : Expr) : ¬ derives pg (env hidden) (eqs hidden) U safety source
    ⟨proof.length, hyps proof, typed (.proj `Witness 0 (.bvar 0)) T⟩ :=
  no_type (ρ := fun _ => Set.univ) (Fits.univ (A := .const `Witness []) (fits_nil _) Sorts.single trivial) id T

/-- `fun (P : A) (y : P) => y`, where `A` is the variable. -/
def body : Expr := .lam (.bvar 0) (.lam (.bvar 0) (.bvar 0))

/-- `let A : Type 1 := Type; fun (P : A) (y : P) => y` has the type `(P : Type) → P → P`. -/
theorem let_typed : derives pg (env hidden) (eqs hidden) U safety source ⟨(0 : ℕ), [],
    typed (.letE (.sort (.succ (.succ .zero))) (.sort (.succ .zero)) body)
      (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.bvar 1)))⟩ := by
  have sort (l : VLevel) (wf : l.WF U) :
      TypedDefEq true pg (env hidden) (eqs hidden) U safety [] (.sort l) (.sort l) (.sort (.succ l)) :=
    .sortDF wf wf rfl
  exact derives_source.mpr ((derivable_iff_typedDefEq (env_closed hidden) [] _ _ _).mpr
    (.letDF rfl (sort (.succ (.succ .zero)) trivial) (sort (.succ .zero) trivial)
      (.lamDF (.bvar .zeroL) (.lamDF (.defeqDF (.bvarZeta rfl (.succ .zero)) (.bvar .zeroC)) (.bvar .zeroC)))))

/-- `fun (A : Type 1) (P : A) (y : P) => y` takes `P` for a type, and `A` may have an element that is none. -/
theorem not_formed (ρ : ℕ → Set ℕ) : ¬ Formed (.lam (.sort (.succ (.succ .zero))) body) ρ := by
  rintro ⟨-, -, inner⟩
  have everything (x : Set ℕ) : apply (graph fun x => x) x = x := apply_graph .id x
  have type : IsClosure (graph fun x => x) :=
    { given := by rw [show apply (graph fun x => x) = fun x => x from funext everything]
      extends_ := fun x => (everything x).ge
      idempotent := fun x => congrArg _ (everything x) }
  obtain ⟨-, -, inner⟩ := inner (graph fun x => x) (Sorts.types_iff.mpr type)
  obtain ⟨closed, -⟩ := inner ∅ (everything ∅)
  obtain ⟨_, -, impossible⟩ := closed.extends_ Set.univ (Set.mem_univ 0)
  exact impossible

/-- **Without the value of `A` the function has no type.** -/
theorem no_function (T : Expr) : ¬ derives pg (env hidden) (eqs hidden) U safety source
    ⟨(0 : ℕ), [], typed (.lam (.sort (.succ (.succ .zero))) body) T⟩ :=
  no_type (Γ := []) (fits_nil fun _ => Set.univ) (not_formed _) T

/-- **Its application to `Type` has no type either.** -/
theorem no_application (T : Expr) : ¬ derives pg (env hidden) (eqs hidden) U safety source
    ⟨(0 : ℕ), [], typed (.app (.lam (.sort (.succ (.succ .zero))) body) (.sort (.succ .zero))) T⟩ :=
  no_type (Γ := []) (e := .app _ _) (fits_nil fun _ => Set.univ) (fun formed => not_formed _ formed.1) T

/-- **A literal needs the declaration of its type.** -/
theorem no_literal (l : Lean.Literal) (T : Expr) :
    ¬ derives pg (env hidden) (eqs hidden) U safety source ⟨(0 : ℕ), [], typed (.lit l) T⟩ :=
  no_type (Γ := []) (fits_nil fun _ => Set.univ) id T

/-- An axiom `Nat : Type` does not declare what a literal stands for. -/
theorem no_literal_for_axiom (n : ℕ) (T : Expr) :
    ¬ derives pg natEnv (fun _ => False) U safety source ⟨(0 : ℕ), [], typed (.lit (.natVal n)) T⟩ :=
  fun h => natLit_needs_prelude n T (means_of_derivable (Γ := []) (derives_source.mp h))

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Refusals
