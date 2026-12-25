module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Derivations
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SortsForParameters
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComparableJudgments
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Pages

/-!
# Judgments in numbers

The sorts, operations and judgments of a page get numbers. Then the terms and judgments of the page have trees in
numbers, different ones for different judgments (`codeJudgment_injective`), and an instance of an inference has the tree
that the program computes from the inference in numbers and from the trees of its values (`code_answer`, `code_read`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields mapHeads mapFieldHeads mapFieldHeads_injective
  mapHeads_comp mapFieldHeads_comp mapHeads_substitute mapFieldHeads_substitute)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Head Coding lower lowerArgs index)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (split skeletonArgs operation)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (substituteFields
  lift_zero_eq_renameMany)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query unit empty)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs

/-! ## Numbers -/

/-- A list in which every element of a type has a place. -/
structure Listed (N : Type) where
  all : List N
  number : N → Nat
  found : ∀ n, all[number n]? = some n

/-- A list in which every element of a type has exactly one place. -/
structure Places (N : Type) extends Listed N where
  once : ∀ (i : Nat) n, all[i]? = some n → number n = i

theorem Places.injective {N : Type} (X : Places N) : Function.Injective X.number := fun a b same =>
  Option.some.inj ((X.found a).symm.trans ((congrArg (X.all[·]?) same).trans (X.found b)))

/-- The numbers below `n`. -/
def Places.fin (n : Nat) : Places (Fin n) where
  all := List.finRange n
  number := Fin.val
  found k := List.getElem?_eq_some_iff.mpr ⟨by simp, by simp⟩
  once i k there := by
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp there
    rw [List.getElem_finRange]
    rfl

/-- The sort parameters of a declaration in their order. -/
def Listed.parameters (names : List String) : Listed (Parameter names) where
  all := names.attach
  number x := names.idxOf x.1
  found x := List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_attach]; exact List.idxOf_lt_length_iff.mpr x.2,
    Subtype.ext (by rw [List.getElem_attach]; exact List.getElem_idxOf _)⟩

def Places.parameters (names : List String) (distinct : names.Nodup) : Places (Parameter names) where
  toListed := .parameters names
  once i x there := by
    obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp there
    have same := (List.getElem_attach _).symm.trans same
    rw [← same]
    exact distinct.idxOf_getElem i _

/-- Numbers for the names of sorts, with the number of arguments of every sort former. -/
structure FormerPlaces (H : Sorts) where
  arities : List Nat
  number : String → Nat
  found : ∀ name n, H name = some n → arities[number name]? = some n
  exact : ∀ (i : Nat) n, arities[i]? = some n → ∃ name, H name = some n ∧ number name = i
  injective : ∀ a b n m, H a = some n → H b = some m → number a = number b → a = b

/-! ## Sorts -/

section Expressions
variable {V W : Type} (former : String → Nat)

mutual
/-- A sort in numbers. -/
def codeExpr (x : V → Nat) : SortExpr V → SortCode
  | .param v => .variable (x v)
  | .con c args => .former (former c) (codeExprs x args)
  | .arrow a b => .arrow (codeExpr x a) (codeExpr x b)
  | .multiBinder a => .binders (codeExpr x a)
  | .collection k a => .collection k (codeExpr x a)
termination_by structural a => a

def codeExprs (x : V → Nat) : List (SortExpr V) → List SortCode
  | [] => []
  | a :: as => codeExpr x a :: codeExprs x as
termination_by structural as => as
end

theorem codeExprs_map (x : V → Nat) (as : List (SortExpr V)) :
    codeExprs former x as = as.map (codeExpr former x) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [codeExprs, ih, List.map_cons]

theorem substAll_map (values : List SortCode) (as : List SortCode) :
    SortCode.substAll values as = as.map (SortCode.subst values) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [SortCode.substAll, ih, List.map_cons]

theorem codeExpr_subst (x : V → Nat) (y : W → Nat) (values : List SortCode) (σ : V → SortExpr W)
    (known : ∀ v, values[x v]? = some (codeExpr former y (σ v))) (a : SortExpr V) :
    (codeExpr former x a).subst values = codeExpr former y (a.subst σ) := by
  induction a using SortExpr.structuralCases with
  | variableCase v => simp [codeExpr, SortCode.subst, SortExpr.subst, known]
  | constructorCase c args ih =>
      simp only [codeExpr, SortCode.subst, SortExpr.subst, codeExprs_map, substAll_map, SortExpr.substArgs_map,
        List.map_map, SortCode.former.injEq, true_and]
      exact List.map_congr_left ih
  | arrowCase a b ha hb => simp only [codeExpr, SortCode.subst, SortExpr.subst, ha, hb]
  | binderCase a ha => simp only [codeExpr, SortCode.subst, SortExpr.subst, ha]
  | collectionCase k a ha => simp only [codeExpr, SortCode.subst, SortExpr.subst, ha]

variable {H : Sorts} (F : FormerPlaces H) (X : Places V)

mutual
theorem codeExpr_injective {vars : V → Bool} (a b : SortExpr V) (ha : a.formed H vars = true)
    (hb : b.formed H vars = true) (same : codeExpr F.number X.number a = codeExpr F.number X.number b) : a = b := by
  match a, b with
  | .param x, .param y => exact congrArg _ (X.injective (SortCode.variable.inj same))
  | .con c as, .con d bs =>
      obtain ⟨h, inner⟩ := Bool.and_eq_true_iff.mp ha
      obtain ⟨k, inner'⟩ := Bool.and_eq_true_iff.mp hb
      obtain ⟨names, args⟩ := SortCode.former.inj same
      obtain rfl := F.injective c d _ _ (beq_iff_eq.mp h) (beq_iff_eq.mp k) names
      exact congrArg _ (codeExprs_injective as bs inner inner' args)
  | .arrow a b, .arrow c d =>
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp ha
      obtain ⟨k, k'⟩ := Bool.and_eq_true_iff.mp hb
      obtain ⟨first, second⟩ := SortCode.arrow.inj same
      rw [codeExpr_injective a c h k first, codeExpr_injective b d h' k' second]
  | .multiBinder a, .multiBinder b =>
      exact congrArg _ (codeExpr_injective a b ha hb (SortCode.binders.inj same))
  | .collection k a, .collection l b =>
      obtain ⟨rfl, inner⟩ := SortCode.collection.inj same
      exact congrArg _ (codeExpr_injective a b ha hb inner)
  | .param _, .con _ _ | .param _, .arrow _ _ | .param _, .multiBinder _ | .param _, .collection _ _ => cases same
  | .con _ _, .param _ | .con _ _, .arrow _ _ | .con _ _, .multiBinder _ | .con _ _, .collection _ _ => cases same
  | .arrow _ _, .param _ | .arrow _ _, .con _ _ | .arrow _ _, .multiBinder _ | .arrow _ _, .collection _ _ => cases same
  | .multiBinder _, .param _ | .multiBinder _, .con _ _ | .multiBinder _, .arrow _ _
  | .multiBinder _, .collection _ _ => cases same
  | .collection _ _, .param _ | .collection _ _, .con _ _ | .collection _ _, .arrow _ _
  | .collection _ _, .multiBinder _ => cases same
termination_by structural a

theorem codeExprs_injective {vars : V → Bool} (as bs : List (SortExpr V)) (ha : SortExpr.formedArgs H vars as = true)
    (hb : SortExpr.formedArgs H vars bs = true)
    (same : codeExprs F.number X.number as = codeExprs F.number X.number bs) : as = bs := by
  match as, bs with
  | [], [] => rfl
  | a :: as, b :: bs =>
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp ha
      obtain ⟨k, k'⟩ := Bool.and_eq_true_iff.mp hb
      obtain ⟨first, others⟩ := List.cons.inj same
      rw [codeExpr_injective a b h k first, codeExprs_injective as bs h' k' others]
  | [], _ :: _ => cases same
  | _ :: _, [] => cases same
termination_by structural as
end

mutual
theorem exists_expr (q : SortCode) (formed : q.formed F.arities X.all.length = true) :
    ∃ a : SortExpr V, a.formed H (fun _ => true) = true ∧ codeExpr F.number X.number a = q := by
  match q with
  | .variable i =>
      have inside : i < X.all.length := Nat.blt_eq.mp formed
      exact ⟨.param X.all[i], rfl, congrArg _ (X.once _ _ (List.getElem?_eq_getElem inside))⟩
  | .former n qs =>
      obtain ⟨count, inner⟩ := Bool.and_eq_true_iff.mp formed
      split at count
      · rename_i k found
        obtain ⟨as, valid, codes⟩ := exists_exprs qs inner
        obtain ⟨name, declared, rfl⟩ := F.exact n k found
        have lengths : as.length = qs.length := by rw [← codes, codeExprs_map, List.length_map]
        refine ⟨.con name as, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ?_, valid⟩, congrArg _ codes⟩
        rw [declared, lengths, Nat.eq_of_beq_eq_true count]
      · cases count
  | .arrow p q =>
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp formed
      obtain ⟨a, valid, code⟩ := exists_expr p h
      obtain ⟨b, valid', code'⟩ := exists_expr q h'
      exact ⟨.arrow a b, Bool.and_eq_true_iff.mpr ⟨valid, valid'⟩, congrArg₂ _ code code'⟩
  | .binders q =>
      obtain ⟨a, valid, code⟩ := exists_expr q formed
      exact ⟨.multiBinder a, valid, congrArg _ code⟩
  | .collection k q =>
      obtain ⟨a, valid, code⟩ := exists_expr q formed
      exact ⟨.collection k a, valid, congrArg _ code⟩
termination_by structural q

theorem exists_exprs (qs : List SortCode) (formed : SortCode.formedAll F.arities X.all.length qs = true) :
    ∃ as : List (SortExpr V), SortExpr.formedArgs H (fun _ => true) as = true ∧
      codeExprs F.number X.number as = qs := by
  match qs with
  | [] => exact ⟨[], rfl, rfl⟩
  | q :: qs =>
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp formed
      obtain ⟨a, valid, code⟩ := exists_expr q h
      obtain ⟨as, valids, codes⟩ := exists_exprs qs h'
      exact ⟨a :: as, Bool.and_eq_true_iff.mpr ⟨valid, valids⟩, congrArg₂ _ code codes⟩
termination_by structural qs
end
end Expressions

section Sorts
variable {H : Sorts} {V W : Type} (F : FormerPlaces H) (x : V → Nat) (y : W → Nat)

/-- **A sort in numbers.** -/
def codeTy (t : Ty H V) : SortCode := codeExpr F.number x t.expr

/-- `values` lists the sorts that `σ` gives to the variables. -/
def SortsAre (values : List SortCode) (σ : V → Ty H W) : Prop := ∀ v, values[x v]? = some (codeTy F y (σ v))

variable {F x y}

theorem codeTy_subst {values : List SortCode} {σ : V → Ty H W} (known : SortsAre F x y values σ) (t : Ty H V) :
    (codeTy F x t).subst values = codeTy F y (t.subst σ) :=
  codeExpr_subst F.number x y values (fun v => (σ v).expr) known t.expr

variable (F) (X : Places V)

theorem codeTy_injective : Function.Injective (codeTy F X.number) := fun a b same =>
  Ty.ext (codeExpr_injective F X a.expr b.expr a.valid b.valid same)

theorem exists_ty {q : SortCode} (formed : q.formed F.arities X.all.length = true) :
    ∃ t : Ty H V, codeTy F X.number t = q := by
  obtain ⟨a, valid, code⟩ := exists_expr F X q formed
  exact ⟨⟨a, valid⟩, code⟩

theorem exists_tys : ∀ {qs : List SortCode}, SortCode.formedAll F.arities X.all.length qs = true →
    ∃ ts : List (Ty H V), ts.map (codeTy F X.number) = qs
  | [], _ => ⟨[], rfl⟩
  | _ :: _, formed => by
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp formed
      obtain ⟨t, code⟩ := exists_ty F X h
      obtain ⟨ts, codes⟩ := exists_tys h'
      exact ⟨t :: ts, congrArg₂ _ code codes⟩

/-- Sorts for the variables of a scheme, from a list in numbers. -/
theorem exists_sorts (Y : Listed W) {qs : List SortCode} (count : qs.length = Y.all.length)
    (formed : SortCode.formedAll F.arities X.all.length qs = true) :
    ∃ σ : W → Ty H V, SortsAre F Y.number X.number qs σ := by
  obtain ⟨ts, rfl⟩ := exists_tys F X formed
  rw [List.length_map] at count
  have inside (w : W) : Y.number w < ts.length := by
    rw [count]
    exact (List.getElem?_eq_some_iff.mp (Y.found w)).1
  exact ⟨fun w => ts[Y.number w]'(inside w), fun w => by simp [inside w]⟩
end Sorts

/-! ## Operations and judgments -/

/-- Numbers for everything that has a name in a page. -/
structure Numbers (H : Sorts) (cs : Schemes H Constructor) (decl tests : Schemes H Relation) where
  formers : FormerPlaces H
  operations : Places cs.Site
  judgment : decl.Site → Nat
  judgment_injective : Function.Injective judgment
  test : tests.Site → Nat
  test_injective : Function.Injective test

section Heads
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (N : Numbers H cs decl tests)
  {V W : Type} (x : V → Nat) (y : W → Nat)

/-- The sort arguments of an operation in numbers, in the order of its parameters. -/
def codeArguments {names : List String} (τ : Parameter names → Ty H V) : List SortCode :=
  names.attach.map fun v => codeTy N.formers x (τ v)

/-- An operation in numbers. -/
def codeOperator : Constructor.Operator (CollectionSplices.extend cs) V → HeadCode
  | .declared ⟨.inl i, τ⟩ => .operation (N.operations.number i) (codeArguments N x τ)
  | .declared ⟨.inr p, τ⟩ => .splice p.kind p.length (codeArguments N x τ)
  | .lambda a b => .lambda (codeTy N.formers x a) (codeTy N.formers x b)
  | .multiLambda a b n => .multiLambda (codeTy N.formers x a) (codeTy N.formers x b) n
  | .substitute a b => .substitute (codeTy N.formers x a) (codeTy N.formers x b)
  | .collection k a n => .collection k (codeTy N.formers x a) n

/-- A judgment without its arguments, in numbers. -/
def codeSite : Occurrence (table decl tests) V → HeadCode
  | ⟨.inl i, τ⟩ => .judgment (N.judgment i) (codeArguments N x τ)
  | ⟨.inr i, τ⟩ => .test (N.test i) (codeArguments N x τ)

section
variable (X : Places V)

theorem codeArguments_injective {names : List String} :
    Function.Injective (codeArguments N X.number (names := names)) := fun _ _ same => funext fun v =>
  codeTy_injective N.formers X (List.map_inj_left.mp same v (List.mem_attach _ _))

theorem codeOperator_injective : Function.Injective (codeOperator N X.number) := by
  intro o o' same
  match o, o' with
  | .declared ⟨.inl i, _⟩, .declared ⟨.inl j, _⟩ =>
      obtain ⟨places, sorts⟩ := HeadCode.operation.inj same
      obtain rfl := N.operations.injective places
      exact congrArg
        (fun τ => Constructor.Operator.declared (⟨Sum.inl i, τ⟩ : Occurrence (CollectionSplices.extend cs) V))
        (codeArguments_injective N X sorts)
  | .declared ⟨.inr ⟨k, n⟩, _⟩, .declared ⟨.inr ⟨l, m⟩, _⟩ =>
      obtain ⟨rfl, rfl, sorts⟩ := HeadCode.splice.inj same
      exact congrArg (fun τ => Constructor.Operator.declared
        (⟨Sum.inr ⟨k, n⟩, τ⟩ : Occurrence (CollectionSplices.extend cs) V)) (codeArguments_injective N X sorts)
  | .lambda a b, .lambda c d =>
      obtain ⟨first, second⟩ := HeadCode.lambda.inj same
      rw [codeTy_injective _ _ first, codeTy_injective _ _ second]
  | .multiLambda a b n, .multiLambda c d m =>
      obtain ⟨first, second, rfl⟩ := HeadCode.multiLambda.inj same
      rw [codeTy_injective _ _ first, codeTy_injective _ _ second]
  | .substitute a b, .substitute c d =>
      obtain ⟨first, second⟩ := HeadCode.substitute.inj same
      rw [codeTy_injective _ _ first, codeTy_injective _ _ second]
  | .collection k a n, .collection l b m =>
      obtain ⟨rfl, first, rfl⟩ := HeadCode.collection.inj same
      rw [codeTy_injective _ _ first]
  | .declared ⟨.inl _, _⟩, .declared ⟨.inr _, _⟩ | .declared ⟨.inr _, _⟩, .declared ⟨.inl _, _⟩ => cases same
  | .declared ⟨.inl _, _⟩, .lambda _ _ | .declared ⟨.inl _, _⟩, .multiLambda _ _ _
  | .declared ⟨.inl _, _⟩, .substitute _ _ | .declared ⟨.inl _, _⟩, .collection _ _ _ => cases same
  | .declared ⟨.inr _, _⟩, .lambda _ _ | .declared ⟨.inr _, _⟩, .multiLambda _ _ _
  | .declared ⟨.inr _, _⟩, .substitute _ _ | .declared ⟨.inr _, _⟩, .collection _ _ _ => cases same
  | .lambda _ _, .declared ⟨.inl _, _⟩ | .lambda _ _, .declared ⟨.inr _, _⟩ | .lambda _ _, .multiLambda _ _ _
  | .lambda _ _, .substitute _ _ | .lambda _ _, .collection _ _ _ => cases same
  | .multiLambda _ _ _, .declared ⟨.inl _, _⟩ | .multiLambda _ _ _, .declared ⟨.inr _, _⟩
  | .multiLambda _ _ _, .lambda _ _ | .multiLambda _ _ _, .substitute _ _
  | .multiLambda _ _ _, .collection _ _ _ => cases same
  | .substitute _ _, .declared ⟨.inl _, _⟩ | .substitute _ _, .declared ⟨.inr _, _⟩ | .substitute _ _, .lambda _ _
  | .substitute _ _, .multiLambda _ _ _ | .substitute _ _, .collection _ _ _ => cases same
  | .collection _ _ _, .declared ⟨.inl _, _⟩ | .collection _ _ _, .declared ⟨.inr _, _⟩
  | .collection _ _ _, .lambda _ _ | .collection _ _ _, .multiLambda _ _ _
  | .collection _ _ _, .substitute _ _ => cases same

theorem codeSite_injective : Function.Injective (codeSite N X.number) := by
  intro o o' same
  match o, o' with
  | ⟨.inl i, _⟩, ⟨.inl j, _⟩ =>
      obtain ⟨places, sorts⟩ := HeadCode.judgment.inj same
      obtain rfl := N.judgment_injective places
      exact congrArg (fun τ => (⟨Sum.inl i, τ⟩ : Occurrence (table decl tests) V)) (codeArguments_injective N X sorts)
  | ⟨.inr i, _⟩, ⟨.inr j, _⟩ =>
      obtain ⟨places, sorts⟩ := HeadCode.test.inj same
      obtain rfl := N.test_injective places
      exact congrArg (fun τ => (⟨Sum.inr i, τ⟩ : Occurrence (table decl tests) V)) (codeArguments_injective N X sorts)
  | ⟨.inl _, _⟩, ⟨.inr _, _⟩ | ⟨.inr _, _⟩, ⟨.inl _, _⟩ => cases same
end

variable {N x y}

theorem codeArguments_subst {values : List SortCode} {σ : V → Ty H W} (known : SortsAre N.formers x y values σ)
    {names : List String} (τ : Parameter names → Ty H V) :
    SortCode.substAll values (codeArguments N x τ) = codeArguments N y (Ty.subst σ ∘ τ) := by
  rw [substAll_map, codeArguments, List.map_map]
  exact List.map_congr_left fun v _ => codeTy_subst known (τ v)

theorem codeOperator_subst {values : List SortCode} {σ : V → Ty H W} (known : SortsAre N.formers x y values σ) :
    ∀ o : Constructor.Operator (CollectionSplices.extend cs) V,
      (codeOperator N x o).subst values = codeOperator N y (o.change σ)
  | .declared ⟨.inl _, τ⟩ => congrArg (HeadCode.operation _) (codeArguments_subst known τ)
  | .declared ⟨.inr _, τ⟩ => congrArg (HeadCode.splice _ _) (codeArguments_subst known τ)
  | .lambda a b => congrArg₂ HeadCode.lambda (codeTy_subst known a) (codeTy_subst known b)
  | .multiLambda a b n => congrArg₂ (HeadCode.multiLambda · · n) (codeTy_subst known a) (codeTy_subst known b)
  | .substitute a b => congrArg₂ HeadCode.substitute (codeTy_subst known a) (codeTy_subst known b)
  | .collection k a n => congrArg (HeadCode.collection k · n) (codeTy_subst known a)

theorem codeSite_subst {values : List SortCode} {σ : V → Ty H W} (known : SortsAre N.formers x y values σ) :
    ∀ o : Occurrence (table decl tests) V, (codeSite N x o).subst values = codeSite N y (o.subst σ)
  | ⟨.inl _, τ⟩ => congrArg (HeadCode.judgment _) (codeArguments_subst known τ)
  | ⟨.inr _, τ⟩ => congrArg (HeadCode.test _) (codeArguments_subst known τ)
end Heads

/-! ## Terms and judgments -/

section Judgments
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (N : Numbers H cs decl tests)
  {U : Type} {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}

section Schemes
variable {W : Type} (y : W → Nat) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
  (l : F.Names → Nat)

/-- The heads of an inference in numbers: operations and unknowns. -/
def codeSchemeHead : Head (Constructor.signature (CollectionSplices.extend cs) W) ⊕ F.Names → HeadCode ⊕ Nat :=
  Sum.map (fun p => codeOperator N y p.2.val) l

/-- A judgment of an inference in numbers. -/
def codeScheme {Ξ : List (Ty H W)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F Ξ) : SchemeTree :=
  .node (.inl (codeSite N y j.head)) (mapFieldHeads (codeSchemeHead N y l) (skeletonArgs j.arguments))
end Schemes

/-- An operation over the unknowns of a clause, in numbers. -/
def codeHead (x : U → Nat) (m : A.Names → Nat) : Head (ParameterTerms (CollectionSplices.extend cs) A) → HeadCode
  | ⟨_, .inl o⟩ => codeOperator N x o.val
  | ⟨_, .inr n⟩ => .unknown (m n.key)

theorem codeOperator_known (x : U → Nat) (o : Constructor.Operator (CollectionSplices.extend cs) U) (i : Nat) :
    codeOperator N x o ≠ .unknown i := by
  match o with
  | .declared ⟨.inl _, _⟩ | .declared ⟨.inr _, _⟩ | .lambda _ _ | .multiLambda _ _ _ | .substitute _ _
  | .collection _ _ _ => exact fun same => by cases same

variable (X : Places U) (M : Places A.Names)

theorem codeHead_injective : Function.Injective (codeHead N X.number M.number) := by
  rintro ⟨_, ⟨a, rfl⟩ | n⟩ ⟨_, ⟨b, rfl⟩ | n'⟩ same
  · obtain rfl := codeOperator_injective N X same
    rfl
  · exact (codeOperator_known N X.number a _ same).elim
  · exact (codeOperator_known N X.number b _ same.symm).elim
  · obtain ⟨m⟩ := n
    obtain ⟨m'⟩ := n'
    obtain rfl : m = m' := M.injective (HeadCode.unknown.inj same)
    rfl

/-- **The terms over the unknowns of a clause, in numbers.** -/
def coding : Coding (ParameterTerms (CollectionSplices.extend cs) A) SortCode HeadCode where
  sort := codeTy N.formers X.number
  head := codeHead N X.number M.number
  sort_injective := codeTy_injective N.formers X
  head_injective := codeHead_injective N X M

/-- **A judgment in numbers.** -/
def codeJudgment {Γ : List (Ty H U)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A Γ) : Tree :=
  .node (codeSite N X.number j.head) ((coding N X M).trees j.arguments)

theorem codeJudgment_injective {Γ : List (Ty H U)} :
    Function.Injective (codeJudgment (decl := decl) (tests := tests) N X M (Γ := Γ)) := by
  rintro ⟨h, xs⟩ ⟨k, ys⟩ same
  obtain ⟨heads, trees⟩ := Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node.inj same
  obtain rfl := codeSite_injective N X heads
  exact congrArg (JudgmentAt.mk h) ((coding N X M).trees_injective trees)

theorem own_split : ∀ h : Head (ParameterTerms (CollectionSplices.extend cs) A),
    Sum.elim id HeadCode.unknown (codeSchemeHead N X.number M.number (split h)) = codeHead N X.number M.number h
  | ⟨_, .inl _⟩ => rfl
  | ⟨_, .inr (.mk _)⟩ => rfl

/-- A judgment over the unknowns of the clause itself. -/
theorem own_codeScheme {Ξ : List (Ty H U)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A Ξ) :
    own (codeScheme N X.number M.number j) = codeJudgment N X M j := by
  refine congrArg (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node (codeSite N X.number j.head)) ?_
  rw [skeletonArgs, mapFieldHeads_comp, mapFieldHeads_comp]
  exact congrArg (fun f => mapFieldHeads f (lowerArgs j.arguments)) (funext (own_split N X M))

/-! ### Instances -/

variable {N X M} {W : Type} {y : W → Nat} {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
  {l : F.Names → Nat} {Ω : List (Ty H U)}

variable (N X M l) in
/-- `values` lists the trees of the values of the unknowns. -/
def ValuesAre {rs : Schemes H Relation} {σ : W → Ty H U} (values : List Tree)
    (θ : RecordedProofs.Values rs F A Ω σ) : Prop :=
  ∀ n, values[l n]? = some ((coding N X M).tree (θ n))

variable {sorts : List SortCode} {values : List Tree} {σ : W → Ty H U}
  {θ : RecordedProofs.Values (table decl tests) F A Ω σ}

/-- **An instance has the tree that is computed from the inference**, whatever numbers the names of the instance get. -/
theorem code_treeAt {x : U → Nat} {m : A.Names → Nat} (sortsAre : SortsAre N.formers y x sorts σ)
    (valuesAre : ∀ n, values[l n]? = some (mapHeads (codeHead N x m) (lower (θ n)))) (depth : Nat) {Ξ : List (Ty H W)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F Ξ) :
    (.node (codeSite N x (RecordedProofs.treeAt ⟨σ, θ⟩ depth j).1)
        (mapFieldHeads (codeHead N x m) (RecordedProofs.treeAt ⟨σ, θ⟩ depth j).2) : Tree) =
      fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth (codeScheme N y l j) := by
  refine congrArg₂ Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node (codeSite_subst sortsAre j.head).symm ?_
  refine (mapFieldHeads_fill _ _ _ _ _).trans (Eq.trans ?_ (fillFields_renamed _ l _ _ _ _).symm)
  refine congrArg₂ (fun f g => fillFields f g depth (skeletonArgs j.arguments)) (funext fun p => ?_)
    (funext fun n => ?_)
  · obtain ⟨_, o, rfl⟩ := p
    exact (codeOperator_subst sortsAre o).symm
  · change _ = (values[l n]?).getD _
    rw [valuesAre n]
    rfl

theorem code_answer (sortsAre : SortsAre N.formers y X.number sorts σ) (valuesAre : ValuesAre N X M l values θ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F []) :
    codeJudgment N X M (answer (rs := table decl tests) σ θ j) =
      fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) 0 (codeScheme N y l j) :=
  (congrArg (fun t : RecordedProofs.Tree (table decl tests) A => (.node (codeSite N X.number t.1)
    (mapFieldHeads (codeHead N X.number M.number) t.2) : Tree)) (RecordedProofs.tree_concluded ⟨σ, θ⟩ j)).trans
      (code_treeAt sortsAre valuesAre 0 j)

theorem code_read (sortsAre : SortsAre N.formers y X.number sorts σ) (valuesAre : ValuesAre N X M l values θ)
    (bs : List (Ty H W)) (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F (bs ++ [])) :
    codeJudgment N X M (read (rs := table decl tests) σ θ bs j) =
      fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) bs.length (codeScheme N y l j) := by
  have asked := RecordedProofs.tree_asked (rs := table decl tests) ⟨σ, θ⟩ [] ⟨bs, [], j⟩
  have same := congrArg (fun q : Query (table decl tests) A => RecordedProofs.tree q.conclusion)
    (request_read (rs := table decl tests) σ θ [] ⟨bs, [], j⟩)
  exact (congrArg (fun t : RecordedProofs.Tree (table decl tests) A => (.node (codeSite N X.number t.1)
    (mapFieldHeads (codeHead N X.number M.number) t.2) : Tree)) (same.symm.trans asked)).trans
      (code_treeAt sortsAre valuesAre bs.length j)

/-- A judgment below new variables. -/
theorem code_weaken (bs : List (Ty H U))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A Ω) :
    codeJudgment N X M (j.weaken bs) = (codeJudgment N X M j).lift 0 bs.length := by
  rw [weaken_eq, lift_zero_eq_renameMany,
    ← Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.substituteMany_renaming]
  refine congrArg (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node (codeSite N X.number j.head)) ?_
  refine (congrArg (mapFieldHeads (codeHead N X.number M.number)) (CommonABT.lowerArgs_rename _
    (fun i => bs.length + i) (fun _ v => (CommonABT.index_weaken bs v).trans (Nat.add_comm _ _)) j.arguments)).trans ?_
  exact mapFieldHeads_substitute _ _ _

/-- A list of trees for the variables, as a substitution. -/
theorem assigned_supplied {S : Signature} (E : Coding S SortCode HeadCode) {Ω : Ctx S} :
    ∀ {Ξ : Ctx S} (δ : Sub S Ξ Ω) (values : List Tree), values.length = Ξ.length →
      (∀ s (v : Var Ξ s), values[index v]? = some (E.tree (δ s v))) →
        ∀ i, mapHeads E.head (CommonABT.assigned δ i) = supplied 0 values i
  | [], _, [], _, _, i => by simp [CommonABT.assigned, supplied, mapHeads]
  | b :: Ξ, δ, t :: values, count, known, 0 => by
      have first := known b .zero
      simp only [index, List.getElem?_cons_zero, Option.some.injEq] at first
      simp only [supplied, List.getElem?_cons_zero, Option.getD_some, first]
      rfl
  | b :: Ξ, δ, t :: values, count, known, i + 1 => by
      have others := assigned_supplied E (fun s v => δ s (.succ v)) values (Nat.succ.inj count)
        (fun s v => by simpa [index] using known s (.succ v)) i
      refine others.trans ?_
      simp [supplied]
  | [], _, _ :: _, count, _, _ => by simp at count
  | _ :: _, _, [], count, _, _ => by simp at count

/-- A judgment after a substitution. -/
theorem code_moved {Ξ : List (Ty H U)} (δ : Local A Ξ Ω) {values : List Tree} (count : values.length = Ξ.length)
    (known : ∀ s (v : Var Ξ s), values[index (S := ParameterTerms (CollectionSplices.extend cs) A) v]? =
      some ((coding N X M).tree (δ s v)))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A Ξ) :
    codeJudgment N X M (moved δ j) = (codeJudgment N X M j).substituteMany (supplied 0 values) := by
  refine congrArg (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node (codeSite N X.number j.head)) ?_
  refine (congrArg (mapFieldHeads (codeHead N X.number M.number)) (CommonABT.lowerArgs_bind δ j.arguments)).trans ?_
  refine (mapFieldHeads_substitute _ _ _).trans ?_
  exact congrArg (fun f => substituteFields f ((coding N X M).trees j.arguments))
    (funext (assigned_supplied (coding N X M) δ values count known))
end Judgments

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
