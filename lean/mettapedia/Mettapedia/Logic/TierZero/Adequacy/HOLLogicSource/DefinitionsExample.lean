module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Definitions

/-!
# Why the type of a constant must have the type variables of its body

The text `(\f s. (\y. f (s y)) = (\y. y)) = (\f s. F)`, with `f:bool->A` and `s:A->bool`, says that no function from
`bool` to `A` has a right inverse, that is, that the type `A` has more than two elements. It is closed and has the type
`bool`. A user would like to define a constant `large : bool` by it.

* **HOL Light refuses this definition** (`refused`): the type variable `A` occurs in the body and not in the type of the
  constant.
* **With the equation `large = …` as a theorem HOL Light would prove everything** (`proves_everything`): the instance at
  `bool -> bool` proves `large`, by the diagonal `\x. ~(f x x)`, and the instance at `bool` refutes it.
* **So the checker of the page accepts a proof of `F` from lines of this library** (`falsity_checked`). On the page a
  constant has one name for each type. `large` has only the type `bool`, and its one name cannot be read as two terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open JudgmentsWithProofs (FromLines checkerFrame CheckedByInferences)

namespace Large

/-- `(\p. p) = (\p. T)`, where `T` is `(\p. p) = (\p. p)`: falsity in terms of equality. -/
abbrev absurdity : DBTerm := PrimitiveSentences.falsityDB

/-- `(\y. f (s y)) = (\y. y)`: `s` is a right inverse of `f`. -/
def inverse (A : Kind) (f s : DBTerm) : DBTerm :=
  equalityDB (.function A A) (.abs A (.app f (.app s (.bound 0)))) (.abs A (.bound 0))

/-- No function from `bool` to `A` has a right inverse. -/
def large (A : Kind) : DBTerm :=
  equalityDB (.function (.function .bool A) (.function (.function A .bool) .bool))
    (.abs (.function .bool A) (.abs (.function A .bool) (inverse A (.bound 2) (.bound 1))))
    (.abs (.function .bool A) (.abs (.function A .bool) absurdity))

theorem absurdity_typed (context : List Kind) : absurdity.inferType context = some .bool := by
  simp [absurdity, PrimitiveSentences.falsityDB, PrimitiveSentences.truthDB, PrimitiveSentences.identityBool,
    equalityDB, Ty.equality, DBTerm.inferType]

theorem large_typed (A : Kind) : (large A).inferType [] = some .bool := by
  simp [large, inverse, equalityDB, Ty.equality, DBTerm.inferType, absurdity_typed]

@[simp] theorem absurdity_instantiated (t : DBTerm) (k : Nat) : DBTerm.instantiateAt t k absurdity = absurdity :=
  DBTerm.instantiateAt_closed (absurdity_typed []) t k

variable {policy : AxiomPolicy} {hyp : Finset CanonicalTerm}

/-- Everything follows from falsity. -/
theorem everything {p : DBTerm} (h : KernelProvable policy hyp absurdity) (typed : p.inferType [] = some .bool) :
    KernelProvable policy hyp p :=
  (KernelProvable.convRule (KernelProvable.forallAppDB_beta
    (DerivedRules.inferType_identityBool (context := []))).sym h).contr typed

/-! ## At `bool` it is false -/

theorem identity_typed (context : List Kind) :
    (DBTerm.abs .bool (.bound 0)).inferType context = some (.function .bool .bool) := by simp [DBTerm.inferType]

theorem identity_applied {p : DBTerm} (typed : p.inferType [] = some .bool) :
    KernelProvable policy ∅ (equalityDB .bool (.app (.abs .bool (.bound 0)) p) p) :=
  KernelProvable.betaConv_of_instantiateAt_eq (DBTerm.inferType_app_of (identity_typed []) typed)
    (DBTerm.instantiateAt_target p 0)

/-- The identity on `bool` is its own right inverse. -/
theorem inverse_identity : KernelProvable policy ∅ (inverse .bool (.abs .bool (.bound 0)) (.abs .bool (.bound 0))) := by
  let y : SourceVar := ⟨.global "y", .bool⟩
  have typed : (DBTerm.free y).inferType [] = some .bool := by simp [y]
  have twice := (identity_applied (policy := policy) (DBTerm.inferType_app_of (identity_typed []) typed)).trans
    (identity_applied typed)
  exact cast (congrArg (KernelProvable policy ∅) (by kernel_rfl))
    ((twice.congr_hyp (Finset.union_self ∅)).abs y (by simp [FreeInHypotheses]))

theorem large_bool (h : KernelProvable policy hyp (large .bool)) : KernelProvable policy hyp absurdity := by
  have applied := (h.apThm (identity_typed [])).apThm (identity_typed [])
  obtain ⟨typedL, typedR⟩ := KernelProvable.inferType_equality_operands applied
  have left := KernelProvable.betaConvTwice_of_instantiateAt_eq (policy := policy) typedL
    (result := inverse .bool (.abs .bool (.bound 0)) (.abs .bool (.bound 0)))
    (by simp [inverse, equalityDB, DBTerm.instantiateAt])
  have right := KernelProvable.betaConvTwice_of_instantiateAt_eq (policy := policy) typedR
    (result := absurdity) (by simp)
  exact ((left.sym.trans (applied.trans right)).eqMp inverse_identity).congr_hyp (by simp)

/-! ## At `bool -> bool` it is true -/

/-- A proposition that is equal to its own negation proves everything. -/
theorem liar {p : DBTerm} (h : KernelProvable policy hyp (equalityDB .bool p (equalityDB .bool p absurdity))) :
    KernelProvable policy hyp absurdity := by
  have typed := (KernelProvable.inferType_equality_operands h).1
  let q : CanonicalTerm := ⟨p, .bool, typed⟩
  let falsity : CanonicalTerm := ⟨absurdity, .bool, absurdity_typed []⟩
  have assumed : KernelProvable policy {q} p := KernelProvable.assume q rfl
  have refuted : KernelProvable policy (hyp ∪ {q}) absurdity :=
    ((h.eqMp assumed).eqMp assumed).congr_hyp (by simp)
  have negated : KernelProvable policy hyp (equalityDB .bool p absurdity) :=
    (KernelProvable.deductAntisym q falsity (everything (KernelProvable.assume falsity rfl) typed) refuted).weaken
      (fun t mem => by
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at mem
        tauto) h.hyp_isBool
  exact (negated.eqMp (h.sym.eqMp negated)).congr_hyp (by simp)

/-- **No function from `bool` to `bool -> bool` has a right inverse**: with `g x = ~(f x x)` and `x = s g` the inverse
gives `f x x = ~(f x x)`. -/
theorem no_inverse {f s : DBTerm} (typedF : f.inferType [] = some (.function .bool (.function .bool .bool)))
    (typedS : s.inferType [] = some (.function (.function .bool .bool) .bool))
    (h : KernelProvable policy hyp (inverse (.function .bool .bool) f s)) : KernelProvable policy hyp absurdity := by
  let diagonal : DBTerm := .abs .bool (equalityDB .bool (.app (.app f (.bound 0)) (.bound 0)) absurdity)
  have typedD : diagonal.inferType [] = some (.function .bool .bool) := by
    simp [diagonal, equalityDB, Ty.equality, DBTerm.inferType, absurdity_typed, DBTerm.inferType_weaken_empty typedF]
  let point : DBTerm := .app s diagonal
  have fixedF (t : DBTerm) (k : Nat) := DBTerm.instantiateAt_closed typedF t k
  have fixedS (t : DBTerm) (k : Nat) := DBTerm.instantiateAt_closed typedS t k
  -- `f (s g) = g`
  have applied := h.apThm typedD
  obtain ⟨typedL, typedR⟩ := KernelProvable.inferType_equality_operands applied
  have left := KernelProvable.betaConv_of_instantiateAt_eq (policy := policy) typedL (result := .app f point)
    (by simp [DBTerm.instantiateAt, fixedF, fixedS, point])
  have right := KernelProvable.betaConv_of_instantiateAt_eq (policy := policy) typedR (result := diagonal)
    (DBTerm.instantiateAt_target _ 0)
  -- `f (s g) (s g) = g (s g)`, and `g (s g) = ~(f (s g) (s g))`
  have equal := (left.sym.trans (applied.trans right)).apThm (DBTerm.inferType_app_of typedS typedD)
  have unfolded := KernelProvable.betaConv_of_instantiateAt_eq (policy := policy)
    (KernelProvable.inferType_equality_operands equal).2
    (result := equalityDB .bool (.app (.app f point) point) absurdity)
    (by simp [DBTerm.instantiateAt, equalityDB, fixedF, point])
  exact liar ((equal.trans unfolded).congr_hyp (by simp))

theorem large_functions : KernelProvable policy ∅ (large (.function .bool .bool)) := by
  let f : SourceVar := ⟨.global "f", .function .bool (.function .bool .bool)⟩
  let s : SourceVar := ⟨.global "s", .function (.function .bool .bool) .bool⟩
  have typedF : (DBTerm.free f).inferType [] = some f.ty := by simp
  have typedS : (DBTerm.free s).inferType [] = some s.ty := by simp
  let claim : CanonicalTerm := ⟨inverse (.function .bool .bool) (.free f) (.free s), .bool, by
    simp [inverse, equalityDB, Ty.equality, DBTerm.inferType, f, s]⟩
  let falsity : CanonicalTerm := ⟨absurdity, .bool, absurdity_typed []⟩
  have refuted := no_inverse typedF typedS (KernelProvable.assume (policy := policy) claim rfl)
  have equal : KernelProvable policy ∅ (equalityDB .bool claim.term absurdity) :=
    (KernelProvable.deductAntisym claim falsity (everything (KernelProvable.assume falsity rfl) claim.checked)
      refuted).congr_hyp (by simp)
  have closed := (equal.abs s (by simp [FreeInHypotheses])).abs f (by simp [FreeInHypotheses])
  exact cast (congrArg (KernelProvable policy ∅) (by kernel_rfl)) closed

/-! ## The definition -/

/-- `l = r`, in the text of a user. -/
def equation (ty : Kind) (l r : SourceTerm) : SourceTerm := .app (.app (.const .equality (Ty.equality ty)) l) r

/-- The text. -/
def source : SourceTerm :=
  let A : Kind := .var (.global "A")
  let identity (x : String) (ty : Kind) : SourceTerm := .abs (.global x) ty (.var (.global x) ty)
  let falsity := equation (.function .bool .bool) (identity "p" .bool)
    (.abs (.global "p") .bool (equation (.function .bool .bool) (identity "p" .bool) (identity "p" .bool)))
  let all (t : SourceTerm) : SourceTerm :=
    .abs (.global "f") (.function .bool A) (.abs (.global "s") (.function A .bool) t)
  let composed : SourceTerm := .abs (.global "y") A (.app (.var (.global "f") (.function .bool A))
    (.app (.var (.global "s") (.function A .bool)) (.var (.global "y") A)))
  equation (.function (.function .bool A) (.function (.function A .bool) .bool))
    (all (equation (.function A A) composed (identity "y" A))) (all falsity)

/-- The constant `large`. -/
def constant : Const := .mk (.global "large") (.defined source)

/-- What the text says, for the type variable `A`. -/
def body : CanonicalTerm := ⟨large (.var (.global "A")), .bool, large_typed _⟩

theorem source_checked : source.check = some body := (SourceTerm.check_eq_some_iff _ _).mpr (by kernel_rfl)

/-- The body is closed. -/
theorem body_closed : body.term.HasNoFreeVariables :=
  (DBTerm.hasNoFreeVariables_eq_true_iff body.term).mp (by kernel_rfl)

/-- **HOL Light refuses the definition**, under every name. -/
theorem refused (name : Name) : checkConstantDefinition name source = none := by
  have unbounded : ¬ body.term.typeVariables ⊆ body.ty.typeVariables := of_decide_eq_false (by kernel_rfl)
  rw [checkConstantDefinition, source_checked]
  simp only [unbounded, ite_false, ite_self]

/-- `large = …`, the theorem that the definition would give. -/
def definition : CanonicalTerm :=
  ⟨equalityDB .bool (.const constant .bool) body.term, .bool,
    DBTerm.inferType_equalityDB (by simp [DBTerm.inferType]) body.checked⟩

/-- It holds at every type. -/
theorem definition_at (ty : Kind) :
    KernelProvable (policy ⊔ library (· = definition)) ∅ (equalityDB .bool (.const constant .bool) (large ty)) := by
  have known : KernelProvable (policy ⊔ library (· = definition)) ∅ definition.term :=
    KernelProvable.axiom ⟨∅, definition⟩ (.inr ⟨rfl, rfl⟩) ⟨rfl, fun _ mem => absurd mem (Finset.notMem_empty _)⟩
  refine cast (congrArg (KernelProvable _ ∅) ?_) (at_types ⟨[(.global "A", ty)]⟩ known)
  refine (types_equality _ _ _ _).trans ?_
  simp [body, large, inverse, equalityDB, Ty.equality, PrimitiveSentences.falsityDB, PrimitiveSentences.truthDB,
    PrimitiveSentences.identityBool, apply_first, -TypeSubst.apply_var]

/-- **From it everything can be proved.** -/
theorem provable {p : DBTerm} (typed : p.inferType [] = some .bool) :
    KernelProvable (policy ⊔ library (· = definition)) ∅ p := by
  have holds := (definition_at (policy := policy) (.function .bool .bool)).sym.eqMp large_functions
  have fails := large_bool ((definition_at (policy := policy) .bool).eqMp holds)
  exact (everything fails typed).congr_hyp (by simp)

theorem boolean : ∀ t : CanonicalTerm, t = definition → t.IsBool := by
  rintro _ rfl
  rfl

/-- **HOL Light would prove every proposition.** -/
theorem proves_everything (concl : CanonicalTerm) (isBool : concl.IsBool) :
    Proves (Standard ⊔ library (· = definition)) ∅ concl :=
  (proves_iff (fun _ start => start.elim (·.cases.1) (·.1)) concl).mpr (provable (isBool ▸ concl.checked))

section
variable [DecidableEq AtomicTy]

/-- **The checker of the page accepts a proof of `F` from lines of this library.** -/
theorem falsity_checked (C' : GuardedPremises.Interpretation
      (checkerFrame (signature standard) no_proofs (allConstants (E := standard)).frame)) :
    FromLines (Line Standard (· = definition)) (CheckedByInferences (signature standard) no_proofs C')
      ⟨[], [], «theorem» Page.F⟩ := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (allConstants (E := standard)).frame
  exact (proves_library_iff_checked C C' boolean noVariables [] Page.F
    (List.forall_mem_singleton.mpr (plain_falsity _))).mp (proves_everything _ rfl)

/-- **`large` cannot be read as a term.** Whatever closed terms the names of the page are read as, HOL Light does not
prove the reading of every line of this library. -/
theorem no_reading (C : GuardedPremises.Interpretation (allConstants (E := standard)).frame)
    (a : Assignment (allConstants (E := standard)).frame.arity (allConstants (E := standard)).frame.arity) :
    ¬ ∀ j, Line Standard (· = definition) j → FamilyFormation.Derives (signature standard) allConstants.frame C
      ⟨[], [], j.instantiate a⟩ := by
  intro lines
  obtain ⟨C'⟩ := JudgmentsWithProofs.exists_interpretation
    (checkerFrame (signature standard) no_proofs (allConstants (E := standard)).frame)
  have derived := (JudgmentsWithProofs.checkedByInferences_lines_iff standard_fits no_proofs bool C C' _).mp
    (falsity_checked C')
  have read := JudgmentsWithProofs.derivesOf_read standard_fits C C a (A' := fun _ => False)
    (fun j line D closed _ => lines j line D closed) derived
  refine falsity_not_derived C [] fun D closed => ?_
  exact cast (congrArg D (by kernel_rfl)) (read D closed fun _ _ step => by
    cases step with
    | line _ none => exact none.elim)
end

end Large

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
