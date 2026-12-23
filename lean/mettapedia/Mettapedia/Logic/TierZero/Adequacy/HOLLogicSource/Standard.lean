module

public import Mettapedia.Languages.HOLLight.SourceProfileModels
public import Mettapedia.Languages.OpenTheory.DerivedRulesEquality
public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings

/-!
# HOL Light's connectives and axioms

The only constant of HOL Light's kernel is the equality. Its files `bool.ml`, `class.ml` and `nums.ml` add the
connectives by definitions, the choice operator, the individuals, and three axioms. Here are the ten definitions
that these axioms and the connectives rest on. `source` is the text that is given to HOL Light, with named
variables. `body` is its nameless form at any types, and `body_source` compares the two.

`Standard` lists the theorems from which HOL Light starts after these files: for each definition the theorem
`⊢ c = t` that defining `c` by `t` returns, and the axioms. HOL Light proves these at all types
(`Defined.provable`, `eta_provable`, `select_provable`, `infinity_provable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.ModelInterpretation (selectionConstant)
open Mettapedia.Languages.HOLLight.StandardTheoryInterpretation.Source

/-! ## The definitions -/

/-- `\\p q. !r. (p ==> r) ==> (q ==> r) ==> r`, by which `bool.ml` defines `\\/`. -/
def disjunctionBody : SourceTerm :=
  let p := Name.global "p"; let q := Name.global "q"; let r := Name.global "r"
  let imp (s t : SourceTerm) : SourceTerm :=
    .app (.app (.const implicationConstant (.function .bool (.function .bool .bool))) s) t
  .abs p .bool (.abs q .bool (.app (.const universalConstant (.function (.function .bool .bool) .bool))
    (.abs r .bool (imp (imp (.var p .bool) (.var r .bool))
      (imp (imp (.var q .bool) (.var r .bool)) (.var r .bool))))))

/-- The constants that HOL Light defines for its connectives, and the two in which it states the axiom of
infinity. `K` is where their type arguments are taken from. -/
inductive Defined (K : Type) where
  | truth | conjunction | implication | universal (a : K) | existential (a : K) | disjunction | falsity | negation
  | oneOne (a b : K) | onto (a b : K)

namespace Defined
variable {K : Type}

def map {K' : Type} (f : K → K') : Defined K → Defined K'
  | truth => truth | conjunction => conjunction | implication => implication | universal a => universal (f a)
  | existential a => existential (f a) | disjunction => disjunction | falsity => falsity | negation => negation
  | oneOne a b => oneOne (f a) (f b) | onto a b => onto (f a) (f b)

def name : Defined K → Name
  | truth => .global "T" | conjunction => .global "/\\" | implication => .global "==>" | universal _ => .global "!"
  | existential _ => .global "?" | disjunction => .global "\\/" | falsity => .global "F" | negation => .global "~"
  | oneOne _ _ => .global "ONE_ONE" | onto _ _ => .global "ONTO"

/-- The term by which HOL Light defines the constant. -/
def source : Defined K → SourceTerm
  | truth => truthBody | conjunction => conjunctionBody | implication => implicationBody | universal _ => universalBody
  | existential _ => existentialBody | disjunction => disjunctionBody | falsity => falsityBody
  | negation => negationBody | oneOne _ _ => oneOneBody | onto _ _ => ontoBody

def constant (c : Defined K) : Const := .mk c.name (.defined c.source)

theorem constant_map {K' : Type} (f : K → K') (c : Defined K) : (c.map f).constant = c.constant := by
  cases c <;> rfl

/-- The type of the constant. -/
def type : Defined Ty → Ty
  | truth => .bool | falsity => .bool | negation => .function .bool .bool
  | conjunction => .function .bool (.function .bool .bool)
  | implication => .function .bool (.function .bool .bool)
  | disjunction => .function .bool (.function .bool .bool)
  | universal a => .function (.function a .bool) .bool
  | existential a => .function (.function a .bool) .bool
  | oneOne a b => .function (.function a b) .bool
  | onto a b => .function (.function a b) .bool
end Defined

/-! Applications of these constants, as nameless terms. -/

def truthDB : DBTerm := .const (Defined.truth (K := Unit)).constant .bool
def falsityDB : DBTerm := .const (Defined.falsity (K := Unit)).constant .bool
def notDB (p : DBTerm) : DBTerm := .app (.const (Defined.negation (K := Unit)).constant (.function .bool .bool)) p
def andDB (p q : DBTerm) : DBTerm :=
  .app (.app (.const (Defined.conjunction (K := Unit)).constant (.function .bool (.function .bool .bool))) p) q
def impDB (p q : DBTerm) : DBTerm :=
  .app (.app (.const (Defined.implication (K := Unit)).constant (.function .bool (.function .bool .bool))) p) q
def orDB (p q : DBTerm) : DBTerm :=
  .app (.app (.const (Defined.disjunction (K := Unit)).constant (.function .bool (.function .bool .bool))) p) q
def forallDB (a : Ty) (p : DBTerm) : DBTerm :=
  .app (.const (Defined.universal ()).constant (.function (.function a .bool) .bool)) (.abs a p)
def existsDB (a : Ty) (p : DBTerm) : DBTerm :=
  .app (.const (Defined.existential ()).constant (.function (.function a .bool) .bool)) (.abs a p)

namespace Defined

/-- The definition of the constant, nameless and at any types. -/
def body : Defined Ty → DBTerm
  | truth => equalityDB (.function .bool .bool) (.abs .bool (.bound 0)) (.abs .bool (.bound 0))
  | conjunction =>
      let f := Ty.function .bool (.function .bool .bool)
      .abs .bool (.abs .bool (equalityDB (.function f .bool)
        (.abs f (.app (.app (.bound 0) (.bound 2)) (.bound 1))) (.abs f (.app (.app (.bound 0) truthDB) truthDB))))
  | implication => .abs .bool (.abs .bool (equalityDB .bool (andDB (.bound 1) (.bound 0)) (.bound 1)))
  | universal a => .abs (.function a .bool) (equalityDB (.function a .bool) (.bound 0) (.abs a truthDB))
  | existential a => .abs (.function a .bool) (forallDB .bool
      (impDB (forallDB a (impDB (.app (.bound 2) (.bound 0)) (.bound 1))) (.bound 0)))
  | disjunction => .abs .bool (.abs .bool (forallDB .bool
      (impDB (impDB (.bound 2) (.bound 0)) (impDB (impDB (.bound 1) (.bound 0)) (.bound 0)))))
  | falsity => forallDB .bool (.bound 0)
  | negation => .abs .bool (impDB (.bound 0) falsityDB)
  | oneOne a b => .abs (.function a b) (forallDB a (forallDB a (impDB
      (equalityDB b (.app (.bound 2) (.bound 1)) (.app (.bound 2) (.bound 0))) (equalityDB a (.bound 1) (.bound 0)))))
  | onto a b => .abs (.function a b) (forallDB b (existsDB a (equalityDB b (.bound 1) (.app (.bound 2) (.bound 0)))))

/-- The type variables of a declaration, for its type arguments. -/
def declared {K : Type} : Defined K → Defined Ty
  | universal _ => universal (.var (.global "A")) | existential _ => existential (.var (.global "A"))
  | oneOne _ _ => oneOne (.var (.global "A")) (.var (.global "B"))
  | onto _ _ => onto (.var (.global "A")) (.var (.global "B"))
  | truth => truth | conjunction => conjunction | implication => implication | disjunction => disjunction
  | falsity => falsity | negation => negation

/-- **The nameless forms are those of HOL Light's own definitions.** -/
theorem body_source {K : Type} (c : Defined K) : c.source.toDB [] = c.declared.body := by
  cases c <;> exact (DBTerm.same_eq_true_iff _ _).mp (by kernel_rfl)

end Defined

/-! ## The axioms -/

def individuals : Ty := .op SourceProfile.individualOperator []

/-- ETA_AX: `!t. (\\x. t x) = t`. -/
def etaDB (a b : Ty) : DBTerm :=
  forallDB (.function a b) (equalityDB (.function a b) (.abs a (.app (.bound 1) (.bound 0))) (.bound 0))

/-- SELECT_AX: `!P x. P x ==> P ((@) P)`. -/
def selectDB (a : Ty) : DBTerm :=
  forallDB (.function a .bool) (forallDB a (impDB (.app (.bound 1) (.bound 0))
    (.app (.bound 1) (.app (.const selectionConstant (.function (.function a .bool) a)) (.bound 1)))))

/-- INFINITY_AX: `?f:ind->ind. ONE_ONE f /\\ ~(ONTO f)`. -/
def infinityDB : DBTerm :=
  let f := Ty.function individuals individuals
  existsDB f (andDB (.app (.const (Defined.oneOne () ()).constant (.function f .bool)) (.bound 0))
    (notDB (.app (.const (Defined.onto () ()).constant (.function f .bool)) (.bound 0))))

theorem eta_source : SourceProfileModels.etaCanonical.term = etaDB (.var (.global "A")) (.var (.global "B")) :=
  (DBTerm.same_eq_true_iff _ _).mp (by decide +kernel)

theorem select_source : SourceProfileModels.selectionCanonical.term = selectDB (.var (.global "A")) :=
  (DBTerm.same_eq_true_iff _ _).mp (by decide +kernel)

theorem infinity_source : SourceProfileModels.infinityCanonical.term = infinityDB :=
  (DBTerm.same_eq_true_iff _ _).mp (by decide +kernel)

/-! ## What HOL Light starts from -/

/-- The theorems that HOL Light has after these definitions and axioms: what defining each constant returns, and
the axioms. -/
def Standard : AxiomPolicy := fun s =>
  (∃ (c : Defined Unit) (r : ConstantDefinitionResult),
    checkConstantDefinition c.name c.source = some r ∧ s = r.definitionTheorem.sequent) ∨ SourceProfileModels.policy s

namespace Defined

/-- `⊢ c = t`, for a constant `c` defined by `t`. -/
def equation (c : Defined Ty) : DBTerm := equalityDB c.type (.const c.constant c.type) c.body

/-- HOL Light accepts the definition, and returns this theorem without hypotheses. -/
theorem accepted {K : Type} (c : Defined K) : ∃ r, checkConstantDefinition c.name c.source = some r ∧
    r.definitionTheorem.sequent.hyp = ∅ ∧ r.definitionTheorem.sequent.IsBool ∧
      r.definitionTheorem.sequent.concl.term = c.declared.equation := by
  let canonical : CanonicalTerm := ⟨c.declared.body, c.declared.type, by cases c <;> kernel_rfl⟩
  have checked : c.source.check = some canonical := (SourceTerm.check_eq_some_iff _ _).mpr c.body_source
  have closed : canonical.term.hasNoFreeVariables = true := by cases c <;> kernel_rfl
  have types : canonical.term.typeVariables ⊆ canonical.ty.typeVariables := by
    cases c <;> exact of_decide_eq_true (by kernel_rfl)
  refine ⟨makeConstantDefinition c.name c.source canonical, ?_, rfl, ?_, ?_⟩
  · rw [checkConstantDefinition, checked]
    simp only [closed, types, ite_true]
  · exact ⟨rfl, fun _ mem => absurd mem (Finset.notMem_empty _)⟩
  · cases c <;> rfl
/-- The types that take the place of the declaration's type variables. -/
def arguments : Defined Ty → TypeSubst
  | universal a => ⟨[(.global "A", a)]⟩ | existential a => ⟨[(.global "A", a)]⟩
  | oneOne a b => ⟨[(.global "A", a), (.global "B", b)]⟩ | onto a b => ⟨[(.global "A", a), (.global "B", b)]⟩
  | _ => .empty
end Defined

section
variable (S : TypeSubst)

/-! INST_TYPE computes on nameless terms. -/

/-- INST_TYPE on a nameless term. -/
abbrev atTypes (t : DBTerm) : DBTerm := (⟨S, []⟩ : TermSubst).applyDB t

theorem types_equality (a : Ty) (l r : DBTerm) :
    atTypes S (equalityDB a l r) = equalityDB (S.apply a) (atTypes S l) (atTypes S r) := by simp [equalityDB, Ty.equality]
theorem types_truth : atTypes S truthDB = truthDB := by simp [truthDB]
theorem types_falsity : atTypes S falsityDB = falsityDB := by simp [falsityDB]
theorem types_not (p : DBTerm) : atTypes S (notDB p) = notDB (atTypes S p) := by simp [notDB]
theorem types_and (p q : DBTerm) : atTypes S (andDB p q) = andDB (atTypes S p) (atTypes S q) := by simp [andDB]
theorem types_imp (p q : DBTerm) : atTypes S (impDB p q) = impDB (atTypes S p) (atTypes S q) := by simp [impDB]
theorem types_forall (a : Ty) (p : DBTerm) : atTypes S (forallDB a p) = forallDB (S.apply a) (atTypes S p) := by
  simp [forallDB]
theorem types_exists (a : Ty) (p : DBTerm) : atTypes S (existsDB a p) = existsDB (S.apply a) (atTypes S p) := by
  simp [existsDB]
end

theorem types_individuals (S : TypeSubst) : S.apply individuals = individuals := by simp [individuals]

theorem apply_first (a : Ty) (rest : List (Name × Ty)) :
    (⟨(.global "A", a) :: rest⟩ : TypeSubst).apply (.var (.global "A")) = a := by
  rw [TypeSubst.apply_var]
  kernel_rfl

theorem apply_second (a b : Ty) :
    (⟨[(.global "A", a), (.global "B", b)]⟩ : TypeSubst).apply (.var (.global "B")) = b := by
  rw [TypeSubst.apply_var]
  kernel_rfl

/-- A theorem without hypotheses holds at all types. -/
theorem at_types {policy : AxiomPolicy} {p : DBTerm} (S : TypeSubst) (h : KernelProvable policy ∅ p) :
    KernelProvable policy ∅ (atTypes S p) :=
  (h.subst (.ofTypes S)).congr_hyp (by simp [TypeCorrectTermSubstitution.applyHypotheses])

namespace Defined

theorem equation_at (c : Defined Ty) : atTypes c.arguments c.declared.equation = c.equation := by
  cases c <;>
    simp [equation, body, declared, type, constant, name, source, arguments, types_equality, types_truth, types_falsity,
      types_and, types_imp, types_forall, types_exists, apply_first, apply_second, -TypeSubst.apply_var]

/-- **HOL Light proves each definition at all types.** -/
theorem provable (c : Defined Ty) : KernelProvable Standard ∅ c.equation := by
  obtain ⟨r, accepted, hyp, bools, concl⟩ := (c.map fun _ => ()).accepted
  have h := KernelProvable.axiom (policy := Standard) _ (.inl ⟨_, r, accepted, rfl⟩) bools
  rw [hyp, concl] at h
  have same : (c.map fun _ => ()).declared = c.declared := by cases c <;> rfl
  rw [same] at h
  exact c.equation_at ▸ at_types c.arguments h
end Defined

theorem eta_provable (a b : Ty) : KernelProvable Standard ∅ (etaDB a b) := by
  have h := KernelProvable.axiom (policy := Standard) ⟨∅, SourceProfileModels.etaCanonical⟩
    (.inr (List.mem_cons_self)) ⟨rfl, fun _ mem => absurd mem (Finset.notMem_empty _)⟩
  have h := at_types ⟨[(.global "A", a), (.global "B", b)]⟩ (eta_source ▸ h)
  simpa [etaDB, types_forall, types_equality, apply_first, apply_second, -TypeSubst.apply_var] using h

theorem select_provable (a : Ty) : KernelProvable Standard ∅ (selectDB a) := by
  have h := KernelProvable.axiom (policy := Standard) ⟨∅, SourceProfileModels.selectionCanonical⟩
    (.inr (List.mem_cons_of_mem _ List.mem_cons_self)) ⟨rfl, fun _ mem => absurd mem (Finset.notMem_empty _)⟩
  have h := at_types ⟨[(.global "A", a)]⟩ (select_source ▸ h)
  simpa [selectDB, types_forall, types_imp, apply_first, -TypeSubst.apply_var] using h

theorem infinity_provable : KernelProvable Standard ∅ infinityDB :=
  infinity_source ▸ KernelProvable.axiom (policy := Standard) ⟨∅, SourceProfileModels.infinityCanonical⟩
    (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    ⟨rfl, fun _ mem => absurd mem (Finset.notMem_empty _)⟩

/-- **Nothing else is assumed**: a definition, or one of the three axioms, without hypotheses. -/
theorem Standard.cases {s : Sequent} (h : Standard s) : s.hyp = ∅ ∧
    ((∃ c : Defined Unit, s.concl.term = c.declared.equation) ∨
      s.concl.term = etaDB (.var (.global "A")) (.var (.global "B")) ∨
      s.concl.term = selectDB (.var (.global "A")) ∨ s.concl.term = infinityDB) := by
  rcases h with ⟨c, r, accepted, rfl⟩ | listed
  · obtain ⟨r', accepted', hyp, _, concl⟩ := c.accepted
    obtain rfl := Option.some.inj (accepted.symm.trans accepted')
    exact ⟨hyp, .inl ⟨c, concl⟩⟩
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact ⟨rfl, .inr (.inl eta_source)⟩
    rcases List.mem_cons.mp listed with rfl | listed
    · exact ⟨rfl, .inr (.inr (.inl select_source))⟩
    obtain rfl := List.mem_singleton.mp listed
    exact ⟨rfl, .inr (.inr (.inr infinity_source))⟩

/-- The recorded history of HOL Light's definitions returns these theorems. -/
theorem recorded {fact : Theorem} (mem : fact ∈ SourceProfileModels.referenceCache) : Standard fact.sequent := by
  obtain ⟨result, inside, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
  have given : ∀ (c : Defined Unit) {context : DefinitionAdapters.TheoryContext} {instances}
      {result : DefinitionAdapters.ContextConstantDefinitionResult},
      DefinitionAdapters.admitConstantInTheory context instances c.name c.source = some result →
        Standard result.output.definitionTheorem.sequent := fun c _ _ _ admitted =>
    .inl ⟨c, _, (DefinitionAdapters.admitConstantInTheory_result admitted).2.2.2.2.1, rfl⟩
  have listed : StandardTheoryInterpretation.referenceHistory.records = [truthResult, conjunctionResult,
      implicationResult, universalResult, existentialResult, falsityResult, negationResult, oneOneResult, ontoResult] := by
    kernel_rfl
  rw [listed] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact given .truth truthAdmitted
  · exact given .conjunction conjunctionAdmitted
  · exact given .implication implicationAdmitted
  · exact given (.universal ()) universalAdmitted
  · exact given (.existential ()) existentialAdmitted
  · exact given .falsity falsityAdmitted
  · exact given .negation negationAdmitted
  · exact given (.oneOne () ()) oneOneAdmitted
  · exact given (.onto () ()) ontoAdmitted

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
