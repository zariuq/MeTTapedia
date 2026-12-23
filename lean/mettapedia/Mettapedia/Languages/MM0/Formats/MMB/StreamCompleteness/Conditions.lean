module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Examples
public import Mettapedia.Languages.MM0.Kernel.DefinitionFreeConversion

/-!
# Each condition of completeness is needed

`Complete asked` says that every statement which the kernel derives has a stream that the machine accepts, provided that the
conditions in `asked` hold. There are five conditions (`Condition`):

* `theory`: the tables hold the declarations of an admitted theory;
* `cited`: the arguments of the assertions in the tables load;
* `loads`: the arguments of the entry load;
* `hypotheses`: the hypotheses are statements;
* `dummies`: the sorts of the dummies are neither strict nor free.

**None of them can be dropped** (`Complete.asks_all`). For each one there is a statement which the kernel derives and for
which the machine accepts no stream at all, while the other four conditions hold:

* `Unadmitted`: an assertion concludes a number.
* `Cited`: a descriptor of an axiom names a rank that no argument has. The kernel reads it as a position and allows an
  inference that the machine refuses.
* `Loaded`: a descriptor of the entry names such a rank.
* `Hypotheses`: a hypothesis is a number. The machine records no hypothesis whose sort is not provable, even if the
  derivation does not use it.
* `Dummies`: every derivation has a dummy of a strict or free sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Examples (prop number variable₀ open₀)
open MeTTa.StreamReading (terms)
open MeTTa.DeclarationSoundness (Allowed sorts)
open MeTTa.FileSoundness (definitions theorems Represents)

/-! ## Completeness under some conditions -/

inductive Condition where
  | theory
  | cited
  | loads
  | hypotheses
  | dummies

/-- What the condition says about tables, an entry, its declaration, and the dummies of a derivation. -/
def Condition.Holds (tables : Tables) (entry : ThmEntry) (declaration : TheoremDecl) (dummies : List Nat) : Condition → Prop
  | .theory => ∃ admissions theory, Theory.Runs {} admissions theory ∧ Represents theory tables
  | .cited => ∀ other ∈ tables.thms, (loadArgs tables.sorts other.args).isSome
  | .loads => (loadArgs tables.sorts entry.args).isSome
  | .hypotheses => ∀ h ∈ declaration.hypotheses, h.IsStatement (sorts tables) (terms tables) declaration.arguments
  | .dummies => ∀ sort ∈ dummies, Allowed (sorts tables) sort

/-- Under the conditions that are asked, every derivable statement has a stream that the machine accepts. -/
def Complete (asked : Condition → Prop) : Prop :=
  ∀ tables entry declaration dummies, (∀ condition, asked condition → condition.Holds tables entry declaration dummies) →
    Statements.theoremDecl tables.terms entry = some declaration →
    Derives (terms tables) (definitions tables) (theorems tables) (declaration.arguments ++ dummies.map Binder.bound)
      declaration.hypotheses declaration.conclusion →
    ∃ commands, checkAssertion tables entry commands false = true

/-- A derivable statement without a stream that fails only one condition shows that this one is needed. -/
theorem Complete.asks {asked : Condition → Prop} (complete : Complete asked) {needed : Condition} (tables : Tables)
    (entry : ThmEntry) (declaration : TheoremDecl) (dummies : List Nat)
    (others : ∀ condition, condition ≠ needed → condition.Holds tables entry declaration dummies)
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (derived : Derives (terms tables) (definitions tables) (theorems tables)
      (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion)
    (refused : ∀ commands, checkAssertion tables entry commands false = false) : asked needed := by
  by_contra dropped
  obtain ⟨commands, accepted⟩ := complete tables entry declaration dummies
    (fun condition among => others condition fun same => dropped (same ▸ among)) declared derived
  rw [refused] at accepted
  cases accepted

namespace Conditions

/-! ## A theory that is not admitted -/

namespace Unadmitted

/-- The assertion `⊢ a` for every number `a`. It is not admissible for the kernel, because its conclusion is not a
statement. -/
def tables : Tables where
  sorts := [{ provable := true }, {}]
  terms := []
  thms := [⟨[number], [.ref 0]⟩]

def statement : ThmEntry := ⟨[number], [.ref 0]⟩

/-- The statement as the kernel reads it. -/
def declaration : TheoremDecl := ⟨[.regular 1 ∅], [], .var 0⟩

theorem declared : Statements.theoremDecl tables.terms statement = some declaration := by decide

theorem derived : Derives (terms tables) (definitions tables) (theorems tables) declaration.arguments
    declaration.hypotheses declaration.conclusion :=
  ((ProofWitness.check_iff _ _ _ _ _ (.theoremApp 0 [.var 0] []) _).mp (by decide +kernel)).derives

/-- **No stream is accepted for the statement**: at the end the machine asks for a conclusion of a provable sort. -/
theorem refused (commands : List ProofCmd) : checkAssertion tables statement commands false = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  obtain ⟨_, declared', _, admissible⟩ := MeTTa.DeclarationSoundness.assertion_admissible checked
  obtain rfl := Option.some.inj (declared.symm.trans declared')
  exact absurd ((TheoremDecl.check_iff _ _ _).mpr admissible) (by decide +kernel)

theorem needed {asked : Condition → Prop} (complete : Complete asked) : asked .theory :=
  complete.asks tables statement declaration [] (fun condition other => match condition, other with
    | .theory, other => absurd rfl other
    | .cited, _ => (by decide : ∀ other ∈ tables.thms, (loadArgs tables.sorts other.args).isSome)
    | .loads, _ => (by decide : (loadArgs tables.sorts statement.args).isSome)
    | .hypotheses, _ => fun _ member => nomatch member
    | .dummies, _ => fun _ member => nomatch member) declared derived refused

end Unadmitted

/-! ## The arguments of a cited assertion -/

namespace Cited

/-- Quantification `all x p`, equality `eq a b`, and the axiom `p ⊢ all x p` with an argument `a` before `x`. The descriptor
of `p` names the ranks of the bound variables on which `p` may depend. The variable `x` has rank 0, and there is no other
bound variable. -/
def tables (ranks : Finset Nat) : Tables where
  sorts := [{ provable := true }, {}]
  terms := [⟨0, [variable₀, open₀], prop, none⟩, ⟨0, [number, number], prop, none⟩]
  thms := [⟨[number, variable₀, ⟨0, false, ranks⟩], [.term 0, .ref 1, .ref 2, .hyp, .ref 2]⟩]

def statements : List Statement :=
  [⟨.sort, []⟩, ⟨.sort, []⟩, ⟨.term, []⟩, ⟨.term, []⟩, ⟨.axiomDecl, [.ref 2, .hyp, .ref 1, .ref 2, .term 0]⟩]

/-- With the rank of `x`, and with no rank, the tables are a file that is accepted. -/
theorem accepted : verify (tables {0}) statements = true ∧ verify (tables ∅) statements = true := by decide

/-- The kernel reads the ranks 0 and 1 in the same way, because it takes a rank without an argument for a position, and `x`
is the argument at position 1. -/
theorem same_theorems : theorems (tables {0}) = theorems (tables {1}) := by
  funext T
  match T with
  | 0 => decide
  | n + 1 => rfl

/-- `{x} (a): eq x x ⊢ all x (eq x x)`. -/
def statement : ThmEntry :=
  ⟨[variable₀, number], [.term 0, .ref 0, .term 1, .ref 0, .ref 0, .hyp, .term 1, .ref 0, .ref 0]⟩

def equation : Preterm := Preterm.applyArgs (.term 1) [.var 0, .var 0]

/-- The statement as the kernel reads it. -/
def declaration : TheoremDecl := ⟨[.bound 1, .regular 1 ∅], [equation], Preterm.applyArgs (.term 0) [.var 0, equation]⟩

theorem declared : Statements.theoremDecl (tables {1}).terms statement = some declaration := by decide

/-- The kernel derives it from the axiom. -/
theorem derived : Derives (terms (tables {1})) (definitions (tables {1})) (theorems (tables {1})) declaration.arguments
    declaration.hypotheses declaration.conclusion :=
  ((ProofWitness.check_iff _ _ _ _ _ (.theoremApp 0 [.var 1, .var 0, equation] [.hyp 0]) _).mp (by decide +kernel)).derives

/-- With the rank of `x` a stream is accepted. -/
theorem accepted_with_rank : checkAssertion (tables {0}) statement
    [.ref 0, .ref 0, .termSave 1, .hyp, .ref 3, .ref 1, .ref 0, .ref 2, .ref 0, .ref 2, .termSave 0, .thm 0] false = true := by
  decide

/-- The machine compares an argument with the bound variables whose rank its descriptor does not name. So a rank that no
argument has is for the machine the same as none. -/
theorem stepThm_eq (state : State) (T : Nat) (save : Bool) :
    stepThm (tables {1}) state T save = stepThm (tables ∅) state T save := by
  match T with
  | n + 1 => rfl
  | 0 =>
    refine congrArg (state.popExpr >>= ·) (funext fun first => congrArg (first.2.popExprs 3 >>= ·) (funext fun others =>
      congrArg (others.1.mapM others.2.typeOf >>= ·) (funext fun types => if_congr (Bool.eq_iff_iff.mp ?_) rfl rfl)))
    match types with
    | [] | [_] | [_, _] => rfl
    | _ :: _ :: _ :: _ => simp [thmArgsDisjoint, thmArgsDisjoint.go, number, variable₀, ExprType.fits]

theorem step_eq (state : State) (command : ProofCmd) :
    step (tables {1}) .assertion state command = step (tables ∅) .assertion state command := by
  cases command with
  | thm T => exact stepThm_eq state T false
  | thmSave T => exact stepThm_eq state T true
  | _ => rfl

theorem run_eq (commands : List ProofCmd) (state : State) :
    run (tables {1}) .assertion state commands = run (tables ∅) .assertion state commands := by
  induction commands generalizing state with
  | nil => rfl
  | cons command commands ih => simp only [run, step_eq, ih]

theorem checkAssertion_eq (entry : ThmEntry) (commands : List ProofCmd) (isAxiom : Bool) :
    checkAssertion (tables {1}) entry commands isAxiom = checkAssertion (tables ∅) entry commands isAxiom := by
  simp only [checkAssertion, run_eq]
  rfl

/-- What follows from `eq x x` if a quantified statement may not depend on the variable of the quantifier: quantifications of
`eq x x` over other variables. -/
inductive OtherQuantifiers : Preterm → Prop where
  | equation : OtherQuantifiers equation
  | all {y : Nat} {p : Preterm} : y ≠ 0 → OtherQuantifiers p → OtherQuantifiers (Preterm.applyArgs (.term 0) [.var y, p])

theorem OtherQuantifiers.occurs {e : Preterm} (others : OtherQuantifiers e) : Preterm.Occurs 0 e := by
  induction others with
  | equation => exact .argument .var
  | all _ _ ih => exact .argument ih

theorem otherQuantifiers_of_derives {context : Context} (bound : context[0]? = some (.bound 1)) {e : Preterm}
    (derived : Derives (terms (tables ∅)) (definitions (tables ∅)) (theorems (tables ∅)) context [equation] e) :
    OtherQuantifiers e := by
  induction derived using Derives.rec (motive_2 := fun es _ => ∀ e ∈ es, OtherQuantifiers e) with
  | hypothesis member => exact List.mem_singleton.mp member ▸ .equation
  | @theoremApp T _ arguments instantiation known instantiates _ ih =>
    match T with
    | n + 1 => simp [theorems, tables] at known
    | 0 =>
      obtain rfl := Option.some.inj ((by decide : theorems (tables ∅) 0 = some ⟨[.regular 1 ∅, .bound 1, .regular 0 ∅],
        [.var 2], Preterm.applyArgs (.term 0) [.var 1, .var 2]⟩).symm.trans known)
      match arguments, instantiates, instantiates.admissible.typed with
      | [_, .var y, p], instantiates, .cons _ (.cons (.bound _) (.cons _ .nil)) =>
        have premise : [p] = instantiation.hypotheses :=
          Option.some.inj ((Substitution.substituteList_eq_some_iff _ _ _).mpr instantiates.hypotheses)
        have conclusion : Preterm.applyArgs (.term 0) [.var y, p] = instantiation.conclusion :=
          Option.some.inj instantiates.conclusion.eval
        have inner := ih p (premise ▸ List.mem_singleton.mpr rfl)
        rw [← conclusion]
        refine .all (fun same => ?_) inner
        subst same
        exact instantiates.admissible.preserves_independence (u := 1) (v := 2) rfl rfl (by simp [Preterm.hasVar_var_iff])
          rfl rfl (inner.occurs.hasVar_of_bound bound)
  | conversion converts _ ih =>
    refine converts.eq_of_no_definitions (fun t => ?_) ▸ ih
    match t with
    | 0 | 1 => decide
    | n + 2 => simp [definitions, tables]
  | nil _ member => cases member
  | cons _ _ first others _ member => exact List.forall_mem_cons.mpr ⟨first, others⟩ _ member

/-- **No stream is accepted for the statement.** The machine would accept it with the axiom in which `p` may not depend on
`x`, and from this axiom the statement is not derivable. -/
theorem refused (commands : List ProofCmd) : checkAssertion (tables {1}) statement commands false = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  rw [checkAssertion_eq] at checked
  obtain ⟨_, declared', _, derivable⟩ :=
    ((accepted_iff_justified (admitted_of_verify accepted.2)).mp ⟨commands, checked⟩).statement
  obtain rfl := Option.some.inj (declared.symm.trans declared')
  obtain ⟨_, _, derived⟩ := derivable rfl
  cases otherQuantifiers_of_derives rfl derived with
  | all other _ => exact other rfl

theorem needed {asked : Condition → Prop} (complete : Complete asked) : asked .cited :=
  complete.asks (tables {1}) statement declaration [] (fun condition other => match condition, other with
    | .theory, _ =>
      have ⟨admissions, theory, runs, represents⟩ := (admitted_of_verify accepted.1).theory
      ⟨admissions, theory, runs, represents.sorts, represents.terms, represents.definitions,
        represents.theorems.trans same_theorems⟩
    | .cited, other => absurd rfl other
    | .loads, _ => (by decide : (loadArgs (tables {1}).sorts statement.args).isSome)
    | .hypotheses, _ => ((TheoremDecl.check_iff _ _ _).mp (by decide +kernel) :
      declaration.Admissible (sorts (tables {1})) (terms (tables {1}))).hypotheses
    | .dummies, _ => fun _ member => nomatch member) declared derived refused

end Cited

/-! ## The arguments of the entry -/

namespace Loaded

/-- `(a) {x} (p): p ⊢ p`. The descriptor of `p` names the rank 1, which no argument has. -/
def statement : ThmEntry := ⟨[number, variable₀, ⟨0, false, {1}⟩], [.ref 2, .hyp, .ref 2]⟩

/-- The statement as the kernel reads it. -/
def declaration : TheoremDecl := ⟨[.regular 1 ∅, .bound 1, .regular 0 {1}], [.var 2], .var 2⟩

theorem declared : Statements.theoremDecl Examples.tables.terms statement = some declaration := by decide

/-- The kernel admits it. -/
theorem admissible : declaration.Admissible (sorts Examples.tables) (terms Examples.tables) :=
  (TheoremDecl.check_iff _ _ _).mp (by decide +kernel)

/-- **No stream is accepted for the statement**: the machine has no initial state. -/
theorem refused (commands : List ProofCmd) : checkAssertion Examples.tables statement commands false = false := by
  simp [checkAssertion, (by decide : loadArgs Examples.tables.sorts statement.args = none)]

/-- With the rank of `x` a stream is accepted. -/
theorem accepted_with_rank : checkAssertion Examples.tables { statement with args := [number, variable₀, open₀] }
    [.ref 2, .hyp, .ref 3] false = true := by decide

theorem needed {asked : Condition → Prop} (complete : Complete asked) : asked .loads :=
  complete.asks Examples.tables statement declaration [] (fun condition other => match condition, other with
    | .theory, _ => (admitted_of_verify Examples.accepted).theory
    | .cited, _ => (admitted_of_verify Examples.accepted).theorems
    | .loads, other => absurd rfl other
    | .hypotheses, _ => admissible.hypotheses
    | .dummies, _ => fun _ member => nomatch member) declared (.hypothesis (List.mem_singleton.mpr rfl)) refused

end Loaded

/-! ## Hypotheses whose sort is not provable -/

namespace Hypotheses

/-- `(a): a ⊢ eq a a`. The hypothesis is a number. -/
def statement : ThmEntry := ⟨[number], [.term 2, .ref 0, .ref 0, .hyp, .ref 0]⟩

/-- The statement as the kernel reads it. -/
def declaration : TheoremDecl := ⟨[.regular 1 ∅], [.var 0], Preterm.applyArgs (.term 2) [.var 0, .var 0]⟩

theorem declared : Statements.theoremDecl Examples.tables.terms statement = some declaration := by decide

/-- The kernel derives the conclusion from an axiom and does not use the hypothesis. -/
theorem derived : Derives (terms Examples.tables) (definitions Examples.tables) (theorems Examples.tables)
    declaration.arguments declaration.hypotheses declaration.conclusion :=
  ((ProofWitness.check_iff _ _ _ _ _ (.theoremApp 2 [.var 0] []) _).mp (by decide +kernel)).derives

/-- **No stream is accepted for the statement**: it is not admissible, and an accepted stream shows that it is. -/
theorem refused (commands : List ProofCmd) : checkAssertion Examples.tables statement commands false = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  obtain ⟨_, declared', _, admissible⟩ := MeTTa.DeclarationSoundness.assertion_admissible checked
  obtain rfl := Option.some.inj (declared.symm.trans declared')
  exact absurd ((TheoremDecl.check_iff _ _ _).mpr admissible) (by decide +kernel)

/-- Without the hypothesis a stream is accepted. -/
theorem accepted_without_hypothesis : checkAssertion Examples.tables
    { statement with unify := [.term 2, .ref 0, .ref 0] } [.ref 0, .ref 0, .ref 0, .term 2, .thm 2] false = true := by decide

theorem needed {asked : Condition → Prop} (complete : Complete asked) : asked .hypotheses :=
  complete.asks Examples.tables statement declaration [] (fun condition other => match condition, other with
    | .theory, _ => (admitted_of_verify Examples.accepted).theory
    | .cited, _ => (admitted_of_verify Examples.accepted).theorems
    | .loads, _ => (by decide : (loadArgs Examples.tables.sorts statement.args).isSome)
    | .hypotheses, other => absurd rfl other
    | .dummies, _ => fun _ member => nomatch member) declared derived refused

end Hypotheses

/-! ## Dummies whose sort is strict or free -/

namespace Dummies

/-- A sort with the given properties, a closed statement `c`, and the axiom `⊢ c` with an argument `a` of this sort. -/
def tables (info : SortInfo) : Tables where
  sorts := [{ provable := true }, info]
  terms := [⟨0, [], prop, none⟩]
  thms := [⟨[number], [.term 0]⟩]

theorem accepted (info : SortInfo) : verify (tables info)
    [⟨.sort, []⟩, ⟨.sort, []⟩, ⟨.term, []⟩, ⟨.axiomDecl, [.term 0]⟩] = true := by
  obtain ⟨pure, strict, provable, free⟩ := info
  cases pure <;> cases strict <;> cases provable <;> cases free <;> decide

/-- `⊢ c`. -/
def statement : ThmEntry := ⟨[], [.term 0]⟩

/-- The statement as the kernel reads it. -/
def declaration : TheoremDecl := ⟨[], [], .term 0⟩

/-- The kernel derives it from the axiom, with a dummy for the argument. -/
theorem derived (info : SortInfo) : Derives (terms (tables info)) (definitions (tables info)) (theorems (tables info))
    ([1].map Binder.bound) [] (.term 0) :=
  have witness : ProofWitness.check (terms (tables {})) (definitions (tables {})) (theorems (tables {}))
    ([1].map Binder.bound) [] (.theoremApp 0 [.var 0] []) (.term 0) = true := by decide +kernel
  ((ProofWitness.check_iff _ _ _ _ _ _ _).mp witness).derives

/-- Without a variable of the sort there is no expression of the sort. -/
theorem no_expression {info : SortInfo} {context remaining : Context} {e : Preterm} {sort : Nat}
    (typed : Preterm.HasType (terms (tables info)) context e remaining sort) (others : ∀ binder ∈ context, binder.sort ≠ 1) :
    sort ≠ 1 := by
  induction typed with
  | var known => exact others _ (List.mem_of_getElem? known)
  | @term t _ known =>
    match t with
    | 0 =>
      obtain rfl := Option.some.inj known
      decide
    | n + 1 => simp [terms, tables] at known
  | bound _ _ ih => exact ih
  | regular _ _ ih _ => exact ih

/-- So nothing is derivable in such a context. -/
theorem not_derives {info : SortInfo} {context : Context} (others : ∀ binder ∈ context, binder.sort ≠ 1) {e : Preterm}
    (derived : Derives (terms (tables info)) (definitions (tables info)) (theorems (tables info)) context [] e) : False := by
  induction derived using Derives.rec (motive_2 := fun _ _ => True) with
  | hypothesis member => cases member
  | @theoremApp T _ _ _ known instantiates _ _ =>
    match T with
    | 0 =>
      obtain rfl := Option.some.inj known
      cases instantiates.admissible.typed with
      | cons fits _ =>
        cases fits with
        | regular typed => exact no_expression typed others rfl
    | n + 1 => simp [theorems, tables] at known
  | conversion _ _ ih => exact ih
  | nil => trivial
  | cons => trivial

/-- **No stream is accepted for the statement if the sort is strict or free.** -/
theorem refused {info : SortInfo} (restricted : info.strict = true ∨ info.free = true) (commands : List ProofCmd) :
    checkAssertion (tables info) statement commands false = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  obtain ⟨_, declared, _, derivable⟩ :=
    ((accepted_iff_justified (admitted_of_verify (accepted info))).mp ⟨commands, checked⟩).statement
  obtain rfl := Option.some.inj declared
  obtain ⟨dummies, allowed, derived⟩ := derivable rfl
  refine not_derives (fun binder member => ?_) derived
  obtain ⟨sort, among, rfl⟩ := List.mem_map.mp member
  rintro rfl
  obtain ⟨_, known, strict, free⟩ := allowed _ among
  obtain rfl := Option.some.inj known
  simp [strict, free] at restricted

/-- With a sort that is neither strict nor free a stream is accepted. -/
theorem accepted_with_dummy : checkAssertion (tables {}) statement [.dummy 1, .term 0, .thm 0] false = true := by decide

theorem needed {asked : Condition → Prop} (complete : Complete asked) : asked .dummies :=
  complete.asks (tables { free := true }) statement declaration [1] (fun condition other => match condition, other with
    | .theory, _ => (admitted_of_verify (accepted _)).theory
    | .cited, _ => (admitted_of_verify (accepted _)).theorems
    | .loads, _ => (by decide : (loadArgs (tables { free := true }).sorts statement.args).isSome)
    | .hypotheses, _ => fun _ member => nomatch member
    | .dummies, other => absurd rfl other) (by decide) (derived _) (refused (.inr rfl))

end Dummies

end Conditions

/-- **Completeness fails if one of the five conditions is dropped.** -/
theorem Complete.asks_all {asked : Condition → Prop} (complete : Complete asked) : ∀ condition, asked condition
  | .theory => Conditions.Unadmitted.needed complete
  | .cited => Conditions.Cited.needed complete
  | .loads => Conditions.Loaded.needed complete
  | .hypotheses => Conditions.Hypotheses.needed complete
  | .dummies => Conditions.Dummies.needed complete

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
