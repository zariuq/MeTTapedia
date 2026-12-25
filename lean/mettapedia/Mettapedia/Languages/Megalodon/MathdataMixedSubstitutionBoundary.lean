module

public import Mettapedia.Languages.Megalodon.SortedABTRefinement
public import Mettapedia.Languages.Megalodon.HenkinTermInterpretation

/-!
# Term substitution below type binders: controls

A term that is put for a term variable can have free type variables. When it is
carried below a type binder these are shifted (`Tm.instantiateAt`), so that the
binder does not capture them. The first part gives the smallest example, and
compares the operation with the two operations on sorted binding trees: the
simultaneous substitution agrees with it, and the substitution that shifts the
replacement on the axis of the replaced variable only captures the type
variable.

Type inference and scope checking do not see the difference, since both results
pass. The second part shows that the difference decides whether the checker is
sound. `claim (.base 0)` is a closed proposition that fails in the usual
interpretation: for every type `α` that has at most two elements, and for which
extensionality holds at the constantly true predicates on `α` and on `α → Prop`,
the first base type has at most two elements. Its hypotheses hold when `α` is
`Prop`. With the capture, `proof (.base 0)` would prove it: the term
`((λ y. Λ β. y) t) [base 0]` would compute to `t` with `base 0` in place of `α`.
The checker refuses this proof (`capture_refused`). The same proof with `α` in
place of the base type proves a true proposition, and it is accepted
(`without_capture_accepted`).

The existing Henkin interpretation excludes the type abstraction of the first
example, so its substitution, normalization and soundness results say nothing
about these inputs.

The third part is about a substitution that stops at type binders and at type
applications (`stopping`). One step of computation with it can change the type
of a term. The function `tmsubst` in Megalodon's file `mathdata.ml` (version
e0fba57) is this one, and with it the checker of that file, `check_doc`, accepts
a proof of `∀ p : prop, p` without any axiom. A report with a repair was handed
in for the authors in December 2026. No document is concerned: Megalodon itself
uses only the hash functions of that file, and a term of a document has no type
abstraction inside.

These controls concern the Lean definitions. They say nothing about documents
that were checked by Megalodon itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.MathdataMixedSubstitutionBoundary

open MathdataKernel
open Mettapedia.GSLT.LanguageDef.SortedSignatureIndexedABT

/-! ## The smallest example -/

/-- A proposition term with no free term variables but one free type variable. -/
def replacement : Tm := .all (.var 0) (.all .prop (.db 0))

/-- The outer term variable occurs beneath a new type binder. -/
def body : Tm := .typeLam (.db 0)

def redex : Tm := .app (.lam .prop body) replacement

/-- The new type binder has captured the type variable of the replacement. -/
def capturedResult : Tm := .typeLam replacement

/-- The type variable of the replacement still refers to the outer type context. -/
def outerTypeResult : Tm := .typeLam (Tm.typeShift 0 1 replacement)

theorem raw_inputs_infer :
    inferTerm {} 1 [] replacement = some .prop ∧
      inferTerm {} 1 [.prop] body = some (.all .prop) ∧
      inferTerm {} 1 [] redex = some (.all .prop) ∧
      Tp.polyWellFormed 1 (.all .prop) = true := by decide

theorem substitution_keeps_outer_type :
    Tm.instantiate replacement body = outerTypeResult := rfl

theorem beta_step_keeps_outer_type :
    Tm.normalizeOne redex = (outerTypeResult, false) := rfl

theorem outer_type_reference :
    outerTypeResult = .typeLam (.all (.var 1) (.all .prop (.db 0))) := rfl

theorem captured_and_outer_type_results_differ : capturedResult ≠ outerTypeResult := by decide

/-- Formation and scope checks accept the captured result as well as the right one. -/
theorem both_results_pass_raw_checks :
    inferTerm {} 1 [] capturedResult = some (.all .prop) ∧
      inferTerm {} 1 [] outerTypeResult = some (.all .prop) ∧
      SortedABTRefinement.supportedAt 1 0 capturedResult = true ∧
      SortedABTRefinement.supportedAt 1 0 outerTypeResult = true := by decide

/-- The case arises inside closed terms too: the crossed binder is still an inner binder. -/
theorem closed_source_keeps_outer_type :
    inferTerm {} 0 [] (.typeLam redex) = some (.all (.all .prop)) ∧
      Tp.polyWellFormed 0 (.all (.all .prop)) = true ∧
      SortedABTRefinement.supportedAt 0 0 (.typeLam redex) = true ∧
      Tm.normalizeOne (.typeLam redex) = (.typeLam outerTypeResult, false) := by decide

/-- The simultaneous substitution weakens all free axes when it enters the
type-binding field, including axes different from the replaced variable. -/
theorem all_sort_substitution_preserves_outer_type :
    Term.substituteTop .term (SortedABTRefinement.encode replacement)
      (SortedABTRefinement.encode body) = SortedABTRefinement.encode outerTypeResult := by
  rw [← SortedABTRefinement.encode_instantiate, substitution_keeps_outer_type]

/-- The substitution that weakens the axis of the replaced variable only is not the operation of the kernel. -/
theorem one_axis_substitution_captures :
    Term.instantiate .term (SortedABTRefinement.encode replacement)
      (SortedABTRefinement.encode body) = SortedABTRefinement.encode capturedResult := rfl

theorem one_axis_and_all_sort_operations_differ :
    Term.instantiate .term (SortedABTRefinement.encode replacement)
        (SortedABTRefinement.encode body) ≠
      Term.substituteTop .term (SortedABTRefinement.encode replacement)
        (SortedABTRefinement.encode body) := by
  rw [one_axis_substitution_captures, all_sort_substitution_preserves_outer_type]
  intro equal
  have sourceEqual := congrArg SortedABTRefinement.decode? equal
  simp only [SortedABTRefinement.decode_encode] at sourceEqual
  exact captured_and_outer_type_results_differ (Option.some.inj sourceEqual)

/-- The published constructorwise Henkin fragment rejects the mixed binder,
although the replacement itself belongs to that fragment. -/
theorem henkin_fragment_boundary :
    HenkinTermInterpretation.supported replacement = true ∧
      HenkinTermInterpretation.plainAnnotations 1 replacement = true ∧
      HenkinTermInterpretation.supported body = false ∧
      HenkinTermInterpretation.plainAnnotations 1 body = false ∧
      HenkinTermInterpretation.supported redex = false := by decide

/-- In particular, no typed erasure can meet the existing Henkin normalization
theorem's input premise for this raw redex. -/
theorem redex_has_no_existing_henkin_erasure
    {environment : Environment} {context : Mettapedia.Logic.HOL.Ctx HenkinTermInterpretation.Base}
    {type : Mettapedia.Logic.HOL.Ty HenkinTermInterpretation.Base} :
    ¬ ∃ interpreted : Mettapedia.Logic.HOL.Term
        (HenkinTermInterpretation.Constant environment) context type,
      HenkinTermInterpretation.erase interpreted = some redex := by
  rintro ⟨interpreted, erased⟩
  have supported := HenkinTermInterpretation.supported_of_erase interpreted erased
  rw [henkin_fragment_boundary.2.2.2.2] at supported
  cases supported

/-! ## A proposition that the capture would prove

Terms and proofs are written with names: a term is a function of the number of
term variables in scope, a proof of the numbers of term variables and of
hypotheses, and a binder passes its variable on. -/

namespace Capture

abbrev Terms := Nat → Tm
abbrev Proofs := Nat → Nat → Pf

def var (level : Nat) : Terms := fun terms => .db (terms - level - 1)
def app (function argument : Terms) : Terms := fun terms => .app (function terms) (argument terms)
def imp (premise conclusion : Terms) : Terms := fun terms => .imp (premise terms) (conclusion terms)
def lam (type : Tp) (body : Terms → Terms) : Terms := fun terms => .lam type (body (var terms) (terms + 1))
def all (type : Tp) (body : Terms → Terms) : Terms := fun terms => .all type (body (var terms) (terms + 1))

def hyp (level : Nat) : Proofs := fun _ hyps => .hyp (hyps - level - 1)
def termLam (type : Tp) (body : Terms → Proofs) : Proofs :=
  fun terms hyps => .termLam type (body (var terms) (terms + 1) hyps)
def proofLam (premise : Terms) (body : Proofs → Proofs) : Proofs :=
  fun terms hyps => .proofLam (premise terms) (body (hyp hyps) terms (hyps + 1))
def termApp (function : Proofs) (argument : Terms) : Proofs :=
  fun terms hyps => .termApp (function terms hyps) (argument terms)
def proofApp (function argument : Proofs) : Proofs :=
  fun terms hyps => .proofApp (function terms hyps) (argument terms hyps)

def truth : Terms := all .prop fun p => imp p p
def falsity : Terms := all .prop fun p => p

/-- The predicates on a type. -/
abbrev Pred (type : Tp) : Tp := .arr type .prop

/-- A predicate `F` on the predicates on `type` that holds of the constantly true one holds of every predicate that is
true everywhere. -/
def extensional (type : Tp) : Terms :=
  all (Pred (Pred type)) fun F => all (Pred type) fun S =>
    imp (app F (lam type fun _ => truth)) (imp (all type fun u => app S u) (app F S))

/-- Two of `x`, `y`, `z` are related by `E`. -/
def related (E x y z : Terms) : Terms :=
  imp (imp (app (app E x) y) falsity)
    (imp (imp (app (app E y) z) falsity) (imp (imp (app (app E x) z) falsity) falsity))

def atMostTwo (type : Tp) (E : Terms) : Terms :=
  all type fun x => all type fun y => all type fun z => related E x y z

/-- Every reflexive relation relates two of any three elements of `type`. -/
def small (type : Tp) : Terms :=
  all (.arr type (Pred type)) fun E => imp (all type fun u => app (app E u) u) (atMostTwo type E)

def equal (type : Tp) : Terms :=
  lam type fun x => lam type fun y => all (Pred type) fun R => imp (app R x) (app R y)

abbrev α : Tp := .var 0

/-- If `α` has at most two elements and predicates on `α` and on `α → Prop` are extensional, then `type` has at most
two elements. -/
def claim (type : Tp) : Tm :=
  .typeAll (imp (small α) (imp (extensional α) (imp (extensional (Pred α)) (atMostTwo type (equal type)))) 0)

/-- `((λ y. Λ β. y) t) [type]`. Its value is `t`. A substitution that captures gives `t` with `type` in place of `α`. -/
def detour (annotation : Tp) (t : Terms) (type : Tp) : Terms :=
  fun terms => .typeApp (.app (.lam annotation (.typeLam (.db 0))) (t terms)) type

/-- The proof uses the three hypotheses for `α`, with arguments that a capturing substitution turns into terms about
`type`. -/
def proof (type : Tp) : Pf :=
  let every := detour (Pred (Pred α)) (lam (Pred α) fun S => all α fun u => app S u) type
  let everyPredicate := detour (Pred (Pred (Pred α))) (lam (Pred (Pred α)) fun Z => all (Pred α) fun R => app Z R) type
  let E := detour (.arr α (Pred α)) (equal α) type
  let trivial : Proofs := termLam .prop fun p => proofLam p fun h => h
  .typeLam <| (proofLam (small α) fun two => proofLam (extensional α) fun first =>
      proofLam (extensional (Pred α)) fun second =>
    let lift := fun (S : Terms) (everywhere : Proofs) =>
      proofApp (proofApp (termApp (termApp first every) S) (termLam type fun _ => trivial)) everywhere
    let reflexive : Proofs := termLam α fun u =>
      proofApp (proofApp (termApp (termApp second everyPredicate) (lam (Pred α) fun R => imp (app R u) (app R u)))
        (termLam (Pred type) fun _ => trivial)) (termLam (Pred α) fun R => proofLam (app R u) fun h => h)
    let S₃ := fun x y : Terms => lam α fun z => related E x y z
    let S₂ := fun x : Terms => lam α fun y => app every (S₃ x y)
    let S₁ := lam α fun x => app every (S₂ x)
    lift S₁ (termLam α fun x => lift (S₂ x) (termLam α fun y => lift (S₃ x y) (termLam α fun z =>
      termApp (termApp (termApp (proofApp (termApp two E) reflexive) x) y) z)))) 0 0

/-- `inferProof` in the empty environment, which has no definitions to replace. In this form it can be computed: the
replacement of definitions is defined by well-founded recursion. -/
def infer (fuel : Nat) : Nat → List Tp → List Tm → Pf → Option Tm
  | _, _, hyps, .hyp index => hyps[index]?
  | _, _, _, .gpa _ => none
  | _, _, _, .known _ => none
  | n, terms, hyps, .termApp function argument => do
      let .all domain body ← infer fuel n terms hyps function | none
      if (← inferTerm {} n terms argument) != domain then none else Tm.normalize fuel (Tm.instantiate argument body)
  | n, terms, hyps, .proofApp function argument => do
      let .imp domain codomain ← infer fuel n terms hyps function | none
      if (← infer fuel n terms hyps argument) = domain then some codomain else none
  | n, terms, hyps, .termLam type body => do
      if !type.plainWellFormed n then none else
      return .all type (← infer fuel n (type :: terms) (hyps.map (Tm.shift 0 1)) body)
  | n, terms, hyps, .proofLam proposition body => do
      if (← inferTerm {} n terms proposition) != .prop then none
      let normalized ← Tm.normalize fuel proposition
      return .imp normalized (← infer fuel n terms (normalized :: hyps) body)
  | n, terms, hyps, .typeApp function type => do
      let .typeAll body ← infer fuel n terms hyps function | none
      some (Tm.typeInstantiate type body)
  | n, terms, hyps, .typeLam body =>
      if terms.isEmpty && hyps.isEmpty then return .typeAll (← infer fuel (n + 1) [] [] body) else none

theorem normalize_empty (fuel : Nat) (t : Tm) : normalize {} fuel t = Tm.normalize fuel t := by
  rw [normalize, deltaNormalize_of_primitive {} (fun _ _ found => by cases found)]
  rfl

theorem inferProof_empty (fuel : Nat) (p : Pf) : ∀ (n : Nat) (terms : List Tp) (hyps : List Tm),
    inferProof {} fuel n terms hyps p = infer fuel n terms hyps p := by
  have delta : ∀ t, deltaNormalize {} fuel t = some t :=
    deltaNormalize_of_primitive {} (fun _ _ found => by cases found) fuel
  induction p with
  | hyp | gpa | known => intros; rfl
  | termLam _ _ ih | proofLam _ _ ih | typeLam _ ih => intros; simp [inferProof, infer, ih, normalize_empty]
  | termApp _ _ ih | typeApp _ _ ih =>
      intros
      simp only [inferProof, infer, ih, delta, normalize_empty, Option.bind_eq_bind, Option.bind_some]
      exact congrArg _ (funext fun p => by cases p <;> rfl)
  | proofApp _ _ one two =>
      intros
      simp only [inferProof, infer, one, two]
      exact congrArg _ (funext fun p => by cases p <;> rfl)

end Capture

open Capture

/-- The proof whose terms would have to capture a type variable is refused, -/
theorem capture_refused : inferProof {} 8 0 [] [] (proof (.base 0)) = none := by
  rw [inferProof_empty]
  decide +kernel

/-- although its claim is a proposition of the kernel. -/
theorem claim_formed : checkProposition {} 0 [] (claim (.base 0)) = true := by decide +kernel

/-- The same proof with `α` in place of the base type needs no capture, and it is accepted. -/
theorem without_capture_accepted :
    ∃ p, normalize {} 8 (claim (.var 0)) = some p ∧ inferProof {} 8 0 [] [] (proof (.var 0)) = some p := by
  rw [inferProof_empty, normalize_empty]
  exact ⟨(Tm.normalize 8 (claim (.var 0))).get (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## A substitution that stops at type binders -/

/-- The substitution that leaves type applications, type abstractions and quantifiers over types as they are, and does
not look inside them. -/
def stopping (depth : Nat) (replacement : Tm) : Tm → Tm
  | .app function argument => .app (stopping depth replacement function) (stopping depth replacement argument)
  | .lam type body => .lam type (stopping (depth + 1) replacement body)
  | .imp domain codomain => .imp (stopping depth replacement domain) (stopping depth replacement codomain)
  | .all type body => .all type (stopping (depth + 1) replacement body)
  | .typeApp function type => .typeApp function type
  | .typeLam body => .typeLam body
  | .typeAll body => .typeAll body
  | term => Tm.instantiateAt depth replacement term

/-- The variable below the type binder is not replaced. -/
theorem stopping_leaves_variable : stopping 0 replacement body = body := rfl

/-- **One step of computation with it changes the type of a term.** Where a variable of the first base type stands in
the context, `(λ y : prop. Λ β. y) t` is a proposition for every `β`. The result `Λ β. y` is an individual for every
`β`, since `y` is now the variable of the context. -/
theorem stopping_changes_type :
    inferTerm {} 1 [.base 0] redex = some (.all .prop) ∧
      inferTerm {} 1 [.base 0] (stopping 0 replacement body) = some (.all (.base 0)) := by decide

/-- The substitution of the kernel keeps the type. -/
theorem instantiate_keeps_type :
    inferTerm {} 1 [.base 0] (Tm.instantiate replacement body) = some (.all .prop) := by decide

end Mettapedia.Languages.Megalodon.MathdataMixedSubstitutionBoundary
