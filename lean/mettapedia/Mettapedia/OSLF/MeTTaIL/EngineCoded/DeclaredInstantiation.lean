module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.RuleApplication
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# The declared reduct computed on codes

Substituting by a member of a family of assignments indexed by numbers is a map of the bound variables
(`substitute_lift_eq_bvarMap`), so it is computable on codes, as a function of the member and the pattern, when the
codes of the family's images are (`substitute_computable`). The assignments a declared reduct reads are such
families: an occurrence's arguments (`RuleBinding.occurrenceAssignment`) and the inverse spine of a binding occurrence,
indexed by the ambient context (`RuleBinding.recoveryAssignment`).

The binders a pattern's loose bound variables reach are computable on codes (`looseBVarRange_computable`), so are the
scope checks (`isWellScopedAt_computable`), the instance of a value at an occurrence
(`instantiateValue?_computable`), the instance at an occurrence of the contextual value of a binding
(`occurrenceInstance?_computable`), the support of bindings (`support_computable`), the scoped instantiation of a
fixed pattern at the contextual values of bindings (`instantiateWith?_computable`), and the reduct of a fixed rule
(`ReferenceStep.ruleReduct?`), as a function of its bindings (`ruleReduct?_computable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth applyBindingsScoped)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.RuleBinding (recoveryAssignment occurrenceAssignment variableSpine? arguments?
  dependencies? ContextualValue instantiateValue? recoverValue?)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute lift Assignment substituteList_eq_map lift_lift lift_zero)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (instantiateWith? instantiateArgsWith?)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? contextualValue? assignment support
  lookup_assignment)
open CodeComputable CodeComputable'

/-! ## Substituting by a family of assignments -/

/-- **Substituting under binders is a map of the bound variables**: at the parameter pairing a member of a family of
assignments with a number of binders, the leaf is the member lifted under those binders. -/
theorem substitute_lift_eq_bvarMap (assignment : ℕ → Assignment) (member : ℕ) (pattern : Pattern) :
    ∀ depth, substitute (lift depth (assignment member)) pattern =
      bvarMap (fun q index => lift q.unpair.2 (assignment q.unpair.1) index)
        (fun q binders => Nat.pair q.unpair.1 (q.unpair.2 + binders)) (Nat.pair member depth) pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro depth; simp [substitute, bvarMap]
  | hfvar name => intro depth; simp [substitute, bvarMap]
  | happly label arguments recurse =>
      intro depth
      simp only [substitute, bvarMap, substituteList_eq_map, bvarMapList_eq_map, Nat.unpair_pair, Nat.add_zero,
        Pattern.apply.injEq, true_and]
      exact List.map_congr_left fun argument inside => recurse argument inside depth
  | hlambda binder body recurse =>
      intro depth
      simp only [substitute, bvarMap, lift_lift, Nat.unpair_pair, recurse]
  | hmultiLambda arity binders body recurse =>
      intro depth
      simp only [substitute, bvarMap, lift_lift, Nat.unpair_pair, recurse]
  | hsubst body replacement bodyRecurse replacementRecurse =>
      intro depth
      simp only [substitute, bvarMap, lift_lift, Nat.unpair_pair, bodyRecurse, replacementRecurse, Nat.add_zero]
  | hcollection kind elements rest recurse =>
      intro depth
      simp only [substitute, bvarMap, substituteList_eq_map, bvarMapList_eq_map, Nat.unpair_pair, Nat.add_zero,
        Pattern.collection.injEq, true_and, and_true]
      exact List.map_congr_left fun element inside => recurse element inside depth

theorem patternCode_bvar (index : ℕ) : patternCode (.bvar index) = Nat.pair 0 index := rfl

/-- The codes of the lifted images of a family of assignments are computable when the codes of its images are. -/
theorem liftImage_computable {assignment : ℕ → Assignment}
    (images : Computable₂ fun member index => patternCode (assignment member index)) :
    Computable₂ fun q index : ℕ => patternCode (lift q.unpair.2 (assignment q.unpair.1) index) := by
  have depth : Computable fun input : ℕ × ℕ => input.1.unpair.2 :=
    Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst)
  have member : Computable fun input : ℕ × ℕ => input.1.unpair.1 :=
    Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst)
  have below : Computable fun input : ℕ × ℕ => decide (input.2 < input.1.unpair.2) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.snd depth
  have bound : Computable fun input : ℕ × ℕ => Nat.pair 0 input.2 :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) Computable.snd
  have inner : Computable fun input : ℕ × ℕ =>
      patternCode (assignment input.1.unpair.1 (input.2 - input.1.unpair.2)) :=
    images.comp member (Primrec.nat_sub.to_comp.comp Computable.snd depth)
  have lifted : Computable fun input : ℕ × ℕ =>
      liftCode 0 input.1.unpair.2 (patternCode (assignment input.1.unpair.1 (input.2 - input.1.unpair.2))) :=
    Computable.comp (f := fun triple : ℕ × ℕ × ℕ => liftCode triple.1 triple.2.1 triple.2.2)
      (g := fun input : ℕ × ℕ =>
        (0, input.1.unpair.2, patternCode (assignment input.1.unpair.1 (input.2 - input.1.unpair.2))))
      liftCode_computable (Computable.pair (Computable.const 0) (Computable.pair depth inner))
  refine (Computable.cond below bound lifted).of_eq fun input => ?_
  beta_reduce
  by_cases inside : input.2 < input.1.unpair.2
  · have image : lift input.1.unpair.2 (assignment input.1.unpair.1) input.2 = .bvar input.2 := by
      simp only [lift, ite_eq_left inside]
    rw [image, patternCode_bvar, decide_eq_true inside, Bool.cond_true]
  · have image : lift input.1.unpair.2 (assignment input.1.unpair.1) input.2 =
        Substitution.liftBVars 0 input.1.unpair.2 (assignment input.1.unpair.1 (input.2 - input.1.unpair.2)) := by
      simp only [lift, ite_eq_right inside]
    rw [image, ← liftCode_patternCode, decide_eq_false inside, Bool.cond_false]

/-- **Substituting by a member of a family of assignments is computable on codes**, as a function of the member and
the pattern, when the codes of the family's images are. -/
theorem substitute_computable {assignment : ℕ → Assignment}
    (images : Computable₂ fun member index => patternCode (assignment member index)) :
    CodeComputable₂ fun (member : ℕ) (pattern : Pattern) => substitute (assignment member) pattern := by
  have under : Computable₂ fun q binders : ℕ => Nat.pair q.unpair.1 (q.unpair.2 + binders) :=
    Primrec₂.natPair.to_comp.comp (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst))
      (Primrec.nat_add.to_comp.comp (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst))
        Computable.snd)
  refine ⟨fun n => bvarMapCode (fun q index => patternCode (lift q.unpair.2 (assignment q.unpair.1) index))
      (fun q binders => Nat.pair q.unpair.1 (q.unpair.2 + binders)) (Nat.pair n.unpair.1 0) n.unpair.2,
    (bvarMapCode_computable (liftImage_computable images) under).comp
      (Primrec₂.natPair.to_comp.comp (Primrec.fst.to_comp.comp Primrec.unpair.to_comp) (Computable.const 0))
      (Primrec.snd.to_comp.comp Primrec.unpair.to_comp), fun input => ?_⟩
  show bvarMapCode _ _ (Nat.pair (code input).unpair.1 0) (code input).unpair.2 =
    code (substitute (assignment input.1) input.2)
  rw [code_pair, Nat.unpair_pair, code_nat, code_pattern, code_pattern,
    bvarMapCode_patternCode (fun _ _ => rfl), ← substitute_lift_eq_bvarMap, lift_zero]

/-! ## The assignments an occurrence reads -/

theorem patternCode_getD (patterns : List Pattern) (index : ℕ) (fallback : Pattern) :
    patternCode (patterns.getD index fallback) = (patterns.map patternCode).getD index (patternCode fallback) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases patterns[index]? <;> rfl

/-- The codes of an occurrence's assignment are computable. -/
theorem occurrenceAssignment_images (dependencies depth : ℕ) (arguments : List Pattern) :
    Computable fun index => patternCode (occurrenceAssignment dependencies depth arguments index) := by
  have below : Computable fun index : ℕ => decide (index < dependencies) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.id (Computable.const dependencies)
  have argument : Computable fun index : ℕ => (arguments.map patternCode).getD index (patternCode (.bvar 0)) :=
    (Primrec.list_getD (patternCode (.bvar 0))).to_comp.comp (Computable.const _) Computable.id
  have ambient : Computable fun index : ℕ => Nat.pair 0 (depth + (index - dependencies)) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) (Primrec.nat_add.to_comp.comp (Computable.const depth)
      (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const dependencies)))
  refine (Computable.cond below argument ambient).of_eq fun index => ?_
  by_cases inside : index < dependencies
  · simp only [occurrenceAssignment, ite_eq_left inside, patternCode_getD, decide_eq_true inside, Bool.cond_true]
  · simp [occurrenceAssignment, inside, patternCode_bvar]

/-- The codes of a binding occurrence's inverse spine are computable, as a function of the ambient context. -/
theorem recoveryAssignment_images (depth dependencies : ℕ) (indices : List ℕ) :
    Computable₂ fun ambient index => patternCode (recoveryAssignment depth dependencies ambient indices index) := by
  have below : Computable fun input : ℕ × ℕ => decide (input.2 < depth) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.snd (Computable.const depth)
  have position : Computable fun input : ℕ × ℕ => indices.idxOf input.2 :=
    Primrec.list_idxOf.to_comp.comp Computable.snd (Computable.const indices)
  have selected : Computable fun input : ℕ × ℕ => decide (indices.idxOf input.2 < indices.length) :=
    (Primrec.nat_lt.decide.to_comp).comp position (Computable.const _)
  have named : Computable fun input : ℕ × ℕ => Nat.pair 0 (indices.idxOf input.2) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) position
  have unselected : Computable fun input : ℕ × ℕ => Nat.pair 0 (dependencies + input.1) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.const _) Computable.fst)
  have outside : Computable fun input : ℕ × ℕ => Nat.pair 0 (dependencies + (input.2 - depth)) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) (Primrec.nat_add.to_comp.comp (Computable.const _)
      (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const depth)))
  refine (Computable.cond below (Computable.cond selected named unselected) outside).of_eq fun input => ?_
  by_cases inside : input.2 < depth
  · by_cases member : input.2 ∈ indices
    · have found : indices.idxOf input.2 < indices.length := List.idxOf_lt_length_iff.mpr member
      simp [recoveryAssignment, inside, member, found, patternCode_bvar]
    · have missing : ¬ indices.idxOf input.2 < indices.length := fun found =>
        member (List.idxOf_lt_length_iff.mp found)
      simp [recoveryAssignment, inside, member, patternCode_bvar]
  · simp [recoveryAssignment, inside, patternCode_bvar]

/-- Substituting by a fixed assignment is computable on codes when the codes of its images are. -/
theorem substitute_fixed_computable {assignment : Assignment}
    (images : Computable fun index => patternCode (assignment index)) :
    CodeComputable (substitute assignment) :=
  ((substitute_computable (assignment := fun _ => assignment) (images.comp Computable.snd)).comp
    (pair (const 0) CodeComputable.id)).of_eq fun _ => rfl

/-! ## Numbers -/

theorem nat_le {α : Type*} [Coded α] {left right : α → ℕ} (hLeft : CodeComputable left)
    (hRight : CodeComputable right) : CodeComputable fun argument => decide (left argument ≤ right argument) :=
  (nat_lt hLeft (nat_add hRight (const 1))).of_eq fun argument => by
    simp only [decide_eq_decide]
    omega

theorem nat_max {α : Type*} [Coded α] {left right : α → ℕ} (hLeft : CodeComputable left)
    (hRight : CodeComputable right) : CodeComputable fun argument => max (left argument) (right argument) :=
  (CodeComputable.ite (nat_le hLeft hRight) hRight hLeft).of_eq fun argument => by
    by_cases below : left argument ≤ right argument
    · simp [below]
    · simp only [below, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## The binders loose bound variables reach -/

/-- **The combination of the binders a pattern's loose bound variables reach**, from those of its parts: a bound
variable reaches past its index; a binder's part reaches past the binders it adds; the other parts reach as far as the
farthest of them. -/
def looseBVarRangeCombine (_ : ℕ) (pattern : Pattern) (values : List ℕ) : ℕ :=
  @Pattern.casesOn (fun _ => ℕ) pattern (fun index => index + 1) (fun _ => 0)
    (fun _ _ => values.foldr max 0) (fun _ _ => values.headI - 1) (fun arity _ _ => values.headI - arity)
    (fun _ _ => max (values.getD 0 0 - 1) (values.getD 1 0)) (fun _ _ _ => values.foldr max 0)

theorem looseBVarRangeList_eq_foldr :
    ∀ patterns : List Pattern, Pattern.looseBVarRangeList patterns = (patterns.map Pattern.looseBVarRange).foldr max 0
  | [] => rfl
  | pattern :: patterns => by
      simp only [Pattern.looseBVarRangeList, List.map_cons, List.foldr_cons, looseBVarRangeList_eq_foldr patterns]

theorem looseBVarRange_node (parameter : ℕ) (pattern : Pattern) :
    pattern.looseBVarRange = looseBVarRangeCombine parameter pattern
      ((underCalls (fun _ binders => binders) parameter pattern).map fun call => call.2.looseBVarRange) := by
  cases pattern <;>
    simp [looseBVarRangeCombine, underCalls, parts, partBinders, Pattern.looseBVarRange, zip_zeros,
      looseBVarRangeList_eq_foldr, Function.comp_def]

theorem looseBVarRangeCombine_computable :
    CodeComputable fun input : ℕ × Pattern × List ℕ => looseBVarRangeCombine input.1 input.2.1 input.2.2 := by
  have folded : CodeComputable fun input : ℕ × Pattern × List ℕ => input.2.2.foldr max 0 :=
    list_foldr (step := fun _ value farthest => max value farthest) (snd.comp snd) (const 0)
      (nat_max (fst.comp snd) (snd.comp snd))
  have first : CodeComputable fun input : ℕ × Pattern × List ℕ => input.2.2.headI := list_headI (snd.comp snd)
  exact (casesOn (pattern := fun input : ℕ × Pattern × List ℕ => input.2.1)
    (onBVar := fun _ index => index + 1) (onFVar := fun _ _ => 0)
    (onApply := fun input _ _ => input.2.2.foldr max 0) (onLambda := fun input _ _ => input.2.2.headI - 1)
    (onMultiLambda := fun input arity _ _ => input.2.2.headI - arity)
    (onSubst := fun input _ _ => max (input.2.2.getD 0 0 - 1) (input.2.2.getD 1 0))
    (onCollection := fun input _ _ _ => input.2.2.foldr max 0)
    (fst.comp snd) (nat_add snd (const 1)) (const 0) (folded.comp fst) (nat_sub (first.comp fst) (const 1))
    (nat_sub (first.comp fst) (fst.comp snd))
    (nat_max (nat_sub (list_getD 0 (snd.comp (snd.comp fst)) (const 0)) (const 1))
      (list_getD 0 (snd.comp (snd.comp fst)) (const 1)))
    (folded.comp fst)).of_eq fun input => by
      rcases input with ⟨parameter, pattern, values⟩
      cases pattern <;> rfl

/-- **The binders a pattern's loose bound variables reach are computable on codes.** -/
theorem looseBVarRange_computable : CodeComputable Pattern.looseBVarRange :=
  ((structural (value := fun (_ : ℕ) (pattern : Pattern) => pattern.looseBVarRange)
    (calls := underCalls fun _ binders => binders) (combine := looseBVarRangeCombine) looseBVarRange_node
    (underCalls_smaller _) (underCalls_codeComputable Computable.snd) looseBVarRangeCombine_computable).comp
    (pair (const 0) CodeComputable.id)).of_eq fun _ => rfl

/-- A pattern is well scoped at a depth exactly when its loose bound variables reach no further. -/
theorem isWellScopedAt_eq_decide (depth : ℕ) (pattern : Pattern) :
    pattern.isWellScopedAt depth = decide (pattern.looseBVarRange ≤ depth) := by
  rw [Bool.eq_iff_iff, Pattern.isWellScopedAt_iff_looseBVarRange_le, decide_eq_true_iff]

/-- **Whether a pattern is well scoped at a depth is computable on codes.** -/
theorem isWellScopedAt_computable :
    CodeComputable₂ fun (depth : ℕ) (pattern : Pattern) => pattern.isWellScopedAt depth :=
  (nat_le (looseBVarRange_computable.comp snd) fst).of_eq fun input =>
    (isWellScopedAt_eq_decide input.1 input.2).symm

/-! ## The instance of a value at an occurrence -/

/-- **The instance of a value at an occurrence is computable on codes**, as a function of the ambient context and the
value's body, for fixed dependencies, binders above the occurrence and arguments. -/
theorem instantiateValue?_computable (dependencies : List TypeExpr) (depth : ℕ) (arguments : List Pattern) :
    CodeComputable₂ fun (ambient : ℕ) (body : Pattern) =>
      instantiateValue? ⟨dependencies, ambient, body⟩ ambient depth arguments := by
  by_cases lengths : arguments.length = dependencies.length
  · have substituted : CodeComputable fun input : ℕ × Pattern =>
        substitute (occurrenceAssignment dependencies.length depth arguments) input.2 :=
      (substitute_fixed_computable (occurrenceAssignment_images dependencies.length depth arguments)).comp snd
    have bodyScoped : CodeComputable fun input : ℕ × Pattern =>
        input.2.isWellScopedAt (dependencies.length + input.1) :=
      isWellScopedAt_computable.comp (pair (nat_add (const _) fst) snd)
    have argumentsScoped : CodeComputable fun input : ℕ × Pattern =>
        arguments.all fun argument => argument.isWellScopedAt (depth + input.1) :=
      list_all (const arguments)
        (isWellScopedAt_computable.comp (pair (nat_add (const depth) (fst.comp fst)) snd))
    have resultScoped : CodeComputable fun input : ℕ × Pattern =>
        (substitute (occurrenceAssignment dependencies.length depth arguments) input.2).isWellScopedAt
          (depth + input.1) :=
      isWellScopedAt_computable.comp (pair (nat_add (const depth) fst) substituted)
    refine (CodeComputable.ite (CodeComputable.not bodyScoped) option_none
      (CodeComputable.ite (CodeComputable.not argumentsScoped) option_none
        (CodeComputable.ite resultScoped (option_some substituted) option_none))).of_eq fun input => ?_
    simp only [instantiateValue?, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lengths]
  · exact option_none.of_eq fun input => by
      simp only [instantiateValue?, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by simpa using lengths)]

/-! ## The instance of a contextual value at an occurrence -/

/-- Whether an optional pattern is a given pattern is computable on codes. -/
theorem optionBEqSome : CodeComputable₂ fun (option : Option Pattern) (pattern : Pattern) => option == some pattern :=
  (option_casesOn (onNone := fun _ => false) (onSome := fun input value => value == input.2) fst (const false)
    (patternBEq.comp (pair snd (snd.comp fst)))).of_eq fun input => by
    rcases input with ⟨option, pattern⟩
    cases option <;> rfl

/-- **A contextual value read through a distinct spine**, in normal form: the value's body read through the spine's
inverse at the reach of its loose bound variables, when the value reaches no farther than the ambient context and is
the instance of that body there. -/
theorem contextualValue?_eq {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {name : String}
    {dependencies : List TypeExpr} {binding : List Pattern} {indices : List ℕ}
    (declared : dependencies? spec name = some dependencies)
    (bound : bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name = some binding)
    (spine : variableSpine? ((captureDepth name 0 sites).getD 0) binding = some indices)
    (arity : indices.length = dependencies.length) (ambient : ℕ) (value : Pattern) :
    contextualValue? rule spec sites ambient name value =
      if value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient ∧
          value.isWellScopedAt ((captureDepth name 0 sites).getD 0 +
            (value.looseBVarRange - (captureDepth name 0 sites).getD 0)) = true ∧
          (instantiateValue? ⟨dependencies, value.looseBVarRange - (captureDepth name 0 sites).getD 0,
              substitute (recoveryAssignment ((captureDepth name 0 sites).getD 0) dependencies.length
                (value.looseBVarRange - (captureDepth name 0 sites).getD 0) indices) value⟩
            (value.looseBVarRange - (captureDepth name 0 sites).getD 0) ((captureDepth name 0 sites).getD 0)
            binding == some value) = true
      then some ⟨dependencies, ambient, substitute (recoveryAssignment ((captureDepth name 0 sites).getD 0)
        dependencies.length (value.looseBVarRange - (captureDepth name 0 sites).getD 0) indices) value⟩
      else none := by
  unfold contextualValue? recoverValue?
  simp only [declared, bound, spine, arity, Option.bind_eq_bind, Option.bind_some, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, Option.pure_def]
  split_ifs <;> simp_all

/-- **The instance at an occurrence of the contextual value of a binding is computable on codes**, as a function of
the ambient context and the value, for a fixed rule, declaration, binding sites, metavariable, binders above the
occurrence and arguments. -/
theorem occurrenceInstance?_computable (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (name : String)
    (depth : ℕ) (arguments : List Pattern) :
    CodeComputable₂ fun (ambient : ℕ) (value : Pattern) =>
      (contextualValue? rule spec sites ambient name value).bind fun contextual =>
        instantiateValue? contextual ambient depth arguments := by
  cases declared : dependencies? spec name with
  | none => exact option_none.of_eq fun input => by simp [contextualValue?, declared]
  | some dependencies =>
      cases bound : bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name with
      | none => exact option_none.of_eq fun input => by simp [contextualValue?, declared, bound]
      | some binding =>
          cases spine : variableSpine? ((captureDepth name 0 sites).getD 0) binding with
          | none =>
              exact option_none.of_eq fun input => by
                simp [contextualValue?, recoverValue?, declared, bound, spine]
          | some indices =>
              by_cases arity : indices.length = dependencies.length
              · have reach : CodeComputable fun input : ℕ × Pattern =>
                    input.2.looseBVarRange - (captureDepth name 0 sites).getD 0 :=
                  nat_sub (looseBVarRange_computable.comp snd) (const _)
                have body : CodeComputable fun input : ℕ × Pattern =>
                    substitute (recoveryAssignment ((captureDepth name 0 sites).getD 0) dependencies.length
                      (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0) indices) input.2 :=
                  (substitute_computable (recoveryAssignment_images _ dependencies.length indices)).comp
                    (pair reach snd)
                have recovered : CodeComputable fun input : ℕ × Pattern =>
                    instantiateValue? ⟨dependencies, input.2.looseBVarRange - (captureDepth name 0 sites).getD 0,
                        substitute (recoveryAssignment ((captureDepth name 0 sites).getD 0) dependencies.length
                          (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0) indices) input.2⟩
                      (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0)
                      ((captureDepth name 0 sites).getD 0) binding :=
                  (instantiateValue?_computable dependencies _ binding).comp (pair reach body)
                have backAgain : CodeComputable fun input : ℕ × Pattern =>
                    (instantiateValue? ⟨dependencies, input.2.looseBVarRange - (captureDepth name 0 sites).getD 0,
                        substitute (recoveryAssignment ((captureDepth name 0 sites).getD 0) dependencies.length
                          (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0) indices) input.2⟩
                      (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0)
                      ((captureDepth name 0 sites).getD 0) binding == some input.2) :=
                  optionBEqSome.comp (pair recovered snd)
                have test : CodeComputable fun input : ℕ × Pattern =>
                    (decide (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ input.1) &&
                      input.2.isWellScopedAt ((captureDepth name 0 sites).getD 0 +
                        (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0))) &&
                      (instantiateValue? ⟨dependencies, input.2.looseBVarRange - (captureDepth name 0 sites).getD 0,
                          substitute (recoveryAssignment ((captureDepth name 0 sites).getD 0) dependencies.length
                            (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0) indices) input.2⟩
                        (input.2.looseBVarRange - (captureDepth name 0 sites).getD 0)
                        ((captureDepth name 0 sites).getD 0) binding == some input.2) :=
                  CodeComputable.and (CodeComputable.and (nat_le reach fst)
                    (isWellScopedAt_computable.comp (pair (nat_add (const _) reach) snd))) backAgain
                refine (CodeComputable.ite test
                  ((instantiateValue?_computable dependencies depth arguments).comp (pair fst body))
                  option_none).of_eq fun input => ?_
                beta_reduce
                rw [contextualValue?_eq declared bound spine arity]
                split_ifs <;> simp_all
              · exact option_none.of_eq fun input => by
                  simp [contextualValue?, recoverValue?, declared, bound, spine, arity]

/-! ## The support of bindings -/

/-- **The support of bindings is computable on codes**, for fixed binding sites. -/
theorem support_computable (sites : Pattern) : CodeComputable (support sites) :=
  (list_foldr (members := fun bindings : Bindings => bindings) (start := fun _ => 0)
    (step := fun _ entry reach => max (entry.2.looseBVarRange - (captureDepth entry.1 0 sites).getD 0) reach)
    CodeComputable.id (const 0)
    (nat_max (nat_sub (looseBVarRange_computable.comp (snd.comp (fst.comp snd)))
      (option_getD (captureDepth_computable.comp (pair (pair (fst.comp (fst.comp snd)) (const 0)) (const sites)))
        (const 0))) (snd.comp snd))).of_eq fun _ => rfl

/-! ## The scoped instantiation at contextual values -/

/-- **A collection's rest spliced from its instance**: the members of a closed collection of the rest's kind, after
the explicit ones; any other instance gives none. -/
def spliceInstance? (kind : CollType) (explicit : List Pattern) (instance' : Pattern) : Option Pattern :=
  @Pattern.casesOn (fun _ => Option Pattern) instance' (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
    (fun actualKind residual rest => Option.casesOn (motive := fun _ => Option Pattern) rest
      (if actualKind == kind then some (.collection kind (explicit ++ residual) none) else none) fun _ => none)

theorem spliceInstance?_computable (kind : CollType) :
    CodeComputable₂ fun (explicit : List Pattern) (instance' : Pattern) => spliceInstance? kind explicit instance' := by
  have kindEq : CodeComputable fun input : (List Pattern × Pattern) × CollType × List Pattern × Option String =>
      decide (input.2.1 = kind) :=
    (beq_of_injective collectionCode_injective).comp (pair (fst.comp snd) (const kind))
  have spliced : CodeComputable fun input : (List Pattern × Pattern) × CollType × List Pattern × Option String =>
      if decide (input.2.1 = kind) then some (Pattern.collection kind (input.1.1 ++ input.2.2.1) none) else none :=
    CodeComputable.ite kindEq
      (option_some (collection (const kind) (list_append (fst.comp fst) (fst.comp (snd.comp snd))) (const none)))
      option_none
  refine (casesOn (pattern := fun input : List Pattern × Pattern => input.2)
    (onBVar := fun _ _ => none) (onFVar := fun _ _ => none) (onApply := fun _ _ _ => none)
    (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
    (onCollection := fun input actualKind residual rest => Option.casesOn (motive := fun _ => Option Pattern) rest
      (if decide (actualKind = kind) then some (.collection kind (input.1 ++ residual) none) else none)
      fun _ => none)
    snd (const none) (const none) (const none) (const none) (const none) (const none)
    (optionString_casesOn (snd.comp (snd.comp snd)) spliced (const none))).of_eq fun input => ?_
  rcases input with ⟨explicit, instance'⟩
  cases instance' with
  | collection actualKind residual rest =>
      cases rest with
      | none =>
          simp only [spliceInstance?]
          by_cases same : actualKind = kind <;> simp [same]
      | some _ => rfl
  | _ => rfl

/-- **A collection with a rest is instantiated by splicing its rest's instance** after its explicit elements. -/
theorem instantiateWith?_rest (operation : Pattern → Pattern → Pattern) (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ)
    (assigned : Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.Assignment) (kind : CollType) (elements : List Pattern)
    (name : String) :
    instantiateWith? operation rule spec ambient site path depth assigned (.collection kind elements (some name)) =
      (instantiateArgsWith? operation rule spec ambient site path depth assigned 0 elements).bind fun explicit =>
        ((Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.lookup assigned name).bind fun value =>
          (arguments? rule spec name site (path ++ [elements.length])).bind fun arguments =>
            instantiateValue? value ambient depth arguments).bind (spliceInstance? kind explicit) := by
  simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_assoc]
  congr 1
  funext explicit
  congr 1
  funext value
  congr 1
  funext arguments
  congr 1
  funext instance'
  cases instance' with
  | collection actualKind residual rest => cases rest <;> rfl
  | _ => rfl

mutual
/-- **The scoped instantiation of a fixed pattern at the contextual values of bindings is computable on codes**, as a
function of the ambient context and the bindings. -/
theorem instantiateWith?_computable (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (site : RulePatternSite) : ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern),
      CodeComputable fun input : ℕ × Bindings =>
        instantiateWith? Substitution.instantiateBVar rule spec input.1 site path depth
          (assignment rule spec sites input.1 input.2) pattern
  | _, _, .bvar index => (const (some (.bvar index))).of_eq fun _ => by simp [instantiateWith?]
  | path, depth, .fvar name => by
      cases supplied : arguments? rule spec name site path with
      | none =>
          exact option_none.of_eq fun input => by
            simp only [instantiateWith?, supplied, Option.bind_eq_bind, Option.bind_none]
            cases Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.lookup (assignment rule spec sites input.1 input.2)
              name <;> rfl
      | some arguments =>
          refine (option_casesOn (onNone := fun _ => none)
            (onSome := fun (input : ℕ × Bindings) (entry : String × Pattern) =>
              (contextualValue? rule spec sites input.1 name entry.2).bind fun contextual =>
                instantiateValue? contextual input.1 depth arguments)
            (list_find? (test := fun (_ : ℕ × Bindings) (entry : String × Pattern) => entry.1 == name) snd
              (stringBEq.comp (pair (fst.comp snd) (const name))))
            option_none ((occurrenceInstance?_computable rule spec sites name depth arguments).comp
              (pair (fst.comp fst) (snd.comp snd)))).of_eq fun input => ?_
          simp only [instantiateWith?, supplied, lookup_assignment, Option.bind_eq_bind, Option.bind_some]
          cases input.2.find? (·.1 == name) <;> rfl
  | path, depth, .apply label arguments =>
      (option_casesOn (instantiateArgsWith?_computable rule spec sites site path depth 0 arguments) option_none
        (option_some (apply (const label) snd))).of_eq fun input => by
          simp only [instantiateWith?, Option.bind_eq_bind]
          cases instantiateArgsWith? Substitution.instantiateBVar rule spec input.1 site path depth
            (assignment rule spec sites input.1 input.2) 0 arguments <;> rfl
  | path, depth, .lambda binder body =>
      (option_casesOn (instantiateWith?_computable rule spec sites site (path ++ [0]) (depth + 1) body) option_none
        (option_some (lambda (const binder) snd))).of_eq fun input => by
          simp only [instantiateWith?, Option.bind_eq_bind]
          cases instantiateWith? Substitution.instantiateBVar rule spec input.1 site (path ++ [0]) (depth + 1)
            (assignment rule spec sites input.1 input.2) body <;> rfl
  | path, depth, .multiLambda arity binders body =>
      (option_casesOn (instantiateWith?_computable rule spec sites site (path ++ [0]) (depth + arity) body)
        option_none (option_some (multiLambda (const arity) (const binders) snd))).of_eq fun input => by
          simp only [instantiateWith?, Option.bind_eq_bind]
          cases instantiateWith? Substitution.instantiateBVar rule spec input.1 site (path ++ [0]) (depth + arity)
            (assignment rule spec sites input.1 input.2) body <;> rfl
  | path, depth, .subst body replacement => by
      have inner : CodeComputable₂ fun (input : ℕ × Bindings) (body' : Pattern) =>
          Option.casesOn (motive := fun _ => Option Pattern)
            (instantiateWith? Substitution.instantiateBVar rule spec input.1 site (path ++ [1]) depth
              (assignment rule spec sites input.1 input.2) replacement) none
            fun replacement' => some (Substitution.instantiateBVar replacement' body') :=
        option_casesOn ((instantiateWith?_computable rule spec sites site (path ++ [1]) depth replacement).comp fst)
          option_none (option_some (instantiateBVar_computable.comp (pair snd (snd.comp fst))))
      refine (option_casesOn (instantiateWith?_computable rule spec sites site (path ++ [0]) (depth + 1) body)
        option_none inner).of_eq fun input => ?_
      simp only [instantiateWith?, Option.bind_eq_bind]
      cases instantiateWith? Substitution.instantiateBVar rule spec input.1 site (path ++ [0]) (depth + 1)
          (assignment rule spec sites input.1 input.2) body with
      | none => rfl
      | some body' =>
          dsimp only
          cases instantiateWith? Substitution.instantiateBVar rule spec input.1 site (path ++ [1]) depth
            (assignment rule spec sites input.1 input.2) replacement <;> rfl
  | path, depth, .collection kind elements none =>
      (option_casesOn (instantiateArgsWith?_computable rule spec sites site path depth 0 elements) option_none
        (option_some (collection (const kind) snd (const none)))).of_eq fun input => by
          simp only [instantiateWith?, Option.bind_eq_bind]
          cases instantiateArgsWith? Substitution.instantiateBVar rule spec input.1 site path depth
            (assignment rule spec sites input.1 input.2) 0 elements <;> rfl
  | path, depth, .collection kind elements (some name) => by
      have instance' : CodeComputable fun input : ℕ × Bindings =>
          ((input.2.find? (·.1 == name)).bind fun entry => contextualValue? rule spec sites input.1 name entry.2).bind
            fun value => (arguments? rule spec name site (path ++ [elements.length])).bind fun arguments =>
              instantiateValue? value input.1 depth arguments := by
        cases supplied : arguments? rule spec name site (path ++ [elements.length]) with
        | none =>
            refine option_none.of_eq fun input => ?_
            simp only [Option.bind_none]
            cases (input.2.find? (·.1 == name)).bind fun entry =>
              contextualValue? rule spec sites input.1 name entry.2 <;> rfl
        | some arguments =>
            refine (option_casesOn (onNone := fun _ => none)
              (onSome := fun (input : ℕ × Bindings) (entry : String × Pattern) =>
                (contextualValue? rule spec sites input.1 name entry.2).bind fun contextual =>
                  instantiateValue? contextual input.1 depth arguments)
              (list_find? (test := fun (_ : ℕ × Bindings) (entry : String × Pattern) => entry.1 == name) snd
              (stringBEq.comp (pair (fst.comp snd) (const name))))
              option_none ((occurrenceInstance?_computable rule spec sites name depth arguments).comp
                (pair (fst.comp fst) (snd.comp snd)))).of_eq fun input => ?_
            simp only [Option.bind_some]
            cases input.2.find? (·.1 == name) <;> rfl
      have spliced : CodeComputable₂ fun (input : ℕ × Bindings) (explicit : List Pattern) =>
          Option.casesOn (motive := fun _ => Option Pattern)
            (((input.2.find? (·.1 == name)).bind fun entry =>
                contextualValue? rule spec sites input.1 name entry.2).bind fun value =>
              (arguments? rule spec name site (path ++ [elements.length])).bind fun arguments =>
                instantiateValue? value input.1 depth arguments) none (spliceInstance? kind explicit) :=
        option_casesOn (onNone := fun _ => none)
          (onSome := fun (input : (ℕ × Bindings) × List Pattern) (instance' : Pattern) =>
            spliceInstance? kind input.2 instance')
          (instance'.comp fst) option_none ((spliceInstance?_computable kind).comp (pair (snd.comp fst) snd))
      refine (option_casesOn (instantiateArgsWith?_computable rule spec sites site path depth 0 elements)
        option_none spliced).of_eq fun input => ?_
      rw [instantiateWith?_rest, lookup_assignment]
      cases instantiateArgsWith? Substitution.instantiateBVar rule spec input.1 site path depth
          (assignment rule spec sites input.1 input.2) 0 elements with
      | none => rfl
      | some explicit =>
          dsimp only
          cases ((input.2.find? (·.1 == name)).bind fun entry =>
              contextualValue? rule spec sites input.1 name entry.2).bind fun value =>
                (arguments? rule spec name site (path ++ [elements.length])).bind fun arguments =>
                  instantiateValue? value input.1 depth arguments <;> rfl

/-- The ordered companion. -/
theorem instantiateArgsWith?_computable (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (site : RulePatternSite) : ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern),
      CodeComputable fun input : ℕ × Bindings =>
        instantiateArgsWith? Substitution.instantiateBVar rule spec input.1 site path depth
          (assignment rule spec sites input.1 input.2) index patterns
  | _, _, _, [] => (const (some [])).of_eq fun _ => by simp [instantiateArgsWith?]
  | path, depth, index, pattern :: patterns => by
      have inner : CodeComputable₂ fun (input : ℕ × Bindings) (head : Pattern) =>
          Option.casesOn (motive := fun _ => Option (List Pattern))
            (instantiateArgsWith? Substitution.instantiateBVar rule spec input.1 site path depth
              (assignment rule spec sites input.1 input.2) (index + 1) patterns) none
            fun tail => some (head :: tail) :=
        option_casesOn ((instantiateArgsWith?_computable rule spec sites site path depth (index + 1) patterns).comp
          fst) option_none (option_some (list_cons (snd.comp fst) snd))
      refine (option_casesOn (instantiateWith?_computable rule spec sites site (path ++ [index]) depth pattern)
        option_none inner).of_eq fun input => ?_
      simp only [instantiateArgsWith?, Option.bind_eq_bind]
      cases instantiateWith? Substitution.instantiateBVar rule spec input.1 site (path ++ [index]) depth
          (assignment rule spec sites input.1 input.2) pattern with
      | none => rfl
      | some head =>
          dsimp only
          cases instantiateArgsWith? Substitution.instantiateBVar rule spec input.1 site path depth
            (assignment rule spec sites input.1 input.2) (index + 1) patterns <;> rfl
end

/-! ## Instantiation by the capture convention -/

/-- A fixed move of bound variables is computable on codes. -/
theorem moveBVars_computable (capture use : ℕ) : CodeComputable (ReferenceStep.moveBVars capture use) := by
  by_cases le : capture ≤ use
  · exact (option_some (liftBVars'.comp (pair (const 0) (pair (const (use - capture)) CodeComputable.id)))).of_eq
      fun value => by simp [ReferenceStep.moveBVars, le]
  · exact (lowerBVars?_computable.comp (pair (pair (const 0) (const (capture - use))) CodeComputable.id)).of_eq
      fun value => by simp [ReferenceStep.moveBVars, le]

theorem mapM_eq_allSome (move : Pattern → Option Pattern) :
    ∀ values : List Pattern, values.mapM move = allSome (values.map move)
  | [] => rfl
  | value :: values => by
      rw [List.mapM_cons, List.map_cons, allSome_cons, ← mapM_eq_allSome move values]
      cases move value <;> cases List.mapM move values <;> rfl

/-- What a rest bound to a value splices in, moved from the capture of its metavariable to the depth of the use. -/
def spliceMovedValue (lhs : Pattern) (depth : ℕ) (kind : CollType) (name : String) (value : Pattern) :
    Option (List Pattern × Option String) :=
  match value with
  | .collection boundKind elements none =>
      if boundKind == kind then
        match captureDepth name 0 lhs with
        | some dc => (allSome (elements.map (ReferenceStep.moveBVars dc depth))).map fun moved => (moved, none)
        | none => some (elements, none)
      else some ([], some name)
  | _ => some ([], some name)

theorem restSpliceMoved?_some (lhs : Pattern) (bindings : Bindings) (depth : ℕ) (kind : CollType) (name : String) :
    ReferenceStep.restSpliceMoved? lhs bindings depth kind (some name) =
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (bindings.find? (·.1 == name))
        (some ([], some name)) fun entry => spliceMovedValue lhs depth kind name entry.2 := by
  simp only [ReferenceStep.restSpliceMoved?]
  cases bindings.find? (·.1 == name) with
  | none => rfl
  | some entry =>
      obtain ⟨_, value⟩ := entry
      cases value with
      | collection boundKind elements tail =>
          cases tail with
          | none =>
              simp only [spliceMovedValue]
              split
              · cases captureDepth name 0 lhs with
                | none => rfl
                | some dc => simp [mapM_eq_allSome]
              · rfl
          | some _ => rfl
      | _ => rfl

theorem spliceMovedValue_computable (lhs : Pattern) (depth : ℕ) (kind : CollType) (name : String) :
    CodeComputable (spliceMovedValue lhs depth kind name) := by
  have stuck : CodeComputable fun _ : Pattern => (some ([], some name) : Option (List Pattern × Option String)) :=
    const _
  have closed : CodeComputable fun x : Pattern × CollType × List Pattern × Option String =>
      decide ((code x.2.2.2).unpair.1 = 0) :=
    nat_eq ((of_computable (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)).comp
      ((code' (α := Option String)).comp (snd.comp (snd.comp snd)))) (const 0)
  have sameKind : CodeComputable fun x : Pattern × CollType × List Pattern × Option String => decide (x.2.1 = kind) :=
    (beq_of_injective collectionCode_injective).comp (pair (fst.comp snd) (const kind))
  have movedOut : CodeComputable fun x : Pattern × CollType × List Pattern × Option String =>
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (captureDepth name 0 lhs)
        (some (x.2.2.1, none)) fun dc =>
          (allSome (x.2.2.1.map (ReferenceStep.moveBVars dc depth))).map fun moved => (moved, none) := by
    cases captureDepth name 0 lhs with
    | none => exact option_some (pair (fst.comp (snd.comp snd)) (const none))
    | some dc =>
        exact option_map (allSome_computable.comp (list_map (fst.comp (snd.comp snd))
          ((moveBVars_computable dc depth).comp snd))) (pair snd (const none))
  refine (casesOn (pattern := fun value : Pattern => value)
    (onBVar := fun _ _ => (some ([], some name) : Option (List Pattern × Option String)))
    (onFVar := fun _ _ => some ([], some name))
    (onApply := fun _ _ _ => some ([], some name))
    (onLambda := fun _ _ _ => some ([], some name))
    (onMultiLambda := fun _ _ _ _ => some ([], some name))
    (onSubst := fun _ _ _ => some ([], some name))
    (onCollection := fun _ boundKind elements boundRest =>
      if decide ((code boundRest).unpair.1 = 0) && decide (boundKind = kind) then
        Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (captureDepth name 0 lhs)
          (some (elements, none)) fun dc =>
            (allSome (elements.map (ReferenceStep.moveBVars dc depth))).map fun moved => (moved, none)
      else some ([], some name)) CodeComputable.id (const _) (const _) (const _) (const _) (const _) (const _)
    (CodeComputable.ite (CodeComputable.and closed sameKind) movedOut (const _))).of_eq fun value => ?_
  cases value with
  | collection boundKind elements boundRest =>
      cases boundRest with
      | none =>
          simp only [spliceMovedValue, optionStringCode, code_optionString, Nat.unpair_pair, decide_true,
            Bool.true_and, beq_iff_eq]
          by_cases same : boundKind = kind
          · subst same
            cases captureDepth name 0 lhs <;> simp
          · simp [same]
      | some other => simp [spliceMovedValue, optionStringCode, Nat.unpair_pair]
  | _ => rfl

theorem restSpliceMoved?_computable (lhs : Pattern) (depth : ℕ) (kind : CollType) :
    ∀ rest : Option String,
      CodeComputable fun bindings : Bindings => ReferenceStep.restSpliceMoved? lhs bindings depth kind rest
  | none => const _
  | some name =>
      (option_casesOn (list_find? CodeComputable.id (stringBEq.comp (pair (fst.comp snd) (const name))))
        (const (some ([], some name))) ((spliceMovedValue_computable lhs depth kind name).comp (snd.comp snd))).of_eq
        fun bindings => (restSpliceMoved?_some lhs bindings depth kind name).symm

mutual
/-- **Instantiation of a fixed pattern by the capture convention is computable on codes**, as a function of the
bindings. -/
theorem applyBindingsMoved?_computable (lhs : Pattern) :
    ∀ (depth : ℕ) (pattern : Pattern),
      CodeComputable fun bindings : Bindings => ReferenceStep.applyBindingsMoved? lhs bindings depth pattern
  | _, .bvar index => const _
  | depth, .fvar name => by
      have found : CodeComputable fun bindings : Bindings => bindings.find? (·.1 == name) :=
        list_find? CodeComputable.id (stringBEq.comp (pair (fst.comp snd) (const name)))
      cases captured : captureDepth name 0 lhs with
      | none =>
          have onSome : CodeComputable₂ fun (_ : Bindings) (entry : String × Pattern) => (some entry.2 : Option Pattern) :=
            option_some (snd.comp snd)
          refine (option_casesOn found (const (some (.fvar name))) onSome).of_eq fun bindings => ?_
          simp only [ReferenceStep.applyBindingsMoved?, captured]
          cases bindings.find? (·.1 == name) <;> rfl
      | some dc =>
          have onSome : CodeComputable₂ fun (_ : Bindings) (entry : String × Pattern) =>
              ReferenceStep.moveBVars dc depth entry.2 :=
            (moveBVars_computable dc depth).comp (snd.comp snd)
          refine (option_casesOn found (const (some (.fvar name))) onSome).of_eq fun bindings => ?_
          simp only [ReferenceStep.applyBindingsMoved?, captured]
          cases bindings.find? (·.1 == name) <;> rfl
  | depth, .apply label arguments =>
      (option_map (applyBindingsMovedList?_computable lhs depth arguments) (apply (const label) snd)).of_eq
        fun _ => rfl
  | depth, .lambda binder body =>
      (option_map (applyBindingsMoved?_computable lhs (depth + 1) body) (lambda (const binder) snd)).of_eq
        fun _ => rfl
  | depth, .multiLambda arity names body =>
      (option_map (applyBindingsMoved?_computable lhs (depth + arity) body)
        (multiLambda (const arity) (const names) snd)).of_eq fun _ => rfl
  | depth, .subst body replacement => by
      have image : CodeComputable₂ fun (x : Bindings × Pattern) (b : Pattern) => Substitution.instantiateBVar x.2 b :=
        instantiateBVar_computable.comp (pair (snd.comp fst) snd)
      have onSome : CodeComputable₂ fun (bindings : Bindings) (r : Pattern) =>
          (ReferenceStep.applyBindingsMoved? lhs bindings (depth + 1) body).map fun b => Substitution.instantiateBVar r b :=
        option_map ((applyBindingsMoved?_computable lhs (depth + 1) body).comp fst) image
      refine (option_casesOn (applyBindingsMoved?_computable lhs depth replacement) (const none) onSome).of_eq
        fun bindings => ?_
      simp only [ReferenceStep.applyBindingsMoved?]
      cases ReferenceStep.applyBindingsMoved? lhs bindings depth replacement <;> rfl
  | depth, .collection kind elements rest => by
      have image : CodeComputable₂ fun (x : Bindings × List Pattern) (spliced : List Pattern × Option String) =>
          Pattern.collection kind (x.2 ++ spliced.1) spliced.2 :=
        collection (const kind) (list_append (snd.comp fst) (fst.comp snd)) (snd.comp snd)
      have onSome : CodeComputable₂ fun (bindings : Bindings) (es : List Pattern) =>
          (ReferenceStep.restSpliceMoved? lhs bindings depth kind rest).map fun spliced =>
            Pattern.collection kind (es ++ spliced.1) spliced.2 :=
        option_map ((restSpliceMoved?_computable lhs depth kind rest).comp fst) image
      refine (option_casesOn (applyBindingsMovedList?_computable lhs depth elements) (const none) onSome).of_eq
        fun bindings => ?_
      simp only [ReferenceStep.applyBindingsMoved?]
      cases ReferenceStep.applyBindingsMovedList? lhs bindings depth elements <;> rfl

/-- Instantiation of a fixed list by the capture convention is computable on codes. -/
theorem applyBindingsMovedList?_computable (lhs : Pattern) :
    ∀ (depth : ℕ) (patterns : List Pattern),
      CodeComputable fun bindings : Bindings => ReferenceStep.applyBindingsMovedList? lhs bindings depth patterns
  | _, [] => const _
  | depth, pattern :: patterns => by
      have image : CodeComputable₂ fun (x : Bindings × Pattern) (rest : List Pattern) => x.2 :: rest :=
        list_cons (snd.comp fst) snd
      have onSome : CodeComputable₂ fun (bindings : Bindings) (q : Pattern) =>
          (ReferenceStep.applyBindingsMovedList? lhs bindings depth patterns).map fun qs => q :: qs :=
        option_map ((applyBindingsMovedList?_computable lhs depth patterns).comp fst) image
      refine (option_casesOn (applyBindingsMoved?_computable lhs depth pattern) (const none) onSome).of_eq
        fun bindings => ?_
      simp only [ReferenceStep.applyBindingsMovedList?]
      cases ReferenceStep.applyBindingsMoved? lhs bindings depth pattern <;> rfl
end

/-- **A fixed rule's reduct is computable on codes**, as a function of its final bindings. -/
theorem ruleReduct?_computable (rule : RewriteRule) : CodeComputable (ReferenceStep.ruleReduct? rule) := by
  have applier : CodeComputable fun bindings : Bindings =>
      some (applyBindingsScoped (ReferenceStep.captureSites rule) bindings 0 rule.right) :=
    option_some (applyBindingsScoped_computable.comp (pair (pair (const (ReferenceStep.captureSites rule))
      (pair CodeComputable.id (const 0))) (const rule.right)))
  cases declared : rule.bindings with
  | none =>
      exact (applyBindingsMoved?_computable (ReferenceStep.captureSites rule) 0 rule.right).of_eq
        fun bindings => (ReferenceStep.ruleReduct?_of_undeclared_moved declared bindings).symm
  | some spec =>
      cases reads : ReferenceStep.readsByCapture rule with
      | true => exact applier.of_eq fun bindings => (ReferenceStep.ruleReduct?_of_readsByCapture reads bindings).symm
      | false =>
          exact ((instantiateWith?_computable rule spec (ReferenceStep.captureSites rule) .right [] 0
            rule.right).comp (pair (support_computable _) CodeComputable.id)).of_eq fun bindings => by
              rw [ReferenceStep.ruleReduct?_of_declared declared reads]
              rfl

end Mettapedia.OSLF.MeTTaIL.EngineCoded
