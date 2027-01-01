module

public import Mettapedia.GSLT.Compilation.EvaluationLocalControlSorts
public import Mettapedia.GSLT.Compilation.EvaluationLocalControlRepresentation
import all Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory

/-! # Total public reading from mixed source constructors and rule declarations

Ordinary constructors may have any number of strict slots in any admitted
order. A unary depth-one abstraction can return as a value or enter
reduction, retaining its open body. The guest rules have explicit source
position typings and stable representation. All public row checks are
consequences of these conditions on the source.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding
open Control.AuthoredEvaluation (Spec Machine)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.WellSorted (parameterType?)
open LanguageDef.SchemaSortInference
open ValueSorts (rawInputFor)
open private represented_for from Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
open Administration (operand continuation)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)

/-- Constructor condition independent of the generated rules. -/
def ReadableConstructor (g : GrammarRule) : Prop :=
  (∀ p ∈ g.params, ∃ name sort, p = .simple name (.base sort)) ∨
    ∃ p dom cod, g.params = [p] ∧ slotDepth p = 1 ∧ parameterType? p = some (.arrow dom cod)

/-- Sort, scope and representation data on a guest schema before wrapping
it in evaluator control or attaching the continuation. -/
structure ReadableRule (l : LanguageDef.Source) (r : RewriteRule) : Prop where
  left : LocatedSyntax l r.left
  right : LocatedSyntax l r.right
  leftForm : RepresentedGuest l r.left
  rightForm : RepresentedGuest l r.right
  roots : ∀ root, .base root ∈ Uniform.WellFormedCheck.ruleSorts l r → root ∈ l.typeNames ∧ SuppliedSorts l r root
  binding : (r.bindings = none ∧ Match.binderFree r.left = true ∧ Match.binderFree r.right = true) ∨
    ∃ d, r.bindings = some d ∧ admittedFor r d = true ∧ dependencySortsDeclared l d = true ∧ r.eraseBinderMetadata = r

theorem LocatedSyntax.unapplied {l : LanguageDef.Source} {p : Pattern}
    (located : LocatedSyntax l p) (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead) :
    ContextualApplications.Unapplied p := by
  induction located with
  | fvar x => exact .free x
  | bvar i => exact .bound i
  | app g decl xs _ ih => exact .app _ _ (regular g decl) ih
  | lam b _ ih => exact .lam b ih
  | multi a bs _ ih => exact .group a bs ih
  | subst _ _ left right => exact .subst left right

theorem readable_scopes {l : LanguageDef.Source}
    (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead)
    (rules : ∀ r ∈ l.rewrites, ReadableRule l r) : SourceInventory.ResolvedSource l := by
  refine ⟨regular,fun r h => ?_⟩
  have g := rules r h
  rcases g.binding with ⟨none,_,_⟩ | ⟨spec,given,proper,_,_⟩
  · exact .implicit none (g.left.unapplied regular) (g.right.unapplied regular)
  · exact .declared given proper

theorem premise_free_contraction {l : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead)
    {r : RewriteRule} (quiet : r.premises = []) (guest : ReadableRule l r) (idx : Nat) (root : String)
    (atRoot : .base root ∈ Uniform.WellFormedCheck.ruleSorts l r) :
    let n := layout l
    let w := contractionRule n r idx root (n.wrapperName r)
    readInstruction? l s w = some w := by
  let n := layout l
  let w := contractionRule n r idx root (n.wrapperName r)
  obtain ⟨decl,vars⟩ := guest.roots root atRoot
  have represented := represent_contraction s valid params regular r quiet guest.left guest.right guest.leftForm guest.rightForm idx root decl
  have infer := infer_contraction l s valid r quiet guest.left guest.right idx root decl vars
  change Reader.readRule? _ (representRow _ w) = some w
  rw [represented]
  simp only [Reader.readRule?,infer,Except.toOption,bind,Option.bind]
  rcases guest.binding with ⟨no,left,right⟩ | ⟨d,given,proper,declared,canon⟩
  · have binds : w.bindings = none := by simp [w,contractionRule,no]
    have L : Match.binderFree w.left = true := by simp [w,contractionRule,wrapRule,Match.binderFree,Match.binderFreeList,left]
    have R : Match.binderFree w.right = true := by simp [w,contractionRule,wrapRule,Match.binderFree,Match.binderFreeList,right]
    exact congrArg Except.toOption (ordinary_binding_read _ w binds quiet L R w.typeContext)
  · exact congrArg Except.toOption ((qualified_contraction s valid r given proper declared canon quiet guest.left guest.right idx root decl vars).2)

theorem unary_raw_only (exit : ValueSorts.Exit) {l : LanguageDef.Source} {s : Spec} (base : BaseSlotsFor l s)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (selected : exit.applies s g.label)
    {r : RewriteRule} (mem : r ∈ controlRules (layout l) s g (slots s g)) :
    r = rawInputFor exit (layout l) g.category g.label := by
  let n := layout l
  have no := ValueSorts.order_empty base source field depth
  have one : controlRules n s g (slots s g) = [rawInputFor exit n g.category g.label] := by
    cases exit with
    | value =>
      change g.label ∈ s.values at selected
      simp [controlRules,selected,field,rawInputFor,ValueSorts.Exit.target,ValueSorts.Exit.label,operand,continuation,controlRule]
    | ready =>
      change g.label ∉ s.values at selected
      simp [controlRules,selected,slots,no,field,rawInputFor,ValueSorts.Exit.target,ValueSorts.Exit.label,operand,continuation,controlRule]
  exact List.mem_singleton.mp (one ▸ mem)

theorem unary_control_shape (exit : ValueSorts.Exit) {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (base : BaseSlotsFor l s)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) (selected : exit.applies s g.label)
    {r : RewriteRule} (mem : r ∈ controlRules (layout l) s g (slots s g)) :
    representRow (rowPresentation l s) r = ValueSorts.emittedFor exit (layout l) g.category g.label := by
  rw [unary_raw_only exit base source field depth selected mem]
  exact represented_for exit s valid source field depth regular

protected theorem unary_control_read (exit : ValueSorts.Exit) {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) (selected : exit.applies s g.label)
    {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {r : RewriteRule} (mem : r ∈ controlRules (layout l) s g (slots s g)) :
    readInstruction? l s r = some (ValueSorts.sortedFor exit (layout l) g.category g.label cod) := by
  let n := layout l
  have shape := unary_control_shape exit valid base source field depth regular selected mem
  have different := Ne.symm (Administration.register_separate n.forbidden (0 : Fin 1))
  have read := install_for exit (target := rowPresentation l s) s valid rfl rfl params source regular field depth arrow different
    (exit.label n g.label) []
  unfold readInstruction? Reader.readRule?
  rw [shape,ValueSorts.infer_emitted_for exit s valid rfl source field arrow]
  exact congrArg Except.toOption read
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (unary_control_read)

theorem simple_control_result {m : Machine} {c : Code} (em : emit m = .ok c)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p) {g : GrammarRule} (source : g ∈ m.language.terms)
    (simple : ∀ p ∈ g.params, ∃ name sort, p = .simple name (.base sort)) {r : RewriteRule}
    (mem : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    let sig := rowPresentation m.language m.spec
    readInstruction? m.language m.spec r = some {r with typeContext := positionContext sig (.base (layout m.language).state) r} := by
  have repr := represent_local_control em source simple mem
  have sortRead := infer_local_control em params source simple mem
  obtain ⟨bd,qs,lhs,rhs⟩ := ordinary_controls _ _ _ _ mem
  unfold readInstruction? Reader.readRule? inferRuleSort
  rw [repr,sortRead]
  exact congrArg Except.toOption (ordinary_binding_read _ r bd qs lhs.binderFree rhs.binderFree _)

theorem control_inventory {m : Machine} {c : Code} (em : emit m = .ok c)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p) {g : GrammarRule} (source : g ∈ m.language.terms)
    (regular : g.label ≠ Pattern.evalHead) (covered : ReadableConstructor g) {r : RewriteRule}
    (mem : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) : ∃ q, readInstruction? m.language m.spec r = some q ∧
      Administration.operationalRow q = Administration.operationalRow (representRow (rowPresentation m.language m.spec) r) := by
  have base := ((emitFor_coverage m.language m.spec false).mp ⟨c,em⟩).1
  rcases covered with simple | ⟨p,dom,cod,field,depth,arrow⟩
  · rw [represent_local_control em source simple mem]
    exact ⟨_,simple_control_result em params source simple mem,rfl⟩
  · have one (exit : ValueSorts.Exit) (applies : exit.applies m.spec g.label) :
        ∃ q, readInstruction? m.language m.spec r = some q ∧
          Administration.operationalRow q = Administration.operationalRow (representRow (rowPresentation m.language m.spec) r) := by
      rw [unary_control_shape exit m.admitted.valid base source field depth regular applies mem]
      exact ⟨_,unary_control_read exit m.admitted.valid params base source field depth regular applies arrow mem,rfl⟩
    by_cases v : g.label ∈ m.spec.values
    · exact one .value v
    · exact one .ready v

theorem control_read {m : Machine} {c : Code} (em : emit m = .ok c)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p) {g : GrammarRule} (source : g ∈ m.language.terms)
    (regular : g.label ≠ Pattern.evalHead) (covered : ReadableConstructor g) {r : RewriteRule}
    (mem : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) : (readInstruction? m.language m.spec r).isSome := by
  obtain ⟨q,read,_⟩ := control_inventory em params source regular covered mem
  exact Option.isSome_iff_exists.mpr ⟨q,read⟩

/-- A validated source machine supplies every successful row of its
serialized evaluator, including its noncapture directional rules.
No membership, success test or typing witness for a target row is assumed. -/
theorem always_reads_mixed {m : Machine} (quiet : ∀ r ∈ m.language.rewrites, r.premises = [])
    (arity : BinderArity.first? m.language = none)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    (base : BaseSlots m) (located : LocatedRoots m)
    (regular : ∀ g ∈ m.language.terms, g.label ≠ Pattern.evalHead)
    (constructors : ∀ g ∈ m.language.terms, ReadableConstructor g)
    (rules : ∀ r ∈ m.language.rewrites, ReadableRule m.language r) :
    ∃ c entry, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok entry := by
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  obtain ⟨c,em,iff⟩ := by_source_component m.admitted.valid empty quiet arity params base located
    (readable_scopes regular rules)
  have accepted := iff.mpr (And.intro (fun g inside r mem => control_read (m := m) em params inside (regular g inside) (constructors g inside) mem) (by
    rintro ⟨r,idx⟩ inside w member
    have old := List.fst_mem_of_mem_zipIdx inside
    obtain ⟨sort,selected,rfl⟩ := List.mem_map.mp member
    obtain ⟨ty,choice,which⟩ := List.mem_filterMap.mp selected
    cases ty <;> cases which
    exact Option.isSome_iff_exists.mpr ⟨_,premise_free_contraction m.spec m.admitted.valid params regular (quiet r old) (rules r old) idx sort choice⟩))
  cases h : ModuleProgram.read [] c.module_ with
  | error why => rw [h] at accepted; cases accepted
  | ok e => exact ⟨c,e,em,h⟩

#print axioms always_reads_mixed
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
