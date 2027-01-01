module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryConversion
public import Mettapedia.GSLT.Compilation.Correctness.ResidualDeclaredMatches
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationAdmission

/-!
# Compiling both sides of conditional laws

The two orientations use their own capture layouts. Each receives the
same ordered list of stored premises. A conditional equation may invoke
a rule that itself asks for an earlier stage of conversion. Equality
of the one-stage generators gives equality at every finite stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ToTransform (Image Test Code perform)
open ReferenceStep (Frame Inputs Witness)
open Match (Bindings)
open Control.FairOccurrenceEnumeration (Enumerates)
open ScopedContexts (Place Load Layer Focused converted modulo)
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration (initial covered)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

open ScopedEquationExecution (Orientation orientedRule)
open EquationFirings (Law Reading)
open PathsModulo (Library)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)

/-- Assemble an oriented matcher once from its binding frames and
actual test reader. Computed applications are needed only before the
checked core boundary. -/
def assembleSide (r : RewriteRule) (plain computed : Bool) (places : Pattern)
    (start : Frame) (localFrame : RuleBindingSpec → Frame) (tests : Frame → List Test) : Reading :=
  if plain then
    .rule .openTerm ⟨EquationFirings.ordinaryMatcher .schematic r.left,tests start,
      .move (ScopedPatterns.lowerAt (ScopedPatterns.moved places) [] 0 r.right)⟩
  else if computed then
    .rule .inContext ⟨ScopedPatterns.entry .schematic r,tests start,RequestInputs.result .schematic r⟩
  else
    match r.bindings with
    | none => .disabled
    | some b =>
      if admittedFor r b then
        .scoped .schematic b (ScopedPatterns.lowerAt (ContextualMatching.locate r b .left) [] 0 r.left)
          (tests (localFrame b)) (ScopedPatterns.lowerAt (ContextualMatching.locate r b .right) [] 0 r.right)
      else .disabled

def side (k : Nat) (layout : Equation) (stored : List Premise) (dir : Orientation) : Reading :=
  let r := orientedRule layout dir
  assembleSide r (ReferenceStep.readsRaw layout) (ReferenceStep.EquationClosure.needsAssignment .schematic r)
    (Inputs.schematic.sitesOf r.left r.premises) (Inputs.schematic.start r)
    (ReferenceStep.EquationClosure.guardFrame .schematic r) (fun f => ports k f stored)

def equation (k : Nat) (layout : Equation) (stored : List Premise) : Law :=
  ⟨side k layout stored .forward,side k layout stored .reverse⟩

/-- Declared equations hold their arguments in parameter order, even
when a matched occurrence sits under additional enclosing binders. -/
def lawFrame (k : Nat) (r : RewriteRule) (b : RuleBindingSpec) : Frame :=
  let places := (ReferenceStep.EquationClosure.guardFrame .schematic (Layout.masked k r) b).sites
  ⟨places,some {rule := r,spec := b,place := .parameters},0⟩

theorem law_frame (k : Nat) (r : RewriteRule) (b : RuleBindingSpec)
    (safe : ∀ p ∈ r.premises, avoids k p) :
    lawFrame k (rule k r) b = Layout.frame k (ReferenceStep.EquationClosure.guardFrame .schematic r b) := by
  simp only [lawFrame,ReferenceStep.EquationClosure.guardFrame,Layout.masked,rule,
    Layout.sitesOf k _ _ safe]
  rfl

theorem locate (k : Nat) (r : RewriteRule) (b : RuleBindingSpec) (site : RulePatternSite) :
    ContextualMatching.locate (rule k r) b site = ContextualMatching.locate r b site := by
  funext x path d
  simp only [ContextualMatching.locate,OrderedQueries.arguments]

/-- Every checked law has static occurrence arguments in either
direction. Compile its own binder layout without materializing a
source guard or an intermediate observation instruction. -/
def issueSide (k : Nat) (c : OrderedQueries.Clause) (dir : Orientation) : Reading :=
  let r := orientedRule c.equation dir
  assembleSide r (ReferenceStep.readsRaw c.equation) false
    (Inputs.schematic.sitesOf r.left (r.premises.map (captureSite k))) (Layout.start k r)
    (lawFrame k r) (fun f => conditions k f c.conditions)

def issueLaw (k : Nat) (c : OrderedQueries.Clause) : Law :=
  ⟨issueSide k c .forward,issueSide k c .reverse⟩

theorem issued_side (k : Nat) {l : LanguageDef.Source} (e : Equation) (dir : Orientation)
    (ok : coreEquation l e) (safe : ∀ p ∈ e.premises, avoids k p) :
    issueSide k (OrderedQueries.Clause.ofLaw k e) dir =
      side k e (e.premises.map (lower k)) dir := by
  have good : ∀ p ∈ (orientedRule e dir).premises, avoids k p := by simpa using safe
  have copied : (OrderedQueries.Clause.ofLaw k e).conditions = e.premises.map (Condition.issue k) := rfl
  have raw : ReferenceStep.readsRaw (law k e) = ReferenceStep.readsRaw e := rfl
  have given : (rule k (orientedRule e dir)).bindings = (orientedRule e dir).bindings := rfl
  have masked : Inputs.schematic.sitesOf (rule k (orientedRule e dir)).left ((rule k (orientedRule e dir)).premises.map (captureSite k)) =
      Inputs.schematic.sitesOf (orientedRule e dir).left (orientedRule e dir).premises :=
    Layout.sitesOf _ _ _ good
  simp only [issueSide,side,assembleSide,OrderedQueries.Clause.project_law,
    copied,oriented,raw,
    ResolvedEquations.core_needs_no_assignment ok dir,Bool.false_eq_true,ite_false]
  split
  · simp only [Layout.start_exact k (orientedRule e dir) good,conditions_exact _ _ _ safe,masked]
    rfl
  · rw [given]
    cases bound : (orientedRule e dir).bindings with
    | none => rfl
    | some b =>
      dsimp only
      rw [declaration]
      split
      · simp only [locate,law_frame k (orientedRule e dir) b good,conditions_exact _ _ _ safe]
        rfl
      · rfl

theorem issued_law (k : Nat) {l : LanguageDef.Source} (e : Equation)
    (ok : coreEquation l e) (safe : ∀ p ∈ e.premises, avoids k p) :
    issueLaw k (OrderedQueries.Clause.ofLaw k e) = equation k e (e.premises.map (lower k)) := by
  simp only [issueLaw,issued_side k e _ ok safe,equation]

def program (env : Engine.RelationEnv) (l : LanguageDef.Source) : Library l.rewrites.length :=
  ⟨translate env l,
    l.equations.map (fun e => equation (width l) e (e.premises.map (lower (width l)))),
    DerivedInstance l⟩

def noGuardSide : Reading → Bool
  | .disabled => true
  | .rule _ code => code.tests.all noGuard
  | .scoped _ _ _ tests _ => tests.all noGuard

private theorem assembled (r : RewriteRule) (plain computed : Bool) (places : Pattern)
    (start : Frame) (localFrame : RuleBindingSpec → Frame) (tests : Frame → List Test)
    (ok : ∀ f, (tests f).all noGuard) :
    noGuardSide (assembleSide r plain computed places start localFrame tests) := by
  unfold assembleSide
  split
  · exact ok _
  · split
    · exact ok _
    · split
      · rfl
      · split
        · exact ok _
        · rfl

theorem side_compiled (k : Nat) (e : Equation) (ps : List Premise) (dir : Orientation) :
    noGuardSide (side k e (ps.map (lower k)) dir) :=
  assembled _ _ _ _ _ _ _ (fun f => noGuard_ports k f ps)

theorem intrinsic_law (k : Nat) (c : OrderedQueries.Clause) (dir : Orientation) :
    noGuardSide ((issueLaw k c).atSide dir) := by
  have same : (issueLaw k c).atSide dir = issueSide k c dir := by cases dir <;> rfl
  rw [same]
  exact assembled _ _ _ _ _ _ _ (fun f => intrinsic_tests k f c.conditions)

theorem at_side (k : Nat) (e : Equation) (ps : List Premise) (dir : Orientation) :
    (equation k e ps).atSide dir = side k e ps dir := by cases dir <;> rfl

theorem tests_empty (k : Nat) (sites : Frame) (ps : List Premise) :
    (ports k sites (ps.map (lower k))).isEmpty =
      (RequestInputs.tests .schematic sites ps).isEmpty := by cases ps <;> rfl

variable (T : Setoid Pattern) (env : Engine.RelationEnv) (l : LanguageDef.Source)

theorem side_eq {e : Equation} (member : e ∈ l.equations) (dir : Orientation)
    (d : Nat) (s t : Pattern) :
    ConditionalExecution.fires T (translate env l) d s t
      (side (width l) e (e.premises.map (lower (width l))) dir) =
    ConditionalExecution.fires T (RequestInputs.translate .schematic env l) d s t
      (EquationFirings.orient e dir .schematic) := by
  have safe : ∀ p ∈ e.premises, avoids (width l) p := fun p hp =>
    separated (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,member,hp⟩))
  have agree (sites : Frame) (bs : Bindings) := finish_eq T env l sites e.premises safe bs
  simp only [side,assembleSide,EquationFirings.orient]
  by_cases raw : ReferenceStep.readsRaw e = true
  · simp only [ite_eq_left raw]
    simp only [ReferenceStep.EquationClosure.usable,ite_true,EquationFirings.ordinary,ConditionalExecution.fires,
      ScopedEquationExecution.orientedRule_premises,agree]
  · simp only [ite_eq_right raw]
    by_cases solve : ReferenceStep.EquationClosure.needsAssignment .schematic (orientedRule e dir) = true
    · simp only [solve,ite_true,RequestInputs.encode,ConditionalExecution.fires,
        ScopedEquationExecution.orientedRule_premises,agree]
    · simp only [ite_eq_right solve]
      cases spec : (orientedRule e dir).bindings with
      | none => rfl
      | some b =>
        by_cases ok : admittedFor (orientedRule e dir) b = true
        · simp only [ok,ite_true,EquationFirings.declared,ConditionalExecution.fires,
            ScopedEquationExecution.orientedRule_premises,tests_empty,agree]
        · simp only [ok,Bool.false_eq_true,ite_false,ConditionalExecution.fires]

theorem root_eq (s t : Pattern) :
    ConditionalExecution.root T (program env l) s t =
      ConditionalExecution.root T (ScopedContexts.compile env l) s t := by
  apply propext
  simp only [ConditionalExecution.root,program,ScopedContexts.compile,ConditionalClosure.compile]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,ma,dir,d,fire⟩
    obtain ⟨e,member,rfl⟩ := List.mem_map.mp ma
    refine ⟨_,List.mem_map_of_mem member,dir,d,?_⟩
    rw [at_side,side_eq T env l member] at fire
    rw [EquationFirings.atSide_declareWith]
    exact fire
  · rintro ⟨a,ma,dir,d,fire⟩
    obtain ⟨e,member,rfl⟩ := List.mem_map.mp ma
    refine ⟨_,List.mem_map_of_mem member,dir,d,?_⟩
    rw [at_side,side_eq T env l member]
    rw [EquationFirings.atSide_declareWith] at fire
    exact fire

theorem edge_eq :
    ConditionalExecution.edge T (program env l) =
      ConditionalExecution.edge T (ScopedContexts.compile env l) := by
  funext s t
  simp only [ConditionalExecution.edge,root_eq]

theorem layer_eq (n : Nat) :
    ConditionalExecution.layer (program env l) n =
      ConditionalExecution.layer (ScopedContexts.compile env l) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ConditionalExecution.layer,ConditionalExecution.layer,ih,edge_eq]

theorem conversion_eq :
    ConditionalExecution.conversion (program env l) =
      ConditionalExecution.conversion (ScopedContexts.compile env l) := by
  funext s t
  exact propext (exists_congr fun n => by rw [layer_eq env l n])

theorem contraction_eq :
    ConditionalExecution.contraction (program env l) =
      ConditionalExecution.contraction (ScopedContexts.compile env l) := by
  funext select s w t
  simp only [ConditionalExecution.contraction,layer_eq]
  exact propext (exists_congr fun n => by
    change Focused _ (converted _ (translate env l)) (modulo _ (translate env l)) _ _ _ ↔ _
    rw [focused_eq]
    rfl)

theorem fires_eq (m : ScopedContexts.Reading) (select : Nat → Bool) :
    ScopedContexts.fires m select (program env l) =
      ScopedContexts.fires m select (ScopedContexts.compile env l) := by
  cases m with
  | presentation => exact focused_eq ⊥ env l select
  | equational => exact congrFun (contraction_eq env l) select

theorem step_eq :
    ConditionalExecution.step (program env l) =
      ConditionalExecution.step (ScopedContexts.compile env l) := by
  funext select s t
  simp only [ConditionalExecution.step,conversion_eq,contraction_eq]

#print axioms issued_law
#print axioms side_compiled
#print axioms side_eq
#print axioms edge_eq
#print axioms conversion_eq
#print axioms fires_eq

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

namespace Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.ResidualQueries.Scoped
  (program issueLaw equation noGuardSide intrinsic_law)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open PathsModulo (Library)
open OrderedQueries (Clause separated lower width)
open Mettapedia.GSLT.LanguageDef (ValidatedLanguageDef)
open Mettapedia.GSLT.LanguageDef.EquationPremiseStability (derivedInstance_forward_of_same_grammar)

variable (c : CoreLanguageDef) (env : Engine.RelationEnv)

/-- The checked program including both orientations of every law. -/
def library : Library c.rewrites.length :=
  ⟨c.compile env,c.equations.map (issueLaw c.namespaceWidth),DerivedInstance c.language⟩

private theorem structural :
    DerivedInstance c.language = DerivedInstance c.presentation := by
  have valid {l : LanguageDef.Source} (h : CoreReduction.isResolved l) : l.validate = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  let src : ValidatedLanguageDef := ⟨c.presentation,valid c.checked⟩
  let dst : ValidatedLanguageDef := ⟨c.language,valid (CoreReduction.resolved_of_core c.core)⟩
  funext a b
  exact propext ⟨derivedInstance_forward_of_same_grammar dst src rfl rfl,
    derivedInstance_forward_of_same_grammar src dst rfl rfl⟩

private theorem issued_laws :
    c.equations.map (issueLaw c.namespaceWidth) =
      c.presentation.equations.map
        (fun e => equation (width c.presentation) e (e.premises.map (lower (width c.presentation)))) := by
  induction c using CoreLanguageDef.induction with
  | step l h =>
    rw [presentation_ofResolved]
    change (l.equations.map (Clause.ofLaw (width l))).map (issueLaw (width l)) = _
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    have safe : ∀ p ∈ e.premises, OrderedQueries.avoids (width l) p := fun p hp =>
      separated (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,he,hp⟩))
    exact ResidualQueries.Scoped.issued_law _ e (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he) safe

theorem library_exact {α : Type} (observe : {n : Nat} → Library n → α) :
    observe (c.library env) = observe (program env c.presentation) := by
  rw [library,issued_laws,structural]
  exact c.compile_exact (fun img => observe ⟨img,_,_⟩) env

theorem laws_compiled (a : EquationFirings.Law) (member : a ∈ (c.library env).laws)
    (dir : ScopedEquationExecution.Orientation) : noGuardSide (a.atSide dir) := by
  change a ∈ c.equations.map (issueLaw c.namespaceWidth) at member
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
  exact intrinsic_law _ e dir

theorem fires_iff (m : ScopedContexts.Reading) (select : Nat → Bool)
    (s : Pattern) (w : ReferenceStep.Witness) (t : Pattern) :
    ScopedContexts.fires m select (c.library env) s w t ↔
      ReferenceStep.StepValid env c.presentation s w t (ScopedContexts.policy env c.presentation m) := by
  rw [library_exact c env (fun lib => ScopedContexts.fires m select lib),
    ResidualQueries.Scoped.fires_eq,ScopedContexts.fires_iff]

theorem conversion_iff (s t : Pattern) :
    ConditionalExecution.conversion (c.library env) s t ↔ ReferenceStep.Equivalent env c.presentation s t := by
  rw [library_exact c env (fun lib => ConditionalExecution.conversion lib),
    ResidualQueries.Scoped.conversion_eq]
  exact ConditionalExecution.conversion_iff env c.presentation .schematic s t

#print axioms library_exact
#print axioms laws_compiled
#print axioms fires_iff
#print axioms conversion_iff

end Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
