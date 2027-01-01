module

public import Mettapedia.GSLT.Control.ReferenceEvaluationMachine
public import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.Compilation.GeneratedVariableNames

/-! # Emitting the control states of a derived evaluator as an ordinary module

Each evaluated sort has evaluation, return, contraction and final states.
The continuation sorts retain the sort of their hole. A frame stores the
other operands and the suspended outer continuation; its constructor identifies
the strict position to resume. Root rules are lifted into contraction states,
retaining their premises and relocating their binding occurrence addresses.

The emitted module is submitted to the public GSLT compiler. Its target
theorem concerns the actual generated module. Identifying its machine
administration and contraction events with an observer of the original
presentation requires an additional relation on reachable configurations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

structure Layout where
  stem : String
  forbidden : List String := []
  deriving Repr, DecidableEq

def Layout.state (n : Layout) := n.stem ++ "State"
def Layout.kont (n : Layout) (s : String) := n.stem ++ "Kont_" ++ s
def Layout.eval (n : Layout) (s : String) := n.stem ++ "Eval_" ++ s
def Layout.ret (n : Layout) (s : String) := n.stem ++ "Apply_" ++ s
def Layout.reduce (n : Layout) (s : String) := n.stem ++ "Reduce_" ++ s
def Layout.done_ (n : Layout) (s : String) := n.stem ++ "Done_" ++ s
def Layout.halt (n : Layout) (s : String) := n.stem ++ "Halt_" ++ s
def Layout.frame (n : Layout) (c : String) (index : Nat) := n.stem ++ "Frame_" ++ c ++ "_" ++ toString index

def baseParam (name sort : String) := TermParam.simple name (.base sort)
def constructorRow (name result : String) (args : List TermParam) : GrammarRule :=
  {label := name,category := result,params := args,syntaxPattern := []}
def controlRule (name : String) (ctx : List (String × TypeExpr)) (lhs rhs : Pattern) : RewriteRule :=
  {name,typeContext := ctx,premises := [],left := lhs,right := rhs}
abbrev app := Pattern.apply
abbrev var_ := Pattern.fvar

def load (n : Layout) (s : String) (t : Pattern) := app (n.eval s) [t,app (n.halt s) []]
def value (n : Layout) (s : String) (t : Pattern) := app (n.done_ s) [t]

def sortCtors (n : Layout) (s : String) : List GrammarRule :=
  let term := baseParam "term" s
  let k := baseParam "kont" (n.kont s)
  [constructorRow (n.eval s) n.state [term,k],constructorRow (n.ret s) n.state [term,k],
   constructorRow (n.reduce s) n.state [term,k],constructorRow (n.done_ s) n.state [term],constructorRow (n.halt s) (n.kont s) []]

def argName (i : Nat) := "operand" ++ toString i

/-- A row has one continuation and one variable for each original operand. -/
def registerNames (arity : Nat) := "continuation" :: (List.range arity).map argName

def register (forbidden : List String) (arity : Nat) (name : String) : String :=
  GeneratedVariableNames.choose forbidden (registerNames arity) name

def Layout.haltVariable (n : Layout) := GeneratedVariableNames.choose n.forbidden ["v"] "v"

def haltRule (n : Layout) (s : String) : RewriteRule :=
  let v := n.haltVariable
  controlRule (n.stem ++ "Return_" ++ s) [(v,.base s)]
    (app (n.ret s) [var_ v,app (n.halt s) []]) (value n s (var_ v))

inductive Refusal where
  | source (failure : DerivationError)
  | focusSlot (constructor : String) (index : Nat)
  | unlocatedRule (rule : String)
  | compiler (failure : ModuleProgram.Error)

/-- The selected position of an ordinary base-sort operand. -/
structure OperandSlot where
  index : Nat
  sort : String

def readSlot (g : GrammarRule) (i : Nat) : Except Refusal OperandSlot :=
  match g.params[i]? with
  | some (.simple _ (.base s)) => .ok ⟨i,s⟩
  | _ => .error (.focusSlot g.label i)

/-- The grammar stores constructor parameters in source order. The frame
omits the hole even for nonmonotone orders such as right-to-left. -/
def frameCtor (n : Layout) (g : GrammarRule) (slot : OperandSlot) (stage : Nat) : GrammarRule :=
  constructorRow (n.frame g.label stage) (n.kont slot.sort)
    (g.params.eraseIdx slot.index ++ [baseParam "kont" (n.kont g.category)])

/-- Physical payload of a suspended constructor after the focused operand
has been removed. The final field is the outer continuation. -/
def packFrame (n : Layout) (head : String) (stage : Nat) (siblings : List Pattern) (outer : Pattern) :=
  app (n.frame head stage) (siblings ++ [outer])

def controlRules (n : Layout) (s : Spec) (g : GrammarRule) (slots : List OperandSlot) : List RewriteRule := Id.run do
  -- Suspended operands stay intact. The public sort inference reads their
  -- full types, including arrow-valued and multiple-binder arguments.
  let localName := register n.forbidden g.params.length
  let args := (List.range g.params.length).map (fun i => var_ (localName (argName i)))
  let k := var_ (localName "continuation")
  let ctx := [(localName "continuation",TypeExpr.base (n.kont g.category))]
  let obj := app g.label args
  let eval_ := app (n.eval g.category) [obj,k]
  let finish := app (n.reduce g.category) [obj,k]
  if g.label ∈ s.values then
    return [controlRule (n.stem ++ "Value_" ++ g.label) ctx eval_ (app (n.ret g.category) [obj,k])]
  let some first := slots.head? | return [controlRule (n.stem ++ "Ready_" ++ g.label) ctx eval_ finish]
  let suspend (p j : Nat) := packFrame n g.label j (args.eraseIdx p) k
  let start (slot : OperandSlot) (j : Nat) := app (n.eval slot.sort) [var_ (localName (argName slot.index)),suspend slot.index j]
  let enter := controlRule (n.stem ++ "Focus_" ++ g.label) ctx eval_ (start first 0)
  return enter :: slots.zipIdx.map fun (p,j) =>
    let before := app (n.ret p.sort) [var_ (localName (argName p.index)),suspend p.index j]
    let after := (slots[j+1]?).elim finish (fun q => start q (j+1))
    controlRule (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString j) ctx before after

def constructorCode (n : Layout) (s : Spec) (g : GrammarRule) :
    Except Refusal (List GrammarRule × List RewriteRule) := do
  let slots ← (s.order g.label).mapM (readSlot g)
  return (slots.zipIdx.map (fun (slot,j) => frameCtor n g slot j), controlRules n s g slots)

/-- Old root patterns are the first operand of a control state on each
side; a premise is still evaluated at its own site. -/
def liftedPath : RulePatternSite → List Nat → List Nat
  | .left | .right => (0 :: ·)
  | .premise .. => id

def liftOccurrence (row : MetavariableOccurrence) : MetavariableOccurrence :=
  {row with path := liftedPath row.site row.path}

def liftBindings (k : String) (spec : RuleBindingSpec) : RuleBindingSpec :=
  { dependencies := spec.dependencies ++ [(k,[])], occurrences := spec.occurrences.map liftOccurrence }

def wrapRule (n : Layout) (r : RewriteRule) (index : Nat) (s k : String) : RewriteRule :=
  {r with name := n.stem ++ "Contract_" ++ toString index ++ "_" ++ s
          typeContext := r.typeContext ++ [(k,.base (n.kont s))]
          left := app (n.reduce s) [r.left,var_ k]
          right := app (n.eval s) [r.right,var_ k]
          bindings := r.bindings.map (liftBindings k)}

/-- Use a source identifier that the text grammar can read. The usual spelling
is retained when available. The exceptional spelling is longer than every
name in the rule, including names used only in its binding declaration. -/
def ruleNames (r : RewriteRule) :=
  r.typeContext.map Prod.fst ++ r.left.freeFvarNames ++ r.right.freeFvarNames ++
  r.premises.flatMap (LanguageDef.Source.premiseFvarNames []) ++
  r.bindings.toList.flatMap (fun spec => spec.dependencies.map Prod.fst ++ spec.occurrences.map MetavariableOccurrence.name)

def continuationName (r : RewriteRule) : String :=
  if "continuation" ∈ ruleNames r then
    "continuation" ++ String.ofList (List.replicate (Uniform.CollectionMatching.widest (ruleNames r) + 1) '_')
  else "continuation"

theorem continuationName_fresh (r : RewriteRule) : continuationName r ∉ ruleNames r := by
  unfold continuationName
  split
  · intro h
    have le := Uniform.CollectionMatching.length_le_widest h
    simp at le
  · assumption

/-- The wrapper variable is fresh for its guest rule and for the guest
constructor labels. All original guest variable spellings remain intact. -/
def Layout.wrapperName (n : Layout) (r : RewriteRule) :=
  GeneratedVariableNames.choose n.forbidden (ruleNames r ++ [continuationName r]) (continuationName r)

theorem Layout.wrapperName_fresh (n : Layout) (r : RewriteRule) : n.wrapperName r ∉ ruleNames r := by
  unfold Layout.wrapperName GeneratedVariableNames.choose
  split
  · intro inside
    have le := Uniform.CollectionMatching.length_le_widest
      (List.mem_append_right n.forbidden (List.mem_append_left [continuationName r] inside))
    simp at le
  · exact continuationName_fresh r

def schemaIdentifiers (r : RewriteRule) :=
  ruleNames r ++ LanguageDef.Source.patternBinderNames r.left ++ LanguageDef.Source.patternBinderNames r.right ++
    (r.premises.flatMap LanguageDef.Source.premisePatterns).flatMap LanguageDef.Source.patternBinderNames ++
    r.premises.flatMap LanguageDef.Source.premiseForAllParams

def presentationNames (l : LanguageDef.Source) := l.typeNames ++ l.terms.map GrammarRule.label ++ l.rewrites.map RewriteRule.name

def schemaNames (l : LanguageDef.Source) := l.rewrites.flatMap schemaIdentifiers ++ l.equations.flatMap (fun e => schemaIdentifiers
  ⟨e.name,e.typeContext,e.premises,e.left,e.right,e.bindings⟩)

def namespaceNames (l : LanguageDef.Source) := presentationNames l ++ schemaNames l

def freshStem (names : List String) : String :=
  if names.any (fun s => s.startsWith "Cek") then
    "Cek" ++ String.ofList (List.replicate (Uniform.CollectionMatching.widest names + 1) '_') else "Cek"

private theorem freshStem_separate {names : List String} {x : String} (used : x ∈ names) (suffix : String) :
    x ≠ freshStem names ++ suffix := by
  unfold freshStem
  split
  · intro eq
    have len := congrArg String.length eq
    have bound := Uniform.CollectionMatching.length_le_widest used
    simp only [String.length_append,String.length_ofList,List.length_replicate] at len
    omega
  · rename_i plain
    intro eq
    have pre : x.startsWith "Cek" = true := by rw [eq,String.startsWith_string_iff]; simp
    exact plain (List.any_eq_true.mpr ⟨_,used,pre⟩)

def preferredRegisters (l : LanguageDef.Source) := ["v","continuation"] ++
  l.terms.flatMap (fun g => (List.range g.params.length).map argName) ++ l.rewrites.map continuationName

def forbiddenRegisters (l : LanguageDef.Source) :=
  let labels := l.terms.map GrammarRule.label
  if (preferredRegisters l).any labels.contains then labels else []

/-- Select a constructor namespace disjoint from all existing rule variables.
On unaffected presentations the register directory is empty and the original
source spellings are retained. -/
def layout (l : LanguageDef.Source) : Layout :=
  let preferred := freshStem (presentationNames l)
  let collision := (schemaNames l).any (fun name => name.startsWith preferred)
  Layout.mk (if collision then freshStem (namespaceNames l) else preferred) (forbiddenRegisters l)

theorem layout_stem_fresh (l : LanguageDef.Source) {x : String} (used : x ∈ namespaceNames l) (suffix : String) :
    x ≠ (layout l).stem ++ suffix := by
  unfold layout
  dsimp only
  split
  · exact freshStem_separate used suffix
  · rename_i absent
    rcases List.mem_append.mp used with declared | schema
    · exact freshStem_separate declared suffix
    · intro eq
      have pre : x.startsWith (freshStem (presentationNames l)) = true := by rw [eq,String.startsWith_string_iff]; simp
      exact absent (List.any_eq_true.mpr ⟨_,schema,pre⟩)

/-- The named reader lists occurrences from left to right, then visits
premises, then the right endpoint. Its two new continuation occurrences
have empty argument lists and sit at operand one. -/
def completedBindings (k : String) (spec : RuleBindingSpec) : RuleBindingSpec :=
  let left := fun (row : MetavariableOccurrence) => row.site == .left
  let before := spec.occurrences.takeWhile left
  let after := spec.occurrences.dropWhile left
  let rows := before.map liftOccurrence ++ [⟨k,.left,[1],[]⟩] ++ after.map liftOccurrence ++ [⟨k,.right,[1],[]⟩]
  { liftBindings k spec with occurrences := rows }

/-- In the textual reading the declaration includes all occurrences, even
the new identity uses with empty dependency lists. -/
def contractionRule (n : Layout) (r : RewriteRule) (index : Nat) (s k : String) : RewriteRule :=
  { wrapRule n r index s k with bindings := r.bindings.map (completedBindings k) }

def liftRule (n : Layout) (lang : LanguageDef.Source) (r : RewriteRule) (index : Nat) : Except Refusal (List RewriteRule) := do
  let sorts := (Uniform.WellFormedCheck.ruleSorts lang r).filterMap fun | .base s => some s | _ => none
  if sorts.isEmpty then throw (.unlocatedRule r.name)
  let k := n.wrapperName r
  return sorts.map (fun s => contractionRule n r index s k)

structure Code where
  layout : Layout
  sort : String
  module_ : LanguageDef.ModuleSource.Module

/-- A strategy can hide source occurrences. The surviving wrappers retain
their source indices, multiplicity and order. -/
abbrev RootSelection (l : LanguageDef.Source) := {rs : List (RewriteRule × Nat) // rs.Sublist l.rewrites.zipIdx}

theorem RootSelection.source {l : LanguageDef.Source} (selection : RootSelection l) {r i}
    (member : (r,i) ∈ selection.val) : l.rewrites[i]? = some r :=
  List.mk_mem_zipIdx_iff_getElem?.mp (selection.property.subset member)

theorem RootSelection.strict_ordinals {l : LanguageDef.Source} (selection : RootSelection l) :
    (selection.val.map Prod.snd).Pairwise (· < ·) := by
  apply List.Pairwise.sublist (selection.property.map Prod.snd)
  rw [List.zipIdx_map_snd]
  exact List.pairwise_lt_range' 1 (by decide)

abbrev allRoots (l : LanguageDef.Source) : RootSelection l := ⟨l.rewrites.zipIdx,.refl _⟩

def emitFor (l : LanguageDef.Source) (spec : Spec) (keepGuestRules : Bool)
    (rootRows : RootSelection l := allRoots l) : Except Refusal Code := do
  let n := layout l
  let sorts := l.typeNames
  let parts ← l.terms.mapM (constructorCode n spec)
  let roots ← rootRows.val.mapM fun (r,i) => liftRule n l r i
  let types := l.types ++ (n.state :: sorts.map n.kont).map TypeDecl.plain
  let constructors := l.terms ++ sorts.flatMap (sortCtors n) ++ parts.flatMap Prod.fst
  let controls := parts.flatMap Prod.snd ++ sorts.map (haltRule n) ++ roots.flatten
  let rules := if keepGuestRules then l.rewrites ++ controls else controls
  let theory : LanguageDef.ModuleSource.Theory :=
    ⟨"Evaluation",[],.extend none [.types types,.terms constructors,.equations l.equations,.rewrites rules]⟩
  return ⟨n,n.state,⟨[],n.stem ++ "Evaluator",[theory],some (["Evaluation"],[])⟩⟩

def emit (m : Machine) := emitFor m.language m.spec false

/-- The order table selects plain arguments at named base sorts. The root
of at least one side of each source rewrite locates a base result sort.
Both conditions are on the input grammar and typing of the rule schemata. -/
def BaseSlotsFor (l : LanguageDef.Source) (spec : Spec) : Prop :=
  ∀ g ∈ l.terms, ∀ i ∈ spec.order g.label,
    ∃ name sort, g.params[i]? = some (.simple name (.base sort))

def LocatedRootsFor (l : LanguageDef.Source) : Prop :=
  ∀ r ∈ l.rewrites, ∃ s,
    .base s ∈ (LanguageDef.EquationSortInference.rootSorts l (LanguageDef.SortedRewriting.instanceContext r) r.left).getD [] ∨
    .base s ∈ (LanguageDef.EquationSortInference.rootSorts l (LanguageDef.SortedRewriting.instanceContext r) r.right).getD []

abbrev BaseSlots (m : Machine) := BaseSlotsFor m.language m.spec
abbrev LocatedRoots (m : Machine) := LocatedRootsFor m.language

private theorem mapM_total_iff {A B E : Type} (f : A → Except E B) (xs : List A) :
    (∃ ys, xs.mapM f = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    simp only [List.mapM_cons,List.forall_mem_cons,← ih]
    cases f x <;> cases xs.mapM f <;> simp [bind,Except.bind,pure,Except.pure]

private theorem slot_iff (g : GrammarRule) (i : Nat) :
    (∃ slot, readSlot g i = .ok slot) ↔
      ∃ name sort, g.params[i]? = some (.simple name (.base sort)) := by
  unfold readSlot
  cases g.params[i]? with
  | none => simp
  | some p =>
    cases p with
    | simple name ty => cases ty <;> simp
    | abstractionNamed | multiAbstractionNamed => simp

private theorem constructor_iff (n : Layout) (s : Spec) (g : GrammarRule) :
    (∃ out, constructorCode n s g = .ok out) ↔ ∀ i ∈ s.order g.label,
      ∃ name sort, g.params[i]? = some (.simple name (.base sort)) := by
  simp only [← slot_iff,← mapM_total_iff]
  unfold constructorCode
  cases (s.order g.label).mapM (readSlot g) <;> simp [bind,Except.bind,pure,Except.pure]

private theorem lift_iff (n : Layout) (l : LanguageDef.Source) (r : RewriteRule) (i : Nat) :
    (∃ out, liftRule n l r i = .ok out) ↔ ∃ s, TypeExpr.base s ∈ Uniform.WellFormedCheck.ruleSorts l r := by
  let sorts := (Uniform.WellFormedCheck.ruleSorts l r).filterMap fun | .base s => some s | _ => none
  have membership (s : String) : s ∈ sorts ↔ TypeExpr.base s ∈ Uniform.WellFormedCheck.ruleSorts l r := by
    simp only [sorts,List.mem_filterMap]
    constructor
    · rintro ⟨ty,mem,h⟩
      cases ty <;> simp_all
    · exact fun h => ⟨_,h,rfl⟩
  simp only [← membership]
  unfold liftRule
  change (∃ out, (if sorts.isEmpty then _ else _) = Except.ok out) ↔ ∃ s, s ∈ sorts
  cases sorts with
  | nil => constructor <;> simp [throw,throwThe,MonadExceptOf.throw,bind,Except.bind]
  | cons h t => simp [pure,Except.pure]

/-- The selected control roots retain the indices of their source occurrences.
Raw guest premises still read the complete source language. -/
theorem selected_coverage (l : LanguageDef.Source) (spec : Spec) (guests : Bool) (rs : RootSelection l) :
    (∃ code, emitFor l spec guests rs = .ok code) ↔ BaseSlotsFor l spec ∧
      ∀ p ∈ rs.val, ∃ s, TypeExpr.base s ∈ Uniform.WellFormedCheck.ruleSorts l p.1 := by
  let n := layout l
  have ct : (∃ out, l.terms.mapM (constructorCode n spec) = .ok out) ↔ BaseSlotsFor l spec := by
    simp only [mapM_total_iff,constructor_iff,BaseSlotsFor]
  have rt : (∃ out, rs.val.mapM (fun (r,i) => liftRule n l r i) = .ok out) ↔
      ∀ p ∈ rs.val, ∃ s, TypeExpr.base s ∈ Uniform.WellFormedCheck.ruleSorts l p.1 := by
    simp only [mapM_total_iff,lift_iff]
  rw [← ct,← rt]
  unfold emitFor
  cases a : l.terms.mapM (constructorCode n spec) <;>
    cases b : rs.val.mapM (fun (r,i) => liftRule n l r i) <;>
    simp [← show n = layout l from rfl, a, b, bind,Except.bind,pure,Except.pure]

/-- Exact coverage for emitting typed control-state syntax. Qualification
of that syntax by the ground Transform compiler is a separate operation. -/
theorem emitFor_coverage (l : LanguageDef.Source) (spec : Spec) (guests : Bool) :
    (∃ code, emitFor l spec guests = .ok code) ↔ BaseSlotsFor l spec ∧ LocatedRootsFor l := by
  rw [selected_coverage]
  apply and_congr_right
  intro _
  simp only [LocatedRootsFor,Uniform.WellFormedCheck.ruleSorts,List.mem_eraseDups,List.mem_append]
  constructor
  · intro all r h
    obtain ⟨i,at_⟩ := List.getElem?_of_mem h
    exact all (r,i) (List.mk_mem_zipIdx_iff_getElem?.mpr at_)
  · exact fun h ri inside => h ri.1 (List.fst_mem_of_mem_zipIdx inside)

theorem emission_coverage (m : Machine) :
    (∃ code, emit m = .ok code) ↔ BaseSlots m ∧ LocatedRoots m :=
  emitFor_coverage m.language m.spec false

def Code.compile (c : Code) (supply : List String) :=
  ModuleProgram.compileAt [] c.module_ (.base c.sort) supply

def compile (library : List (String × LanguageDef.ModuleSource.Module)) (module_ : LanguageDef.ModuleSource.Module) (strategy : String) (supply : List String)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) :
    Except Refusal (Σ c : Code, ModuleProgram.Output (.base c.sort)) := do
  let machine ← (deriveModule library module_ strategy policy).mapError .source
  let code ← emit machine
  return ⟨code,← (code.compile supply).mapError .compiler⟩

/-- A successful public call retains the derived machine and the exact code
passed to the Transform compiler. The reverse direction constructs the public
result from successful stages. -/
theorem compile_iff {library : ModuleProgram.Library} {module_ : LanguageDef.ModuleSource.Module}
    {strategy : String} {supply : List String} {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    {c : Code} {out : ModuleProgram.Output (.base c.sort)} :
    compile library module_ strategy supply policy = .ok ⟨c,out⟩ ↔
      (∃ m, deriveModule library module_ strategy policy = .ok m ∧ emit m = .ok c) ∧
        c.compile supply = .ok out := by
  cases d : deriveModule library module_ strategy policy with
  | error reason => simp [compile,d,Except.mapError,bind,Except.bind]
  | ok m =>
    cases e : emit m with
    | error reason => simp [compile,d,e,Except.mapError,bind,Except.bind]
    | ok target =>
      cases f : target.compile supply with
      | error reason =>
        simp only [compile,d,e,f,Except.mapError,bind,Except.bind,Except.ok.injEq,exists_eq_left']
        constructor
        · intro h; cases h
        · rintro ⟨rfl,h⟩
          rw [f] at h
          cases h
      | ok program =>
        constructor
        · intro h
          have eq : (⟨target,program⟩ : Σ c : Code, ModuleProgram.Output (.base c.sort)) = ⟨c,out⟩ := by
            simpa [compile,d,e,f,Except.mapError,bind,Except.bind,pure,Except.pure] using h
          cases eq
          exact ⟨⟨_,rfl,e⟩,f⟩
        · rintro ⟨⟨machine,hm,h⟩,compiled⟩
          obtain rfl := Except.ok.inj hm
          obtain rfl := Except.ok.inj (e.symm.trans h)
          obtain rfl := Except.ok.inj (f.symm.trans compiled)
          simp [compile,d,e,f,Except.mapError,bind,Except.bind,pure,Except.pure]

/-- At the control-state sort the compiled program implements the generated
machine when external rows are well sorted and data queries receive data. -/
theorem emitted_correct {c : Code} {supply : List String} {out : ModuleProgram.Output (.base c.sort)}
    (compiled : c.compile supply = .ok out) (env : RelationEnv) (sorted : out.entry.SortedRows env)
    (data : Uniform.QueryPremises.DataRows env out.entry.language) :
    Uniform.CompiledGSLT.RunsAsSortedGSLT env out.entry.language out.entry.language.eraseBinderMetadata (.base c.sort) supply ∧
      Uniform.EquationRules.compile out.entry.language supply = .ok out.rules :=
  ModuleProgram.correct compiled env sorted data

/-- The selected source, control layout and target qualification are individually
observable at the public entry. Target qualification is checked on the emitted
rows and their inferred relation signatures at the control-state sort. -/
theorem accepted_iff (library : ModuleProgram.Library) (module_ : LanguageDef.ModuleSource.Module)
    (strategy : String) (supply : List String) (policy : LanguageDef.ModuleSource.ApplicationPolicy) :
    (∃ result, compile library module_ strategy supply policy = .ok result) ↔
      ∃ (m : Machine) (c : Code) (entry : ModuleProgram.Entry),
        LanguageDef.ModuleSource.elaborate library module_ policy = .ok m.language ∧ Written strategy m.spec ∧
        emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok entry ∧
        Uniform.CompiledGSLT.checks entry.signatures entry.language.eraseBinderMetadata (.base c.sort) supply = true := by
  constructor
  · rintro ⟨⟨c,out⟩,returned⟩
    obtain ⟨⟨m,derived,emitted⟩,compiled⟩ := compile_iff.mp returned
    obtain ⟨lang,written⟩ := (deriveModule_iff ..).mp derived
    obtain ⟨read,checks,_⟩ := (ModuleProgram.compileAt_iff ..).mp compiled
    exact ⟨m,c,out.entry,lang,written,emitted,read,checks⟩
  · rintro ⟨m,c,entry,lang,written,emitted,read,checks⟩
    obtain ⟨out,compiled⟩ := (ModuleProgram.accepted_iff [] c.module_ (.base c.sort) supply).mpr ⟨entry,read,checks⟩
    exact ⟨_,compile_iff.mpr ⟨⟨m,(deriveModule_iff ..).mpr ⟨lang,written⟩,emitted⟩,compiled⟩⟩

/-- On well-sorted control states a goal is reachable in the generated
presentation exactly when increasing the two exploration budgets eventually
answers yes at every later budget. -/
theorem reach_diagonal {library : ModuleProgram.Library} {module_ : LanguageDef.ModuleSource.Module}
    {strategy : String} {supply : List String} {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    {c : Code} {out : ModuleProgram.Output (.base c.sort)}
    (compiled : compile library module_ strategy supply policy = .ok ⟨c,out⟩)
    (env : RelationEnv) (sorted : out.entry.SortedRows env)
    (data : Uniform.QueryPremises.DataRows env out.entry.language) (bound : List TypeExpr)
    (legal : bound ∈ LanguageDef.SortedRewriting.collectionFreeContexts LanguageDef.WellSorted.FreeTypeContext.empty)
    (s t : LanguageDef.SortedRewriting.ObjectTerm out.entry.language.eraseBinderMetadata bound (.base c.sort)) :
    CompiledObjectRunner.ObjectReaches env out.entry.language.eraseBinderMetadata bound (.base c.sort) s t ↔
      ∃ budget, ∀ n ≥ budget, out.reach env bound s.val t.val n n = .yes :=
  ModuleProgram.reach_diagonal (compile_iff.mp compiled).2 env sorted data bound legal s t

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
