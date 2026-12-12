module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck

/-!
# Compiling scoped patterns

An occurrence of an unknown carries its own operation. It can bind a
value directly, lower it across additional binders, or abstract it at
its written arguments and apply the result at its binding occurrence.
A matcher therefore needs neither a rule nor paths into a source tree.

The object algebra is shared. Templates distinguish instructions from
objects, retain binder labels, and select bag and set members by occurrence.
A vector reads a prefix, in order. The exactness statements compare lists
of assignments, including their order and multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

open Mettapedia.OSLF.MeTTaIL
open Syntax Match RuleBinding
open DeclaredInstantiation (bindingArguments?)

/-- The argument `slot` records operations on unknowns. The same scope
and collection structure serves matching and instantiation. -/
inductive Template (slot : Type) where
  | unknown (operation : slot)
  | bound (index : Nat)
  | node (head : String) (fields : List (Template slot))
  | bind (display : Option String) (body : Template slot)
  | bindMany (arity : Nat) (displays : List String) (body : Template slot)
  | openAt (body argument : Template slot)
  | carrier (kind : CollType) (elements : List (Template slot)) (rest : Option slot)

abbrev Annotate (α : Type) := String → List Nat → Nat → α

variable {α : Type}

mutual
def lowerAt (annotate : Annotate α) (path : List Nat) (depth : Nat) : Pattern → Template α
  | .fvar name => .unknown (annotate name path depth)
  | .bvar i => .bound i
  | .apply label args => .node label (lowerList annotate path depth 0 args)
  | .lambda name body => .bind name (lowerAt annotate (path ++ [0]) (depth + 1) body)
  | .multiLambda n names body => .bindMany n names (lowerAt annotate (path ++ [0]) (depth + n) body)
  | .subst body arg =>
    .openAt (lowerAt annotate (path ++ [0]) (depth + 1) body) (lowerAt annotate (path ++ [1]) depth arg)
  | .collection kind values rest =>
    .carrier kind (lowerList annotate path depth 0 values)
      (rest.map fun name => annotate name (path ++ [values.length]) depth)
termination_by structural p => p

def lowerList (annotate : Annotate α) (path : List Nat) (depth i : Nat) : List Pattern → List (Template α)
  | [] => []
  | first :: rest =>
    lowerAt annotate (path ++ [i]) depth first :: lowerList annotate path depth (i + 1) rest
termination_by structural ps => ps
end

@[simp] theorem lowerList_length (annotate : Annotate α) (path : List Nat) (depth i : Nat) (ps : List Pattern) :
    (lowerList annotate path depth i ps).length = ps.length := by
  induction ps generalizing i <;> simp_all [lowerList]

inductive Capture where
  | direct
  | lower (count : Nat)
  | apply (domains : List TypeExpr) (here : Nat) (arguments : List Pattern)
      (there : Nat) (parameters : List Pattern)
  | impossible

structure Port where
  name : String
  action : Capture

def Capture.read : Capture → Pattern → Option Pattern
  | .direct, value => some value
  | .lower count, value => Substitution.lowerBVars? 0 count value
  | .apply domains here args there params, value => do
    let body ← recoverValue? domains (value.looseBVarRange - here) here args value
    instantiateValue? body body.ambient there params
  | .impossible, _ => none

def Port.accept (port : Port) (value : Pattern) : List Bindings :=
  ((port.action.read value).map fun read => [(port.name, read)]).toList

/-- Compute all addresses and the two spines once, at lowering time. -/
def capture (r : RewriteRule) (name : String) (path : List Nat) (depth : Nat) : Port :=
  let first := (captureDepth name 0 r.left).getD 0
  let action := match r.bindings with
    | none => if first ≤ depth then Capture.lower (depth - first) else .impossible
    | some spec =>
      match dependencies? spec name, arguments? r spec name .left path, bindingArguments? r spec first name with
      | some domains, some args, some params => .apply domains depth args first params
      | _, _, _ => .impossible
  ⟨name, action⟩

def input (r : RewriteRule) : Template Port := lowerAt (capture r) [] 0 r.left

def outputPattern (p : Pattern) : Template Port :=
  lowerAt (fun name _ _ => ⟨name, .direct⟩) [] 0 p

/-- A join tries every candidate on the right, under each answer on
the left. The later readings must agree with the earlier ones. -/
def join (left right : List Bindings) : List Bindings :=
  left.flatMap fun bs => right.filterMap (mergeBindings bs)

mutual
def run : Template Port → Pattern → List Bindings
  | .unknown port, value => port.accept value
  | .bound i, .bvar j => if i == j then [[]] else []
  | .node c fields, .apply d values =>
    if c == d && fields.length == values.length then ordered fields values else []
  | .bind _ code, .lambda _ value => run code value
  | .bindMany n _ code, .multiLambda k _ value => if n == k then run code value else []
  | .openAt body arg, .subst left right => join (run body left) (run arg right)
  | .carrier kind code rest, .collection actual values _ =>
    if kind == actual then
      if kind == .vec then
        match rest with
        | none => ordered code values
        | some port => (ordered code (values.take code.length)).filterMap fun known => do
            let suffix ← port.action.read (.collection .vec (values.drop code.length) none)
            mergeBindings known [(port.name, suffix)]
      else unordered kind rest code values
    else []
  | _, _ => []
termination_by structural code _ => code

def ordered : List (Template Port) → List Pattern → List Bindings
  | [], [] => [[]]
  | p :: ps, v :: vs => join (run p v) (ordered ps vs)
  | _, _ => []
termination_by structural ps _ => ps

def unordered (kind : CollType) (rest : Option Port) : List (Template Port) → List Pattern → List Bindings
  | [], values =>
    match rest with
    | none => if values.isEmpty then [[]] else []
    | some port => port.accept (.collection kind values none)
  | p :: ps, values =>
    values.zipIdx.flatMap fun (v, i) => join (run p v) (unordered kind rest ps (values.eraseIdx i))
termination_by structural ps _ => ps
end

theorem capture_read (r : RewriteRule) (name : String) (path : List Nat) (depth : Nat) (t : Pattern) :
    (capture r name path depth).action.read t = ReferenceStep.ruleReading r name path depth t := by
  unfold capture ReferenceStep.ruleReading
  cases r.bindings with
  | none =>
    simp only [ReferenceStep.captureReading]
    split <;> rfl
  | some spec =>
    simp only [ReferenceStep.declaredReading]
    cases dependencies? spec name <;> cases arguments? r spec name .left path <;>
      cases bindingArguments? r spec ((captureDepth name 0 r.left).getD 0) name <;>
      simp [Capture.read, Option.bind_eq_bind]

section Simulation

variable (port : Annotate Port) (read : OccurrenceReading)
  (named : ∀ x path depth, (port x path depth).name = x)
  (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)

include named correct in
theorem accept_eq (x : String) (path : List Nat) (depth : Nat) (value : Pattern) :
    (port x path depth).accept value = readBinding read x path depth value := by
  simp only [Port.accept, named, correct, readBinding]

mutual
theorem run_lower
    (named : ∀ x path depth, (port x path depth).name = x)
    (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)
    (path : List Nat) (depth : Nat) : ∀ (source value : Pattern),
    run (lowerAt port path depth source) value = matchPatternReading (· == ·) read path depth source value
  | .fvar name, value => by
    exact accept_eq port read named correct name path depth value
  | .bvar _, value => by cases value <;> rfl
  | .apply label fields, value => by
    cases value <;> simp only [lowerAt, run, matchPatternReading, lowerList_length]
    split
    · exact ordered_lower named correct path depth 0 fields _
    · rfl
  | .lambda _ body, value => by
    cases value <;> simp only [lowerAt, run, matchPatternReading]
    exact run_lower named correct _ _ body _
  | .multiLambda _ _ body, value => by
    cases value <;> simp only [lowerAt, run, matchPatternReading]
    split
    · exact run_lower named correct _ _ body _
    · rfl
  | .subst body arg, value => by
    cases value <;> simp only [lowerAt, run, matchPatternReading]
    rw [run_lower named correct _ _ body, run_lower named correct _ _ arg]
    rfl
  | .collection kind ps rest, value => by
    cases value <;> simp only [lowerAt, run, matchPatternReading, lowerList_length]
    split
    · split
      · cases rest <;>
          simp only [Option.map_none, Option.map_some, ordered_lower named correct path depth 0 ps,
            named, correct, mergeBindingsWith_beq, Option.bind_eq_bind]
      · simpa only [Nat.zero_add] using unordered_lower named correct path depth 0 ps rest kind _
    · rfl
termination_by structural source _ => source

theorem ordered_lower
    (named : ∀ x path depth, (port x path depth).name = x)
    (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)
    (path : List Nat) (depth i : Nat) : ∀ (ps values : List Pattern),
    ordered (lowerList port path depth i ps) values =
      matchArgsReading (· == ·) read path depth i ps values
  | [], values => by cases values <;> rfl
  | p :: ps, values => by
    cases values <;> simp only [lowerList, ordered, matchArgsReading]
    rw [run_lower named correct _ _ p, ordered_lower named correct path depth (i + 1) ps]
    rfl
termination_by structural ps _ => ps

theorem unordered_lower
    (named : ∀ x path depth, (port x path depth).name = x)
    (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)
    (path : List Nat) (depth i : Nat) :
    ∀ (ps : List Pattern) (rest : Option String) (kind : CollType) (values : List Pattern),
    unordered kind (rest.map fun x => port x (path ++ [i + ps.length]) depth)
        (lowerList port path depth i ps) values =
      matchBagReading (· == ·) read path depth i ps rest kind values
  | [], rest, kind, values => by
    cases rest with
    | none => rfl
    | some name => exact accept_eq port read named correct name _ _ _
  | p :: ps, rest, kind, values => by
    simp only [lowerList, unordered, matchBagReading, List.length_cons]
    rw [show i + (ps.length + 1) = i + 1 + ps.length by omega]
    apply List.flatMap_congr
    rintro ⟨value, j⟩ _
    rw [run_lower named correct _ _ p,
      unordered_lower named correct path depth (i + 1) ps]
    rfl
termination_by structural ps _ _ _ => ps
end

end Simulation

/-- All input matches, including each choice of a collection occurrence. -/
theorem input_exact (r : RewriteRule) (value : Pattern) :
    run (input r) value = ReferenceStep.matchRule r value :=
  run_lower (capture r) (ReferenceStep.ruleReading r) (fun _ _ _ => rfl) (capture_read r) [] 0 _ _

/-- A returned value is matched against the output pattern, with its
bindings merged into the caller only afterwards. -/
theorem output_exact (p value : Pattern) :
    run (outputPattern p) value = matchPattern p value :=
  (run_lower (fun name _ _ => ⟨name, .direct⟩) identityReading (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) [] 0 p value).trans (matchPatternReading_identity _ _ _ _)

#print axioms input_exact
#print axioms output_exact

/-! ## Instantiating a compiled template -/

open Substitution (instantiateBVar liftBVars lowerBVars?)

/-- Operations for ordinary occurrences and for the rest of a carrier. -/
structure Writer (α : Type) where
  value : α → Option Pattern
  rest : CollType → α → Option (List Pattern × Option String)

def Writer.suffix (w : Writer α) (kind : CollType) : Option α → Option (List Pattern × Option String)
  | none => some ([], none)
  | some slot => w.rest kind slot

mutual
def build (w : Writer α) : Template α → Option Pattern
  | .unknown slot => w.value slot
  | .bound i => some (.bvar i)
  | .node c fields => (buildList w fields).map (.apply c)
  | .bind name body => (build w body).map (.lambda name)
  | .bindMany arity names body => (build w body).map (.multiLambda arity names)
  | .openAt body argument => do
    let arg ← build w argument
    let bound ← build w body
    return instantiateBVar arg bound
  | .carrier kind fields rest => do
    let items ← buildList w fields
    let extra ← w.suffix kind rest
    return .collection kind (items ++ extra.1) extra.2
termination_by structural code => code

def buildList (w : Writer α) : List (Template α) → Option (List Pattern)
  | [] => some []
  | first :: rest => (build w first).bind fun head => (buildList w rest).map (head :: ·)
termination_by structural fields => fields
end

/-- Decide the change of scope at compilation, leaving only the action
on the value to the interpreter. -/
inductive Movement where
  | same
  | raise (amount : Nat)
  | lower (amount : Nat)

def displacement (source : Option Nat) (dest : Nat) : Movement :=
  match source with
  | none => .same
  | some start => if start ≤ dest then .raise (dest - start) else .lower (start - dest)

def Movement.act : Movement → Pattern → Option Pattern
  | .same, p => some p
  | .raise n, p => some (liftBVars 0 n p)
  | .lower n, p => lowerBVars? 0 n p

structure Use where
  name : String
  movement : Movement

def moved (sites : Pattern) : Annotate Use :=
  fun name _ depth => ⟨name, displacement (captureDepth name 0 sites) depth⟩

def useBindings (bs : Bindings) : Writer Use where
  value slot :=
    match bs.find? (·.1 == slot.name) with
    | none => some (.fvar slot.name)
    | some (_, value) => slot.movement.act value
  rest kind slot :=
    match bs.find? (·.1 == slot.name) with
    | some (_, .collection actual values none) =>
      if actual == kind then
        (values.mapM slot.movement.act).map fun pieces => (pieces, none)
      else some ([], some slot.name)
    | _ => some ([], some slot.name)

theorem displacement_act (start target : Nat) :
    (displacement (some start) target).act = ReferenceStep.moveBVars start target := by
  funext p
  simp only [displacement, ReferenceStep.moveBVars]
  split <;> rfl

theorem unchanged (values : List Pattern) : values.mapM Movement.same.act = some values := by
  induction values with
  | nil => rfl
  | cons first tail ih => simp [List.mapM_cons, ih, Movement.act]

theorem suffix_moved (sites : Pattern) (bs : Bindings) (path : List Nat) (depth : Nat)
    (kind : CollType) (rest : Option String) :
    (useBindings bs).suffix kind (rest.map fun x => moved sites x path depth) =
      ReferenceStep.restSpliceMoved? sites bs depth kind rest := by
  cases rest with
  | none => rfl
  | some name =>
    simp only [Writer.suffix, Option.map_some, useBindings, moved, ReferenceStep.restSpliceMoved?]
    cases bs.find? (·.1 == name) with
    | none => rfl
    | some binding =>
      obtain ⟨key, value⟩ := binding
      cases value <;> try rfl
      rename_i actual values tail
      cases tail <;> try rfl
      cases captureDepth name 0 sites with
      | none => simp [displacement, unchanged]
      | some start => simp only [displacement_act]

mutual
theorem build_moved (sites : Pattern) (bs : Bindings) (path : List Nat) (depth : Nat) : ∀ p : Pattern,
    build (useBindings bs) (lowerAt (moved sites) path depth p) =
      ReferenceStep.applyBindingsMoved? sites bs depth p
  | .fvar name => by
    simp only [lowerAt, build, useBindings, moved, ReferenceStep.applyBindingsMoved?]
    cases bs.find? (·.1 == name) with
    | none => rfl
    | some binding =>
      obtain ⟨key, value⟩ := binding
      cases captureDepth name 0 sites with
      | none => rfl
      | some start => simp only [displacement_act]
  | .bvar _ => rfl
  | .apply _ fields => by
    simp only [lowerAt, build, ReferenceStep.applyBindingsMoved?, buildList_moved sites bs _ _ _ fields]
  | .lambda _ body => by
    simp only [lowerAt, build, ReferenceStep.applyBindingsMoved?, build_moved sites bs _ _ body]
  | .multiLambda _ _ body => by
    simp only [lowerAt, build, ReferenceStep.applyBindingsMoved?, build_moved sites bs _ _ body]
  | .subst body value => by
    simp only [lowerAt, build, ReferenceStep.applyBindingsMoved?, build_moved sites bs _ _ body,
      build_moved sites bs _ _ value, Option.bind_eq_bind]
    cases ReferenceStep.applyBindingsMoved? sites bs depth value <;>
      cases ReferenceStep.applyBindingsMoved? sites bs (depth + 1) body <;> rfl
  | .collection kind fields rest => by
    simp only [lowerAt, build, ReferenceStep.applyBindingsMoved?, buildList_moved sites bs _ _ _ fields,
      suffix_moved, Option.bind_eq_bind]
    cases ReferenceStep.applyBindingsMovedList? sites bs depth fields <;>
      cases ReferenceStep.restSpliceMoved? sites bs depth kind rest <;> rfl
termination_by structural p => p

theorem buildList_moved (sites : Pattern) (bs : Bindings) (path : List Nat) (depth i : Nat) :
    ∀ ps : List Pattern,
    buildList (useBindings bs) (lowerList (moved sites) path depth i ps) =
      ReferenceStep.applyBindingsMovedList? sites bs depth ps
  | [] => rfl
  | first :: rest => by
    simp only [lowerList, buildList, ReferenceStep.applyBindingsMovedList?, build_moved sites bs _ _ first,
      buildList_moved sites bs path depth (i + 1) rest]
termination_by structural ps => ps
end

#print axioms build_moved

/-! ## Declared argument spines -/

open DeclaredInstantiation (assignment contextualValue? lookup_assignment)
open ScopedRuleMatching (instantiateWith? instantiateArgsWith?)

/-- Both spines are fixed by the declaration. Only the ambient support
of the actual bindings remains to be computed at run time. -/
structure Application where
  name : String
  source : Nat
  target : Nat
  domains : Option (List TypeExpr)
  parameters : Option (List Pattern)
  arguments : Option (List Pattern)

def application (r : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) : Annotate Application :=
  fun name path depth =>
    let first := (captureDepth name 0 sites).getD 0
    ⟨name, first, depth, dependencies? spec name, bindingArguments? r spec first name,
      arguments? r spec name .right path⟩

def Application.close (op : Application) (ambient : Nat) (value : Pattern) : Option ContextualValue :=
  let reach := value.looseBVarRange - op.source
  if reach ≤ ambient then do
    let domains ← op.domains
    let params ← op.parameters
    let body ← recoverValue? domains reach op.source params value
    return { body with ambient := ambient }
  else none

def Application.resolve (op : Application) (ambient : Nat) (bs : Bindings) : Option Pattern := do
  let body ← (bs.find? (·.1 == op.name)).bind fun entry => op.close ambient entry.2
  let args ← op.arguments
  instantiateValue? body ambient op.target args

def useValues (resolve : α → Option Pattern) : Writer α where
  value := resolve
  rest kind op := do
    match ← resolve op with
    | .collection actual values none => if actual == kind then some (values, none) else none
    | _ => none

def useApplications (ambient : Nat) (bs : Bindings) : Writer Application :=
  useValues (fun op => op.resolve ambient bs)

section Instantiation

variable (r : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : Nat) (bs : Bindings)

theorem resolve_exact (name : String) (path : List Nat) (depth : Nat) :
    (application r spec sites name path depth).resolve ambient bs = (do
      let value ← ScopedRuleMatching.lookup (assignment r spec sites ambient bs) name
      let args ← arguments? r spec name .right path
      instantiateValue? value ambient depth args) := by
  rw [lookup_assignment]
  rfl

variable (annotate : Annotate α) (resolve : α → Option Pattern)
  (values : ScopedRuleMatching.Assignment)

mutual
theorem build_resolved (correct : ∀ name path depth,
    resolve (annotate name path depth) = (do
      let value ← ScopedRuleMatching.lookup values name
      let args ← arguments? r spec name .right path
      instantiateValue? value ambient depth args)) (path : List Nat) (depth : Nat) : ∀ p : Pattern,
    build (useValues resolve) (lowerAt annotate path depth p) =
      instantiateWith? instantiateBVar r spec ambient .right path depth values p
  | .fvar name => by
    rw [lowerAt, build, instantiateWith?]
    exact correct name path depth
  | .bvar _ => rfl
  | .apply _ fields => by
    simp only [lowerAt, build, instantiateWith?, buildList_resolved correct _ _ _ fields,
      Option.bind_eq_bind, Option.map_eq_bind, Function.comp_def]
  | .lambda _ body => by
    simp only [lowerAt, build, instantiateWith?, build_resolved correct _ _ body,
      Option.bind_eq_bind, Option.map_eq_bind, Function.comp_def]
  | .multiLambda _ _ body => by
    simp only [lowerAt, build, instantiateWith?, build_resolved correct _ _ body,
      Option.bind_eq_bind, Option.map_eq_bind, Function.comp_def]
  | .subst body value => by
    simp only [lowerAt, build, instantiateWith?, build_resolved correct _ _ body,
      build_resolved correct _ _ value, Option.bind_eq_bind]
    cases instantiateWith? instantiateBVar r spec ambient .right (path ++ [1]) depth
       values value <;>
      cases instantiateWith? instantiateBVar r spec ambient .right (path ++ [0]) (depth + 1)
        values body <;> rfl
  | .collection kind fields rest => by
    simp only [lowerAt, build, instantiateWith?, buildList_resolved correct _ _ _ fields,
      Option.bind_eq_bind]
    congr 1
    funext explicit
    cases rest with
    | none => simp [Writer.suffix]
    | some name =>
      simp only [Option.map_some, Writer.suffix, useValues, correct,
        Option.bind_eq_bind, Option.bind_assoc]
      congr 1
      funext value
      congr 1
      funext args
      congr 1
      funext result
      cases result <;> try rfl
      rename_i actual values rest
      cases rest <;> try rfl
      cases h : (actual == kind) <;> simp [h]
termination_by structural p => p

theorem buildList_resolved (correct : ∀ name path depth,
    resolve (annotate name path depth) = (do
      let value ← ScopedRuleMatching.lookup values name
      let args ← arguments? r spec name .right path
      instantiateValue? value ambient depth args)) (path : List Nat) (depth i : Nat) : ∀ ps : List Pattern,
    buildList (useValues resolve) (lowerList annotate path depth i ps) =
      instantiateArgsWith? instantiateBVar r spec ambient .right path depth
        values i ps
  | [] => rfl
  | first :: rest => by
    simp only [lowerList, buildList, instantiateArgsWith?, build_resolved correct _ _ first,
      buildList_resolved correct path depth (i + 1) rest,
      Option.bind_eq_bind, Option.map_eq_bind, Function.comp_def]
termination_by structural ps => ps
end

theorem build_declared (path : List Nat) (depth : Nat) (p : Pattern) :
    build (useApplications ambient bs) (lowerAt (application r spec sites) path depth p) =
      instantiateWith? instantiateBVar r spec ambient .right path depth (assignment r spec sites ambient bs) p :=
  build_resolved r spec ambient (application r spec sites) (fun op => op.resolve ambient bs)
    (assignment r spec sites ambient bs) (resolve_exact r spec sites ambient bs) path depth p

end Instantiation

/-- The ambient support is determined by the binding depths, so the
source pattern need not travel with the compiled right side. -/
def depths (sites : Pattern) : List (String × Nat) :=
  sites.freeFvarNames.map fun name => (name, (captureDepth name 0 sites).getD 0)

def support (table : List (String × Nat)) (bs : Bindings) : Nat :=
  bs.foldr (fun entry n => max (entry.2.looseBVarRange - (table.lookup entry.1).getD 0) n) 0

theorem depth_at (sites : Pattern) (name : String) :
    ((depths sites).lookup name).getD 0 = (captureDepth name 0 sites).getD 0 := by
  have lookup (xs : List String) :
      ((xs.map fun key => (key, (captureDepth key 0 sites).getD 0)).lookup name).getD 0 =
        if name ∈ xs then (captureDepth name 0 sites).getD 0 else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases h : name = x
      · subst x
        simp
      · simp [List.lookup, h, beq_eq_false_iff_ne.mpr h, ih]
  unfold depths
  rw [lookup]
  split
  · rfl
  · rename_i absent
    have nowhere : DeclaredInstantiation.firstOccurrence? name sites = none := by
      cases h : DeclaredInstantiation.firstOccurrence? name sites with
      | none => rfl
      | some p =>
        exact False.elim (absent
          (LanguageDef.DeclaredSchemaTypingCheck.mem_freeFvarNames_of_firstOccurrence? name sites h))
    rw [DeclaredInstantiation.captureDepth_of_firstOccurrence?_none name _ _ nowhere]
    rfl

theorem support_exact (sites : Pattern) (bs : Bindings) :
    support (depths sites) bs = DeclaredInstantiation.support sites bs := by
  unfold support DeclaredInstantiation.support
  simp only [depth_at]

/-- Every rule has a single output template. Movement is enough for the
capture convention. Other declarations apply contextual values. -/
inductive Result where
  | move (template : Template Use)
  | apply (table : List (String × Nat)) (template : Template Application)

def rhs (r : RewriteRule) : Result :=
  let sites := ReferenceStep.captureSites r
  let simple := Result.move (lowerAt (moved sites) [] 0 r.right)
  match r.bindings with
  | none => simple
  | some spec =>
    if ReferenceStep.readsByCapture r then simple
    else .apply (depths sites) (lowerAt (application r spec sites) [] 0 r.right)

def emit (code : Result) (bs : Bindings) : Option Pattern :=
  match code with
  | .move template => build (useBindings bs) template
  | .apply table template => build (useApplications (support table bs) bs) template

open ReferenceStep (captureSites readsByCapture)

theorem emit_exact (r : RewriteRule) (bs : Bindings) :
    emit (rhs r) bs = ReferenceStep.ruleReduct? r bs := by
  cases decl : r.bindings with
  | none =>
    rw [ReferenceStep.ruleReduct?_of_undeclared_moved decl]
    simp only [rhs, decl, emit, build_moved]
  | some spec =>
    by_cases ordinary : readsByCapture r = true
    · rw [ReferenceStep.ruleReduct?_of_readsByCapture ordinary]
      simp only [rhs, decl, ordinary, ite_true, emit, build_moved]
      exact ReferenceStep.applyBindingsMoved?_of_keepsCaptures
        (ReferenceStep.keepsCaptures_of_readsByCapture ordinary) bs
    · simp only [rhs, decl, ordinary, Bool.false_eq_true, ite_false, emit, support_exact, build_declared,
        ReferenceStep.ruleReduct?]
      rfl

#print axioms emit_exact

/-! ## Examples at the pattern boundary -/

namespace Examples

def swap : RewriteRule where
  name := "exchange"
  typeContext := [("F", .base "Term")]
  premises := []
  left := .multiLambda 2 ["x", "y"] (.fvar "F")
  right := .multiLambda 2 ["u", "v"] (.fvar "F")
  bindings := some {
    dependencies := [("F", [.base "Term", .base "Term"])]
    occurrences := [⟨"F", .left, [0], [.bvar 1, .bvar 0]⟩,
                    ⟨"F", .right, [0], [.bvar 0, .bvar 1]⟩] }

/-- Reverse just the two local parameters. The outer reference stays put. -/
theorem exchange :
    (run (input swap) (.multiLambda 2 ["a", "b"] (.apply "pair" [.bvar 1, .bvar 2]))).filterMap
        (emit (rhs swap)) =
      [.multiLambda 2 ["u", "v"] (.apply "pair" [.bvar 0, .bvar 2])] := by
  decide +kernel

def dropBinder : RewriteRule where
  name := "drop"
  typeContext := [("X", .base "Term")]
  premises := []
  left := .lambda (some "x") (.fvar "X")
  right := .fvar "X"

/-- Removing a binder must not turn its variable into a reference to a
surrounding binder. An actual outer variable moves down one level. -/
theorem drop_open :
    emit (rhs dropBinder) [("X", .bvar 0)] = none ∧
    emit (rhs dropBinder) [("X", .bvar 1)] = some (.bvar 0) := by
  decide +kernel

end Examples

#print axioms Examples.exchange
#print axioms Examples.drop_open

/-! ## Relation outputs -/

/-- A top-level slot already bound is a value. In particular any free
variables inside it belong to the value itself. -/
inductive Field where
  | slot (name : String)
  | shape (template : Template Port)

def field : Pattern → Field
  | .fvar name => .slot name
  | p => .shape (outputPattern p)

def Field.matchesAt (current : Bindings) (value : Pattern) : Field → List Bindings
  | .slot name =>
    match current.lookup name with
    | some known => if known = value then [[]] else []
    | none => [[(name, value)]]
  | .shape template => run template value

def tuple (current : Bindings) : List Field → List Pattern → List Bindings
  | [], [] => [[]]
  | arg :: args, value :: values =>
    (arg.matchesAt current value).flatMap fun first =>
      match mergeBindings current first with
      | none => []
      | some extended => (tuple extended args values).filterMap fun later => mergeBindings first later
  | _, _ => []

theorem field_exact (current : Bindings) (arg value : Pattern) :
    (field arg).matchesAt current value = Engine.matchRelationArgument current arg value := by
  cases arg <;> simp only [field, Field.matchesAt, Engine.matchRelationArgument, output_exact]
  rename_i name
  cases current.lookup name <;> rfl

theorem tuple_exact (current : Bindings) (args values : List Pattern) :
    tuple current (args.map field) values = Engine.matchRelationArgs current args values := by
  induction args generalizing current values with
  | nil => cases values <;> simp [tuple, Engine.matchRelationArgs]
  | cons first tail ih =>
    cases values <;> simp only [List.map_cons, tuple, Engine.matchRelationArgs, field_exact, ih]
    apply List.flatMap_congr
    intro found _
    cases mergeBindings current found <;> rfl

#print axioms tuple_exact

end Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
