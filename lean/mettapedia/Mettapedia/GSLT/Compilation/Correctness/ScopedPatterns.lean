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

/- Specializing the holes of a template leaves its syntax, scope
and occurrence order intact. -/
mutual
def Template.map {β : Type} (f : α → β) : Template α → Template β
  | .unknown x => .unknown (f x)
  | .bound i => .bound i
  | .node c ts => .node c (mapList f ts)
  | .bind hint t => .bind hint (t.map f)
  | .bindMany n hints t => .bindMany n hints (t.map f)
  | .openAt t u => .openAt (t.map f) (u.map f)
  | .carrier k ts rest => .carrier k (mapList f ts) (rest.map f)
termination_by structural t => t

def Template.mapList {β : Type} (f : α → β) : List (Template α) → List (Template β)
  | [] => []
  | t::ts => t.map f :: mapList f ts
termination_by structural ts => ts
end

section Map

variable {β : Type} (f : α → β) (g : Annotate α)

mutual
theorem lower_map (path : List Nat) (d : Nat) : ∀ p : Pattern,
    (lowerAt g path d p).map f = lowerAt (fun x q i => f (g x q i)) path d p
  | .fvar _ | .bvar _ => rfl
  | .apply _ args => by simp only [lowerAt, Template.map, list_map_lower path d 0 args]
  | .lambda _ t => by simp only [lowerAt, Template.map, lower_map _ _ t]
  | .multiLambda _ _ t => by simp only [lowerAt, Template.map, lower_map _ _ t]
  | .subst t u => by simp only [lowerAt, Template.map, lower_map _ _ t,lower_map _ _ u]
  | .collection _ args rest => by
    cases rest <;> simp only [lowerAt, Template.map, list_map_lower path d 0 args,Option.map_none, Option.map_some]
termination_by structural p => p

theorem list_map_lower (path : List Nat) (d i : Nat) : ∀ ps : List Pattern,
    Template.mapList f (lowerList g path d i ps) =
      lowerList (fun x q i => f (g x q i)) path d i ps
  | [] => rfl
  | x :: xs => by simp only [lowerList,Template.mapList,lower_map _ _ x,list_map_lower path d (i+1) xs]
termination_by structural ps => ps
end

end Map

inductive Capture where
  | direct
  | lower (count : Nat)
  | raise (count : Nat)
  | apply (domains : List TypeExpr) (here : Nat) (arguments : List Pattern)
      (there : Nat) (parameters : List Pattern) (outer : Nat)
  | verify (expected : Option Pattern) (held : Pattern)
  | impossible

structure Port where
  name : String
  action : Capture

def Capture.read : Capture → Pattern → Option Pattern
  | .direct, value => some value
  | .lower count, value => Substitution.lowerBVars? 0 count value
  | .raise count, value => some (Substitution.liftBVars 0 count value)
  | .apply domains here args there params outer, value => do
    let body ← recoverValue? domains (max outer (value.looseBVarRange - here)) here args value
    instantiateValue? body body.ambient there params
  | .verify expected held, value => do
    let required ← expected
    if ReferenceStep.Frame.agrees required value then some held else none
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
      | some domains, some args, some params => .apply domains depth args first params 0
      | _, _, _ => .impossible
  ⟨name, action⟩

/-- A matcher remembers the equality used for repeated captures.
This applies both inside a pattern and when a return rejoins its caller. -/
structure Matcher where
  mode : ReferenceStep.Inputs
  pattern : Template Port

/-- Each implicit occurrence is read in the context of its binding.
The offset depends on the port and its enclosing binders alone. -/
def backTo (sites : Pattern) : Annotate Port :=
  fun name _ depth =>
    let dest := (captureDepth name 0 sites).getD 0
    ⟨name, if depth ≤ dest then .raise (dest - depth) else .lower (depth - dest)⟩

theorem backTo_read (s : Pattern) (x : String) (path : List Nat) (d : Nat) (v : Pattern) :
    (backTo s x path d).action.read v = ReferenceStep.Inputs.atBinding s x path d v := by
  simp only [backTo, ReferenceStep.Inputs.atBinding, ReferenceStep.moveBVars]
  split <;> rfl

def leftSlot (mode : ReferenceStep.Inputs) (r : RewriteRule) : Annotate Port :=
  match mode,r.bindings with
  | .schematic, none => backTo r.left
  | .schematic, some b => fun x path d =>
      if implicitCapture r b x then backTo r.left x path d else capture r x path d
  | .literal,_ => capture r

theorem leftSlot_name (mode : ReferenceStep.Inputs) (r : RewriteRule)
    (x : String) (path : List Nat) (d : Nat) :
    (leftSlot mode r x path d).name = x := by
  cases mode <;> cases h : r.bindings <;> simp only [leftSlot,h] <;> try rfl
  split <;> rfl

def entry (mode : ReferenceStep.Inputs) (r : RewriteRule) : Matcher :=
  ⟨mode,lowerAt (leftSlot mode r) [] 0 r.left⟩

abbrev input := entry .literal

def outputPattern (p : Pattern) : Matcher :=
  ⟨.literal,lowerAt (fun name _ _ => ⟨name, .direct⟩) [] 0 p⟩

/-- A join tries every candidate on the right, under each answer on
the left. The later readings must agree with the earlier ones. -/
def join (same : Pattern → Pattern → Bool) (left right : List Bindings) : List Bindings :=
  left.flatMap fun bs => right.filterMap (mergeBindingsWith same bs)

mutual
def runWith (same : Pattern → Pattern → Bool) : Template Port → Pattern → List Bindings
  | .unknown port, value => port.accept value
  | .bound i, .bvar j => if i == j then [[]] else []
  | .node c fields, .apply d values =>
    if c == d && fields.length == values.length then ordered same fields values else []
  | .bind _ code, .lambda _ value => runWith same code value
  | .bindMany n _ code, .multiLambda k _ value => if n == k then runWith same code value else []
  | .openAt body arg, .subst left right => join same (runWith same body left) (runWith same arg right)
  | .carrier kind code rest, .collection actual values _ =>
    if kind == actual then
      if kind == .vec then
        match rest with
        | none => ordered same code values
        | some port => (ordered same code (values.take code.length)).filterMap fun known => do
            let suffix ← port.action.read (.collection .vec (values.drop code.length) none)
            mergeBindingsWith same known [(port.name, suffix)]
      else unordered same kind rest code values
    else []
  | _, _ => []
termination_by structural code _ => code

def ordered (same : Pattern → Pattern → Bool) : List (Template Port) → List Pattern → List Bindings
  | [], [] => [[]]
  | p :: ps, v :: vs => join same (runWith same p v) (ordered same ps vs)
  | _, _ => []
termination_by structural ps _ => ps

def unordered (same : Pattern → Pattern → Bool) (kind : CollType) (rest : Option Port) : List (Template Port) → List Pattern → List Bindings
  | [], values =>
    match rest with
    | none => if values.isEmpty then [[]] else []
    | some port => port.accept (.collection kind values none)
  | p :: ps, values =>
    values.zipIdx.flatMap fun (v, i) => join same (runWith same p v) (unordered same kind rest ps (values.eraseIdx i))
termination_by structural ps _ => ps
end

abbrev run (m : Matcher) := runWith m.mode.equality m.pattern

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

theorem leftSlot_read (mode : ReferenceStep.Inputs) (r : RewriteRule)
    (x : String) (path : List Nat) (d : Nat) (t : Pattern) :
    (leftSlot mode r x path d).action.read t = mode.leftValue r x path d t := by
  cases mode <;> cases h : r.bindings <;> simp only [leftSlot,ReferenceStep.Inputs.leftValue,h]
  · exact capture_read ..
  · exact capture_read ..
  · exact backTo_read ..
  · split
    · exact backTo_read ..
    · exact capture_read ..

section Simulation

variable (port : Annotate Port) (read : OccurrenceReading)
  (named : ∀ x path depth, (port x path depth).name = x)
  (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)

include named correct in
theorem accept_eq (x : String) (path : List Nat) (depth : Nat) (value : Pattern) :
    (port x path depth).accept value = readBinding read x path depth value := by
  simp only [Port.accept, named, correct, readBinding]

mutual
theorem runWith_lower (same : Pattern → Pattern → Bool)
    (named : ∀ x path depth, (port x path depth).name = x)
    (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)
    (path : List Nat) (depth : Nat) : ∀ (source value : Pattern),
    runWith same (lowerAt port path depth source) value = matchPatternReading same read path depth source value
  | .fvar name, value => by
    exact accept_eq port read named correct name path depth value
  | .bvar _, value => by cases value <;> rfl
  | .apply label fields, value => by
    cases value <;> simp only [lowerAt, runWith, matchPatternReading, lowerList_length]
    split
    · exact ordered_lower same named correct path depth 0 fields _
    · rfl
  | .lambda _ body, value => by
    cases value <;> simp only [lowerAt, runWith, matchPatternReading]
    exact runWith_lower same named correct _ _ body _
  | .multiLambda _ _ body, value => by
    cases value <;> simp only [lowerAt, runWith, matchPatternReading]
    split
    · exact runWith_lower same named correct _ _ body _
    · rfl
  | .subst body arg, value => by
    cases value <;> simp only [lowerAt, runWith, matchPatternReading]
    rw [runWith_lower same named correct _ _ body, runWith_lower same named correct _ _ arg]
    rfl
  | .collection kind ps rest, value => by
    cases value <;> simp only [lowerAt, runWith, matchPatternReading, lowerList_length]
    split
    · split
      · cases rest <;>
          simp only [Option.map_none, Option.map_some, ordered_lower same named correct path depth 0 ps,
            named, correct, Option.bind_eq_bind]
      · simpa only [Nat.zero_add] using unordered_lower same named correct path depth 0 ps rest kind _
    · rfl
termination_by structural source _ => source

theorem ordered_lower (same : Pattern → Pattern → Bool)
    (named : ∀ x path depth, (port x path depth).name = x)
    (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)
    (path : List Nat) (depth i : Nat) : ∀ (ps values : List Pattern),
    ordered same (lowerList port path depth i ps) values =
      matchArgsReading same read path depth i ps values
  | [], values => by cases values <;> rfl
  | p :: ps, values => by
    cases values <;> simp only [lowerList, ordered, matchArgsReading]
    rw [runWith_lower same named correct _ _ p, ordered_lower same named correct path depth (i + 1) ps]
    rfl
termination_by structural ps _ => ps

theorem unordered_lower (same : Pattern → Pattern → Bool)
    (named : ∀ x path depth, (port x path depth).name = x)
    (correct : ∀ x path depth t, (port x path depth).action.read t = read x path depth t)
    (path : List Nat) (depth i : Nat) :
    ∀ (ps : List Pattern) (rest : Option String) (kind : CollType) (values : List Pattern),
    unordered same kind (rest.map fun x => port x (path ++ [i + ps.length]) depth)
        (lowerList port path depth i ps) values =
      matchBagReading same read path depth i ps rest kind values
  | [], rest, kind, values => by
    cases rest with
    | none => rfl
    | some name => exact accept_eq port read named correct name _ _ _
  | p :: ps, rest, kind, values => by
    simp only [lowerList, unordered, matchBagReading, List.length_cons]
    rw [show i + (ps.length + 1) = i + 1 + ps.length by omega]
    apply List.flatMap_congr
    rintro ⟨value, j⟩ _
    rw [runWith_lower same named correct _ _ p,
      unordered_lower same named correct path depth (i + 1) ps]
    rfl
termination_by structural ps _ _ _ => ps
end

end Simulation

/-- All input matches, including each choice of a collection occurrence. -/
theorem entry_exact (mode : ReferenceStep.Inputs) (r : RewriteRule) (value : Pattern) :
    run (entry mode r) value = mode.matchLeft r value :=
  runWith_lower (leftSlot mode r) (mode.leftValue r) mode.equality (leftSlot_name mode r)
    (leftSlot_read mode r) [] 0 _ _

theorem input_exact (r : RewriteRule) (value : Pattern) :
    run (input r) value = ReferenceStep.matchRule r value := entry_exact .literal r value

/-- A returned value is matched against the output pattern, with its
bindings merged into the caller only afterwards. -/
theorem output_exact (p value : Pattern) :
    run (outputPattern p) value = matchPattern p value :=
  (runWith_lower (fun name _ _ => ⟨name, .direct⟩) identityReading (· == ·) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) [] 0 p value).trans (matchPatternReading_identity _ _ _ _)

#print axioms input_exact
#print axioms output_exact

/-- Compile a transport to its operation on one operand. There is
no lookup of the source occurrence left in the interpreter. -/
def action : ReferenceStep.Passage → Capture
  | .keep => .direct
  | .move d e => if d ≤ e then .raise (e-d) else .lower (d-e)
  | .apply ds d args e params outer => .apply ds d args e params outer
  | .blocked => .impossible

theorem action_exact (x : ReferenceStep.Passage) :
    (action x).read = x.act := by
  funext t
  cases x <;> try rfl
  simp only [action, ReferenceStep.Passage.act, ReferenceStep.moveBVars]
  split <;> rfl

@[simp] theorem output_mode (p : Pattern) : (outputPattern p).mode = .literal := rfl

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
def displacement (source : Option Nat) (dest : Nat) : Capture :=
  match source with
  | none => .direct
  | some start => if start ≤ dest then .raise (dest - start) else .lower (start - dest)

def moved (sites : Pattern) : Annotate Port :=
  fun name _ depth => ⟨name, displacement (captureDepth name 0 sites) depth⟩

def useBindings (bs : Bindings) : Writer Port where
  value slot :=
    match bs.find? (·.1 == slot.name) with
    | none => some (.fvar slot.name)
    | some (_, value) => slot.action.read value
  rest kind slot :=
    match bs.find? (·.1 == slot.name) with
    | some (_, value) => ReferenceStep.restContribution kind slot.name slot.action.read value
    | none => some ([], some slot.name)

theorem displacement_act (start target : Nat) :
    (displacement (some start) target).read = ReferenceStep.moveBVars start target := by
  funext p
  simp only [displacement, ReferenceStep.moveBVars]
  split <;> rfl

theorem unchanged (values : List Pattern) : values.mapM Capture.direct.read = some values := by
  induction values with
  | nil => rfl
  | cons first tail ih => simp [List.mapM_cons, ih, Capture.read]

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
      · simp only [ReferenceStep.restContribution]
        cases captureDepth name 0 sites with
        | none => rfl
        | some => rw [displacement_act, ReferenceStep.index_moved]; rfl
      rename_i actual values tail
      cases tail <;> try rfl
      simp only [ReferenceStep.restContribution]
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

/-! ## Applying parameters inside another substitution -/

def Capture.supply (c : Capture) (args : List Pattern) : Capture :=
  match c with
  | .apply ds d xs e _ _ => .apply ds d xs e args (ReferenceStep.extraScope e args)
  | other => if args.isEmpty then other else .impossible

theorem supply_action (op : ReferenceStep.Passage) (args : List Pattern) :
    (action op).supply args = action (op.supply args) := by
  cases op <;> cases args <;> try rfl
  all_goals simp [action,ReferenceStep.Passage.supply]; split <;> rfl

def parameterAt (f : ReferenceStep.Frame) : Annotate Port :=
  fun x _ d => ⟨x,action (f.parameter x d)⟩

namespace Parameters

variable (bs : Bindings)

def invoke (p : Port) (args : List Pattern) : Option Pattern := do
  let value ← bs.lookup p.name
  (p.action.supply args).read value

def splice (k : CollType) : Option Port → Option (List Pattern)
  | none => some []
  | some p => do
    let .collection kind values none ← invoke bs p [] | none
    if kind == k then return values else none

mutual
def execute : Template Port → Option Pattern
  | .unknown p => invoke bs p []
  | .bound i => some (.bvar i)
  | .node c args =>
    let ordinary := fun _ : Unit => (sequence args).map (.apply c)
    match args with
    | .unknown p :: xs =>
      if c == Pattern.evalHead then do
        let actual ← sequence xs
        invoke bs p actual
      else ordinary ()
    | _ => ordinary ()
  | .bind n t => (execute t).map (.lambda n)
  | .bindMany n ns t => (execute t).map (.multiLambda n ns)
  | .openAt t u => do
    let body ← execute t
    let value ← execute u
    return instantiateBVar value body
  | .carrier k xs rest => do
    let fields ← sequence xs
    let suffix ← splice bs k rest
    return .collection k (fields ++ suffix) none
termination_by structural t => t

def sequence : List (Template Port) → Option (List Pattern)
  | [] => some []
  | t::ts => do
    let value ← execute t
    let more ← sequence ts
    return value::more
termination_by structural ts => ts
end

variable (f : ReferenceStep.Frame)

theorem invoke_exact (x : String) (path : List Nat) (d : Nat) (args : List Pattern) :
    invoke bs (parameterAt f x path d) args = f.call bs d x args := by
  simp only [parameterAt, invoke, supply_action, action_exact, ReferenceStep.Frame.call]

theorem splice_exact (k : CollType) (r : Option String) (path : List Nat) (d : Nat) :
    splice bs k (r.map (fun x => parameterAt f x path d)) = f.splice bs d k r := by
  cases r <;> simp only [Option.map_none, Option.map_some, splice, invoke_exact, ReferenceStep.Frame.splice]
  rfl

mutual
theorem execute_exact (path : List Nat) (d : Nat) : ∀ t : Pattern,
    execute bs (lowerAt (parameterAt f) path d t) = f.expression bs d t
  | .fvar x => invoke_exact bs f x path d []
  | .bvar _ => rfl
  | .apply c args => by
    have usual := sequence_exact path d 0 args
    cases args with
    | nil => rfl
    | cons t ts =>
      have more := sequence_exact path d 1 ts
      cases t <;> try exact congrArg (Option.map (Pattern.apply c)) usual
      rename_i x
      change (if c == Pattern.evalHead then (do
          let vals ← sequence bs (lowerList (parameterAt f) path d 1 ts)
          invoke bs (parameterAt f x (path ++ [0]) d) vals)
        else (sequence bs (lowerList (parameterAt f) path d 0 (.fvar x :: ts))).map (.apply c)) =
        (if c == Pattern.evalHead then (do
          let vals ← f.expressions bs d ts
          f.call bs d x vals)
        else (f.expressions bs d (.fvar x :: ts)).map (.apply c))
      rw [usual,more]
      simp only [invoke_exact]
  | .lambda n t => by
    simp only [lowerAt,execute,ReferenceStep.Frame.expression,execute_exact _ _ t]
  | .multiLambda k ns t => by
    simp only [lowerAt,execute,ReferenceStep.Frame.expression,execute_exact _ _ t]
  | .subst t u => by
    simp only [lowerAt,execute,ReferenceStep.Frame.expression,execute_exact _ _ t,execute_exact _ _ u]
  | .collection k xs rest => by
    simp only [lowerAt,execute,ReferenceStep.Frame.expression,sequence_exact path d 0 xs,splice_exact]
termination_by structural t => t

theorem sequence_exact (path : List Nat) (d i : Nat) : ∀ xs : List Pattern,
    sequence bs (lowerList (parameterAt f) path d i xs) = f.expressions bs d xs
  | [] => rfl
  | t :: ts => by
    simp only [lowerList,sequence,ReferenceStep.Frame.expressions,execute_exact _ _ t,
      sequence_exact path d (i+1) ts]
termination_by structural ts => ts
end

#print axioms execute_exact
#print axioms sequence_exact

end Parameters

/-- An application can mention variables supplied by earlier calls.
These arguments have their own templates. They are read before applying
the stored body and are never inverted. -/
inductive Operand where
  | plain (action : Capture)
  | apply (domains : List TypeExpr) (d : Nat) (xs : List Pattern)
      (e : Nat) (args : List (Template Port))

def Operand.ready (bs : Bindings) : Operand → Capture
  | .plain op => op
  | .apply ds d xs e args =>
    match Parameters.sequence bs args with
    | none => .impossible
    | some ys => .apply ds d xs e ys (ReferenceStep.extraScope e ys)

def operand (f : ReferenceStep.Frame) : ReferenceStep.Passage → Operand
  | .apply ds d xs e args _ => .apply ds d xs e (lowerList (parameterAt f) [] e 0 args)
  | op => .plain (action op)

theorem ready_exact (f : ReferenceStep.Frame) (bs : Bindings) (op : ReferenceStep.Passage) :
    (operand f op).ready bs = action (f.resolveUse bs op) := by
  cases op <;> try rfl
  rename_i ds d xs e args outer
  simp only [operand,Operand.ready,Parameters.sequence_exact,ReferenceStep.Frame.resolveUse]
  cases f.expressions bs e args <;> rfl

abbrev ReadSlot := String × Operand

def sendAt (f : ReferenceStep.Frame) (index : Nat) : Annotate ReadSlot :=
  fun x path d => (x,operand f (f.forward index x path d))

def supply (bs : Bindings) : Writer ReadSlot where
  value slot := (useBindings bs).value ⟨slot.1,slot.2.ready bs⟩
  rest k slot := (useBindings bs).rest k ⟨slot.1,slot.2.ready bs⟩

theorem rest_exact (f : ReferenceStep.Frame) (index : Nat) (bs : Bindings) (path : List Nat) (d : Nat)
    (k : CollType) (tail : Option String) :
    (supply bs).suffix k (tail.map fun x => sendAt f index x path d) = f.rest index bs k path d tail := by
  cases tail with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Writer.suffix, supply, useBindings, sendAt, ready_exact, action_exact, ReferenceStep.Frame.sending, ReferenceStep.Frame.rest]
    rfl

mutual
theorem build_at (f : ReferenceStep.Frame) (index : Nat) (bs : Bindings) (path : List Nat) (d : Nat) : ∀ p : Pattern,
    build (supply bs) (lowerAt (sendAt f index) path d p) = f.instantiate index bs path d p
  | .fvar x => by
    simp only [lowerAt, build, sendAt, supply, useBindings, ready_exact, action_exact, ReferenceStep.Frame.sending, ReferenceStep.Frame.instantiate]
    cases bs.find? (·.1 == x) with
    | none => rfl
    | some pair => cases pair; rfl
  | .bvar _ => rfl
  | .apply c args => by
    simp only [lowerAt, build, buildList_at, ReferenceStep.Frame.instantiate]
  | .lambda name b => by
    simp only [lowerAt, build, build_at f index bs _ _ b, ReferenceStep.Frame.instantiate]
  | .multiLambda n names b => by
    simp only [lowerAt, build, build_at f index bs _ _ b, ReferenceStep.Frame.instantiate]
  | .subst b v => by
    simp only [lowerAt, build, build_at f index bs _ _ b, build_at f index bs _ _ v, ReferenceStep.Frame.instantiate]
  | .collection k xs tail => by
    simp only [lowerAt, build, buildList_at, rest_exact, ReferenceStep.Frame.instantiate]
termination_by structural p => p

theorem buildList_at (f : ReferenceStep.Frame) (index : Nat) (bs : Bindings) (path : List Nat) (d i : Nat) :
    ∀ ps : List Pattern,
    buildList (supply bs) (lowerList (sendAt f index) path d i ps) = f.arguments index bs path d i ps
  | [] => rfl
  | x :: xs => by
    simp only [lowerList, buildList, build_at f index bs _ _ x, buildList_at f index bs path d (i+1) xs,
      ReferenceStep.Frame.arguments, Option.bind_eq_bind, Option.map_eq_bind, Option.pure_def, Function.comp_def]
termination_by structural ps => ps
end

inductive Subject where
  | literal (term : Pattern)
  | captured (code : Template Port)
  | scoped (code : Template ReadSlot)

def Subject.offer (s : Subject) (bs : Bindings) : Option Pattern :=
  match s with
  | .literal p => some (applyBindings bs p)
  | .captured code => build (useBindings bs) code
  | .scoped code => build (supply bs) code

def request (mode : ReferenceStep.Inputs) (sites : ReferenceStep.Frame) (d : Nat) (p : Pattern) : Subject :=
  match mode with
  | .literal => .captured (lowerAt (moved sites.sites) [] d p)
  | .schematic =>
    match sites.address with
    | none => .captured (lowerAt (moved sites.sites) [] d p)
    | some _ => .scoped (lowerAt (sendAt sites 0) [] d p)

theorem request_exact (mode : ReferenceStep.Inputs) (sites : ReferenceStep.Frame) (d : Nat)
    (p : Pattern) (bs : Bindings) :
    (request mode sites d p).offer bs = mode.send sites bs d p := by
  cases mode with
  | literal => exact build_moved sites.sites bs [] d p
  | schematic =>
    obtain ⟨places,here,opened⟩ := sites
    cases here with
    | none => exact build_moved places bs [] d p
    | some a => exact build_at ⟨places,some a,opened⟩ 0 bs [] d p

#print axioms request_exact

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
  (values : ScopedRuleMatching.Assignment) {site : RulePatternSite}

mutual
theorem build_resolved (correct : ∀ name path depth,
    resolve (annotate name path depth) = (do
      let value ← ScopedRuleMatching.lookup values name
      let args ← arguments? r spec name site path
      instantiateValue? value ambient depth args)) (path : List Nat) (depth : Nat) : ∀ p : Pattern,
    build (useValues resolve) (lowerAt annotate path depth p) =
      instantiateWith? instantiateBVar r spec ambient site path depth values p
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
    cases instantiateWith? instantiateBVar r spec ambient site (path ++ [1]) depth
       values value <;>
      cases instantiateWith? instantiateBVar r spec ambient site (path ++ [0]) (depth + 1)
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
      let args ← arguments? r spec name site path
      instantiateValue? value ambient depth args)) (path : List Nat) (depth i : Nat) : ∀ ps : List Pattern,
    buildList (useValues resolve) (lowerList annotate path depth i ps) =
      instantiateArgsWith? instantiateBVar r spec ambient site path depth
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

/-- Compile a produced use against the final assignment. A missing
argument, a missing body, or a suffix of the wrong kind all fail. -/
def produceAt (f : ReferenceStep.Frame) : Annotate ReadSlot :=
  fun x path d => (x,operand f (f.production x path d))

def readFinal (bs : Bindings) (slot : ReadSlot) : Option Pattern := do
  let value ← bs.lookup slot.1
  (slot.2.ready bs).read value

section Conclusion

variable (f : ReferenceStep.Frame) (bs : Bindings)

theorem readFinal_exact (x : String) (path : List Nat) (d : Nat) :
    readFinal bs (produceAt f x path d) = f.conclusion bs x path d := by
  simp only [readFinal,produceAt,ready_exact,action_exact,ReferenceStep.Frame.conclusion]

theorem finishRest_exact (path : List Nat) (d : Nat) (k : CollType) (tail : Option String) :
    (useValues (readFinal bs)).suffix k (tail.map fun x => produceAt f x path d) =
      (f.finishRest bs path d k tail).map (fun xs => (xs,none)) := by
  cases tail with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Writer.suffix,useValues,readFinal_exact,ReferenceStep.Frame.finishRest]
    cases f.conclusion bs x path d with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i actual vs rest
      cases rest <;> try rfl
      simp [ReferenceStep.closedElements]

mutual
theorem finish_exact (path : List Nat) (d : Nat) : ∀ t : Pattern,
    build (useValues (readFinal bs)) (lowerAt (produceAt f) path d t) = f.finish bs path d t
  | .fvar x => readFinal_exact f bs x path d
  | .bvar _ => rfl
  | .apply op args => by
    simp only [lowerAt,build,ReferenceStep.Frame.finish,finished_exact path d 0 args]
  | .lambda n t => by
    simp only [lowerAt,build,ReferenceStep.Frame.finish,finish_exact _ _ t]
  | .multiLambda k ns t => by
    simp only [lowerAt,build,ReferenceStep.Frame.finish,finish_exact _ _ t]
  | .subst t u => by
    simp only [lowerAt,build,ReferenceStep.Frame.finish,finish_exact _ _ t,finish_exact _ _ u]
  | .collection k xs rest => by
    simp only [lowerAt,build,ReferenceStep.Frame.finish,finished_exact path d 0 xs,finishRest_exact]
    cases f.finishRest bs (path ++ [xs.length]) d k rest <;> rfl
termination_by structural t => t

theorem finished_exact (path : List Nat) (d i : Nat) : ∀ ts : List Pattern,
    buildList (useValues (readFinal bs)) (lowerList (produceAt f) path d i ts) =
      f.finished bs path d i ts
  | [] => rfl
  | t::ts => by
    simp only [lowerList,buildList,ReferenceStep.Frame.finished,finish_exact _ _ t,
      finished_exact path d (i+1) ts, Option.bind_eq_bind,Option.map_eq_bind,Function.comp_def]
    rfl
termination_by structural ts => ts
end

#print axioms finish_exact

end Conclusion

/-- Every rule has a single output template. Movement is enough for the
capture convention. Other declarations apply contextual values. -/
inductive Result where
  | move (template : Template Port)
  | apply (table : List (String × Nat)) (template : Template Application)
  | compute (template : Template ReadSlot)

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
  | .compute template => build (useValues (readFinal bs)) template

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

abbrev Cell := String × Operand × Capture

/-- An observation decides its direction from the assignment at the
start of this field. An earlier column may already have supplied it. -/
def cell (f : ReferenceStep.Frame) (i : Nat) : Annotate Cell :=
  fun x path d => (x,operand f (f.forward i x path d),action (f.backward i x path d))

def specialize (bs : Bindings) (use : Cell) : Port :=
  ⟨use.1,match bs.lookup use.1 with
    | some held => .verify ((use.2.1.ready bs).read held) held
    | none => use.2.2⟩

theorem specialize_exact (f : ReferenceStep.Frame) (bs : Bindings) (i : Nat)
    (x : String) (path : List Nat) (d : Nat) (value : Pattern) :
    (specialize bs (cell f i x path d)).action.read value = f.compareAt bs i x path d value := by
  simp only [specialize, cell, ready_exact, ReferenceStep.Frame.compareAt, ReferenceStep.Frame.sending]
  cases bs.lookup x with
  | none => exact congrFun (action_exact _) _
  | some held =>
    change (Capture.verify _ held).read value = _
    simp only [action_exact]
    rfl

/-- A return pattern is ready on its own or needs the bindings on entry
to the child. In the latter case each occurrence chooses its direction
independently, as for the columns of a relation. -/
inductive ReturnPattern where
  | fixed (out : Matcher)
  | contextual (slots : Template Cell)

def ReturnPattern.mode : ReturnPattern → ReferenceStep.Inputs
  | .fixed m => m.mode
  | .contextual _ => .schematic

def ReturnPattern.ready (current : Bindings) : ReturnPattern → Matcher
  | .fixed m => m
  | .contextual t => ⟨.schematic,t.map (specialize current)⟩

def ReturnPattern.read (entered : Option Bindings) (value : Pattern) : ReturnPattern → List Bindings
  | .fixed m => run m value
  | .contextual t =>
    match entered with
    | none => []
    | some bs => runWith ReferenceStep.Frame.agrees (t.map (specialize bs)) value

theorem ReturnPattern.read_entered (p : ReturnPattern) (known : Bindings) (v : Pattern) :
    p.read (some known) v = run (p.ready known) v := by
  cases p <;> rfl

@[simp] theorem ReturnPattern.mode_ready (p : ReturnPattern) (current : Bindings) :
    (p.ready current).mode = p.mode := by cases p <;> rfl

def replyPattern (mode : ReferenceStep.Inputs) (sites : ReferenceStep.Frame) (depth : Nat) (p : Pattern) :
    ReturnPattern :=
  match mode with
  | .literal => .fixed (outputPattern p)
  | .schematic =>
    match sites.address with
    | none => .fixed ⟨.schematic,lowerAt (backTo sites.sites) [] depth p⟩
    | some _ => .contextual (lowerAt (cell sites 1) [] depth p)

@[simp] theorem reply_mode (mode : ReferenceStep.Inputs) (sites : ReferenceStep.Frame) (d : Nat)
    (p : Pattern) : (replyPattern mode sites d p).mode = mode := by
  cases mode <;> cases h : sites.address <;> simp [replyPattern,ReturnPattern.mode,h]

theorem reply_exact (mode : ReferenceStep.Inputs) (sites : ReferenceStep.Frame) (depth : Nat)
    (p value : Pattern) (entered : Option Bindings) :
    (replyPattern mode sites depth p).read entered value = mode.outputs sites depth p value entered := by
  cases mode with
  | literal => exact output_exact p value
  | schematic =>
    obtain ⟨places,here,opened⟩ := sites
    cases here with
    | none =>
      apply runWith_lower (backTo places) (ReferenceStep.Inputs.atBinding places) ReferenceStep.Frame.agrees (fun _ _ _ => rfl)
      intro x path d t
      simp only [backTo, ReferenceStep.Inputs.atBinding, ReferenceStep.moveBVars]
      split <;> rfl
    | some a =>
      cases entered with
      | none => rfl
      | some bs =>
        let f : ReferenceStep.Frame := ⟨places,some a,opened⟩
        change runWith ReferenceStep.Frame.agrees ((lowerAt (cell f 1) [] depth p).map (specialize bs)) value =
          matchPatternReading ReferenceStep.Frame.agrees (f.compareAt bs 1) [] depth p value
        rw [lower_map]
        exact runWith_lower _ _ _ (fun _ _ _ => rfl) (specialize_exact f bs 1) _ _ _ _

theorem reply_entered (mode : ReferenceStep.Inputs) (sites : ReferenceStep.Frame) (depth : Nat)
    (p value : Pattern) (known : Bindings) :
    run ((replyPattern mode sites depth p).ready known) value =
      mode.outputs sites depth p value (some known) := by
  rw [← ReturnPattern.read_entered,reply_exact]

#print axioms reply_exact

/-- A top-level slot already bound is a value. In particular any free
variables inside it belong to the value itself. -/
inductive Field where
  | slot (name : String)
  | parameter (name : String) (send : Operand) (receive : Capture)
  | mixed (fields : Template Cell)
  | shape (template : Matcher)

def field : Pattern → Field
  | .fvar name => .slot name
  | p => .shape (outputPattern p)

def Field.matchesAt (current : Bindings) (value : Pattern) : Field → List Bindings
  | .slot name =>
    match current.lookup name with
    | some known => if known = value then [[]] else []
    | none => [[(name, value)]]
  | .parameter x send receive =>
    match current.lookup x with
    | some v => if ((send.ready current).read v).any (ReferenceStep.Frame.agrees value) then [[]] else []
    | none => Port.accept ⟨x,receive⟩ value
  | .mixed code => runWith ReferenceStep.Frame.agrees (code.map (specialize current)) value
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

/-! ## Requests to a relation or a freshness test -/

open ReferenceStep

/-- A name is a free atom or one of the variables in the active scope.
The movement to this scope is computed when the premise is compiled. -/
inductive NameOperand where
  | literal (x : String)
  | scoped (port : Port)

def NameOperand.read (op : NameOperand) (bs : Bindings) : Option Pattern :=
  match op with
  | .literal x => (Engine.resolveFreshVarName bs x).map Pattern.fvar
  | .scoped port =>
    match bs.lookup port.name with
    | none => some (.fvar port.name)
    | some t => port.action.read t

def nameOperand : Option Frame → String → NameOperand
  | none, x => .literal x
  | some f, x => .scoped ⟨x, displacement (some ((captureDepth x 0 f.sites).getD 0)) f.depth⟩

theorem name_exact (scope : Option Frame) (bs : Bindings) (x : String) :
    (nameOperand scope x).read bs = Guard.nameAt scope bs x := by
  cases scope with
  | none => rfl
  | some f =>
    simp only [nameOperand,NameOperand.read,Guard.nameAt,displacement_act]
    cases bs.lookup x <;> rfl

def atField (f : Frame) (i : Nat) : Pattern → Field
  | .fvar x => .parameter x (operand f (f.forward i x [] f.depth)) (action (f.backward i x [] f.depth))
  | p => .mixed (lowerAt (cell f i) [] f.depth p)

theorem read_field (f : Frame) (bs : Bindings) (i : Nat) (a v : Pattern) :
    (atField f i a).matchesAt bs v = f.receive bs i a v := by
  have shape (p : Pattern) :
      runWith Frame.agrees ((lowerAt (cell f i) [] f.depth p).map (specialize bs)) v =
        matchPatternReading Frame.agrees (f.compareAt bs i) [] f.depth p v := by
    rw [lower_map]
    exact runWith_lower _ _ _ (fun _ _ _ => rfl) (specialize_exact f bs i) _ _ _ _
  cases a <;> simp only [atField, Field.matchesAt, Frame.receive, shape]
  rename_i x
  cases bs.lookup x <;> simp only [ready_exact,action_exact,Frame.sending,Port.accept,
    Frame.readback, matchPatternReading,readBinding]
  rfl

/-- Each column reads a request and recognizes the corresponding reply. -/
inductive Columns where
  | literal (args : List Pattern)
  | scoped (ports : List (Template ReadSlot × Field))

def Columns.fields : Columns → List Field
  | .literal args => args.map field
  | .scoped ports => ports.map Prod.snd

def Columns.offer (columns : Columns) (bs : Bindings) : Option (List Pattern) :=
  match columns with
  | .literal args => some (args.map (applyBindings bs))
  | .scoped ports => buildList (supply bs) (ports.map Prod.fst)

def Columns.read (columns : Columns) (query : List Pattern → List (List Pattern)) (bs : Bindings) :
    List (List Pattern) :=
  match columns.offer bs with
  | none => []
  | some terms => query terms

def subject : Option Frame → Pattern → Subject
  | none, p => .literal p
  | some f, p =>
    let (n,g) := Guard.Support.prepare f p
    match n with
    | 0 => .scoped (lowerAt (sendAt g 0) [] g.depth p)
    | k+1 => .scoped (.bindMany (k+1) []
        (lowerAt (sendAt g 0) [] (g.depth + (k+1)) (Substitution.liftBVars 0 (k+1) p)))

def ports (f : Frame) : Nat → List Pattern → List (Template ReadSlot × Field)
  | _, [] => []
  | i, a :: args => (lowerAt (sendAt f i) [] f.depth a, atField f i a) :: ports f (i+1) args

def columns : Option Frame → List Pattern → Columns
  | none, args => .literal args
  | some f, args => .scoped (ports f 0 args)

theorem subject_exact (scope : Option Frame) (bs : Bindings) (p : Pattern) :
    (subject scope p).offer bs = Guard.subject scope bs p := by
  cases scope with
  | none => rfl
  | some f =>
    simp only [subject,Guard.subject]
    obtain ⟨n,g⟩ := Guard.Support.prepare f p
    cases n <;> simp only [Subject.offer,Guard.Support.read,build,build_at]

theorem offer_exact (scope : Option Frame) (bs : Bindings) (args : List Pattern) :
    (columns scope args).offer bs = Guard.offer scope bs args := by
  cases scope with
  | none => rfl
  | some f =>
    suffices ∀ i, buildList (supply bs) ((ports f i args).map Prod.fst) =
        f.offer bs i args from this 0
    induction args with
    | nil => intro i; rfl
    | cons a args ih =>
      intro i
      simp only [ports,List.map_cons,buildList,build_at,ih,Frame.offer,Option.bind_eq_bind,
        Option.map_eq_bind,Option.pure_def,Function.comp_def]

theorem accept_exact (scope : Option Frame) (bs : Bindings) (args values : List Pattern) :
    tuple bs (columns scope args).fields values = Guard.accept scope bs args values := by
  cases scope with
  | none => exact tuple_exact bs args values
  | some f =>
    suffices ∀ i, tuple bs ((ports f i args).map Prod.snd) values =
        f.readFields bs i args values from this 0
    induction args generalizing bs values with
    | nil => intro i; cases values <;> simp [ports, tuple, Frame.readFields]
    | cons a args ih =>
      intro i
      cases values <;> simp only [ports, List.map_cons, tuple, Frame.readFields, read_field, ih]
      apply List.flatMap_congr
      intro found _
      cases mergeBindings bs found <;> rfl

theorem provided_exact (scope : Option Frame) (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (bs : Bindings) (name : String) (args : List Pattern) :
    (columns scope args).read (fun request =>
        Engine.builtinRelationTuples lang name request ++ env.tuples name request) bs =
      Guard.provided scope env lang bs name args := by
  simp only [Columns.read,offer_exact,Guard.provided]
  cases Guard.offer scope bs args <;> rfl

#print axioms subject_exact
#print axioms provided_exact
#print axioms accept_exact

end Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
