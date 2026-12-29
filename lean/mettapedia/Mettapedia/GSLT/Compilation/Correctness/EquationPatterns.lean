module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Patterns in an ambient context

A declared equation is matched at the context in which it fires.
Its unknowns denote contextual values at that common ambient scope.
Compile each occurrence to its dependency sorts and arguments, then
thread one assignment through the template. Reversing an equation
exchanges the two sites before lowering.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.EquationPatterns

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding ScopedRuleMatching
open ReferenceStep (Inputs)
open ContextualMatching (Choices Site both locate immediate solve align)
open ScopedPatterns (Template Annotate lowerAt lowerList build useValues)

def write (op : Site) (d : Nat) (known : Assignment) : Option Pattern := do
  let value ← lookup known op.name
  let spine ← op.args
  instantiateValue? value d op.depth spine

def instantiate (template : Template Site) (ambient : Nat) (known : Assignment) : Option Pattern :=
  build (useValues (fun op => write op ambient known)) template

theorem instantiate_exact (r : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (known : Assignment) :
    instantiate (lowerAt (locate r spec .right) [] 0 r.right) ambient known =
      reduct? r spec ambient known :=
  ScopedPatterns.build_resolved r spec ambient (locate r spec .right)
    (fun op => write op ambient known) known (fun _ _ _ => rfl) [] 0 r.right

/-! A compiled template contains the selectors and the actual
substitutions. Its interpreter looks at neither source paths nor
syntax declarations. -/

mutual
def choices : Template Site → Pattern → Choices
  | .unknown op, t => [[(op,t)]]
  | .bound i, .bvar j => if i == j then [[]] else []
  | .node c fields, .apply d args => if c == d then sequence fields args else []
  | .bind _ body, .lambda _ t => choices body t
  | .bindMany n _ body, .multiLambda m _ t => if n == m then choices body t else []
  | .openAt body argument, .subst s t => both (choices body s) (choices argument t)
  | .carrier kind fields rest, .collection actual values tail =>
    if kind == actual && tail.isNone then
      if kind == .vec then
        match rest with
        | none => sequence fields values
        | some op => both (sequence fields (values.take fields.length))
            [[(op,.collection kind (values.drop fields.length) none)]]
      else select kind rest fields values
    else []
  | _, _ => []
termination_by structural code _ => code

def sequence : List (Template Site) → List Pattern → Choices
  | [], [] => [[]]
  | field :: fields, t :: ts => both (choices field t) (sequence fields ts)
  | _, _ => []
termination_by structural fields _ => fields

def select (kind : CollType) (rest : Option Site) :
    List (Template Site) → List Pattern → Choices
  | [], values =>
    match rest with
    | none => if values.isEmpty then [[]] else []
    | some op => [[(op,.collection kind values none)]]
  | field :: fields, values =>
    values.zipIdx.flatMap fun (v, i) =>
      both (choices field v) (select kind rest fields (values.eraseIdx i))
termination_by structural fields _ => fields
end

section Simulation

variable (op : Annotate Site)

mutual
theorem choices_exact (path : List Nat) (depth : Nat) : ∀ p t : Pattern,
    choices (lowerAt op path depth p) t = align op path depth p t
  | .fvar name, _ => rfl
  | .bvar _, t => by cases t <;> rfl
  | .apply _ fields, t => by
    cases t <;> simp only [lowerAt,choices,align,sequence_exact path depth 0 fields]
  | .lambda _ body, t => by
    cases t <;> simp only [lowerAt,choices,align,choices_exact _ _ body]
  | .multiLambda _ _ body, t => by
    cases t <;> simp only [lowerAt,choices,align,choices_exact _ _ body]
  | .subst body arg, t => by
    cases t <;> simp only [lowerAt,choices,align,choices_exact _ _ body,choices_exact _ _ arg]
  | .collection kind ps rest, t => by
    cases t <;> simp only [lowerAt,choices,align,ScopedPatterns.lowerList_length]
    split
    · split
      · cases rest <;>
          simp only [Option.map_none, Option.map_some, sequence_exact path depth 0 ps]
      · simpa only [Nat.zero_add] using select_exact path depth 0 ps rest kind _
    · rfl
termination_by structural p _ => p

theorem sequence_exact (path : List Nat) (depth i : Nat) : ∀ ps ts : List Pattern,
    sequence (lowerList op path depth i ps) ts = ContextualMatching.ordered op path depth i ps ts
  | [], ts => by cases ts <;> rfl
  | p :: ps, ts => by
    cases ts <;> simp only [lowerList,sequence,ContextualMatching.ordered,choices_exact _ _ p,
      sequence_exact path depth (i + 1) ps]
termination_by structural ps _ => ps

theorem select_exact (path : List Nat) (depth i : Nat) :
    ∀ (ps : List Pattern) (rest : Option String) (kind : CollType) (ts : List Pattern),
    select kind (rest.map fun x => op x (path ++ [i + ps.length]) depth)
        (lowerList op path depth i ps) ts =
      ContextualMatching.unordered op path depth i ps rest kind ts
  | [], rest, kind, ts => by
    cases rest <;> simp [lowerList,select,ContextualMatching.unordered]
  | p :: ps, rest, kind, ts => by
    simp only [lowerList,select,ContextualMatching.unordered,List.length_cons]
    rw [show i + (ps.length + 1) = i + 1 + ps.length by omega]
    simp only [choices_exact _ _ p,select_exact path depth (i + 1) ps]
termination_by structural ps _ _ _ => ps
end

end Simulation

def collect (mode : Inputs) (ambient : Nat) (known : Assignment) (p : Template Site) (t : Pattern) :
    List Assignment :=
  match mode with
  | .literal => immediate literalBodyComparison ambient known (choices p t)
  | .schematic => (choices p t).filterMap (solve (fun _ => ReferenceStep.Frame.agrees) ambient known)

theorem captures_exact (mode : Inputs) (ambient : Nat) (r : RewriteRule) (spec : RuleBindingSpec) (t : Pattern) :
    collect mode ambient [] (lowerAt (locate r spec .left) [] 0 r.left) t =
      ReferenceStep.EquationClosure.captures mode r spec ambient t := by
  cases mode <;> rw [collect,choices_exact]
  · exact ContextualMatching.immediate_rule ..
  · rfl

#print axioms choices_exact
#print axioms captures_exact
#print axioms instantiate_exact

open Match
open ScopedPatterns (Port Capture useBindings Writer buildList)

/-- The ordinary equation orientation has already passed the source's
capture test. Its instantiation shifts a value by the additional depth. -/
def shift (sites : Pattern) : Annotate Port :=
  fun name _ depth => ⟨name, match captureDepth name 0 sites with
    | none => .direct
    | some d => .raise (depth - d)⟩

theorem shifts (n : Nat) (values : List Pattern) :
    values.mapM (Capture.raise n).read = some (values.map (Substitution.liftBVars 0 n)) := by
  induction values with
  | nil => rfl
  | cons p tail ih => simp [List.mapM_cons, ih, Capture.read]

theorem suffix_shift (sites : Pattern) (bs : Bindings) (path : List Nat) (depth : Nat)
    (kind : CollType) (rest : Option String) :
    (useBindings bs).suffix kind (rest.map fun x => shift sites x path depth) =
      some (restSplice sites bs depth kind rest) := by
  cases rest with
  | none => rfl
  | some name =>
    simp only [Writer.suffix, Option.map_some, useBindings, shift, restSplice]
    cases bs.find? (·.1 == name) with
    | none => rfl
    | some binding =>
      obtain ⟨key, value⟩ := binding
      cases value <;> try rfl
      · cases captureDepth name 0 sites <;> rfl
      rename_i actual values tail
      cases tail <;> try rfl
      cases captureDepth name 0 sites <;> cases h : (actual == kind) <;>
        simp [h, ReferenceStep.restContribution, shifts, ScopedPatterns.unchanged]

mutual
theorem build_shift (sites : Pattern) (bs : Bindings) (path : List Nat) (depth : Nat) : ∀ p : Pattern,
    build (useBindings bs) (lowerAt (shift sites) path depth p) =
      some (applyBindingsScoped sites bs depth p)
  | .fvar name => by
    simp only [lowerAt, build, useBindings, shift, applyBindingsScoped]
    cases bs.find? (·.1 == name) with
    | none => rfl
    | some binding =>
      obtain ⟨key, value⟩ := binding
      cases captureDepth name 0 sites <;> rfl
  | .bvar _ => rfl
  | .apply _ fields => by
    simp only [lowerAt, build, applyBindingsScoped, buildList_shift sites bs _ _ _ fields, Option.map_some]
  | .lambda _ body => by
    simp only [lowerAt, build, applyBindingsScoped, build_shift sites bs _ _ body, Option.map_some]
  | .multiLambda _ _ body => by
    simp only [lowerAt, build, applyBindingsScoped, build_shift sites bs _ _ body, Option.map_some]
  | .subst body value => by
    simp only [lowerAt, build, applyBindingsScoped, build_shift sites bs _ _ body,
      build_shift sites bs _ _ value, Option.bind_eq_bind]
    rfl
  | .collection kind fields rest => by
    simp only [lowerAt, build, applyBindingsScoped, buildList_shift sites bs _ _ _ fields,
      suffix_shift, Option.bind_eq_bind]
    rfl
termination_by structural p => p

theorem buildList_shift (sites : Pattern) (bs : Bindings) (path : List Nat) (depth i : Nat) :
    ∀ ps : List Pattern,
    buildList (useBindings bs) (lowerList (shift sites) path depth i ps) =
      some (applyBindingsScopedList sites bs depth ps)
  | [] => rfl
  | first :: rest => by
    simp only [lowerList, buildList, applyBindingsScopedList, build_shift sites bs _ _ first,
      buildList_shift sites bs path depth (i + 1) rest, Option.map_some, Option.bind_some]
termination_by structural ps => ps
end

#print axioms build_shift

end Mettapedia.GSLT.Compilation.Correctness.EquationPatterns
