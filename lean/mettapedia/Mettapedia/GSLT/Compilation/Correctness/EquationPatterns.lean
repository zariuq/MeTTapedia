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
open ScopedPatterns (Template Annotate lowerAt lowerList build useValues)

structure Slot where
  name : String
  depth : Nat
  domains : Option (List TypeExpr)
  args : Option (List Pattern)

def annotate (r : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) : Annotate Slot :=
  fun name path depth => ⟨name, depth, dependencies? spec name, arguments? r spec name site path⟩

def Slot.read (op : Slot) (ambient : Nat) (known : Assignment) (t : Pattern) : Option Assignment := do
  let deps ← op.domains
  let spine ← op.args
  let captured ← recoverValue? deps ambient op.depth spine t
  assign known op.name captured

def Slot.write (op : Slot) (ambient : Nat) (known : Assignment) : Option Pattern := do
  let value ← lookup known op.name
  let spine ← op.args
  instantiateValue? value ambient op.depth spine

def instantiate (template : Template Slot) (ambient : Nat) (known : Assignment) : Option Pattern :=
  build (useValues (fun op : Slot => op.write ambient known)) template

theorem instantiate_exact (r : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (known : Assignment) :
    instantiate (lowerAt (annotate r spec .right) [] 0 r.right) ambient known =
      reduct? r spec ambient known :=
  ScopedPatterns.build_resolved r spec ambient (annotate r spec .right)
    (fun op => op.write ambient known) known (fun _ _ _ => rfl) [] 0 r.right

variable (ambient : Nat)

mutual
def collect (known : Assignment) : Template Slot → Pattern → List Assignment
  | .unknown op, t => (op.read ambient known t).toList
  | .bound i, .bvar j => if i == j then [known] else []
  | .node c fields, .apply d args => if c == d then sequence known fields args else []
  | .bind _ body, .lambda _ t => collect known body t
  | .bindMany n _ body, .multiLambda m _ t => if n == m then collect known body t else []
  | .openAt body argument, .subst s t =>
    (collect known body s).flatMap fun found => collect found argument t
  | .carrier kind fields rest, .collection actual values tail =>
    if kind == actual && tail.isNone then
      if kind == .vec then
        match rest with
        | none => sequence known fields values
        | some op =>
          (sequence known fields (values.take fields.length)).filterMap fun found =>
            op.read ambient found (.collection kind (values.drop fields.length) none)
      else select kind rest known fields values
    else []
  | _, _ => []
termination_by structural code _ => code

def sequence (known : Assignment) : List (Template Slot) → List Pattern → List Assignment
  | [], [] => [known]
  | field :: fields, t :: ts =>
    (collect known field t).flatMap fun found => sequence found fields ts
  | _, _ => []
termination_by structural fields _ => fields

def select (kind : CollType) (rest : Option Slot) (known : Assignment) :
    List (Template Slot) → List Pattern → List Assignment
  | [], values =>
    match rest with
    | none => if values.isEmpty then [known] else []
    | some op => (op.read ambient known (.collection kind values none)).toList
  | field :: fields, values =>
    values.zipIdx.flatMap fun (v, i) =>
      (collect known field v).flatMap fun found => select kind rest found fields (values.eraseIdx i)
termination_by structural fields _ => fields
end

section Simulation

variable (r : RewriteRule) (spec : RuleBindingSpec)

theorem read_exact (known : Assignment) (name : String) (path : List Nat) (depth : Nat) (t : Pattern) :
    (annotate r spec .left name path depth).read ambient known t =
      captureWith? literalBodyComparison r spec ambient depth .left path known name t := by
  rw [captureWith?_literal]
  rfl

mutual
theorem collect_exact (known : Assignment) (path : List Nat) (depth : Nat) : ∀ p t : Pattern,
    collect ambient known (lowerAt (annotate r spec .left) path depth p) t =
      matchAtWith literalBodyComparison r spec ambient .left path depth known p t
  | .fvar name, t => by
    simp only [lowerAt, collect, matchAtWith, read_exact]
  | .bvar _, t => by cases t <;> simp only [lowerAt, collect, matchAtWith]
  | .apply _ fields, t => by
    cases t <;> simp only [lowerAt, collect, matchAtWith, sequence_exact known path depth 0 fields]
  | .lambda _ body, t => by
    cases t <;> simp only [lowerAt, collect, matchAtWith, collect_exact known _ _ body]
  | .multiLambda _ _ body, t => by
    cases t <;> simp only [lowerAt, collect, matchAtWith, collect_exact known _ _ body]
  | .subst body arg, t => by
    cases t <;> simp only [lowerAt, collect, matchAtWith, collect_exact known _ _ body, collect_exact _ _ _ arg]
  | .collection kind ps rest, t => by
    cases t <;> simp only [lowerAt, collect, matchAtWith, ScopedPatterns.lowerList_length]
    rw [matchAtWith.eq_def]
    dsimp only
    split
    · split
      · cases rest <;>
          simp only [Option.map_none, Option.map_some, sequence_exact known path depth 0 ps,
            read_exact, captureRestWith?]
      · simpa only [Nat.zero_add] using select_exact known path depth 0 ps rest kind _
    · rfl
termination_by structural p _ => p

theorem sequence_exact (known : Assignment) (path : List Nat) (depth i : Nat) :
    ∀ ps ts : List Pattern,
    sequence ambient known (lowerList (annotate r spec .left) path depth i ps) ts =
      matchArgsAtWith literalBodyComparison r spec ambient .left path depth known i ps ts
  | [], ts => by cases ts <;> simp only [lowerList, sequence, matchArgsAtWith]
  | p :: ps, ts => by
    cases ts <;> simp only [lowerList, sequence, matchArgsAtWith, collect_exact known _ _ p,
      sequence_exact _ path depth (i + 1) ps]
termination_by structural ps _ => ps

theorem select_exact (known : Assignment) (path : List Nat) (depth i : Nat) :
    ∀ (ps : List Pattern) (rest : Option String) (kind : CollType) (ts : List Pattern),
    select ambient kind (rest.map fun x => annotate r spec .left x (path ++ [i + ps.length]) depth)
        known (lowerList (annotate r spec .left) path depth i ps) ts =
      matchBagAtWith literalBodyComparison r spec ambient .left path depth known i ps rest kind ts
  | [], rest, kind, ts => by
    cases rest <;> simp only [lowerList, select, matchBagAtWith, List.length_nil, Nat.add_zero,
      Option.map_none, Option.map_some, read_exact, captureRestWith?]
  | p :: ps, rest, kind, ts => by
    simp only [lowerList, select, matchBagAtWith, List.length_cons]
    rw [show i + (ps.length + 1) = i + 1 + ps.length by omega]
    simp only [collect_exact known _ _ p, select_exact _ path depth (i + 1) ps]
termination_by structural ps _ _ _ => ps
end

theorem captures_exact (t : Pattern) :
    collect ambient [] (lowerAt (annotate r spec .left) [] 0 r.left) t = matchRuleAt r spec ambient t :=
  collect_exact ambient r spec [] [] 0 r.left t

end Simulation

#print axioms captures_exact
#print axioms instantiate_exact

open Match
open ScopedPatterns (Use Movement useBindings Writer buildList)

/-- The ordinary equation orientation has already passed the source's
capture test. Its instantiation shifts a value by the additional depth. -/
def shift (sites : Pattern) : Annotate Use :=
  fun name _ depth => ⟨name, match captureDepth name 0 sites with
    | none => .same
    | some d => .raise (depth - d)⟩

theorem shifts (n : Nat) (values : List Pattern) :
    values.mapM (Movement.raise n).act = some (values.map (Substitution.liftBVars 0 n)) := by
  induction values with
  | nil => rfl
  | cons p tail ih => simp [List.mapM_cons, ih, Movement.act]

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
      rename_i actual values tail
      cases tail <;> try rfl
      cases captureDepth name 0 sites <;> cases h : (actual == kind) <;>
        simp [h, shifts, ScopedPatterns.unchanged]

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
