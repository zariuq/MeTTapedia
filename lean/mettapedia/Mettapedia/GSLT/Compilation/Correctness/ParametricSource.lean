module

public import Mettapedia.GSLT.Compilation.Correctness.SortInstantiation
public import Mettapedia.GSLT.LanguageDef.CollectionSplices
public import Mettapedia.GSLT.Compilation.Correctness.ImplicitArguments

/-!
# From sort-polymorphic declarations to contextual inferences

A solution supplies sort arguments. The reader independently reconstructs
an intrinsic term for every argument using the declared operation and the
binder context at that occurrence. The only possible output is an inference
over this signature. A wrong arity, absent binder or inconsistent sort
argument fails in reconstruction.

For example, `Bind[A,B]` opens its second argument at sort `A`. In
`Bind a ^x.?f[x]` the occurrence of `f` has the bound variable as its
actual argument. Both the binder and the dependency survive instantiation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Mettapedia.OSLF.Binding (Signature Term Args Ctx Var MetaArity castTermCtx)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise HypotheticalInference)
open Hosting.Premises (ContextualInference)

variable {H : Sorts} {V : Type}

abbrev constructors (d : Declarations H) := CollectionSplices.extend (.ofList d.constructors)
abbrev objects (d : Declarations H) (V : Type) := Constructor.signature (constructors d) V

/-- Split at the supplied dependency count before instantiating the
rule's sort parameters. -/
def telescope : Nat → Ty H V → List (Ty H V) × Ty H V
  | n+1, ⟨.arrow a b,h⟩ =>
    have ok : a.formed H (fun _ => true) ∧ b.formed H (fun _ => true) := by
      simpa only [SortExpr.formed,Bool.and_eq_true] using h
    let rest := telescope n ⟨b,ok.2⟩
    (⟨a,ok.1⟩ :: rest.1,rest.2)
  | _,t => ([],t)

theorem telescope_fold (bs : List (Ty H V)) (t : Ty H V) :
    telescope bs.length (bs.foldr Ty.arrow t) = (bs,t) := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    change (a :: (telescope bs.length (bs.foldr Ty.arrow t)).1,
      (telescope bs.length (bs.foldr Ty.arrow t)).2) = _
    rw [ih]

/-- Recover exactly the original arrow type, including every unapplied
arrow in the functional result. -/
theorem telescope_type (n : Nat) (a : Ty H V) :
    (telescope n a).1.foldr Ty.arrow (telescope n a).2 = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    obtain ⟨e,h⟩ := a
    cases e with
    | arrow l r =>
      have valid : l.formed H (fun _ => true) ∧ r.formed H (fun _ => true) := by
        simpa only [SortExpr.formed,Bool.and_eq_true] using h
      exact congrArg (Ty.arrow ⟨l,valid.1⟩) (ih ⟨r,valid.2⟩)
    | _ => rfl

structure Environment (d : Declarations H) (V : Type) where
  context : List (String × Ty H V)
  dependencies : List (String × Nat) := []
  captures : ImplicitArguments.Captures H V := []

variable {d : Declarations H} (E : Environment d V)

/-- A written dependency telescope takes precedence over implicit
capture. An arrow-valued formal with neither keeps its whole type. -/
def arity (p : String × Ty H V) : List (Ty H V) × Ty H V :=
  match E.dependencies.lookup p.1 with
  | some n => telescope n p.2
  | none => (((E.captures.lookup p.1).map ImplicitArguments.Telescope.parameters).getD [],p.2)

theorem whole_value {x t} (bare : ((E.dependencies.lookup x).getD 0) = 0)
    (closed : ((E.captures.lookup x).map ImplicitArguments.Telescope.parameters).getD [] = []) :
    arity E (x,t) = ([],t) := by
  cases h : E.dependencies.lookup x with
  | none => simp [arity,h,closed]
  | some n =>
    have zero : n = 0 := by simpa [h] using bare
    simp [arity,h,zero,telescope]

theorem declared_arguments {x t} (ds : List (Ty H V))
    (declared : E.dependencies.lookup x = some ds.length) :
    arity E (x,ds.foldr Ty.arrow t) = (ds,t) := by
  simp only [arity,declared,telescope_fold]

abbrev frame : Frame (objects d V) :=
  ⟨Fin E.context.length, fun i => arity E (E.context.get i)⟩

abbrev terms : Signature :=
  Mettapedia.OSLF.Binding.ContextualFamily.signature (objects d V) (frame E).arity

abbrev Typed (Γ : List (Ty H V)) := Σ s, Term (terms E) Γ s

structure Supply (H : Sorts) (V : Type) where
  sorts : List (Ty H V)
  tails : ParametricDecode.Remainders

def Supply.isEmpty (s : Supply H V) := s.sorts.isEmpty && s.tails.consumed

abbrev Read (H : Sorts) (V : Type) := StateT (Supply H V) (Except String)

def next : Read H V (Ty H V) := do
  let a :: rest := (← get).sorts | throw "missing sort argument"
  modify fun s => {s with sorts := rest}
  return a

def readArguments {F : Type → Type} (s : Scheme H F) :
    Read H V (Parameter s.names → Ty H V) := do
  let input := (← get).sorts
  let args := input.take s.names.length
  if h : args.length = s.names.length then
    modify fun st => {st with sorts := input.drop s.names.length}
    return fun x => args.get ⟨s.names.idxOf x.val, h.symm ▸ List.idxOf_lt_length_of_mem x.property⟩
  throw "missing sort arguments"

/-- Read a binder prefix as the intrinsic argument of its operator. -/
def unbind {Γ : List (Ty H V)} (n : Nat) (t : Typed E Γ) :
    Except String (Σ bs : List (Ty H V), Typed E (bs ++ Γ)) :=
  match n with
  | 0 => pure ⟨[],t⟩
  | n+1 => do
    match t with
    | ⟨_,.op (.inl ⟨.lambda a b,_⟩) (.cons body .nil)⟩ =>
      let ⟨bs,s,u⟩ ← unbind (Γ := a :: Γ) n ⟨b,body⟩
      return ⟨bs ++ [a],s,castTermCtx (by simp) u⟩
    | _ => throw "expected a binder"

variable {E} {Γ : List (Ty H V)} [DecidableEq V]

def expect (t : Typed E Γ) (s : Ty H V) : Except String (Term (terms E) Γ s) :=
  if h : t.1 = s then pure (h ▸ t.2) else throw "sort mismatch"

def pack : (ps : List (MetaArity (terms E))) → List (Typed E Γ) →
    Except String (Args (terms E) ps Γ)
  | [], [] => pure .nil
  | (bs,s) :: tail, t :: rest => do
    let ⟨locals,v⟩ ← unbind E bs.length t
    if h : locals = bs then
      return .cons (castTermCtx (congrArg (· ++ Γ) h) (← expect v s)) (← pack tail rest)
    throw "the binding telescope does not match the argument"
  | _, _ => throw "wrong number of arguments"

theorem pack_length {ps : List (MetaArity (terms E))} {values : List (Typed E Γ)}
    {args : Args (terms E) ps Γ} (ok : pack ps values = .ok args) :
    ps.length = values.length := by
  induction ps generalizing values with
  | nil => cases values <;> first | rfl | contradiction
  | cons p ps ih =>
    obtain ⟨bs,s⟩ := p
    cases values with
    | nil => contradiction
    | cons t rest =>
      rw [pack] at ok
      cases h : unbind E bs.length t with
      | error => rw [h] at ok; contradiction
      | ok v =>
        obtain ⟨locals,v⟩ := v
        simp only [h,bind,Except.bind] at ok
        split at ok
        · cases e : expect v s with
          | error => rw [e] at ok; contradiction
          | ok x =>
            simp only [e] at ok
            cases tail : pack ps rest with
            | error => rw [tail] at ok; contradiction
            | ok => exact congrArg Nat.succ (ih tail)
        · contradiction

def operation (op : Constructor.Operator (constructors d) V)
    (args : List (Typed E Γ)) : Except String (Typed E Γ) := do
  return ⟨op.result,.op (.inl ⟨op,rfl⟩) (← pack op.arity args)⟩

def position {A : Type} (test : A → Bool) (xs : List A) : Option (Fin xs.length) :=
  let i := xs.findIdx test
  if hi : i < xs.length then some ⟨i,hi⟩ else none

def formal (i : Fin E.context.length) (args : List (Typed E Γ)) : Except String (Typed E Γ) := do
  let p := (frame E).arity i
  return ⟨p.2, .op (.inr (.mk i)) (← pack (p.1.map (fun t => ([],t))) args)⟩

/-- Successful reconstruction confirms the parameter count at every
use. An incorrect suggestion of arity cannot be silently accepted. -/
theorem formal_length {i : Fin E.context.length} {values : List (Typed E Γ)}
    {v : Typed E Γ} (ok : formal i values = .ok v) :
    (arity E (E.context.get i)).1.length = values.length := by
  unfold formal at ok
  cases h : pack (((frame E).arity i).1.map (fun t => ([],t))) values with
  | error => dsimp only at ok; rw [h] at ok; contradiction
  | ok => simpa only [List.length_map] using pack_length h

def variableAt (Γ : List (Ty H V)) (i : Nat) : Except String (Σ s, Var Γ s) :=
  match Γ, i with
  | [], _ => throw "out of scope"
  | t :: _, 0 => pure ⟨t,.zero⟩
  | _ :: tail, i+1 => do
    let ⟨s,v⟩ ← variableAt tail i
    return ⟨s,.succ v⟩

/-- The suffix of the ordinary object telescope is the common
outer context. Additional inner binders shift its projections, while
the hypotheses and element binders in the caller are inaccessible. -/
def occurrence (outside : Nat) (i : Fin E.context.length) (values : List (Typed E Γ)) :
    Except String (Typed E Γ) := do
  let name := (E.context.get i).1
  if (E.dependencies.lookup name).isSome then return ← formal i values
  let bs := ((E.captures.lookup name).map ImplicitArguments.Telescope.parameters).getD []
  unless values.isEmpty && bs.length + outside ≤ Γ.length do
    throw s!"incorrect dependency scope for {name}"
  let actual ← (List.range bs.length).mapM fun j => do
    let ⟨a,v⟩ ← variableAt Γ (Γ.length - outside - bs.length + j)
    return (⟨a,.var v⟩ : Typed E Γ)
  formal i actual

def declared (d : Declarations H) (label : String) :
    Read H V (Constructor.Operator (constructors d) V) := do
  let some i := position (fun c => c.body.label == label) d.constructors
    | throw s!"undeclared constructor {label}"
  let σ ← readArguments (d.constructors.get i)
  return .declared ⟨.inl i,σ⟩

def applyValue (fn arg : Typed E Γ) : Except String (Typed E Γ) := do
  match fn with
  | ⟨_, .op (.inl ⟨.lambda a b,_⟩) (.cons body .nil)⟩ =>
    let value ← expect arg a
    return ⟨b, .op (.inl ⟨.substitute a b,rfl⟩) (.cons body (.cons value .nil))⟩
  | _ => throw "application expects a formal or an abstraction"

variable (E)

mutual
/-- The sort arguments are consumed in the order in which the source
generates its unknowns. Each assembled spine checks every actual field. -/
def descend (outside : Nat) (tail : (scope : List (Ty H V)) → String → Read H V (Typed E scope))
    (Γ : List (Ty H V)) : Pattern → Read H V (Typed E Γ)
  | .bvar i => do
    let ⟨s,v⟩ ← variableAt Γ i
    return ⟨s,.var v⟩
  | .fvar x => do
    if let some i := position (fun p => p.1 == x) E.context then occurrence outside i []
    else operation (← declared d x) []
  | .apply f args => do
    if f = Pattern.evalHead then
      let value ← match args with
        | .fvar x :: values => do
          let some i := position (fun p => p.1 == x) E.context
            | throw s!"undeclared formal {x}"
          occurrence outside i (← descendList outside tail Γ values)
        | fn :: values => do
          let fn ← descend outside tail Γ fn
          let args ← descendList outside tail Γ values
          (args.foldlM applyValue fn : Except String _)
        | [] => throw "missing formal"
      let s ← next
      return ⟨s,← expect value s⟩
    let op ← declared d f
    operation op (← descendList outside tail Γ args)
  | .lambda _ body => do
    let a ← next
    let ⟨b,u⟩ ← descend outside tail (a :: Γ) body
    return ⟨.arrow a b,.op (.inl ⟨.lambda a b,rfl⟩) (.cons u .nil)⟩
  | .multiLambda n _ body => do
    let a ← next
    let ⟨b,u⟩ ← descend outside tail (List.replicate n a ++ Γ) body
    return ⟨.arrow a.multiBinder b,.op (.inl ⟨.multiLambda a b n,rfl⟩) (.cons u .nil)⟩
  | .subst body replacement => do
    let a ← next
    let ⟨b,u⟩ ← descend outside tail (a :: Γ) body
    let v ← expect (← descend outside tail Γ replacement) a
    return ⟨b, .op (.inl ⟨.substitute a b,rfl⟩) (.cons u (.cons v .nil))⟩
  | .collection k elems rest => do
    let a ← next
    let fields ← descendList outside tail Γ elems
    match rest with
    | none => operation (.collection k a elems.length) fields
    | some x =>
      let site := CollectionSplices.spread (.ofList d.constructors) ⟨k,elems.length⟩ a
      operation (.declared site) (fields ++ [← tail Γ x])
termination_by structural pat => pat

def descendList (outside : Nat) (tail : (scope : List (Ty H V)) → String → Read H V (Typed E scope))
    (Γ : List (Ty H V)) : List Pattern → Read H V (List (Typed E Γ))
  | [] => pure []
  | x :: xs => return (← descend outside tail Γ x) :: (← descendList outside tail Γ xs)
termination_by structural xs => xs
end

theorem descendList_mapM (outside : Nat) (tail : (scope : List (Ty H V)) → String → Read H V (Typed E scope))
    (Γ : List (Ty H V)) (xs : List Pattern) :
    descendList E outside tail Γ xs = xs.mapM (descend E outside tail Γ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [descendList,List.mapM_cons,ih]

/-- The extra binders for elements of a collection are internal to
the iteration. Their names are visible, their indices are not among
the written object variables. Insert the corresponding gaps before
resolving names in a pattern. -/
def shiftMembers (inner : Nat) (members : List Nat) (t : Pattern) : Pattern :=
  members.foldl (fun u i => Substitution.liftBVars (inner + i) 1 u) t

theorem shiftMembers_empty (inner : Nat) (t : Pattern) :
    shiftMembers inner [] t = t := rfl

theorem shiftMembers_cons (n : Nat) (is : List Nat) (t : Pattern) :
    shiftMembers n (0 :: is.map (· + 1)) t =
      shiftMembers (n+1) is (Substitution.liftBVars n 1 t) := by
  simp only [shiftMembers,List.foldl_cons,List.foldl_map,Nat.add_zero]
  simp only [Nat.add_comm,Nat.add_left_comm]

/-- A local member can be a whole collection. A use as a remainder
reads that member at its own position, even when it shadows a formal. -/
def resolve (outside : Nat) (Γ : List (Ty H V)) (names : List (Option String))
    (x : String) (values : List (Typed E Γ)) : Except String (Typed E Γ) := do
  match names.findIdx? (· == some x) with
  | some i =>
    unless values.isEmpty do throw s!"local variable {x} cannot take dependency arguments"
    let ⟨a,v⟩ ← variableAt Γ i
    return ⟨a,.var v⟩
  | none =>
    let some i := position (fun p => p.1 == x) E.context
      | throw s!"unknown variable {x}"
    occurrence outside i values

/-- Remainder arguments are supplied at the position of the final field,
which can lie below additional binders. Any surrounding member slots
must be skipped by written indices just as in an ordinary argument. -/
def remainder (names : List (Option String)) (inner : Nat) (members : List Nat)
    (Γ : List (Ty H V)) (x : String) : Read H V (Typed E Γ) := do
  let (args,rest) ← ParametricDecode.Remainders.take x (← get).tails
  modify fun s => {s with tails := rest}
  let extra := Γ.length - names.length
  let visible := List.replicate extra none ++ names
  let values ← args.mapM fun t =>
    descend E names.length (fun _ _ => throw "open argument of a remainder") Γ
      (CoreReduction.bindNames visible (shiftMembers (extra + inner) members t))
  resolve E names.length Γ visible x values

def term (Γ : List (Ty H V)) (names : List (Option String))
    (inner : Nat) (members : List Nat) (t : Pattern) : Read H V (Typed E Γ) :=
  descend E names.length (remainder E names inner members) Γ
    (CoreReduction.bindNames names (shiftMembers inner members t))

/-- A declared relation and an observation of steps, equations or paths
are different sorts of judgment. Their names cannot collide. -/
abbrev Head (d : Declarations H) := Fin d.judgments.length ⊕ Judgments.Claim

abbrev before : Parameter ["A","B"] := ⟨"A", by simp⟩
abbrev after : Parameter ["A","B"] := ⟨"B", by simp⟩

def observation (H : Sorts) : Scheme H Relation :=
  ⟨["A","B"],by decide,⟨"relation",[⟨"source",[],.param before⟩],[⟨"target",[],.param after⟩]⟩⟩

abbrev relationTable (js : List (Scheme H ParametricDecode.Judgment)) : Schemes H Relation where
  Site := Fin js.length ⊕ Judgments.Claim
  entry := fun
    | .inl i => Scheme.mk (js.get i).names (js.get i).distinct (js.get i).body.form
    | .inr _ => observation H

abbrev relations (d : Declarations H) := relationTable d.judgments

abbrev arities (d : Declarations H) (V : Type) :=
  SortInstantiation.arities (constructors d) (relations d) V

abbrev At (Γ : List (Ty H V)) := JudgmentAt (arities d V) (frame E) Γ

/-- Binders with names are read as the corresponding projections. -/
abbrev Scope (H : Sorts) (V : Type) := List (Option String × Ty H V)
def body (scope : Scope H V) (p : Pattern) : Read H V (Typed E (scope.map Prod.snd)) :=
  term E _ (scope.map Prod.fst) 0 [] p

def readCall {Γ : List (Ty H V)} (read : Pattern → Read H V (Typed E Γ)) (j : Judgments.Call) :
    Read H V (At E Γ) := do
  let some i := position (fun c => c.body.form.label == j.head) d.judgments
    | throw s!"undeclared judgment {j.head}"
  let σ ← readArguments (d.judgments.get i)
  let head : Occurrence (relations d) V := ⟨.inl i,σ⟩
  return ⟨head,← pack (arities d V head) (← j.args.mapM read)⟩

def call (scope : Scope H V) (j : Judgments.Call) :
    Read H V (At E (scope.map Prod.snd)) := readCall E (body E scope) j

def observe {Γ : List (Ty H V)} (claim : Judgments.Claim) (left right : Typed E Γ)
    (ends : Option (Ty H V × Ty H V)) : Except String (At E Γ) := do
  let result := match claim with
    | .holds .step | .path => right.1
    | .holds .equation | .apart => left.1
  let (a,b) := ends.getD (left.1,result)
  let head : Occurrence (relations d) V :=
    ⟨.inr claim, fun x => if x.val = "A" then a else b⟩
  return ⟨head, ← pack (arities d V head) [left,right]⟩

abbrev ParameterTerms (cs : Schemes H Constructor) {V : Type}
    (A : Frame (Constructor.signature cs V)) :=
  Mettapedia.OSLF.Binding.ContextualFamily.signature _ A.arity

/-- A call retains its local binders and assumptions. A test and an
iteration likewise open an actual telescope. The element variable of an
iteration is local to its body, independently of any sibling iteration. -/
inductive Condition (cs : Schemes H Constructor) (rs : Schemes H Relation) {V : Type}
    (A : Frame (Constructor.signature cs V)) : List (Ty H V) → Type where
  | claim {Γ : List (Ty H V)} (q : HypotheticalPremise (SortInstantiation.arities cs rs V) A Γ) :
      Condition cs rs A Γ
  | fresh {Γ : List (Ty H V)} (Δ : List (Ty H V))
      (name term : Σ s, Term (ParameterTerms cs A) (Δ ++ Γ) s) : Condition cs rs A Γ
  | literal {Γ : List (Ty H V)} (Δ : List (Ty H V)) (spelling : String)
      (term : Σ s, Term (ParameterTerms cs A) (Δ ++ Γ) s) : Condition cs rs A Γ
  | each {Γ : List (Ty H V)} (Δ : List (Ty H V)) (k : Syntax.CollType) (a : Ty H V)
      (values : Term (ParameterTerms cs A) (Δ ++ Γ) (.collection k a))
      (n : Nat) (body : Fin n → Condition cs rs A (a :: (Δ ++ Γ))) : Condition cs rs A Γ

abbrev Obligation := Condition (constructors d) (relations d) (frame E)

abbrev Premise := HypotheticalPremise (arities d V) (frame E) []

section
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {A : Frame (Constructor.signature cs V)}
omit [DecidableEq V]

/-- A source with no side conditions has a projection into the ordinary
sequent calculus. There is no rule discarding a test or an iteration. -/
def Condition.sequent {Γ : List (Ty H V)} (p : Condition cs rs A Γ) :
    Option (HypotheticalPremise (SortInstantiation.arities cs rs V) A Γ) :=
  match p with
  | .claim q => some q
  | _ => none

theorem Condition.sequent_iff {Γ : List (Ty H V)} (p : Condition cs rs A Γ)
    (q : HypotheticalPremise (SortInstantiation.arities cs rs V) A Γ) :
    p.sequent = some q ↔ p = .claim q := by
  cases p <;> simp [sequent]

end

abbrev types (s : Scope H V) := s.map Prod.snd
abbrev Locals (s g : Scope H V) := List (At E (types s ++ types g))

def inScope (s g : Scope H V) (members : List Nat) (t : Pattern) :
    Read H V (Typed E (types s ++ types g)) :=
  term E _ ((s ++ g).map Prod.fst) s.length members t

def localCall (s g : Scope H V) (members : List Nat) (j : Judgments.Call) :
    Read H V (At E (types s ++ types g)) :=
  readCall E (inScope E s g members) j

def entry (s g : Scope H V) (x : String) : Except String (Typed E (types s ++ types g)) :=
  resolve E (s.length + g.length) _ ((s ++ g).map Prod.fst) x []

/-- The member sort is extracted from the carrier, with its equation
kept to type the occurrence. -/
def element (s : Ty H V) :
    Except String (Σ k : Syntax.CollType, {a : Ty H V // s = Ty.collection k a}) :=
  match s with
  | ⟨.collection k a,h⟩ =>
    return ⟨k,⟨a,by simpa only [SortExpr.formed] using h⟩,rfl⟩
  | _ => throw "the quantified parameter is not a collection"

def transport {α : Type} (P : α → Type) {a b : α} (e : a = b) (v : P a) : P b := e ▸ v

omit [DecidableEq V] in
theorem extendScope (s g : Scope H V) (bs : List (Ty H V)) :
    types (bs.map (none,·) ++ s) ++ types g = bs ++ (types s ++ types g) := by
  simp [types,List.map_map,Function.comp_def]

def thin {Γ : List (Ty H V)} (a : Ty H V) (hs : List (At E Γ)) : List (At E (a :: Γ)) :=
  hs.map (fun j => j.weaken ([a] : List (Ty H V)))

mutual
/-- Names and hypotheses opened at one premise are local to its subtree.
At an iteration, values are substituted for the element only in its
body. Local binders of enclosed judgments still have their original
order. -/
def premises (s g : Scope H V) (members : List Nat) (hs : Locals E s g) :
    ParametricDecode.Hypothesis (Ty H V) → Read H V (List (Obligation E (types g)))
  | .call fact => do return [.claim ⟨types s,hs,← localCall E s g members fact⟩]
  | .assuming fact ps => do
    let assumption ← localCall E s g members fact
    conditions s g members (assumption :: hs) ps
  | .fresh x a ps => do
    let scope : Scope H V := (some x,a) :: s
    let localFacts : Locals E scope g := thin E a hs
    conditions scope g members localFacts ps
  | .proving claim bs ends l r => do
    let scope : Scope H V := bs.map (none,·) ++ s
    let answer ← observe E claim (← inScope E scope g members l) (← inScope E scope g members r) ends
    let binders := types scope
    let localFacts : Locals E scope g :=
      transport (fun Γ => List (At E Γ)) (extendScope s g bs).symm (hs.map (·.weaken bs))
    return [.claim ⟨binders,localFacts,answer⟩]
  | .absent x t => do
    let subject ← inScope E s g members t
    if (s ++ g).any (·.1 == some x) || E.context.any (·.1 == x) then
      return [.fresh (types s) (← entry E s g x) subject]
    return [.literal (types s) x subject]
  | .each xs x p => do
    let ⟨ty,carrier⟩ ← entry E s g xs
    let ⟨k,a,eq⟩ ← element ty
    let nested : Scope H V := (some x,a) :: (s ++ g)
    have context : types nested = a :: (types s ++ types g) := by simp [nested,types]
    let localFacts : Locals E [] nested :=
      transport (fun Γ => List (At E Γ)) context.symm (thin E a hs)
    let indices := 0 :: members.map (· + (s.length+1))
    let body ← premises [] nested indices localFacts p
    let obligations := transport (fun Γ => List (Obligation E Γ)) context body
    return [.each (types s) k a (transport (Term (terms E) (types s ++ types g)) eq carrier)
      obligations.length obligations.get]

termination_by structural h => h

def conditions (s g : Scope H V) (members : List Nat) (hs : Locals E s g) :
    List (ParametricDecode.Hypothesis (Ty H V)) → Read H V (List (Obligation E (types g)))
  | [] => pure []
  | p :: ps => do
    let first ← premises s g members hs p
    return first ++ (← conditions s g members hs ps)
termination_by structural hs => hs
end

def conclusion : ParametricDecode.Goal → Read H V (At E [])
  | .judgment goal => call E [] goal
  | .rewriting l r => do observe E (.holds .step) (← body E [] l) (← body E [] r) none
  | .equation l r => do observe E (.holds .equation) (← body E [] l) (← body E [] r) none

abbrev Inference (d : Declarations H) (V : Type) := HypotheticalInference (arities d V)

/-- A rule body over the signature and context determined by the source. -/
abbrev Components := List (Premise E) × At E []

mutual
/-- Record explicit argument counts, including applications nested in
arguments. A bare use of an arrow-valued formal reads a function value.
Bound names have already become projections at this point. -/
def applications : Pattern → List (String × Nat)
  | .apply op args =>
    let head := match args with
      | .fvar name :: xs => if op == Pattern.evalHead then [(name,xs.length)] else []
      | _ => []
    head ++ applicationsList args
  | .lambda _ t | .multiLambda _ _ t => applications t
  | .subst t u => applications t ++ applications u
  | .collection _ xs _ => applicationsList xs
  | _ => []
termination_by structural t => t

def applicationsList : List Pattern → List (String × Nat)
  | [] => []
  | t::ts => applications t ++ applicationsList ts
termination_by structural ts => ts
end

theorem application_spine (x : String) (xs : List Pattern) :
    applications (.apply Pattern.evalHead (.fvar x :: xs)) =
      (x,xs.length) :: applicationsList xs := by
  simp [applications,applicationsList]

def uses (scope : List (Option String)) (p : Pattern) :=
  applications (CoreReduction.bindNames scope p)

mutual
def premiseUses {S : Type} (scope : List (Option String)) :
    ParametricDecode.Hypothesis S → List (String × Nat)
  | .call fact => fact.args.flatMap (uses scope)
  | .fresh x _ ps => premisesUses (some x :: scope) ps
  | .assuming fact ps => fact.args.flatMap (uses scope) ++ premisesUses scope ps
  | .proving _ _ _ l r => uses scope l ++ uses scope r
  | .absent _ t => uses scope t
  | .each _ x p => premiseUses (some x :: scope) p
termination_by structural p => p

def premisesUses {S : Type} (scope : List (Option String)) :
    List (ParametricDecode.Hypothesis S) → List (String × Nat)
  | [] => []
  | p :: ps => premiseUses scope p ++ premisesUses scope ps
termination_by structural ps => ps
end

def goalUses : ParametricDecode.Goal → List (String × Nat)
  | .judgment goal => goal.args.flatMap (uses [])
  | .rewriting l r | .equation l r => uses [] l ++ uses [] r

/-- Binding by a pattern and supplying the subject of a call are
different operations. Only the former inherits local object binders. -/
inductive ParameterOrigin where
  | matched
  | supplied
  deriving DecidableEq

def mentions (name : String) (p : Pattern) :=
  (CoreReduction.bindNames [] p).freeFvarNames.contains name

mutual
def firstUse {S : Type} (x : String) : ParametricDecode.Hypothesis S → Option ParameterOrigin
  | .proving _ _ _ l r =>
    if mentions x l then some .supplied else if mentions x r then some .matched else none
  | .call c => if c.args.any (mentions x) then some .matched else none
  | .assuming c ps => if c.args.any (mentions x) then some .supplied else firstIn x ps
  | .fresh y _ ps => if x = y then none else firstIn x ps
  | .each xs y p =>
    if x = xs then some .supplied else if x = y then none else firstUse x p
  | .absent .. => none
termination_by structural p => p

def firstIn {S : Type} (x : String) : List (ParametricDecode.Hypothesis S) → Option ParameterOrigin
  | [] => none
  | p :: ps => firstUse x p <|> firstIn x ps
termination_by structural ps => ps
end

def callerParameter {S : Type} (r : ParametricDecode.Rule S) (x : String) : Bool :=
  match r.goal with
  | .judgment _ => true
  | .rewriting l _ => !mentions x l && decide (firstIn x r.hypotheses = some .supplied)
  | .equation l t => !mentions x l && !mentions x t &&
      decide (firstIn x r.hypotheses = some .supplied)

/-- A judgment introduces its parameters at the declared telescope.
A bare parameter keeps its whole type there, even when its only use is
below an object binder. A written application supplies the arguments of
an arrow-valued parameter. A rewrite can also bind by matching. -/
def dependencies {S : Type} (r : ParametricDecode.Rule S) : List (String × Nat) :=
  let written := match r.bindings with
    | some spec => spec.dependencies.map fun (x,ds) => (x,ds.length)
    | none => premisesUses [] r.hypotheses ++ goalUses r.goal
  written ++ (r.context.filter fun p => callerParameter r p.1).map fun (x,_) => (x,0)

def environment (d : Declarations H) (r : ParametricDecode.Rule (Ty H V)) :
    Environment d V := ⟨r.context,dependencies r,[]⟩

def inferred (d : Declarations H) (r : ParametricDecode.Rule (Ty H V)) (ts : List (Ty H V)) :
    Option (ImplicitArguments.Captures H V) := do
  let p ← (SortInference.collect d r).toOption
  let reads ← ImplicitArguments.readScopes p ts
  return ImplicitArguments.table reads r.context

/-- Scope formation occurs at the chosen sort assignment. A different
assignment can change the common telescope of an implicit argument. -/
def atSorts (d : Declarations H) (r : ParametricDecode.Rule (Ty H V)) (ts : List (Ty H V)) :
    Environment d V :=
  { environment d r with captures := (inferred d.signatureOnly r ts).getD [] }

/-- An undeclared argument list cannot turn a caller value into a
function of the names introduced inside a request. -/
theorem input_parameter {r : ParametricDecode.Rule (Ty H V)} {x t}
    (caller : callerParameter r x) (declared : (x,t) ∈ r.context) (implicit : r.bindings = none)
    (bare : (premisesUses [] r.hypotheses ++ goalUses r.goal).lookup x = none)
    (d : Declarations H) (ts : List (Ty H V)) :
    arity (atSorts d r ts) (x,t) = ([],t) := by
  let ctx := r.context.filter fun p => callerParameter r p.1
  have included : (x,t) ∈ ctx := List.mem_filter.mpr ⟨declared,caller⟩
  have found : (ctx.map fun (y,_) => (y,(0 : Nat))).lookup x = some 0 := by
    clear_value ctx
    induction ctx with
    | nil => contradiction
    | cons h rest ih =>
      obtain ⟨y,a⟩ := h
      by_cases same : x = y
      · simp [same]
      · have kept := ih ((List.mem_cons.mp included).resolve_left (fun h => same (Prod.mk.inj h).1))
        simp [List.lookup,kept,show (x == y) = false by simpa using same]
  have assigned : (dependencies r).lookup x = some 0 := by
    simp only [dependencies,implicit,List.lookup_append,bare]
    exact found
  simp only [arity,atSorts,environment,assigned,telescope]

theorem judgment_parameter {r : ParametricDecode.Rule (Ty H V)} {c x t}
    (concludes : r.goal = .judgment c) (declared : (x,t) ∈ r.context)
    (implicit : r.bindings = none)
    (bare : (premisesUses [] r.hypotheses ++ goalUses r.goal).lookup x = none)
    (d : Declarations H) (ts : List (Ty H V)) :
    arity (atSorts d r ts) (x,t) = ([],t) :=
  input_parameter (by simp [callerParameter,concludes]) declared implicit bare d ts

theorem first_request {r : ParametricDecode.Rule (Ty H V)} {x t l u h ps bs ends a b}
    (movement : r.goal = .rewriting l u) (unbound : mentions x l = false)
    (first : r.hypotheses = .proving h bs ends a b :: ps) (asked : mentions x a)
    (declared : (x,t) ∈ r.context) (implicit : r.bindings = none)
    (bare : (premisesUses [] r.hypotheses ++ goalUses r.goal).lookup x = none)
    (d : Declarations H) (ts : List (Ty H V)) :
    arity (atSorts d r ts) (x,t) = ([],t) :=
  input_parameter (by simp [callerParameter,movement,unbound,first,firstIn,firstUse,asked]) declared implicit bare d ts

theorem implicit_arity {r : ParametricDecode.Rule (Ty H V)} {ts p reads x t}
    (seen : SortInference.collect d r = .ok p)
    (closed : ImplicitArguments.readScopes p ts = some reads)
    (known : (x,t) ∈ r.context) (bare : (dependencies r).lookup x = none) :
    arity (atSorts d r ts) (x,t) =
      ((ImplicitArguments.bindName reads x).parameters,t) := by
  change SortInference.collect d.signatureOnly r = .ok p at seen
  simp only [arity,atSorts,environment,bare,inferred,seen,Except.toOption,
    bind,Option.bind,closed,pure,Option.map_some,Option.getD_some,ImplicitArguments.lookup _ known]

omit [DecidableEq V] in
/-- Recover a typed projection from a position, without requiring the
other sorts in the telescope to be decidable. -/
theorem projection_at {Γ : List (Ty H V)} {i : Nat} {s : Ty H V}
    (found : Γ[i]? = some s) : ∃ v, variableAt Γ i = .ok ⟨s,v⟩ := by
  induction Γ generalizing i with
  | nil => simp at found
  | cons a Γ ih =>
    cases i with
    | zero =>
      have e : a = s := Option.some.inj found
      subst s
      exact ⟨.zero,rfl⟩
    | succ i =>
      obtain ⟨v,hv⟩ := ih (i := i) found
      exact ⟨.succ v,by simp [variableAt,hv]⟩

/-- At every use, a shared dependency is projected from the ordinary
binders at that use. Any local parameters of the surrounding sequent
are beyond the selected positions. -/
theorem captured_projection {r : ParametricDecode.Rule (Ty H V)} {ts p reads x t Γ}
    (seen : SortInference.collect d r = .ok p)
    (closed : ImplicitArguments.readScopes p ts = some reads)
    (known : (x,t) ∈ r.context) (bare : (dependencies r).lookup x = none)
    (use : (x,Γ) ∈ reads.all) (outside : List (Ty H V))
    (i : Fin (arity (atSorts d r ts) (x,t)).1.length) :
    ∃ v, variableAt (Γ ++ outside) ((Γ ++ outside).length - outside.length -
      (arity (atSorts d r ts) (x,t)).1.length + i.val) =
        .ok ⟨(arity (atSorts d r ts) (x,t)).1.get i,v⟩ := by
  have inside : List.IsSuffix (arity (atSorts d r ts) (x,t)).1 Γ := by
    rw [implicit_arity seen closed known bare]
    exact ImplicitArguments.inferred_at reads use
  apply projection_at
  simp only [List.length_append,Nat.add_sub_cancel]
  rw [List.getElem?_append_left (by have := inside.length_le; omega)]
  exact ImplicitArguments.projection inside i

def inference (b : Components E) : Inference d V :=
  ⟨frame E, [], b.1, b.2⟩

/-- A formation with its guard tree and its intrinsically typed conclusion. -/
abbrev RuleBody (E : Environment d V) := List (Obligation E []) × At E []

/-- Reconstruction checks all the terms of a proposed assignment.
In particular an assignment with the wrong number of choices is refused. -/
def reconstruct (d : Declarations H) (r : ParametricDecode.Rule (Ty H V))
    (choices : List (Ty H V)) : Except String (RuleBody (atSorts d r choices)) := do
  unless (inferred d.signatureOnly r choices).isSome do throw "unresolved object dependency"
  let env := atSorts d.signatureOnly r choices
  let action : Read H V (RuleBody env) := do
    let pre ← conditions env [] [] [] [] r.hypotheses
    return (pre, ← conclusion env r.goal)
  let (result,rest) ← action.run ⟨choices,r.tails⟩
  unless rest.isEmpty do throw "extra sort arguments"
  return result

/-- Precisely the purely hypothetical fragment of the general reader. -/
def claims (b : Components E) : RuleBody E := (b.1.map .claim,b.2)

omit [DecidableEq V] in
theorem project {ps : List (Obligation E [])} {qs : List (Premise E)} :
    ps.mapM Condition.sequent = some qs ↔ ps = qs.map .claim := by
  rw [List.mapM_eq_some_iff_forall₂]
  induction ps generalizing qs with
  | nil => cases qs <;> simp
  | cons p tail ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      rw [List.forall₂_cons,ih,Condition.sequent_iff,List.map_cons,List.cons.injEq]

def sequents (d : Declarations H) (r : ParametricDecode.Rule (Ty H V))
    (choices : List (Ty H V)) : Except String (Components (atSorts d r choices)) := do
  let (ps,c) ← reconstruct d r choices
  let some qs := ps.mapM Condition.sequent | throw "inference depends on a guard"
  return (qs,c)

theorem sequents_iff (d : Declarations H) (r : ParametricDecode.Rule (Ty H V))
    (ts : List (Ty H V)) (b : Components (atSorts d r ts)) :
    sequents d r ts = .ok b ↔ reconstruct d r ts = .ok (claims _ b) := by
  obtain ⟨qs,c⟩ := b
  unfold sequents
  cases h : reconstruct d r ts with
  | error msg => simp [bind,Except.bind]
  | ok pair =>
    obtain ⟨ps,j⟩ := pair
    simp only [bind,Except.bind]
    cases e : ps.mapM Condition.sequent with
    | none =>
      have ne : ps ≠ qs.map .claim := by
        intro same
        have used := (project _).mpr same
        rw [e] at used
        contradiction
      simp [claims,ne]
    | some qs' =>
      have same := (project _).mp e
      subst ps
      simp [claims,pure,Except.pure]
      intro _
      exact ⟨fun h => h ▸ rfl,fun equal => Option.some.inj
        ((project _).mpr equal |>.symm.trans e) |>.symm⟩

/-- Unknowns are read in allocation order. An unconstrained sort stays
unresolved, even when other occurrences of the same constructor are known. -/
def choices (p : SortInference.Problem H V) : Except String (List (Ty H V)) := do
  let some σ := Unification.solve p.constraints | throw "inconsistent sort constraints"
  let some ts := (List.range p.next).mapM (fun i => Unification.close? (σ i))
    | throw "unresolved sort arguments"
  return ts

def elaborate (d : Declarations H) (r : ParametricDecode.Rule (Ty H V))
    (position : SortInference.Position := .root) :
    Except String (Σ ts, Components (atSorts d r ts)) := do
  let p ← SortInference.constraints d r position
  let ts ← choices p
  return ⟨ts, ← sequents d r ts⟩

/-- A rule without local hypotheses uses the ordinary contextual inference
directly. A nonempty local context of variables remains on the judgment. -/
def contextual (r : Inference d V) : Except String (ContextualInference (arities d V)) :=
  if r.premises.all (fun p => p.hypotheses.isEmpty) then
    .ok ⟨r.frame,r.premises.map (fun p => ⟨p.judgment.head,p.binders ++ r.context,p.judgment.arguments⟩),
      ⟨r.conclusion.head, r.context, r.conclusion.arguments⟩⟩
  else .error "the premise has local assumptions"

/-- The inferred rule for one authored site. -/
def site (d : Declarations H) (r : Scheme H ParametricDecode.Rule) :
    Except String (ContextualInference (arities d (Parameter r.names))) :=
  match elaborate d r.body with
  | .error msg => .error msg
  | .ok ⟨ts,b⟩ => contextual (inference (atSorts d r.body ts) b)

/-- A finite family of ordinary contextual rules can be read precisely
when each declaration elaborates without local assumptions. -/
def admitted (d : Declarations H) : Bool :=
  d.rules.all (fun r => (site d r).toOption.isSome)

/-- Every rule has a distinct site and keeps its own sort telescope.
There is no enumeration of possible instances. -/
def family (d : Declarations H) (ok : admitted d) :
    SortInstantiation.Family (constructors d) (relations d) where
  Site := Fin d.rules.length
  Parameters i := Parameter (d.rules.get i).names
  rule i := (site d (d.rules.get i)).toOption.get
    (List.all_eq_true.mp ok _ (List.get_mem _ i))

/-- Reading back a compiled site recovers the inference at the original
declaration. This includes sites with identical labels. -/
theorem readBack (d : Declarations H) (ok : admitted d) (i : Fin d.rules.length) :
    Presentation.readBack ((family d ok).compile i) = (site d (d.rules.get i)).toOption := by
  exact (Presentation.readBack_compile ((family d ok).rule i)).trans (Option.some_get _)

/-- Local assumptions are interpreted by the hypothetical presentation
of the very same source rules. They are never promoted to global facts. -/
def scopedAdmitted (d : Declarations H) : Bool :=
  d.rules.all (fun r => (elaborate d r.body).toOption.isSome)

def scopedFamily (d : Declarations H) (ok : scopedAdmitted d) :
    SortInstantiation.HypotheticalFamily (constructors d) (relations d) where
  Site := Fin d.rules.length
  Parameters i := Parameter (d.rules.get i).names
  rule i :=
    let lifted := (elaborate d (d.rules.get i).body).toOption.get
      (List.all_eq_true.mp ok _ (List.get_mem _ i))
    inference (atSorts d (d.rules.get i).body lifted.1) lifted.2

#print axioms judgment_parameter
#print axioms first_request

end Mettapedia.GSLT.Compilation.Correctness.ParametricSource
