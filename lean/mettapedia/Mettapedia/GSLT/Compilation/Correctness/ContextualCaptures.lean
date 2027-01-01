module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.ArgumentSlots

public import Mettapedia.GSLT.Compilation.Correctness.BinderArguments
public import Mettapedia.GSLT.Compilation.Correctness.DependentNominal
public import Mettapedia.GSLT.Compilation.Correctness.LocalReplies
public import Mettapedia.GSLT.Compilation.Correctness.MovementReading
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications
public import Mettapedia.OSLF.MeTTaIL.NamedResolution

/-!
# Shared binder slots of ordinary clauses

A formal applied explicitly already has its function sort. A bare
formal below a binder depends on that binder, on either side of a rule
and in the answers of its premises. An equation reaches what its two
directions reach, so the direction of a rule does not matter here.

The source of a premise asks a question. A formal that stands only there
has one value, chosen outside the binders of the question. So the source
`Forall(^a.Same(a,x))` asks for one `x` that is the same as every `a`.

The same formal can stand below different binders. It depends on those
of its shallowest place. The names of these binders locate them at every
other place. If the names differ, the outermost binders correspond, and
so do slots without a name.

A step on a body runs at the place of the body, and its reply is then
available in that scope to the other premises. A test on the members of
a body runs there too. A test inside it stays in this scope, and its
collection is applied there like any other formal.

An exclusion `x # t` takes a binder away from the formals of `t` if `x`
means a binder around a place of such a formal. Any other `x` is a
parameter or a free name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Captures

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open CoreReduction (Anchors Binding exposed localGuard)
open BinderPositions (select)
open LbnfDecode (Decode)
open ParametricDecode (Hypothesis)
open DependentJudgments (remainderHead scopeSlot)
open DependentJudgments.Motion.LocalReplies (fold atSlots)

/-- The binders on which a formal depends, and the exclusions that take
others away from it. After an exclusion only names identify the binders
that are left. -/
structure Telescope extends Binding where
  tests : List FreshnessCondition

abbrev Env := List Telescope

def lookup (env : Env) (x : String) := env.find? (·.name == x)

def ofSource (env : Env) : Pattern → Option Telescope
  | .fvar x => lookup env x
  | _ => none

/-! ## Places of the formals -/

/-- An occurrence of a formal: the binders around it, nearest first, and
their sorts if the pattern determines them. In the `source` of a premise
the formal is not opened, but it has to be expressible there. -/
structure Place where
  name : String
  names : BinderPositions.Scope
  sorts : Option (List TypeExpr)
  source : Bool := false
  deriving DecidableEq

def root (x : String) : Place := {name := x, names := [], sorts := some []}

/-- A written application supplies the arguments at its own site.
The use of the function cannot take a binder away from the body
that supplied it. Its arguments can still contain implicit bodies. -/
def implicitSites (names : BinderPositions.Scope) (p : Pattern) :=
  (CoreReduction.sites .left names [] p).filter fun s => !CoreReduction.applicationAt p s.path

theorem implicitSites_iff (names : BinderPositions.Scope) (p : Pattern) (site) :
    site ∈ implicitSites names p ↔ site ∈ CoreReduction.sites .left names [] p ∧
      CoreReduction.applicationAt p site.path = false := by
  simp [implicitSites]

-- A use of p at q and a constructor taking both p and q.
example :
    (implicitSites [some "a"] (.apply Pattern.evalHead [.fvar "p",.fvar "q"])).map
      (fun s => (s.name,s.names)) = [("q",[some "a"])] ∧
    (implicitSites [some "a"] (.apply "Pair" [.fvar "p",.fvar "q"])).map
      (fun s => (s.name,s.names)) = [("p",[some "a"]),("q",[some "a"])] := by
  decide +kernel

/-- Follow an occurrence through an applied abstraction. The innermost
domain of its body comes from the actual argument. Unlike an ordinary
constructor this application supplies no field telescope of its own. -/
def atValue (l : LanguageDef.Source) (ctx : List (String × TypeExpr)) (around : List TypeExpr)
    (expected : Option TypeExpr) (p : Pattern) : List Nat → Option (List TypeExpr)
  | [] => some around
  | i :: is => do
    let sortOf := fun x => ((EquationSortInference.rootSorts l ctx x).getD []).head?
    match p with
    | .apply f [.lambda name b,v] =>
      if f == Pattern.evalHead then
        if i == 0 then return ← atValue l ctx ((← sortOf v) :: around) expected b is
        if i == 1 then return ← atValue l ctx around (sortOf v) v is
        none
      else
        let c ← EquationSortInference.constructorRule? l f
        let slot ← c.params[i]?
        atValue l ctx around (WellSorted.parameterType? slot) (← [.lambda name b, v][i]?) is
    | .apply f args =>
      let c ← EquationSortInference.constructorRule? l f
      let slot ← c.params[i]?
      atValue l ctx around (WellSorted.parameterType? slot) (← args[i]?) is
    | .lambda _ b =>
      guard (i == 0)
      let .arrow a t ← expected | none
      atValue l ctx (a :: around) (some t) b is
    | .collection k xs _ =>
      let (_,t) ← EquationSortInference.collectionSort? l k (← expected)
      atValue l ctx around (some t) (← xs[i]?) is
    | _ => none
termination_by structural path => path

/-- The places in a pattern that itself stands below the binders of `here`. -/
def placesIn (l : LanguageDef.Source) (ctx : List (String × TypeExpr)) (here : Place)
    (expected : Option TypeExpr) (p : Pattern) : List Place :=
  let q := CoreReduction.resolve [] p
  let type := expected.orElse fun _ => ((EquationSortInference.rootSorts l ctx q).getD []).head?
  (implicitSites here.names p).map fun s => {here with
    name := s.name
    names := s.names
    sorts := if s.names.isEmpty then some [] else do
      let around ← here.sorts
      let direct := type.bind fun t =>
        (EquationSortInference.occurrenceAt? l around t q s.path).map (·.binders)
      let bs ← direct <|> atValue l ctx around type p s.path
      guard (bs.length = s.names.length)
      return bs}

/-- A shallowest place of a formal. Among those of one depth, prefer the
first one whose sorts are known. -/
def shallowest : List Place → Option Place
  | [] => none
  | p :: ps => match shallowest ps with
    | none => some p
    | some q =>
      let nearer := q.names.length < p.names.length
      let clearer := q.names.length = p.names.length ∧ p.sorts.isNone ∧ q.sorts.isSome
      if nearer ∨ clearer then some q else some p

/-- The binders around a place that no exclusion takes away from `x`, each
with its position. The first binder inside a subject supplies the outermost
slot. -/
def remaining (tests : List FreshnessCondition) (x : String) (names : BinderPositions.Scope) :
    List (Option String × Nat) :=
  names.zipIdx.filter fun (w,j) => !(w.any fun w => tests.any fun c =>
    c.varName == w && exposed [(x,w,names.length - 1 - j)] c x)

/-- A place without the binders that an exclusion takes away. -/
def retained (tests : List FreshnessCondition) (p : Place) : Place :=
  let slots := remaining tests p.name p.names
  {p with
    names := slots.map Prod.fst
    sorts := if slots.isEmpty then some [] else
      p.sorts.map fun ts => slots.filterMap fun s => ts[s.2]?}

/-- The place that decides on which binders a formal depends. -/
def decisive (tests : List FreshnessCondition) (seen : List Place) (x : String) : Option Place :=
  shallowest ((seen.filter (·.name == x)).map (retained tests))

/-- What is known inside a premise that names a local value. -/
def openPlace (seen : List Place) (p : Place) : List Place := p :: seen.filter (·.name != p.name)

/-- The formals at whose places the parts of a premise run. -/
def subjects : Hypothesis TypeExpr → List String := fold fun p inner =>
  match p with
  | .proving _ [] _ (.fvar x) _ => [x]
  | .each xs x _ => xs :: inner.flatten.filter (· != x)
  | .fresh x _ _ => inner.flatten.filter (· != x)
  | _ => inner.flatten

/-- The places in a premise that stands below the binders of `here`. What
runs at the place of a formal waits until that place is known. In a scope a
collection is asked about like the source of a step. -/
def within (l : LanguageDef.Source) (ctx : List (String × TypeExpr)) (tests : List FreshnessCondition) :
    Hypothesis TypeExpr → List Place → Place → List Place := fold fun p inner seen here =>
  let through := fun seen here => inner.flatMap fun g => g seen here
  match p with
  | .call c => c.args.flatMap (placesIn l ctx here none)
  | .assuming c _ => c.args.flatMap (placesIn l ctx here none) ++ through seen here
  | .fresh x _ _ => (through (openPlace seen (root x)) here).filter (·.name != x)
  | .each xs x _ =>
    let members := fun (body : Place) =>
      (through (openPlace seen {body with name := x}) body).filter (·.name != x)
    if here.names.isEmpty then
      match decisive tests seen xs with
      | none => []
      | some body => members {body with source := false}
    else {here with name := xs, source := true} :: members here
  | .absent x _ => [root x]
  | .proving _ bs ends a b =>
    match bs,here.names,a with
    | [],[],.fvar x => match decisive tests seen x with
      | none => []
      | some body => placesIn l ctx {body with source := false} (ends.map Prod.snd) b
    | _,_,_ =>
      let inner := {here with
        names := List.replicate bs.length none ++ here.names, sorts := here.sorts.map (bs ++ ·)}
      placesIn l ctx {inner with source := true} (ends.map Prod.fst) a ++
        placesIn l ctx inner (ends.map Prod.snd) b

/-- Derive places until no new one appears, in at most so many rounds. -/
def spread (derive : List Place → List Place) : Nat → List Place → List Place
  | 0, seen => seen
  | n+1, seen =>
    let next := (seen ++ derive seen).eraseDups
    if next = seen then seen else spread derive n next

/-- Put the subjects that have no place at the root, first those that no other
premise places. The premises of a circle start at the root together. One round
passes a place on to the next subject of a chain. After an exclusion at one of
them a chain can return to a subject, so there are more rounds than subjects.
`read` refuses a rule whose places are not complete after them. -/
def settle (derive : List Place → List Place) (waiting : List String) : Nat → List Place → List Place
  | 0, known => known
  | n+1, known =>
    let all := spread derive (2 * (waiting.length + 1) ^ 2)
    let seen := all known
    match waiting.filter fun x => !seen.any (·.name == x) with
    | [] => seen
    | xs =>
      let replies := derive (all (known ++ xs.map root))
      let alone := xs.filter fun x => !replies.any fun p => !p.source && p.name == x
      settle derive waiting n (known ++ (if alone.isEmpty then xs else alone).map root)

/-- The places in the premises of a rule, once those in `seen` are known. The
source of a premise counts for the formals that have another place. -/
def derived (l : LanguageDef.Source) (m : Movements.Movement) (tests : List FreshnessCondition)
    (seen : List Place) : List Place :=
  (m.premises.flatMap (within l m.context tests · seen (root ""))).filter
    fun p => !p.source || seen.any (·.name == p.name)

/-- The places of the formals. The places on the two sides come first, then
those in the answers of premises that run at the root, then those in the steps
on a body and the tests on its members. The reply of one step can be the
subject of another, wherever that premise is written. -/
def places (l : LanguageDef.Source) (m : Movements.Movement) (tests : List FreshnessCondition) :
    List Place :=
  let canonical := fun p => CoreReduction.unwrap (CoreReduction.bareLabels l)
    (CoreReduction.betaNormal (ArgumentSlots.term l m.context (CoreReduction.slotDepths l 0 m.left) 0 p))
  let sides := [m.left,m.right].flatMap fun p => placesIn l m.context (root "") none (canonical p)
  let waiting := (m.premises.flatMap subjects).eraseDups
  settle (derived l m tests) waiting (waiting.length + 1) (sides ++ derived l m tests []).eraseDups

mutual

/-- A bare formal below a binder. A formal applied to a list of operands
already has its function sort. -/
def implicitBody (inside : Bool) : Pattern → Bool
  | .fvar _ => inside
  | .bvar _ => false
  | .apply f xs => f != Pattern.evalHead && implicitBodies inside xs
  | .collection _ xs tail => (inside && tail.isSome) || implicitBodies inside xs
  | .lambda _ b | .multiLambda _ _ b => implicitBody true b
  | .subst b x => implicitBody inside b || implicitBody inside x
termination_by structural p => p

def implicitBodies (inside : Bool) : List Pattern → Bool
  | [] => false
  | p :: ps => implicitBody inside p || implicitBodies inside ps
termination_by structural ps => ps

end

def implicitPremise : Hypothesis TypeExpr → Bool := fold fun p inner =>
  match p with
  | .call c => implicitBodies false c.args
  | .assuming c _ => implicitBodies false c.args || inner.any id
  | .proving _ bs _ a b => implicitBody (!bs.isEmpty) a || implicitBody (!bs.isEmpty) b
  | _ => inner.any id

/-- Does a bare formal stand below a binder, on a side or in a premise? -/
def implicit (left right : Pattern) (premises : List (Hypothesis TypeExpr)) : Bool :=
  implicitBody false left || implicitBody false right || premises.any implicitPremise

/-! ## Names of binders

A step on a body and a test on its members run below the binders around
the body. An undeclared name there can be one of these binders, and so
can the name of an exclusion. A declared name is always the parameter. -/

/-- The binder `word` around a place of `subject`. No source identifier
has this spelling. The length separates the two names. -/
def binderName (subject word : String) : String :=
  ScopedString.encode word.toList.length
    (String.ofList ('$' :: '$' :: 'b' :: (word.toList ++ subject.toList)))

def binder? (label : String) : Option String := do
  let '$' :: '$' :: 'b' :: chars := label.toList | none
  let width ← ScopedString.scope? label
  return String.ofList (chars.take width)

@[simp] theorem binder_name (subject word : String) :
    binder? (binderName subject word) = some word := by
  have chars : (binderName subject word).toList = '$' :: '$' :: 'b' ::
      (word.toList ++ subject.toList ++ ("#" ++ Nat.repr word.toList.length).toList) := by
    simp [binderName,ScopedString.encode]
  unfold binder?
  rw [chars]
  simp [binderName,List.append_assoc]

/-- The binders around each formal, with their distance from the root. -/
def anchors (l : LanguageDef.Source) (declared : List String) (m : Movements.Movement) : Anchors :=
  ((places l m []).flatMap fun p =>
    p.names.reverse.zipIdx.filterMap fun (x,i) => x.map (p.name,·,i)).filter
      fun a => !declared.contains a.2.1

/-- The exclusions about a binder of the rule. -/
def own : Hypothesis TypeExpr → Option FreshnessCondition
  | .absent x t => (binder? x).map (⟨·,t⟩)
  | _ => none

mutual

/-- Replace the free occurrences of these names. -/
def rename (f : String → String) (names : List String) : Pattern → Pattern
  | .fvar x => .fvar (if names.contains x then f x else x)
  | .bvar i => .bvar i
  | .apply g xs => .apply g (renames f names xs)
  | .lambda x b => .lambda x (rename f (names.filter (some · != x)) b)
  | .multiLambda n xs b => .multiLambda n xs (rename f (names.filter (!xs.contains ·)) b)
  | .subst b x => .subst (rename f names b) (rename f names x)
  | .collection k xs r => .collection k (renames f names xs) r
termination_by structural p => p

def renames (f : String → String) (names : List String) : List Pattern → List Pattern
  | [] => []
  | p :: ps => rename f names p :: renames f names ps
termination_by structural ps => ps

end

/-- Rename the undeclared names that mean a binder at this place. -/
def nameBinders (declared : List String) (here : Place) : Pattern → Pattern :=
  rename (binderName here.name) ((here.names.filterMap id).filter (!declared.contains ·))

mutual

/-- Resolve the names of binders in a premise that stands below those of
`here`. A member and a fresh name hide a binder with the same name. -/
def resolveNames (tests : List FreshnessCondition) (declared : List String) (seen : List Place)
    (here : Place) : Hypothesis TypeExpr → Hypothesis TypeExpr
  | .call c => .call {c with args := c.args.map (nameBinders declared here)}
  | .assuming c ps => .assuming {c with args := c.args.map (nameBinders declared here)}
      (resolveAll tests declared seen here ps)
  | .fresh x a ps =>
    .fresh x a (resolveAll tests (x :: declared) (openPlace seen (root x)) here ps)
  | .each xs x p =>
    let body := if here.names.isEmpty then (decisive tests seen xs).getD (root xs) else here
    .each xs x (resolveNames tests (x :: declared) (openPlace seen {body with name := x}) body p)
  | .absent x t =>
    let bound := here.names.contains (some x) && !declared.contains x
    .absent (if bound then binderName here.name x else x) (nameBinders declared here t)
  | .proving k bs ends a b =>
    let scope := match bs,here.names,a with
      | [],[],.fvar x => (decisive tests seen x).getD here
      | _,_,_ => here
    .proving k bs ends (nameBinders declared scope a) (nameBinders declared scope b)
termination_by structural p => p

def resolveAll (tests : List FreshnessCondition) (declared : List String) (seen : List Place)
    (here : Place) : List (Hypothesis TypeExpr) → List (Hypothesis TypeExpr)
  | [] => []
  | p :: ps => resolveNames tests declared seen here p :: resolveAll tests declared seen here ps
termination_by structural ps => ps

end

/-- Decide for each undeclared name of a premise of `m` whether it means a
binder. Then the sort of the binder is known as well. The movement `known`
is the same rule after its constants have been resolved. A binder hides a
constant with the same name. -/
def resolveBinders (l : LanguageDef.Source) (known m : Movements.Movement) : Movements.Movement :=
  let declared := m.context.map Prod.fst
  let around := anchors l declared known
  let premises := m.premises.map fun
    | .absent x t => .absent (if localGuard around ⟨x,t⟩ then binderName "" x else x) t
    | p => p
  let tests := premises.filterMap own
  let seen := places l known tests
  let premises := premises.map fun p =>
    if (own p).isSome then p else resolveNames tests declared seen (root "") p
  let binders := (known.premises.flatMap subjects).eraseDups.flatMap fun x =>
    match decisive tests seen x with
    | none => []
    | some p => (p.names.zip (p.sorts.getD [])).filterMap fun (w,t) =>
      w.map fun w => (binderName x w,t)
  {m with premises, context := m.context ++ binders}

/-! ## The dependencies of a formal -/

/-- The binders on which a formal depends. After an exclusion only the names
of the other binders identify them. -/
def telescope (label : String) (tests : List FreshnessCondition) (seen : List Place)
    (x : String) (t : TypeExpr) : Decode (Option Telescope) := do
  let whole := seen.filter (·.name == x)
  let ps := whole.map (retained tests)
  let some p := shallowest ps | return none
  if p.names.isEmpty then return none
  let some sorts := p.sorts | throw s!"cannot infer the binder types for {x} in {label}"
  let reduced := ps.map (·.names) != whole.map (·.names)
  if reduced && !ps.all (fun q => (BinderPositions.named p.names q.names).isSome) then
    throw s!"a binder of {x} disagrees with a local exclusion in {label}"
  return some ⟨⟨x,p.names,sorts,t⟩,if reduced then tests else []⟩

/-! ## Applying the formals -/

/-- A slot without a name corresponds to the binder at the same distance
from the root, provided that every shared name agrees with its position. -/
def positional (source target : BinderPositions.Scope) : Option (List Nat) :=
  if decide (source.length ≤ target.length) && (source ++ target).contains none &&
      BinderPositions.aligned source target then
    some (BinderPositions.positions source.length target.length)
  else select source target

/-- The binders of a scope to which a formal is applied. It never gets one
that an exclusion took away. -/
def Telescope.slots (b : Telescope) (around : BinderPositions.Scope) : Option (List Nat) := do
  let left := remaining b.tests b.name around
  let choose := if b.tests.isEmpty then positional else BinderPositions.named
  (← choose b.names (left.map Prod.fst)).mapM fun i => (left[i]?).map Prod.snd

variable {source target : BinderPositions.Scope} {indices : List Nat}

theorem select_named (ok : BinderPositions.named source target = some indices) :
    select source target = some indices := by
  rw [select,ok]

theorem positional_spec (ok : positional source target = some indices) :
    indices.length = source.length ∧
      (BinderPositions.Unambiguous source → indices.Nodup) := by
  unfold positional at ok
  split at ok
  · cases ok
    exact ⟨by simp [BinderPositions.positions],fun _ => BinderArguments.positional_distinct _ _⟩
  · exact ⟨(BinderArguments.bounds ok).1,BinderArguments.distinct ok⟩

theorem positional_shared (ok : positional source target = some indices)
    {x : String} {i j : Nat} (declared : source[i]? = some (some x))
    (visible : BinderPositions.index target x = some j) : indices[i]? = some j := by
  unfold positional at ok
  split at ok
  · rename_i h
    cases ok
    have aligned := (Bool.and_eq_true_iff.mp h).2
    have equal := List.all_eq_true.mp aligned (some x,i)
      (List.mem_zipIdx_iff_getElem?.mpr declared)
    simp [visible] at equal
    have hi := (List.getElem?_eq_some_iff.mp declared).choose
    simp [BinderPositions.positions,hi,equal]
  · exact BinderArguments.shared ok declared visible

theorem remaining_distinct (tests : List FreshnessCondition) (x : String) :
    ((remaining tests x target).map Prod.snd).Nodup := by
  refine (List.Sublist.map _ List.filter_sublist).nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

section
variable {b : Telescope}

theorem Telescope.chosen (ok : b.slots target = some indices) :
    ∃ js, (js.length = b.names.length ∧ (BinderPositions.Unambiguous b.names → js.Nodup) ∧
      ∀ {x : String} {i j : Nat}, b.names[i]? = some (some x) →
        BinderPositions.index ((remaining b.tests b.name target).map Prod.fst) x = some j →
          js[i]? = some j) ∧
      List.Forall₂ (fun i k => ∃ w, (remaining b.tests b.name target)[i]? = some (w,k)) js indices := by
  unfold Telescope.slots at ok
  obtain ⟨js,first,rest⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨js,?_,(List.mapM_eq_some_iff_forall₂.mp rest).imp fun i k hit => ?_⟩
  · split at first
    · exact ⟨(positional_spec first).1,(positional_spec first).2,positional_shared first⟩
    · have hit := select_named first
      exact ⟨(BinderArguments.bounds hit).1,BinderArguments.distinct hit,BinderArguments.shared hit⟩
  · obtain ⟨⟨w,l⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨w,found⟩

/-- Every argument is a binder of the scope that is left. Different binders
stay different if their names do. -/
theorem Telescope.slots_spec (ok : b.slots target = some indices) :
    indices.length = b.names.length ∧
      (∀ k ∈ indices, ∃ w, (w,k) ∈ remaining b.tests b.name target) ∧
      (BinderPositions.Unambiguous b.names → indices.Nodup) := by
  obtain ⟨js,⟨size,distinct,_⟩,all⟩ := Telescope.chosen ok
  refine ⟨all.length_eq.symm.trans size,?_,fun unique => ?_⟩
  · intro k mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨w,found⟩ := (List.forall₂_iff_get.mp all).2 i (all.length_eq.symm ▸ hi) hi
    exact ⟨w,List.mem_of_getElem? found⟩
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj less same => ?_
    have li := all.length_eq.symm ▸ hi
    have lj := all.length_eq.symm ▸ hj
    obtain ⟨v,first⟩ := (List.forall₂_iff_get.mp all).2 i li hi
    obtain ⟨w,second⟩ := (List.forall₂_iff_get.mp all).2 j lj hj
    have equal : ((remaining b.tests b.name target).map Prod.snd)[js[i]]? =
        ((remaining b.tests b.name target).map Prod.snd)[js[j]]? := by
      rw [List.getElem?_map,List.getElem?_map]
      simp only [List.get_eq_getElem] at first second
      rw [first,second]
      exact congrArg some same
    exact List.pairwise_iff_getElem.mp (distinct unique) i j li lj less
      (((remaining_distinct _ _).getElem?_inj
        (by simpa using (List.getElem?_eq_some_iff.mp first).choose)).mp equal)

/-- A name that is left at both places denotes the same binder. -/
theorem Telescope.slots_shared (ok : b.slots target = some indices) {x : String} {i j k : Nat}
    (declared : b.names[i]? = some (some x))
    (visible : BinderPositions.index ((remaining b.tests b.name target).map Prod.fst) x = some j)
    (position : ((remaining b.tests b.name target)[j]?).map Prod.snd = some k) :
    indices[i]? = some k := by
  obtain ⟨js,⟨_,_,shared⟩,all⟩ := Telescope.chosen ok
  obtain ⟨hi,at_i⟩ := List.getElem?_eq_some_iff.mp (shared declared visible)
  obtain ⟨w,found⟩ := (List.forall₂_iff_get.mp all).2 i hi (all.length_eq ▸ hi)
  simp only [List.get_eq_getElem] at found
  rw [at_i] at found
  rw [found] at position
  rw [List.getElem?_eq_getElem (all.length_eq ▸ hi)]
  exact position

end

/-- A shadowed dependency can select the same binder twice. Distinguish
that collision from a missing dependency or a partial exchange, even
when the scope check rejects the application before returning indices. -/
def placementError (source target : BinderPositions.Scope) (x : String) : String :=
  match BinderPositions.named source target with
  | some args =>
    if args.Nodup then s!"cannot place the dependencies of {x} in this scope"
    else s!"repeated binder arguments for {x}"
  | none => s!"cannot place the dependencies of {x} in this scope"

example : placementError [some "i",some "i"] [some "i",some "i"] "p" =
    "repeated binder arguments for p" := by decide

example : placementError [some "j",some "i"] [some "k",some "j"] "p" =
    "cannot place the dependencies of p in this scope" := by decide

/-- The binders below which a premise runs, nearest first: the name of each,
and how a term below so many binders of its own refers to it. -/
abbrev Frame := List (Option String × (Nat → Pattern))

/-- The slots of a step on a body stand directly outside its endpoints. -/
def anonymous (names : BinderPositions.Scope) : Frame :=
  names.zipIdx.map fun (x,i) => (x,fun depth => .bvar (depth + i))

/-- The slots of a test on members have names of their own, because the
member is bound inside them. -/
def slotted (names : BinderPositions.Scope) : Frame :=
  names.zipIdx.map fun (x,i) => (x,fun _ => .fvar (scopeSlot i))

/-- The positions of the binders to which a formal is applied in this scope. -/
def Telescope.place (b : Telescope) (around : BinderPositions.Scope) : Decode (List Nat) := do
  let some indices := b.slots around
    | throw (placementError b.names ((remaining b.tests b.name around).map Prod.fst) b.name)
  unless indices.Nodup do throw s!"repeated binder arguments for {b.name}"
  return indices

variable (env : Env) (frame : Frame)

variable (outerFirst : Bool)

/-- A name that means a binder denotes it. A formal is applied to the
binders on which it depends, in the order of its sorts. An
occurrence under a permutation uses the corresponding projections. -/
def applyBody (names : BinderPositions.Scope) (x : String) : Decode Pattern := do
  if names.contains (some x) then return .fvar x
  let around := names ++ frame.map Prod.fst
  let refer := fun i => if i < names.length then Pattern.bvar i else
    ((frame[i - names.length]?).map fun s => s.2 names.length).getD (.bvar i)
  if let some w := binder? x then
    let some i := BinderPositions.index around w | throw s!"the binder {w} is not in scope"
    return refer i
  let some b := lookup env x | return .fvar x
  let chosen ← b.place around
  return DeclaredApplications.applyAt x ((if outerFirst then chosen.reverse else chosen).map refer)

mutual

def termIn (names : BinderPositions.Scope) : Pattern → Decode Pattern
  | .fvar x => applyBody env frame outerFirst names x
  | .bvar i => return .bvar i
  | .apply f xs => do
    if f == Pattern.evalHead then
      if let .fvar x :: a :: rest := xs then
        return .apply f (.fvar x :: (← termsIn names (a :: rest)))
    return .apply f (← termsIn names xs)
  | .lambda x b => return .lambda x (← termIn (x :: names) b)
  | .multiLambda n xs b => do
    let ns := if xs.length == n then xs.reverse.map some else List.replicate n none
    return .multiLambda n xs (← termIn (ns ++ names) b)
  | .subst b x => return .subst (← termIn (none :: names) b) (← termIn names x)
  | .collection k xs r => do
    let items ← termsIn names xs
    if let some x := r then
      if (lookup env x).isSome then
        let tail ← applyBody env frame outerFirst names x
        return .collection k (.apply remainderHead [tail] :: items) none
    return .collection k items r
termination_by structural p => p

def termsIn (names : BinderPositions.Scope) : List Pattern → Decode (List Pattern)
  | [] => return []
  | p :: ps => return (← termIn names p) :: (← termsIn names ps)
termination_by structural ps => ps

end

/-- Movement captures take their nearest binder first. Inference parameters
follow the written order of the enclosing binders. -/
abbrev term := termIn env frame false
abbrev terms := termsIn env frame false

theorem applied (names : BinderPositions.Scope) (x : String) (a : Pattern) (args : List Pattern) :
    term env frame names (.apply Pattern.evalHead (.fvar x :: a :: args)) =
      (do return .apply Pattern.evalHead (.fvar x :: (← terms env frame names (a :: args)))) := by
  unfold term terms
  rw [termIn]
  simp

def openScope (x : String) : Env := env.filter (·.name != x)

/-- A freshness test can look under a local binder in its subject.
Open only the outer slots not already supplied by that binder. -/
def missing (t : Pattern) : List (Option String × TypeExpr) := Id.run do
  let mut extra := []
  for site in implicitSites [] t do
    let some b := lookup env site.name | continue
    let around := site.names ++ extra.map Prod.fst ++ frame.map Prod.fst
    if (b.slots around).isSome then continue
    for (name,ty) in b.names.zip b.sorts do
      if name.isSome && (site.names ++ extra.map Prod.fst ++ frame.map Prod.fst).contains name then
        continue
      extra := extra ++ [(name,ty)]
  return extra

mutual

def premise (env : Env) (frame : Frame) : Hypothesis TypeExpr → Decode (Hypothesis TypeExpr)
  | .call c => return .call {c with args := ← terms env frame [] c.args}
  | .assuming c ps => do
    let args ← terms env frame [] c.args
    return .assuming {c with args} (← premises env frame ps)
  | .fresh x a ps => return .fresh x a (← premises (openScope env x) frame ps)
  | .each c x p => do
    let some b := lookup env c | return .each c x (← premise (openScope env x) frame p)
    if frame.isEmpty then
      let q := Hypothesis.each c x (← premise (openScope env x) (slotted b.names) p)
      return b.sorts.zipIdx.foldl (fun h i => .fresh (scopeSlot i.2) i.1 [h]) q
    let slots ← b.place (frame.map Prod.fst)
    return .each (atSlots c slots) x (← premise (openScope env x) frame p)
  | .proving k bs ends a b => do
    let (names,domains) := match bs,frame,ofSource env a with
      | [],[],some body => (body.names,body.sorts)
      | _,_,_ => (List.replicate bs.length none,bs)
    let around := anonymous names ++ frame
    return .proving k domains ends (← term env around [] a) (← term env around [] b)
  | .absent x t => do
    let name ← match binder? x with
      | none => pure x
      | some w => match (frame.find? (·.1 == some w)).map (·.2 0) with
        | some (Pattern.fvar y) => pure y
        | _ => throw s!"the binder {w} is not in scope"
    let extra := missing env frame t
    let subject ← term env (anonymous (extra.map Prod.fst) ++ frame) [] t
    return extra.zipIdx.foldl (fun p i => .fresh (scopeSlot (frame.length + i.2)) i.1.2 [p])
      (.absent name subject)
termination_by structural p => p

def premises (env : Env) (frame : Frame) :
    List (Hypothesis TypeExpr) → Decode (List (Hypothesis TypeExpr))
  | [] => return []
  | p :: ps => return (← premise env frame p) :: (← premises env frame ps)
termination_by structural ps => ps

end

/-- A name tested for absence is already a closed value, or a reference
to an enclosing binder. Its value may vary from member to member without
taking the surrounding binders as arguments. A nested test introduces
its own member and reads its collection in the surrounding scope. -/
def testedName (y : String) : Hypothesis TypeExpr → Bool
  | .absent x _ => y == x
  | .each xs x p => y != xs && y != x && testedName y p
  | _ => false
termination_by structural p => p

def read (l : LanguageDef.Source) (m : Movements.Movement) : Decode Movements.Movement := do
  let tests := m.premises.filterMap own
  let kept := m.premises.filter fun p => (own p).isNone
  let context := m.context.filter fun (x,_) => (binder? x).isNone
  let seen := places l m tests
  unless derived l m tests seen ⊆ seen do
    throw s!"the binders around the formals of {m.label} do not settle"
  -- A reply computed under the test needs its enclosing slots. A
  -- tested name has no such application. Its member index remains.
  for p in kept do
    let .each xs x body := p | continue
    let some outer := decisive tests seen xs | continue
    if outer.names.isEmpty then continue
    for y in DependentJudgments.Motion.LocalReplies.inside xs x body do
      if testedName y body then continue
      if DependentJudgments.Motion.LocalReplies.level
          (.rewriting m.left m.right) kept y == 0 then continue
      let some result := decisive tests seen y | continue
      unless outer.names.isSuffixOf result.names do
        throw s!"the value of {y} leaves out a binder of the test on {xs}"
  let env := (← context.mapM fun (x,t) => telescope m.label tests seen x t).filterMap id
  let side := fun p => if env.isEmpty then pure p else
    return CoreReduction.resolve [] (← term env [] [] p)
  return {m with
    context := context.map fun (x,t) =>
      (x,((lookup env x).map fun b => b.sorts.foldr TypeExpr.arrow t).getD t)
    left := ← side m.left
    right := ← side m.right
    premises := ← premises env [] kept}

/-- **A rule is read with all its places**: its premises have no place that is not among them. -/
theorem read_complete {l : LanguageDef.Source} {m v : Movements.Movement} (ok : read l m = .ok v) :
    let tests := m.premises.filterMap own
    derived l m tests (places l m tests) ⊆ places l m tests := by
  by_contra open_
  simp [read, open_, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

#print axioms implicitSites_iff
#print axioms applied

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Captures
