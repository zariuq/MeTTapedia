module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionAddresses
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AppliedDeclarations
public import Mettapedia.OSLF.MeTTaIL.ConditionalEquations

/-!
# Resolving collection operations at a use of a declaration

The notation determines the available heads. The signature of the
executing language checks applications, including heads already present
in the text. Once a head is chosen it occurs in the term itself, so
ordinary matching and substitution can observe the choice.

For an addressed rule the path to a captured variable may gain edges.
Transport each path at its own premise or endpoint, preserving argument
order. The same operation applies to each direction of an equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open CollectionViews (Body Choice)
open CarrierChoices (fits aligned relocate)

def body (r : RewriteRule) : Body :=
  (r, (r.bindings.map RuleBindingSpec.occurrences).getD [])

def expressions (r : RewriteRule) : List Pattern :=
  r.premises.flatMap LanguageDef.Source.premisePatterns ++
    [r.left,r.right] ++ (body r).2.flatMap (·.arguments)

def move (r t : RewriteRule) (o : MetavariableOccurrence) : Option MetavariableOccurrence := do
  let p ← sitePattern? r o.site
  let q ← sitePattern? t o.site
  relocate p q o

theorem move_reversible {r t : RewriteRule} {o : MetavariableOccurrence} {p q : Pattern}
    {d : CarrierChoices.Labels} (same : fits d p q)
    (original : sitePattern? r o.site = some p) (selected : sitePattern? t o.site = some q)
    (read : occurrenceAt? p o.path = some o.name) :
    ∃ path, move r t o = some {o with path} ∧ move t r {o with path} = some o ∧
      occurrenceAt? q path = some o.name ∧ occurrenceDepthAt? q path 0 = occurrenceDepthAt? p o.path 0 := by
  obtain ⟨path,h,back,found,depth⟩ := CarrierChoices.reversible same o read
  exact ⟨path,by simp [move,original,selected,h],by simp [move,original,selected,back],found,depth⟩

/-- Only the patterns and the addresses of their uses can change. -/
def place (r : RewriteRule) (chosen : Body) : Decode RewriteRule := do
  let row := {r with premises := chosen.1.premises, left := chosen.1.left, right := chosen.1.right}
  match r.bindings with
  | none => return row
  | some b =>
    let some uses := chosen.2.mapM (move r row)
      | throw s!"a collection choice in {r.name} lost a declared occurrence"
    return {row with bindings := some {b with occurrences := uses}}

variable (notationLanguage signature : LanguageDef.Source)

/-- In particular, changing the named head of any existing application
is forbidden, even if both applications have the same type. -/
def select (r : RewriteRule) (cs : List (Choice notationLanguage)) : Decode RewriteRule := do
  let chosen ← CollectionViews.resolve (l := notationLanguage) signature.terms (body r) cs
  let t ← place r chosen
  unless aligned (bareLabels notationLanguage) (expressions r) (expressions t) do
    throw s!"collection notation would change an explicit operand in {r.name}"
  return t

structure Placement (r t : RewriteRule) (cs : List (Choice notationLanguage)) : Prop where
  offered : cs ∈ CollectionViews.choices notationLanguage (body r)
  selected : ∃ pair, CollectionViews.resolve (l := notationLanguage) signature.terms (body r) cs = .ok pair ∧
    place r pair = .ok t
  name : t.name = r.name
  context : t.typeContext = r.typeContext
  dependencies : t.bindings.map RuleBindingSpec.dependencies = r.bindings.map RuleBindingSpec.dependencies
  operands : List.Forall₂ (fun x y => fits (bareLabels notationLanguage) x y)
    (expressions r) (expressions t)

variable {notationLanguage signature} {r t : RewriteRule} {cs : List (Choice notationLanguage)}

theorem placement (ok : select notationLanguage signature r cs = .ok t) :
    Placement notationLanguage signature r t cs := by
  unfold select at ok
  cases h : CollectionViews.resolve (l := notationLanguage) signature.terms (body r) cs with
  | error msg => simp [h,bind,Except.bind] at ok
  | ok pair =>
    cases placed : place r pair with
    | error msg => simp [h,bind,Except.bind,placed] at ok
    | ok row =>
      simp only [h,bind,Except.bind,placed] at ok
      split at ok
      · rename_i same
        obtain rfl := Except.ok.inj ok
        refine ⟨CollectionViews.mem_choices h,⟨_,h,placed⟩,?_,?_,?_,
          (CarrierChoices.aligned_iff _ _ _).mp same⟩
        all_goals
          unfold place at placed
          dsimp only at placed
          split at placed
          · cases placed; rfl
          · rename_i bound
            split at placed
            · cases placed
              first | rfl | rw [bound]; rfl
            · contradiction
      · contradiction

/-- Applies to a direct operand, a guard, a child endpoint, or an
occurrence argument, with the same numbering before and after choice. -/
theorem Placement.head (valid : Placement notationLanguage signature r t cs)
    {i : Nat} {f : String} {xs : List Pattern} (named : (expressions r)[i]? = some (.apply f xs)) :
    ∃ ys, (expressions t)[i]? = some (.apply f ys) ∧
      xs.map (unwrap (bareLabels notationLanguage)) = ys.map (unwrap (bareLabels notationLanguage)) := by
  obtain ⟨bound,h⟩ := List.getElem?_eq_some_iff.mp named
  have same := List.forall₂_iff_get.mp valid.operands
  have bound' := bound.trans_eq same.1
  have kept := same.2 i bound bound'
  rw [List.get_eq_getElem,h] at kept
  obtain ⟨ys,position,inside⟩ := (CarrierChoices.fixed _ _ _ _).mp kept
  refine ⟨ys,(List.getElem?_eq_getElem bound').trans (congrArg some position),?_⟩
  simpa only [unwrapList_eq_map] using CarrierChoices.erased_list _ ((CarrierChoices.aligned_iff _ _ _).mpr inside)

/-- Two choices can coincide only if their explicit heads already agreed. -/
theorem distinct {s : RewriteRule} {ds : List (Choice notationLanguage)}
    (first : select notationLanguage signature r cs = .ok t)
    (second : select notationLanguage signature s ds = .ok t)
    {i : Nat} {f g : String} {xs ys : List Pattern}
    (a : (expressions r)[i]? = some (.apply f xs))
    (b : (expressions s)[i]? = some (.apply g ys)) : f = g := by
  obtain ⟨_,left,_⟩ := (placement first).head a
  obtain ⟨_,right,_⟩ := (placement second).head b
  exact (Pattern.apply.inj (Option.some.inj (left.symm.trans right))).1

open ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ContextualApplications (Endpoints readback)

/-- Arguments supplied by a match or an earlier reply cannot be
reconstructed by inspecting binder names alone. Recover the application
and require the original addressing pass to reproduce every operand. -/
def supplied (kind : Endpoints) (l : LanguageDef.Source) (r : RewriteRule) : Decode RewriteRule := do
  let original ← readback r
  unless bindNamesRule original = original ∧ AppliedDeclarations.matchesAt kind l original r do
    throw s!"the application of {r.name} does not restore its written operand"
  return original

theorem supplied_iff {kind : Endpoints} {l : LanguageDef.Source} {original : RewriteRule} :
    supplied kind l r = .ok original ↔ readback r = .ok original ∧
      bindNamesRule original = original ∧ AppliedDeclarations.Written kind l original r := by
  unfold supplied
  cases h : readback r with
  | error msg => simp [bind,Except.bind]
  | ok src =>
    simp only [bind,Except.bind]
    split <;> rename_i condition
    · constructor
      · intro same
        cases same
        exact ⟨rfl,condition.1,AppliedDeclarations.matchesAt_iff.mp condition.2⟩
      · rintro ⟨same,_⟩; cases same; rfl
    · constructor
      · intro fail; contradiction
      · rintro ⟨same,scope,valid⟩
        cases same
        exact (condition ⟨scope,AppliedDeclarations.matchesAt_iff.mpr valid⟩).elim

/-- A supplied spine records an application even if its arguments happen
to be a permutation of the local variables. An admitted canonical row
already has all the evidence required by the core. -/
def addressed (l : LanguageDef.Source) (row : RewriteRule) :=
  row.bindings.isSome && !coreRule l row

theorem computed_is_addressed {l : LanguageDef.Source} {row : RewriteRule}
    (used : EquationClosure.needsAssignment .schematic row) : addressed l row := by
  cases h : row.bindings with
  | none => simp [EquationClosure.needsAssignment,h] at used
  | some spec =>
    simp only [addressed,h,Option.isSome_some,Bool.true_and,Bool.not_eq_true']
    by_contra active
    have admitted : coreRule l row = true := Bool.eq_true_of_not_eq_false active
    simp only [coreRule,h,Bool.and_eq_true] at admitted
    rw [EquationClosure.needsAssignment_static h admitted.1.1.2] at used
    contradiction

open Mettapedia.GSLT.LanguageDef.SortedRewriting (restNames)

/-- A remainder in the output is a splice. A type declaration alone
does not supply the collection to splice. Either a matched field or
a premise of this very clause must supply it. -/
def boundRests (r : RewriteRule) :=
  let places := Inputs.schematic.sitesOf r.left r.premises
  (restNames r.right).all fun x => (Match.captureDepth x 0 places).isSome

theorem boundRests_iff :
    boundRests r ↔ ∀ x ∈ restNames r.right, ∃ d,
      Match.captureDepth x 0 (Inputs.schematic.sitesOf r.left r.premises) = some d := by
  simp [boundRests,Option.isSome_iff_exists]

/-- At this point only the operation choices are fixed. The caller
submits the missing variable sorts and the typed occurrence check
then computes any implicit applications under the chosen heads. -/
def resolve (notationLanguage signature : LanguageDef.Source) (r : RewriteRule)
    (cs : List (Choice notationLanguage)) : Decode RewriteRule := do
  let row ← select notationLanguage signature r cs
  unless bindNamesRule row = row ∧ boundRests row do
    throw s!"unresolved binder or collection remainder in {row.name}"
  if addressed signature row then
    let _ ← supplied .rewrite signature row
  return row

structure Resolved (notationLanguage signature : LanguageDef.Source) (r row : RewriteRule)
    (cs : List (Choice notationLanguage)) : Prop where
  placed : Placement notationLanguage signature r row cs
  lexical : bindNamesRule row = row
  rests : boundRests row
  applied : addressed signature row →
    ∃ original, supplied .rewrite signature row = .ok original

theorem resolved (ok : resolve notationLanguage signature r cs = .ok t) :
    Resolved notationLanguage signature r t cs := by
  unfold resolve at ok
  cases h : select notationLanguage signature r cs with
  | error msg => rw [h] at ok; contradiction
  | ok row =>
    simp only [h,bind,Except.bind] at ok
    split at ok
    · rename_i keep
      split at ok
      · cases wit : supplied .rewrite signature row with
        | error msg => rw [wit] at ok; contradiction
        | ok src =>
          rw [wit] at ok
          cases ok
          exact ⟨placement h,keep.1,keep.2,fun _ => ⟨_,wit⟩⟩
      · rename_i plain
        cases ok
        exact ⟨placement h,keep.1,keep.2,fun needed => (plain needed).elim⟩
    · contradiction

#print axioms computed_is_addressed
#print axioms supplied_iff
#print axioms boundRests_iff
#print axioms resolved
#print axioms move_reversible
#print axioms Placement.head
#print axioms distinct

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
