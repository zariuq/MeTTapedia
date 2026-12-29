module

public import Mettapedia.GSLT.Compilation.ProgramText.Acting

/-!
# A space and the transforms beside it

The flat and sectioned notations describe the same objects. Section
membership determines the role, so an atom called `step` or `mode` in
a space is still an atom. The theory, execution policy and questions
are preserved for their respective interpretations. `one` projects the
underlying one-match, bag, after-tells calculus.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (readSource)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Binding.ContextualFamily (observe)
open RuleSyntax.Contextual (Terms)

structure Source where
  kind : Option String := none
  atoms : List Atom := []
  fixed : List (String × List Atom) := []
  theory : List Atom := []
  policy : List Atom := []
  questions : List Atom := []

def options := ["step","ask","matches","backend","observe","schedule","budget","region","halt"]

def queries := ["prove","read-proof","check-proof","compatible","successors","outgoing",
  "derivations","reachable","query","fire","derive","form-judgment","derive-sequent",
  "form-sequent","form-term","read-judgment","read-sequent","under","canonical"]

def declarations := ["rewrite","equation","object-signature","context","congruence","presentations",
  "result-sort","telescope","relation-table","collection-members","relation-step","native-binder",
  "collection","normal-cancel","normal-carrier","binary-digits","mode","compute","family",
  "host-rel","signature","lemma","parameter","infer","admit","admit-step","store-map",
  "store-set","ignore-make","prefix","notation"]

def entry : Atom → Option (String × List Atom)
  | .expression (.symbol name :: parts) => some (name,parts)
  | _ => none

def hasHead (allowed : List String) : Atom → Bool
  | .expression (.symbol name :: _) => allowed.contains name
  | _ => false

def space (s : Source) (kind : String) (atoms : List Atom) : Option Source := do
  guard (s.kind.isNone && (kind == "multiset" || kind == "set"))
  return {s with kind := some kind, atoms := s.atoms ++ atoms}

def sectionItem (s : Source) : String × List Atom → Option Source
  | ("space",.symbol kind :: atoms) => space s kind atoms
  | ("transforms",xs) => do return {s with fixed := ← xs.mapM entry}
  | ("theory",xs) => do
    guard (xs.all (hasHead declarations))
    return {s with theory := xs}
  | ("policy",xs) => do
    guard (xs.all (hasHead options))
    return {s with policy := xs}
  | ("queries",xs) => do
    guard (xs.all (hasHead queries))
    return {s with questions := xs}
  | _ => none

def flat (s : Source) : Atom → Option Source
  | .expression [.symbol "space",.symbol kind] => space s kind []
  | .expression (.symbol "transform" :: .symbol label :: parts) =>
    some {s with fixed := s.fixed ++ [(label,parts)]}
  | .expression [.symbol "put",x] => some {s with atoms := s.atoms ++ [x]}
  | x => do
    guard (!hasHead ["tcalc","space","transform","put"] x)
    if hasHead options x then return {s with policy := s.policy ++ [x]}
    if hasHead queries x then return {s with questions := s.questions ++ [x]}
    if hasHead declarations x then return {s with theory := s.theory ++ [x]}
    return {s with atoms := s.atoms ++ [x]}

def source (forms : List Atom) : Option Source := do
  let s ← match forms with
    | [.expression (.symbol "tcalc" :: items)] => do
      let sections ← items.mapM entry
      guard (sections.map Prod.fst).Nodup
      sections.foldlM sectionItem {}
    | _ => forms.foldlM flat {}
  guard (s.fixed.map Prod.fst).Nodup
  return s

/-- An authored collection of clauses, each with its own local scope. -/
def fixed (x : String × List Atom) : Option (String × ScopedRule) :=
  let locals := x.2.flatMap names
  (body (x.2.map (scope locals []))).map (x.1,·)

structure Reading where
  source : Source
  fixed : List (String × ScopedRule)
  initial : RuleSyntax.State (Terms sig) Nat

/-- The identifiers are the positions in the input. The label outside
the finite support is immaterial. -/
def initial (forms : List Form) : Option (RuleSyntax.State (Terms sig) Nat) :=
  let decl := slots forms
  (forms.mapM (value decl)).map fun rows =>
    let fallback : Tree decl [] := .op (.inl (.tuple 0)) .nil
    RuleSyntax.State.mk (frame decl) [] (Finset.range rows.length) (fun i => rows[i]?.getD (observe fallback))

def read (s : Source) : Option Reading := do
  let rules ← s.fixed.mapM fixed
  let start ← initial (s.atoms.map (scope [] []))
  return ⟨s,rules,start⟩

def readText (text : String) : Option Reading :=
  (readSource text).toOption.bind source |>.bind read

def Reading.program (r : Reading) := RuleSyntax.Program.ofList (r.fixed.map Prod.snd)

/-- A single firing in the multiset interpretation. This does not apply
a set quotient or a scheduler. -/
def Reading.one (r : Reading) (s s' : RuleSyntax.State (Terms sig) Nat) : Prop :=
  Step r.program s s'

theorem Reading.no_acting {r : Reading} {s s' : RuleSyntax.State (Terms sig) Nat}
    (empty : RuleSyntax.Reflection.Acting.live language s = ∅) :
    r.one s s' ↔ RuleSyntax.Transition action Nat
      (RuleSyntax.Contextual.declarations sig) r.program s s' :=
  RuleSyntax.Reflection.Acting.no_acting_atom _ _ _ empty

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
