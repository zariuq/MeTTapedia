module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorHistory

/-!
# Resolving dependent declarations through exports and replacements

Each block has a lexical view of one registered signature. An earlier
use of a constructor follows its declaration through any later change
of argument order. Reading in a different block changes the visible
names and their applications, leaving the underlying rules unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open ModuleSource.JudgmentTelescopes (Section)
open DependentFormation (Registration register)
open LbnfDecode (Decode)
open ConstructorNames (Registry Positions View)

structure Entry where
  symbols : Registry
  collections : DependentFormation.Table Tower.Head := []
  registration : Registration Tower.rules
  resolved : (symbols.mapM (ConstructorNames.resolve symbols)).map (· ++ collections) =
    .ok registration.profiles
  positions : Positions symbols
  current : Fin positions.views.length

abbrev program (e : Entry) := e.registration.program
abbrev rules (e : Entry) := (program e).rules

namespace Entry

def view (e : Entry) := e.positions.views.get e.current

def atPosition (e : Entry) : Option Nat → Option Entry
  | none => some e
  | some i =>
    if h : i < e.positions.views.length then some {e with current := ⟨i,h⟩} else none

theorem at_or_current (e : Entry) (n : Option Nat) :
    e.atPosition (some (n.getD e.current.val)) = e.atPosition n := by
  cases n with
  | none => simp [atPosition]
  | some => rfl

theorem same_program {e current : Entry} {i : Option Nat}
    (seen : e.atPosition i = some current) : program current = program e := by
  cases i with
  | none => cases seen; rfl
  | some j =>
    simp only [atPosition] at seen
    split at seen <;> cases seen
    rfl

theorem lookup_source (e : Entry) (j : Fin e.view.length) :
    ∃ earlier first last, e.positions.states[e.current.val]? = some earlier ∧
      earlier[j.val]? = some first ∧ e.symbols[j.val]? = some last ∧
      ConstructorNames.interpret e.symbols first last = some (e.view.get j) :=
  ConstructorNames.occurrence e.positions _ (List.getElem?_eq_getElem e.current.isLt) j

end Entry

section Collections

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType TypeExpr TermParam Pattern)

def termKinds : InductiveSyntax.Term → List CollType
  | .name "HashBag" => [.hashBag]
  | .name "HashSet" => [.hashSet]
  | .name "Vec"     => [.vec]
  | .name _         => []
  | .app f a | .arrow f a | .pi _ f a => termKinds f ++ termKinds a
  | .project _ _ r  => termKinds r

def typeExprKinds : TypeExpr → List CollType
  | .collection k a => k :: typeExprKinds a
  | .arrow a b      => typeExprKinds a ++ typeExprKinds b
  | .multiBinder a  => typeExprKinds a
  | .base _         => []

def paramKinds : TermParam → List CollType
  | .simple _ t | .abstractionNamed _ _ t | .multiAbstractionNamed _ _ t => typeExprKinds t

mutual
def patternKinds : Pattern → List CollType
  | .collection k xs _ => k :: patternsKinds xs
  | .apply _ xs        => patternsKinds xs
  | .lambda _ b | .multiLambda _ _ b => patternKinds b
  | .subst b v         => patternKinds b ++ patternKinds v
  | .bvar _ | .fvar _  => []
termination_by structural p => p

def patternsKinds : List Pattern → List CollType
  | [] => []
  | p :: ps => patternKinds p ++ patternsKinds ps
termination_by structural ps => ps
end

mutual
def premiseKinds : Judgments.Premise → List CollType
  | .call c             => patternsKinds c.args
  | .fresh _ a ps       => typeExprKinds a ++ premisesKinds ps
  | .assuming c ps      => patternsKinds c.args ++ premisesKinds ps
  | .proving _ a b l r  => typeExprKinds a ++ typeExprKinds b ++ patternKinds l ++ patternKinds r
termination_by structural p => p

def premisesKinds : List Judgments.Premise → List CollType
  | [] => []
  | p :: ps => premiseKinds p ++ premisesKinds ps
termination_by structural ps => ps
end

def argKinds (a : ContextualOperationDeclarations.Argument) : List CollType :=
  a.locals.flatMap (fun b => termKinds b.type) ++ termKinds a.result

def sectionKinds : Section → List CollType
  | .objects (.terms rs _)      => rs.flatMap (fun r => r.params.flatMap paramKinds)
  | .objects (.replacements rs) => rs.flatMap (fun r => r.rule.params.flatMap paramKinds)
  | .objects (.inductives fs)   => fs.flatMap fun f =>
      (f.parameters ++ f.indices).flatMap (fun b => termKinds b.type) ++ termKinds f.sort ++
      f.constructors.flatMap fun c => c.fields.flatMap (fun b => termKinds b.type) ++ termKinds c.result
  | .objects (.operations ops)  => ops.flatMap fun o =>
      o.arguments.flatMap argKinds ++ termKinds o.result
  | .objects _                  => []
  | .judgments js               => js.flatMap (fun h => h.fields.flatMap argKinds)
  | .inferences rs              => rs.flatMap fun r =>
      r.arguments.flatMap argKinds ++ premisesKinds r.premises ++ patternsKinds r.conclusion.args

def collectionProfiles (parts : List Section) (additional : List CollType := []) :
    DependentFormation.Table Tower.Head :=
  (parts.flatMap sectionKinds ++ additional).eraseDups.flatMap ConstructorNames.collProfilesFor

end Collections

def atPositions {xs : Registry} (positions : Positions xs)
    (extras : DependentFormation.Table Tower.Head := []) : Decode Entry := do
  match ok : xs.mapM (ConstructorNames.resolve xs) with
  | .error msg => throw msg
  | .ok entries =>
    match h : register Tower.rules (entries ++ extras) with
    | none => throw "a constant has already been declared"
    | some r =>
      return ⟨xs,extras,r,by rw [(DependentFormation.register_iff _ _).mp h,ok]; rfl,
        positions,⟨positions.views.length - 1,by have := positions.nonempty; omega⟩⟩

def assemble (parts : List Section)
    (additional : List Mettapedia.OSLF.MeTTaIL.Syntax.CollType := []) : Decode Entry := do
  let ⟨_,positions⟩ ← ConstructorNames.prepare parts
  atPositions positions (collectionProfiles parts additional)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Entry.lookup_source
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Entry.same_program
