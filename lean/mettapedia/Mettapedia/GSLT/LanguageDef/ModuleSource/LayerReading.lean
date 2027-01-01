module

public import Mettapedia.GSLT.LanguageDef.LayeredAtSorts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# The sorted meaning of a resource layer

Read the pair and its prices from the same plan as the declaration
reader. Cutting each side at the name of the held purse gives two
contexts. Filling either context recovers the written side. The
judgments of the original language are parameters to its steps.

The sorted theorem applies once the selected presentation is concrete
and satisfies the checks on sorted equations. The base of this theorem
is the presentation selected in the plan, after any factoring of a
bag congruence.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers

open Mettapedia.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open EquationSemantics WellSorted SortedRewriting RewriteFirings
open LbnfDecode (Decode node token)
open LayeredDefinition

def cut (held : String) (p : Pattern) : Option OneHoleContext :=
  match zippersAt (.fvar held) p with
  | [c] => if simpleAround c && p.freeFvarNames.count held == 1 then some c else none
  | _ => none

theorem cut_sound {held : String} {p : Pattern} {c : OneHoleContext} (ok : cut held p = some c) :
    c.fill (.fvar held) = p ∧ simpleAround c = true ∧ p.freeFvarNames.count held = 1 := by
  unfold cut at ok
  split at ok
  · rename_i chosen h
    split at ok
    · rename_i check
      obtain rfl := Option.some.inj ok
      refine ⟨Selects.fill_eq (zippersAt_sound ?_),?_⟩
      · simp [h]
      · simpa only [Bool.and_eq_true,beq_iff_eq] using check
    · contradiction
  · contradiction

/-- Only the constructor context is restricted. A subject may have
binders, collection rests, or both. -/
def tollOf (held : String) (r : RewriteRule) : Option Toll := do
  return ⟨← cut held r.left, ← cut held r.right, r.premises⟩

theorem tollOf_sound {held : String} {r : RewriteRule} {price : Toll} (ok : tollOf held r = some price) :
    price.takes.fill (.fvar held) = r.left ∧ price.leaves.fill (.fvar held) = r.right ∧
    price.asks = r.premises ∧ r.left.freeFvarNames.count held = 1 ∧ r.right.freeFvarNames.count held = 1 := by
  cases h : cut held r.left <;> cases k : cut held r.right <;> simp [tollOf,h,k] at ok
  subst price
  exact ⟨(cut_sound h).1,(cut_sound k).1,rfl,(cut_sound h).2.2,(cut_sound k).2.2⟩

/-- Ordinary monomorphic blocks of the chosen language. The judgment
declarations are interpreted separately by a relation environment. -/
def language (owner : String) (blocks : List Atom) : Decode LanguageDef.Source := do
  let mut result := LanguageDef.Source.empty owner
  let mut index := (owner,0)
  for raw in blocks do
    if (← node raw).1 ∈ ["BInferences","BJudgments"] then continue
    let (b,i) ← (LbnfDecode.block raw).run index
    index := i
    match b with
    | .types ts => result := {result with types := result.types ++ ts}
    | .terms ts _ _ => result := {result with terms := result.terms ++ ts}
    | .equations es => result := {result with equations := result.equations ++ es}
    | .rewrites rs => result := {result with rewrites := result.rewrites ++ rs}
    | .exports _ => continue
    | _ => throw "assemble the concrete declarations before reading the sorted layer"
  return (SortVocabulary.close result).resolveNullaryPatterns

structure Reading where
  base : LanguageDef.Source
  subject : String
  purse : Purse
  prices : List (String × Toll)

def Reading.forRule (s : Reading) (r : RewriteRule) : Toll :=
  (s.prices.lookup r.name).getD {takes := .hole}

def Reading.output (s : Reading) := layered s.purse s.forRule s.base

def Plan.read (p : Plan) (owner : String) : Decode Reading := do
  let layer := p.header
  let actions := block layer.site "BRewrites" "[RewriteRow]" (p.actions.map Row.write)
  let base ← language owner (p.standing ++ [actions])
  let decl ← LbnfDecode.termDecl layer.constructor
  let more := if p.words.sorts.contains decl.category then [] else [TypeDecl.plain decl.category]
  let w : Purse := ⟨decl.label,layer.held,← LbnfDecode.typeExpr layer.resource,
    .base decl.category,more,[decl]⟩
  let prices ← p.prices.mapM fun t => do
    let written ← LbnfDecode.rewriteRow t.write
    let some price := tollOf w.held (written.resolveNullary base.nullaryLabels)
      | throw s!"cannot isolate the rest of the purse of {t.name}"
    return (t.name,price)
  return ⟨base,layer.subject,w,prices⟩

/-- The source reader checks the sort of a rewrite against the
declaration of each variable as well as against constructor signatures.
The sorted correspondence can therefore also be used for a typed
variable as a whole side. It requires fresh pairs, valid prices and
equations that do not ask for steps. -/
def Reading.applicable (s : Reading) : Bool :=
  pairs s.purse s.subject &&
    s.base.rewrites.all (fun r => fits s.purse (s.forRule r) r) &&
    pairNew s.purse s.subject (withWords s.purse s.base) &&
    s.base.equations.all (fun e => e.premises.all still)

def read (owner : String) (before : List Atom) (raw : Atom) : Decode Reading := do
  let p ← plan before raw
  let s ← p.read owner
  if s.applicable then return s
  throw "the sorted equation criterion does not apply to this layer"

variable {owner : String} {below : List Atom} {raw : Atom} {s : Reading}

theorem checked (accepted : read owner below raw = .ok s) : s.applicable = true := by
  unfold read at accepted
  cases a : plan below raw with
  | error e => simp [a,bind,Except.bind] at accepted
  | ok p =>
    cases b : p.read owner with
    | error e => simp [a,b,bind,Except.bind] at accepted
    | ok t =>
      simp only [a,b,bind,Except.bind] at accepted
      split at accepted
      · cases accepted
        assumption
      · contradiction

theorem parts (accepted : read owner below raw = .ok s) :
    FitsAll s.purse s.forRule s.base ∧ PairNew s.purse s.subject (withWords s.purse s.base) ∧
      pairs s.purse s.subject = true ∧ Resting s.base := by
  have h := checked accepted
  simp only [Reading.applicable,Bool.and_eq_true] at h
  exact ⟨fitsAll_of_check h.1.1.2,pairNew_sound h.1.2,h.1.1.1,fun e listed p here =>
    List.all_eq_true.mp (List.all_eq_true.mp h.2 e listed) p here⟩

/-- A written price gives precisely the steps of the mathematical
resource layer, allowing equations of the purse at their own sorts. -/
theorem steps_iff (accepted : read owner below raw = .ok s) (relations : RelationEnv)
    {t u r r' : Pattern}
    (ht : HasType (withWords s.purse s.base) FreeTypeContext.empty [] t (.base s.subject))
    (hu : HasType (withWords s.purse s.base) FreeTypeContext.empty [] u (.base s.subject))
    (hr : HasType (withWords s.purse s.base) FreeTypeContext.empty [] r s.purse.purseSort)
    (hr' : HasType (withWords s.purse s.base) FreeTypeContext.empty [] r' s.purse.purseSort) :
    (gsltModuloSortedEquations (engineBasePremises relations) s.output).Step
      (s.purse.beside t r) (s.purse.beside u r') ↔
    (purseLayerAt (engineBasePremises relations) s.base s.purse s.forRule s.subject).language.Step (t,r) (u,r') :=
  have ⟨fit,new,paired,resting⟩ := parts accepted
  modulo_iff_at_sorts fit new paired resting ht hu hr hr'

#print axioms cut_sound
#print axioms tollOf_sound
#print axioms steps_iff

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
