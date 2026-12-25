module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# Variable-width constructor fields at their actual uses

The finite support of a binder declaration consists of the tuples
of widths in its applications. Uniformly named copies have ordinary
dependent telescopes. A zero-width block contributes its body, one
block of positive width contributes its complete curried telescope.
Only the constructor identity records which widths were opened.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Blocks

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax
open ModuleSource
open MovementTelescopes (Site Statement Selection)
open LbnfDecode (Decode)
open DependentJudgments

abbrev Shape := List (Option Nat)

def domain : TermParam → Option (TypeExpr × TypeExpr)
  | .multiAbstractionNamed _ _ (.base s) => some (.base s,.base s)
  | .multiAbstractionNamed _ _ (.arrow (.multiBinder a) t) => some (a,t)
  | _ => none

def varying (g : GrammarRule) := g.params.any fun p => (domain p).isSome

def width : Pattern → Option Nat
  | .multiLambda k _ _ => some k
  | _ => none

def code (label : String) (shape : Shape) :=
  String.ofList ('$' :: '$' :: 'b' :: (String.intercalate "." (shape.map fun
    | none => "-"
    | some k => Nat.repr k)).toList ++ '/' :: label.toList)

theorem private_head (f : String) (s : Shape) (label : String) :
    code f s ≠ Pattern.literalHead label := by
  intro eq
  have chars := congrArg String.toList eq
  unfold Pattern.literalHead at chars
  split at chars
  · simp [code] at chars
  · rename_i h
    simp [code] at chars
    exact h _ chars.symm

def field (k : Option Nat) (p : TermParam) : Decode TermParam := do
  let some (a,b) := domain p | return p
  let .multiAbstractionNamed offered body _ := p | throw "expected a variable-width field"
  let some n := k | throw "missing binder width"
  if n = 0 then return .simple body b
  let names := if offered.length = n then offered else
    (List.range n).map fun i => s!"i{i}"
  let t := (List.replicate n a).foldr TypeExpr.arrow b
  return .multiAbstractionNamed names body t

def shape (g : GrammarRule) (xs : List Pattern) : Decode Shape := do
  unless xs.length = g.params.length do throw s!"wrong arity at {g.label}"
  (g.params.zip xs).mapM fun (p,x) => do
    if (domain p).isNone then return none
    let .multiLambda k ns _ := x | throw s!"expected an explicit block at {g.label}"
    unless ns.isEmpty || (ns.length == k && decide ns.Nodup) do throw "malformed binder block"
    return some k

def knownShape (g : GrammarRule) (xs : List Pattern) :=
  (g.params.zip xs).map fun (p,x) => if (domain p).isSome then width x else none

def offered : Pattern → List (String × List Pattern)
  | .apply f xs => (f,xs) :: xs.flatMap offered
  | .lambda _ b | .multiLambda _ _ b => offered b
  | .collection _ xs _ => xs.flatMap offered
  | .subst b x => offered b ++ offered x
  | _ => []

def terms : Statement → List Pattern
  | .movement m =>
    m.left :: m.right :: m.premises.flatMap ParametricReplacements.terms
  | .inference r =>
    r.conclusion.args ++ (r.premises.map JudgmentFormation.premise).flatMap ParametricReplacements.terms

def specialize (uses : List (String × List Pattern)) (g : GrammarRule) :
    Decode (List GrammarRule) := do
  unless varying g do return [g]
  let forms ← (uses.filter (·.1 == g.label)).mapM fun row => shape g row.2
  unless !forms.isEmpty do throw s!"no width supplied for {g.label}"
  forms.eraseDups.mapM fun ks => do
    let ps ← (ks.zip g.params).mapM fun (k,p) => field k p
    return {g with label := code g.label ks, params := ps}

def openEmpty : Option Nat × Pattern → Pattern
  | (some 0,.multiLambda 0 [] b) => b
  | (_,x) => x

def expand (gs : List GrammarRule) : Pattern → Pattern
  | .apply f xs =>
    let ys := xs.map (expand gs)
    match gs.find? (·.label == f) with
    | none => .apply f ys
    | some g =>
      let ks := knownShape g xs
      .apply (code f ks) ((ks.zip ys).map openEmpty)
  | .collection k xs rest => .collection k (xs.map (expand gs)) rest
  | .lambda n t => .lambda n (expand gs t)
  | .multiLambda k ns t => .multiLambda k ns (expand gs t)
  | .subst b x => .subst (expand gs b) (expand gs x)
  | other => other

def site (f : Change) (s : Site) : Site := {s with statement := match s.statement with
  | .inference r => .inference {r with premises := r.premises.map f.premise, conclusion := f.call r.conclusion}
  | .movement m => .movement {m with premises := m.premises.map (Movements.move f),
                                      left := f.term m.left, right := f.term m.right}}

theorem origin (f : Change) (s : Site) :
    (site f s).origin = s.origin ∧ (site f s).statement.name = s.statement.name := by
  cases h : s.statement <;> simp [site,h,Statement.name]

/-- A constructor of variable width becomes one constructor for each width in use. The order of the
operators concerns the notation only and is left out. -/
def prepare (src : Selection) (extra : List Pattern := []) : Decode Selection := do
  let gs := src.parts.flatMap fun
    | .objects (.terms rows _ _) => rows.filter varying
    | _ => []
  if gs.isEmpty then return src
  let uses := (extra ++ src.sites.flatMap fun s => terms s.statement).flatMap offered
  let parts ← src.parts.mapM fun
    | .objects (.terms rows bare _) => do
      let groups ← rows.mapM (specialize uses)
      return JudgmentTelescopes.Section.objects (.terms groups.flatten bare)
    | other => pure other
  let f : Change := {name := id, sort := id, term := expand gs}
  return ⟨⟨parts,src.sites.map (site f)⟩,src.target,by
    simpa only [List.map_map,Function.comp_def,site] using src.distinct⟩

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Blocks
