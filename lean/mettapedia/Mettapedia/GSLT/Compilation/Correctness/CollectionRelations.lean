module

public import Mettapedia.GSLT.Compilation.Correctness.StructuralComputation
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms
public import Mettapedia.GSLT.Compilation.Correctness.DependentLiterals
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation

/-!
# Representations of positive claims with collection operands

Bags admit permutations, sets admit repeated members, and vectors
retain order. Singleton elimination additionally requires a homogeneous
carrier with a declared flattening law. These conversions leave the
binders, assumption set, predicate and observation of the claim intact.
The local assumption list can be reordered or deduplicated. This does
not change the order or number of premises of an inference.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax
open ConstructorNames (collLit unfoldCollLit)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Export Replacement)
open Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes (Section)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation (renameGrammarRuleSort
  renameUnitInAlgebra)

variable (T : Theory) {n : Nat}

/-- The constructors after an export. The sort has its new name in all of them. -/
def exported (rs : List GrammarRule) (row : Export) : List GrammarRule :=
  rs.map (renameGrammarRuleSort row.sort (row.renamed.getD row.sort))

/-- The constructors after a replacement. The new constructor stands in the
place of the old one. A law whose unit was the old one names the new one. -/
def replaced (rs : List GrammarRule) (row : Replacement) : List GrammarRule :=
  rs.map fun r => renameUnitInAlgebra row.old row.rule.label
    (if r.label = row.old then row.rule else r)

/-- The constructors after one more section of the signature. -/
@[simp] def constructorsAfter (rs : List GrammarRule) : Section → List GrammarRule
  | .objects (.terms new _ _) => rs ++ new
  | .objects (.exports rows) => rows.foldl exported rs
  | .objects (.replacements rows) => rows.foldl replaced rs
  | _ => rs

/-- The constructors that the language has in the end, with the laws that they
state. The sections are read in the order in which the signature is built. So
a constructor that replaces another one counts with its own laws, and an
exported sort with its new name. -/
def declared : List GrammarRule := T.source.parts.foldl constructorsAfter []

def reduceCarrier (r : GrammarRule) (v : Term n) : Option (Term n) := do
  let some law := r.algebra? | none
  let [.simple _ (.collection k (.base a))] := r.bareParams | none
  guard (r.category == a)
  let .app _ members := v | none
  guard (readHead T.entry r.label [members] = some v)
  let (j,ty,xs) ← unfoldCollLit members
  guard (j == k)
  guard (ty = liftClosed (← types T.entry a))
  let unit ← match law.unit with
    | none => pure none
    | some u => do
      let x ← readHead T.entry (n := n) u []
      guard ((declared T).any (fun c => c.label == u && c.category == a && c.params.isEmpty))
      pure (some x)
  -- Splice one level of the same homogeneous operation. Neither a
  -- different carrier of this element type nor a tuple with a matching
  -- arity grants a flattening permission.
  let expose := fun (x : Term n) => Id.run do
    unless law.flatten do return [x]
    let .app _ ys := x | return [x]
    unless readHead T.entry r.label [ys] = some x do return [x]
    let some (l,t,zs) := unfoldCollLit ys | return [x]
    unless k = l ∧ ty = t do return [x]
    return zs
  let core := (xs.flatMap expose).filter fun x => unit != some x
  if let [x] := core then
    if law.flatten then return x
  if core.isEmpty then return ← unit
  guard (core ≠ xs)
  readHead T.entry r.label [collLit k ty core]

inductive Related : {n : Nat} → Term n → Term n → Prop where
  | computation {n : Nat} {x y : Term n} (h : Conv Tower.rules.headEq x y Tower.rules.computation) :
      Related x y
  | same {n : Nat} (x : Term n) : Related x x
  | trans {n : Nat} {x y z : Term n} (first : Related x y) (second : Related y z) : Related x z
  | symm {n : Nat} {x y : Term n} (h : Related x y) : Related y x
  | app {n : Nat} {f g x y : Term n} (hf : Related f g) (hx : Related x y) : Related (.app f x) (.app g y)
  | lam {n : Nat} {x y : Term (n+1)} (h : Related x y) : Related (.lam x) (.lam y)
  | bag {n : Nat} (a : Term n) {xs ys} (perm : List.Perm xs ys) :
      Related (collLit .hashBag a xs) (collLit .hashBag a ys)
  | set {n : Nat} (a : Term n) {xs ys} (members : ∀ x, x ∈ xs ↔ x ∈ ys) :
      Related (collLit .hashSet a xs) (collLit .hashSet a ys)
  | collapse {n : Nat} {r : GrammarRule} (source : r ∈ declared T) {x y z : Term n}
      (one : reduceCarrier T r x = some z) (body : Related z y) : Related x y

def members? (x y : Term n) : Option (PLift (Related T x y)) := do
  match hx : unfoldCollLit x, hy : unfoldCollLit y with
  | some (.hashBag,a,xs),some (.hashBag,b,ys) =>
    if h : a = b ∧ xs.Perm ys then
      return ⟨by
        rw [ConstructorNames.unfoldCollLit_eq hx,ConstructorNames.unfoldCollLit_eq hy,← h.1]
        exact .bag a h.2⟩
    else none
  | some (.hashSet,a,xs),some (.hashSet,b,ys) =>
    if h : a = b ∧ xs ⊆ ys ∧ ys ⊆ xs then
      return ⟨by
        rw [ConstructorNames.unfoldCollLit_eq hx,ConstructorNames.unfoldCollLit_eq hy,← h.1]
        exact .set a (fun _ => ⟨fun p => h.2.1 p,fun p => h.2.2 p⟩)⟩
    else none
  | _,_ => none

/-- First reduce the member expressions. Their types and multiplicities
are then checked with the collection law. Both computation legs require
conversion proofs, including when a member contains an open binder. -/
def convertedMembers (fuel : Nat) (x y : Term n) : Option (PLift (Related T x y)) := do
  let some _ := unfoldCollLit x | none
  let some _ := unfoldCollLit y | none
  let a := DependentFormation.Standard.choices.normalize fuel x
  let b := DependentFormation.Standard.choices.normalize fuel y
  let mid ← members? T a b
  if h : agreesAt fuel x a ∧ agreesAt fuel y b then
    return ⟨.trans (.computation (agreesAt_sound h.1))
      (.trans mid.down (.symm (.computation (agreesAt_sound h.2))))⟩
  else none

def shrink (x y : Term n) (next : (z : Term n) → Option (PLift (Related T z y))) :
    Option (PLift (Related T x y)) :=
  (declared T).attach.findSome? fun r =>
    match h : reduceCarrier T r.val x with
    | none => none
    | some z => (next z).map (fun v => ⟨.collapse r.property h v.down⟩)

/-- A substitution can expose the unit or a nested carrier only after
a beta step. The conversion certificate must justify that intermediate
term before the collection law can be applied. -/
def computedCarrier (fuel : Nat) (x y : Term n)
    (next : (z : Term n) → Option (PLift (Related T z y))) :
    Option (PLift (Related T x y)) := do
  let .app _ members := x | none
  let some _ := unfoldCollLit members | none
  let t := DependentFormation.Standard.choices.normalize fuel x
  guard (x ≠ t)
  let rest ← shrink T t y next
  if h : agreesAt fuel x t then
    return ⟨.trans (.computation (agreesAt_sound h)) rest.down⟩
  else none

def compare : Nat → {n : Nat} → (x y : Term n) → Option (PLift (Related T x y))
  | 0,_,_,_ => none
  | k+1,_,x,y =>
    if h : x = y then some ⟨h ▸ Related.same (T := T) x⟩
    else if h : agreesAt (k+1) x y then some ⟨.computation (agreesAt_sound h)⟩
    else members? T x y <|> convertedMembers T (k+1) x y <|>
      shrink T x y (fun z => compare k z y) <|>
      ((shrink T y x (fun z => compare k z x)).map fun h => ⟨.symm h.down⟩) <|>
      computedCarrier T (k+1) x y (fun z => compare k z y) <|>
      ((computedCarrier T (k+1) y x (fun z => compare k z x)).map fun h => ⟨.symm h.down⟩) <|>
      match x,y with
      | .app f u,.app g v => do return ⟨.app (← compare k f g).down (← compare k u v).down⟩
      | .lam u,.lam v => do return ⟨.lam (← compare k u v).down⟩
      | _,_ => none

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
