module

public import Mettapedia.GSLT.Compilation.Correctness.DependentExecution
public import Mettapedia.Data.ScopedString
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage
public import Mettapedia.GSLT.LanguageDef.CarrierWellSorted

/-!
# Lexical views of dependent operations

An occurrence resolves a name in the vocabulary visible when it was
written. The resulting position identifies the declaration through
later exports and replacements. A new declaration may then use the old
spelling without capturing the earlier occurrence.

A constructor version records the actual scope of its field types.
The argument order is recovered by the same permutation used in
the typed interpretation of the resolved telescopes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ContextualOperationDeclarations (Operation Argument)
open ModuleSource
open ModuleSource.JudgmentTelescopes (Section)
open DependentFormation (permitted)
open DependentFormation.Standard (defaults)
open DependentSignatures (Scope Profile TelescopePermutation)
open LbnfDecode (Decode)

inductive Kind where
  | family
  | operation
  deriving DecidableEq

structure Spelling where
  kind : Kind
  label : String
  fields : List String
  available : Bool := true
  deriving DecidableEq

abbrev Vocabulary := List Spelling

/-- A carrier introduced by a types block has a generated universe
judgment. Its telescope is closed over the initial vocabulary. Explicit
declaration telescopes retain the vocabulary of their application. -/
inductive TelescopeOrigin where
  | authored
  | generatedSort (declarations : List Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl)
  deriving DecidableEq

structure Version where
  operation : Operation
  visible : Vocabulary
  origin : TelescopeOrigin := .authored
  deriving DecidableEq

structure Named where
  kind : Kind
  label : String
  active : Version
  prior : List Version := []
  /-- Every registration slot retains its position. Only declarations
  of this lexical application can be used or renamed here. -/
  available : Bool := true

abbrev Registry := List Named

def fieldNames (op : Operation) := op.arguments.map Argument.name

def spelling (s : Named) : Spelling := ⟨s.kind,s.label,fieldNames s.active.operation,s.available⟩

def vocabulary (xs : Registry) := xs.map spelling

def labels (xs : Vocabulary) (k : Kind) :=
  (xs.filter fun x => x.available && x.kind == k).map (·.label)

def introduce (xs : Registry) (ops : List (Kind × Operation))
    (origin : TelescopeOrigin := .authored) : Decode Registry := do
  let scope := vocabulary xs ++ ops.map (fun x => Spelling.mk x.1 x.2.name (fieldNames x.2) true)
  unless (labels scope .family).Nodup && (labels scope .operation).Nodup do
    throw "two distinct declarations introduce the same name"
  return xs ++ ops.map fun (k,op) => {kind := k,label := op.name,active := ⟨op,scope,origin⟩}

theorem earlier {xs ys : Registry} {ops origin}
    (added : introduce xs ops origin = .ok ys) : xs <+: ys := by
  simp only [introduce,bind,Except.bind] at added
  split at added
  · obtain rfl := Except.ok.inj added
    exact ⟨_,rfl⟩
  · contradiction

def change (xs : Registry) (kind : Kind) (old fresh : String)
    (replacement : Option Operation) : Decode Registry := do
  let current := vocabulary xs
  unless (labels current kind).contains old do throw s!"unknown declaration {old}"
  unless old == fresh || !(labels current kind).contains fresh do
    throw s!"the name {fresh} already denotes a declaration"
  let scope := current.map fun head =>
    if head.available && head.kind == kind && head.label == old then
      {head with label := fresh,fields := (replacement.map fieldNames).getD head.fields}
    else head
  return xs.map fun s =>
    if s.available && s.kind == kind && s.label == old then
      match replacement with
      | none => {s with label := fresh}
      | some op => ⟨s.kind,fresh,⟨op,scope,.authored⟩,s.active :: s.prior,true⟩
    else s

theorem change_length {xs ys : Registry} {kind old fresh replacement}
    (ok : change xs kind old fresh replacement = .ok ys) : ys.length = xs.length := by
  simp only [change,bind,Except.bind] at ok
  split at ok
  · split at ok
    · obtain rfl := Except.ok.inj ok
      exact List.length_map _
    · contradiction
  · contradiction

def family (f : InductiveSyntax.Family) : List (Kind × Operation) :=
  (DependentSignatures.declarations f).zipIdx.map fun (d,i) =>
    (if i = 0 then .family else .operation,DependentFormation.interface d)

def add (xs : Registry) : Section → Decode Registry
  | .judgments _ | .inferences _ => return xs
  | .objects (.inductives fs) => do
    unless permitted fs do throw "ill-scoped indexed block or constructor result"
    introduce xs (fs.flatMap family)
  | .objects (.operations ds) => introduce xs (ds.map (.operation,·))
  | .objects (.types ss) => do
    introduce xs (ss.map fun s => (.family,⟨s.name,[],.name "Type"⟩)) (.generatedSort ss)
  | .objects (.terms rs _) => do
    introduce xs ((← rs.mapM JudgmentTelescopes.constructor).map (.operation,·))
  | .objects (.exports labels) =>
    labels.foldlM (fun acc e => change acc .family e.sort (e.renamed.getD e.sort) none) xs
  | .objects (.replacements rs) =>
    rs.foldlM (fun acc r => do
      change acc .operation r.old r.rule.label (some (← JudgmentTelescopes.constructor r.rule))) xs
  | .objects _ => throw "unresolved object declaration in judgment theory"

def key (xs : Registry) (s : Named) : DeclName :=
  if s.kind == .family && xs.any (fun other => other.kind == .operation && other.label == s.label)
    then Lean.Name.str (Lean.Name.mkSimple "Sort") s.label
    else Lean.Name.mkSimple s.label

structure Image where
  label : DeclName
  source : Nat
  target : Nat
  order : Fin source ≃ Fin target

def layout (name : DeclName) (src dst : List String) : Option Image := do
  if src = dst then
    return ⟨name,src.length,src.length,Equiv.refl _⟩
  else
    let order ← TelescopePermutation.permutation src.length dst.length src dst
    return ⟨name,src.length,dst.length,order⟩

def image (xs : Registry) (source : Vocabulary) (k : Kind) (name : String) : Option Image := do
  let i := source.findIdx fun t => t.available && t.kind == k && t.label == name
  let first ← source[i]?
  let last ← xs[i]?
  guard (last.kind = k)
  layout (key xs last) first.fields (fieldNames last.active.operation)

def Image.term (a : Image) : Tower.Tm 0 :=
  if ∀ i, (a.order i).val = i.val then .const a.label
  else DependentSignatures.ConstructorImage.sectionTerm a.label a.order

def select (xs : Registry) (scope : Vocabulary) (kind : Kind) (name : String) : Option Image :=
  image xs scope kind name <|>
    image xs scope (if kind = .operation then .family else .operation) name

abbrev collTag : Mettapedia.OSLF.MeTTaIL.Syntax.CollType → String
  | .hashBag => "HashBag"
  | .hashSet => "HashSet"
  | .vec     => "Vec"

abbrev collTyName (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) : DeclName :=
  Lean.Name.str (Lean.Name.mkSimple "Coll") (collTag k)

abbrev collNilName (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) : DeclName :=
  Lean.Name.str (Lean.Name.mkSimple "CollNil") (collTag k)

abbrev collConsName (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) : DeclName :=
  Lean.Name.str (Lean.Name.mkSimple "CollCons") (collTag k)

def collTy {n : Nat} (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (A : Tower.Tm n) : Tower.Tm n :=
  .app (.const (collTyName k)) A

def collNil {n : Nat} (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (A : Tower.Tm n) : Tower.Tm n :=
  .app (.const (collNilName k)) A

def collCons {n : Nat} (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (A x xs : Tower.Tm n) :
    Tower.Tm n :=
  .app (.app (.app (.const (collConsName k)) A) x) xs

def collLit {n : Nat} (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (A : Tower.Tm n)
    (xs : List (Tower.Tm n)) : Tower.Tm n :=
  xs.foldr (collCons k A) (collNil k A)

def collSplice {n : Nat} (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (A : Tower.Tm n)
    (xs : List (Tower.Tm n)) (rest : Tower.Tm n) : Tower.Tm n :=
  xs.foldr (collCons k A) rest

def collTyProfile (_k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) : Profile Tower.Head :=
  ⟨1, .snoc .nil (.head (.sort Tower.zero)), .head (.sort Tower.zero)⟩

def collNilProfile (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) : Profile Tower.Head :=
  ⟨1, .snoc .nil (.head (.sort Tower.zero)), collTy k (.var ⟨0, by decide⟩)⟩

def collConsProfile (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) : Profile Tower.Head :=
  ⟨3,
    .snoc (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var ⟨0, by decide⟩))
      (collTy k (.var ⟨1, by decide⟩)),
    collTy k (.var ⟨2, by decide⟩)⟩

def collProfilesFor (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) :
    List (DeclName × Profile Tower.Head) :=
  [(collTyName k, collTyProfile k),
   (collNilName k, collNilProfile k),
   (collConsName k, collConsProfile k)]

def collectionGlobal : String → Option (Tower.Tm 0)
  | "HashBag" => some (.const (collTyName .hashBag))
  | "HashSet" => some (.const (collTyName .hashSet))
  | "Vec"     => some (.const (collTyName .vec))
  | _         => none

/-- An indexed signature may introduce universe parameters in addition
to Type. This spelling is internal to the checked declaration reader.
The encoded ordinal is the one in the original universe environment. -/
def universeName (i : Nat) := ScopedString.encode i "$$universe"

/-- A named family result keeps the original sort spelling as well as
its ordinal in the universe environment. No registry position is used
as a substitute for that ordinal. -/
def markedUniverse (i : Nat) (name : String) := ScopedString.encode i ("$$universe/" ++ name)

def universeOrdinal? (name marker : String) : Option Nat := do
  let i ← ScopedString.scope? marker
  guard (marker = markedUniverse i name)
  return i

theorem universe_ordinal_iff {name marker : String} {i : Nat} :
    universeOrdinal? name marker = some i ↔ marker = markedUniverse i name := by
  constructor
  · intro h
    obtain ⟨j,_,r⟩ := Option.bind_eq_some_iff.mp h
    by_cases ok : marker = markedUniverse j name
    · simp [ok] at r
      exact r ▸ ok
    · simp [ok] at r
  · rintro rfl
    simp [universeOrdinal?,markedUniverse]

def universeMarker (x : String) : Bool :=
  "$$universe#".toList.isPrefixOf x.toList || "$$universe/".toList.isPrefixOf x.toList

private theorem universeMarker_name (i : Nat) : universeMarker (universeName i) = true := by
  simp only [universeMarker,universeName,ScopedString.encode,String.toList_append,String.reduceToList]
  rfl

/-- Test the two marker prefixes before decoding an ordinal. Ordinary
constructor comparisons can then reduce in the kernel without invoking
a decimal parser on arbitrary names. -/
def universe? (x : String) : Option (Tower.Tm 0) := do
  guard (universeMarker x)
  let i ← ScopedString.scope? x
  guard (x = universeName i ∨ "$$universe/".toList.isPrefixOf x.toList)
  return .head (.sort (.param i))

theorem universe_read (x : String) :
    universe? x = (do
      let i ← ScopedString.scope? x
      guard (x = universeName i ∨ "$$universe/".toList.isPrefixOf x.toList)
      return .head (.sort (.param i))) := by
  by_cases marked : universeMarker x
  · simp [universe?,marked]
  · have other : ∀ i, x ≠ universeName i := by
      rintro i rfl
      exact marked (universeMarker_name i)
    have no : ¬ "$$universe/".toList.isPrefixOf x.toList := by
      intro h
      apply marked
      unfold universeMarker
      rw [h,Bool.or_true]
    simp at no
    cases sc : ScopedString.scope? x <;> simp [universe?,marked,sc,no,other]

example : (universe? "Bump").isNone = true := by decide +kernel

@[simp] theorem marked_universe_at (i : Nat) (name : String) :
    universe? (markedUniverse i name) = some (.head (.sort (.param i))) := by
  have starts : "$$universe/".toList.isPrefixOf (markedUniverse i name).toList := by
    simp only [markedUniverse,ScopedString.encode,String.toList_append,String.reduceToList]
    rfl
  have sc : ScopedString.scope? (markedUniverse i name) = some i :=
    ScopedString.scope?_encode i _
  simp only [universe_read,sc,starts]
  simp

@[simp] theorem universe_at (i : Nat) :
    universe? (universeName i) = some (.head (.sort (.param i))) := by
  simp [universe_read,universeName]

def symbols (xs : Registry) (scope : Vocabulary) (kind : Kind) : Scope Tower.Head 0 :=
  fun name => ((select xs scope kind name).map Image.term) <|> collectionGlobal name <|> defaults.globals name <|> universe? name

def profile (xs : Registry) (v : Version) : Option (Profile Tower.Head) :=
  let scope := match v.origin with
    | .authored => symbols xs v.visible .family
    | .generatedSort _ => defaults.globals
  DependentSignatures.telescope defaults.projections scope .nil
    v.operation.declaration.arguments v.operation.declaration.result

/-- The operation name is the one at introduction. Renaming a sort at
export cannot change the alphabet of its permitted primitive atoms. -/
def Version.acceptsAtom (v : Version) (a : String) : Bool :=
  match v.origin with
  | .authored => false
  | .generatedSort ss => ss.any fun d =>
    d.name == v.operation.name && CarrierWellSorted.carrierAcceptsAtom d.carrier a

theorem Version.acceptsAtom_iff {v : Version} {ss} (declared : v.origin = .generatedSort ss)
    (a : String) :
    v.acceptsAtom a ↔ CarrierWellSorted.BuiltinAtomHasType
      {name := "", types := ss, terms := [], equations := [], rewrites := []} a (.base v.operation.name) := by
  rw [← CarrierWellSorted.checkBuiltinAtomHasType_eq_true_iff]
  simp only [acceptsAtom,declared,CarrierWellSorted.checkBuiltinAtomHasType,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr.base.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => eq_comm

/-- Every generated carrier retains its universe even when a later
application makes additional constructor or family names visible. -/
theorem carrier_at {xs ys : Registry} {ss}
    (added : add xs (.objects (.types ss)) = .ok ys) (i : Fin ss.length) :
    ∃ s, ys[xs.length + i.val]? = some s ∧ s.kind = .family ∧ s.label = (ss.get i).name ∧
      s.active.origin = .generatedSort ss ∧ s.active.operation.name = (ss.get i).name ∧
      ∀ target scope, profile target {s.active with visible := scope} =
        some ⟨0,.nil,.head (.sort Tower.zero)⟩ := by
  rw [add] at added
  unfold introduce at added
  dsimp only at added
  split at added
  swap
  · contradiction
  obtain rfl := Except.ok.inj added
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem indexed {xs : Registry} {scope : Vocabulary} {k : Kind} {name : String} {a : Image}
    (ok : image xs scope k name = some a) :
    ∃ (i : Nat) (first : Spelling) (last : Named), scope[i]? = some first ∧
      xs[i]? = some last ∧ first.available ∧ first.label = name ∧ first.kind = k ∧ last.kind = k ∧
      a.label = key xs last := by
  simp only [image,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,seen,t,mapped,_,typed,result⟩ := ok
  have found := List.findIdx_of_getElem?_eq_some seen
  simp only [Bool.and_eq_true,beq_iff_eq] at found
  split at typed <;> try contradiction
  refine ⟨_,x,t,seen,mapped,found.1.1,found.2,found.1.2,by assumption,?_⟩
  unfold layout at result
  split at result
  · cases result
    rfl
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp result
    cases eq
    rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.indexed
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames.carrier_at
