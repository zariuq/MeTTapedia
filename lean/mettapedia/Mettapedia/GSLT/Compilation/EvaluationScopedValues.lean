module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public import Mettapedia.OSLF.MeTTaIL.Substitution
public import Mettapedia.OSLF.MeTTaIL.CollectionLaws
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions

/-! # Scoped values: binders and collections as nodes

The evaluator's value encoding (`EvaluationMetagraphValues.tree`) keeps binders and collections as
opaque leaves, so no address enters them. This encoding (`scope`) makes every part a node: an
application keeps its constructor's tag, a binder, an explicit substitution and a collection get
marked tags, and a variable is a marked leaf. A marked code is one bit longer than a whole number
of bytes, so it is never a constructor's tag.

* `unscope` reads a scoped value back (`unscope_scope`), so the encoding is injective
  (`scope_injective`).
* **Opening is native** (`openAt`): it replaces the leaves of one bound variable by a name,
  counting the binders each child of a node sits under (`boundAt`). It agrees with opening the
  pattern (`openAt_scope`), and a tree that opens to a scoped value is a scoped value
  (`scope_of_openAt`). A binder of several variables opens at several names (`openNamesAt`,
  `openNamesAt_scope`, `scope_of_openNamesAt`).
* `patternScopes` is how scoped values give the scoped step its applications, binders with their
  numbers of variables, collections, sets and vectors, and how a carrier packs a part and merges a
  contractum: merging is splicing under the collection's laws (`mergeTree_scope`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationScopedValues

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (Laws splice)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Algorithms.Compression
open FramedTree (Tree)
open KolmogorovComplexity (BinString)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tag name name_tag)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Scopes)

/- A constructor's tag is read through its lemmas, never unfolded: unfolding it walks the name's
characters. -/
attribute [local irreducible] tag

/-! ## Marked codes -/

/-- A marked code: one bit, then a padded record. -/
def mark (fields : List BinString) : BinString := true :: Framing.encodePadded fields

/-- The record of a marked code. -/
def unmark : BinString → Option (List BinString)
  | true :: rest => Framing.decodePadded rest
  | _ => none

@[simp] theorem unmark_mark (fields : List BinString) : unmark (mark fields) = some fields :=
  Framing.decodePadded_encode fields

theorem mark_injective : Function.Injective mark := fun a b same => by
  simpa using congrArg unmark same

theorem decodePadded_of_length {b : BinString} (unaligned : b.length % 8 ≠ 0) :
    Framing.decodePadded b = none := by
  unfold Framing.decodePadded
  split
  · rfl
  · simp [unaligned]

theorem length_mark (fields : List BinString) : (mark fields).length % 8 = 1 := by
  simp only [mark, List.length_cons, Framing.encodePadded_length]
  omega

/-- A marked code is no constructor's name. -/
@[simp] theorem name_mark (fields : List BinString) : name (mark fields) = none := by
  simp [name, decodePadded_of_length (b := mark fields) (by rw [length_mark]; omega)]

/-- A constructor's tag is not marked. -/
@[simp] theorem unmark_tag (c : String) : unmark (tag c) = none := by
  have aligned : (tag c).length % 8 = 0 := by
    simp only [tag, Framing.encodePadded_length]
    omega
  generalize tag c = t at aligned
  match t, aligned with
  | [], _ => rfl
  | false :: _, _ => rfl
  | true :: rest, aligned =>
      simp only [unmark]
      apply decodePadded_of_length
      simp only [List.length_cons] at aligned
      omega

/-- A number written as a whole field. -/
def natOf? (b : BinString) : Option Nat :=
  match Framing.readNat b with
  | some (n, []) => some n
  | _ => none

@[simp] theorem natOf?_writeNat (n : Nat) : natOf? (Framing.writeNat n) = some n := by
  have written := Framing.readNat_write n []
  simp only [List.append_nil] at written
  simp [natOf?, written]

theorem writeNat_injective : Function.Injective Framing.writeNat := fun a b same => by
  have read := natOf?_writeNat a
  rw [same, natOf?_writeNat] at read
  exact (Option.some.inj read).symm

/-- A marked code of kind `k`. -/
def code (k : Nat) (fields : List BinString) : BinString := mark (Framing.writeNat k :: fields)

@[simp] theorem name_code (k : Nat) (fields : List BinString) : name (code k fields) = none :=
  name_mark _

@[simp] theorem unmark_code (k : Nat) (fields : List BinString) :
    unmark (code k fields) = some (Framing.writeNat k :: fields) :=
  unmark_mark _

theorem code_injective {k k' : Nat} {fields fields' : List BinString}
    (same : code k fields = code k' fields') : k = k' ∧ fields = fields' := by
  have := mark_injective same
  simp only [List.cons.injEq] at this
  exact ⟨writeNat_injective this.1, this.2⟩

/-! ## The scoped encoding -/

/-- The leaf of a bound variable. -/
def bvarCode (n : Nat) : BinString := code 0 [Framing.writeNat n]

/-- The leaf of a free name. -/
def fvarCode (x : String) : BinString := code 1 [tag x]

/-- The tag of a one-variable binder, with its display name if any. -/
def lambdaTag (h : Option String) : BinString := code 2 (h.toList.map tag)

/-- The tag of a binder of `n` variables. -/
def multiTag (n : Nat) (names : List String) : BinString :=
  code 3 (Framing.writeNat n :: names.map tag)

/-- The tag of an explicit substitution. -/
def substTag : BinString := code 4 []

def collCode : CollType → Nat
  | .vec => 0
  | .hashBag => 1
  | .hashSet => 2

def collType? : Nat → Option CollType
  | 0 => some .vec
  | 1 => some .hashBag
  | 2 => some .hashSet
  | _ => none

@[simp] theorem collType?_collCode (ct : CollType) : collType? (collCode ct) = some ct := by
  cases ct <;> rfl

/-- The tag of a collection, with its rest variable if any. -/
def collTag (ct : CollType) (rest : Option String) : BinString :=
  code 5 (Framing.writeNat (collCode ct) :: rest.toList.map tag)

theorem bvarCode_injective : Function.Injective bvarCode := fun a b same => by
  have := (code_injective same).2
  simp only [List.cons.injEq, and_true] at this
  exact writeNat_injective this

theorem fvarCode_ne_bvarCode (x : String) (n : Nat) : fvarCode x ≠ bvarCode n := fun same => by
  have := (code_injective same).1
  omega

mutual
/-- **The scoped encoding**: every part of a pattern is a node, every variable a marked leaf. -/
def scope : Pattern → Tree
  | .bvar n => .leaf (bvarCode n)
  | .fvar x => .leaf (fvarCode x)
  | .apply c args => .node (tag c) (scopeList args)
  | .lambda h body => .node (lambdaTag h) [scope body]
  | .multiLambda n names body => .node (multiTag n names) [scope body]
  | .subst body repl => .node substTag [scope body, scope repl]
  | .collection ct elems rest => .node (collTag ct rest) (scopeList elems)

def scopeList : List Pattern → List Tree
  | [] => []
  | p :: ps => scope p :: scopeList ps
end

theorem scopeList_eq_map (ps : List Pattern) : scopeList ps = ps.map scope := by
  induction ps <;> simp_all [scopeList]

@[simp] theorem scope_bvar (n : Nat) : scope (.bvar n) = .leaf (bvarCode n) := by simp [scope]

@[simp] theorem scope_fvar (x : String) : scope (.fvar x) = .leaf (fvarCode x) := by simp [scope]

@[simp] theorem scope_apply (c : String) (args : List Pattern) :
    scope (.apply c args) = .node (tag c) (args.map scope) := by
  simp [scope, scopeList_eq_map]

@[simp] theorem scope_lambda (h : Option String) (body : Pattern) :
    scope (.lambda h body) = .node (lambdaTag h) [scope body] := by
  simp [scope]

@[simp] theorem scope_collection (ct : CollType) (elems : List Pattern) (rest : Option String) :
    scope (.collection ct elems rest) = .node (collTag ct rest) (elems.map scope) := by
  simp [scope, scopeList_eq_map]

/-! ## Reading a scoped value back -/

/-- A display name or a rest variable: no field, or one name. -/
def hint? : List BinString → Option (Option String)
  | [] => some none
  | [s] => (name s).map some
  | _ => none

@[simp] theorem hint?_tag (h : Option String) : hint? (h.toList.map tag) = some h := by
  cases h <;> simp [hint?]

theorem mapM_name_tag (names : List String) : names.mapM (name ∘ tag) = some names := by
  induction names with
  | nil => rfl
  | cons n names ih => simp [List.mapM_cons, ih]

mutual
/-- Read a scoped value back. -/
def unscope : Tree → Option Pattern
  | .leaf b =>
      match unmark b with
      | some [k, v] =>
          match natOf? k with
          | some 0 => (natOf? v).map .bvar
          | some 1 => (name v).map .fvar
          | _ => none
      | _ => none
  | .node tg xs =>
      match name tg with
      | some c => (unscopeList xs).map (.apply c)
      | none =>
          match unmark tg, unscopeList xs with
          | some (k :: fields), some kids =>
              match natOf? k, fields, kids with
              | some 2, hint, [body] => (hint? hint).map fun h => .lambda h body
              | some 3, n :: names, [body] =>
                  match natOf? n, names.mapM name with
                  | some n, some names => some (.multiLambda n names body)
                  | _, _ => none
              | some 4, [], [body, repl] => some (.subst body repl)
              | some 5, c :: restFields, elems =>
                  match (natOf? c).bind collType?, hint? restFields with
                  | some ct, some rest => some (.collection ct elems rest)
                  | _, _ => none
              | _, _, _ => none
          | _, _ => none

def unscopeList : List Tree → Option (List Pattern)
  | [] => some []
  | t :: ts =>
      match unscope t, unscopeList ts with
      | some p, some ps => some (p :: ps)
      | _, _ => none
end

mutual
theorem unscope_scope : ∀ p : Pattern, unscope (scope p) = some p
  | .bvar n => by simp [scope, unscope, bvarCode]
  | .fvar x => by simp [scope, unscope, fvarCode]
  | .apply c args => by simp [scope, unscope, unscopeList_scopeList]
  | .lambda h body => by simp [scope, unscope, lambdaTag, unscopeList, unscope_scope body]
  | .multiLambda n names body => by
      simp [scope, unscope, multiTag, unscopeList, unscope_scope body, mapM_name_tag]
  | .subst body repl => by
      simp [scope, unscope, substTag, unscopeList, unscope_scope body, unscope_scope repl]
  | .collection ct elems rest => by
      simp [scope, unscope, collTag, unscopeList_scopeList]

theorem unscopeList_scopeList : ∀ ps : List Pattern, unscopeList (scopeList ps) = some ps
  | [] => rfl
  | p :: ps => by simp [scopeList, unscopeList, unscope_scope p, unscopeList_scopeList ps]
end

/-- **The scoped encoding is injective.** -/
theorem scope_injective : Function.Injective scope := fun x y same =>
  Option.some.inj (by simpa only [unscope_scope] using congrArg unscope same)

theorem unscopeList_map_scope (ps : List Pattern) : unscopeList (ps.map scope) = some ps := by
  rw [← scopeList_eq_map, unscopeList_scopeList]

/-! ## Opening a binder body -/

/-- The kind of a marked tag. -/
def kindOf (tg : BinString) : Option Nat :=
  match unmark tg with
  | some (k :: _) => natOf? k
  | _ => none

/-- The number of variables child `j` of a node is bound under. -/
def boundAt (tg : BinString) (j : Nat) : Nat :=
  match unmark tg with
  | some (k :: fields) =>
      match natOf? k, fields with
      | some 2, _ => 1
      | some 3, n :: _ => (natOf? n).getD 0
      | some 4, _ => if j = 0 then 1 else 0
      | _, _ => 0
  | _ => 0

mutual
/-- **Open bound variable `d` at the name `x`**: its leaves become the name's leaf. -/
def openAt (x : String) : Nat → Tree → Tree
  | d, .leaf b => if b = bvarCode d then .leaf (fvarCode x) else .leaf b
  | d, .node tg xs => .node tg (openAtList x d tg 0 xs)

def openAtList (x : String) (d : Nat) (tg : BinString) : Nat → List Tree → List Tree
  | _, [] => []
  | j, t :: ts => openAt x (d + boundAt tg j) t :: openAtList x d tg (j + 1) ts
end

theorem openAtList_unbound {x : String} {d : Nat} {tg : BinString} (unbound : ∀ j, boundAt tg j = 0) :
    ∀ (j : Nat) (ts : List Tree), openAtList x d tg j ts = ts.map (openAt x d) := by
  intro j ts
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih => simp [openAtList, unbound, ih]

@[simp] theorem boundAt_tag (c : String) (j : Nat) : boundAt (tag c) j = 0 := by
  simp [boundAt]

@[simp] theorem boundAt_collTag (ct : CollType) (rest : Option String) (j : Nat) :
    boundAt (collTag ct rest) j = 0 := by
  simp [boundAt, collTag]

/-- **Opening a scoped value is opening the pattern.** -/
theorem openAt_scope (x : String) (p : Pattern) :
    ∀ d, openAt x d (scope p) = scope (openBVar d (.fvar x) p) := by
  induction p using Pattern.inductionOn with
  | hbvar n =>
      intro d
      by_cases same : n = d
      · subst same
        simp [scope, openAt, openBVar]
      · have differ : bvarCode n ≠ bvarCode d := fun e => same (bvarCode_injective e)
        simp [scope, openAt, openBVar, differ, same]
  | hfvar y =>
      intro d
      simp [scope, openAt, openBVar, fvarCode_ne_bvarCode]
  | happly c args ih =>
      intro d
      simp only [scope, openAt, openBVar, scopeList_eq_map]
      rw [openAtList_unbound (boundAt_tag c), List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun q mem => ih q mem d
  | hlambda h body ih =>
      intro d
      simp [scope, openAt, openAtList, openBVar, boundAt, lambdaTag, ih (d + 1)]
  | hmultiLambda n names body ih =>
      intro d
      simp [scope, openAt, openAtList, openBVar, boundAt, multiTag, ih (d + n)]
  | hsubst body repl ihb ihr =>
      intro d
      simp [scope, openAt, openAtList, openBVar, boundAt, substTag, ihb (d + 1), ihr d]
  | hcollection ct elems rest ih =>
      intro d
      simp only [scope, openAt, openBVar, scopeList_eq_map]
      rw [openAtList_unbound (boundAt_collTag ct rest), List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun q mem => ih q mem d

/-! ## A tree that opens to a scoped value is a scoped value -/

theorem openAt_leaf {x : String} {d : Nat} {b b' : BinString} (opened : openAt x d (.leaf b) = .leaf b') :
    (b = bvarCode d ∧ b' = fvarCode x) ∨ (b ≠ bvarCode d ∧ b' = b) := by
  simp only [openAt] at opened
  split at opened
  · next same => exact .inl ⟨same, (Tree.leaf.inj opened).symm⟩
  · next differ => exact .inr ⟨differ, (Tree.leaf.inj opened).symm⟩

theorem lift_list {x : String} {d : Nat} {ps : List Pattern}
    (each : ∀ q ∈ ps, ∀ b, openAt x d b = scope q → ∃ w, b = scope w) :
    ∀ {xs : List Tree}, xs.map (openAt x d) = ps.map scope → ∃ ws : List Pattern, xs = ws.map scope := by
  induction ps with
  | nil =>
      intro xs opened
      simp only [List.map_nil, List.map_eq_nil_iff] at opened
      exact ⟨([] : List Pattern), by simp [opened]⟩
  | cons q ps ih =>
      intro xs opened
      match xs, opened with
      | b :: bs, opened =>
          simp only [List.map_cons, List.cons.injEq] at opened
          obtain ⟨w, rfl⟩ := each q List.mem_cons_self b opened.1
          obtain ⟨ws, rfl⟩ := ih (fun q' mem => each q' (List.mem_cons_of_mem _ mem)) opened.2
          exact ⟨w :: ws, rfl⟩

theorem openAt_node {x : String} {d : Nat} {tg : BinString} {xs : List Tree} :
    openAt x d (.node tg xs) = .node tg (openAtList x d tg 0 xs) := by
  simp [openAt]

theorem openAt_leaf_ne_node {x : String} {d : Nat} {b tg : BinString} {xs : List Tree} :
    openAt x d (.leaf b) ≠ .node tg xs := by
  simp only [openAt]
  split <;> exact Tree.noConfusion

/-- **A tree that opens to a scoped value is a scoped value.** -/
theorem scope_of_openAt (x : String) (v : Pattern) :
    ∀ d b, openAt x d b = scope v → ∃ w, b = scope w := by
  induction v using Pattern.inductionOn with
  | hbvar n =>
      intro d b opened
      rw [scope_bvar] at opened
      cases b with
      | leaf b =>
          rcases openAt_leaf opened with ⟨-, impossible⟩ | ⟨-, rfl⟩
          · exact absurd impossible.symm (fvarCode_ne_bvarCode x n)
          · exact ⟨.bvar n, (scope_bvar n).symm⟩
      | node tg xs =>
          rw [openAt_node] at opened
          exact Tree.noConfusion opened
  | hfvar y =>
      intro d b opened
      rw [scope_fvar] at opened
      cases b with
      | leaf b =>
          rcases openAt_leaf opened with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact ⟨.bvar d, (scope_bvar d).symm⟩
          · exact ⟨.fvar y, (scope_fvar y).symm⟩
      | node tg xs =>
          rw [openAt_node] at opened
          exact Tree.noConfusion opened
  | happly c args ih =>
      intro d b opened
      cases b with
      | leaf b => exact absurd opened openAt_leaf_ne_node
      | node tg xs =>
          rw [openAt_node] at opened
          simp only [scope, Tree.node.injEq, scopeList_eq_map] at opened
          obtain ⟨rfl, opened⟩ := opened
          rw [openAtList_unbound (boundAt_tag c)] at opened
          obtain ⟨ws, rfl⟩ := lift_list (fun q mem b => ih q mem d b) opened
          exact ⟨.apply c ws, by simp [scope, scopeList_eq_map]⟩
  | hlambda h body ih =>
      intro d b opened
      cases b with
      | leaf b => exact absurd opened openAt_leaf_ne_node
      | node tg xs =>
          rw [openAt_node] at opened
          simp only [scope, Tree.node.injEq] at opened
          obtain ⟨rfl, opened⟩ := opened
          match xs, opened with
          | [b₁], opened =>
              simp only [openAtList, List.cons.injEq, and_true] at opened
              simp only [boundAt, lambdaTag, unmark_code, natOf?_writeNat] at opened
              obtain ⟨w, rfl⟩ := ih (d + 1) b₁ opened
              exact ⟨.lambda h w, rfl⟩
          | [], opened => simp [openAtList] at opened
          | _ :: _ :: _, opened => simp [openAtList] at opened
  | hmultiLambda n names body ih =>
      intro d b opened
      cases b with
      | leaf b => exact absurd opened openAt_leaf_ne_node
      | node tg xs =>
          rw [openAt_node] at opened
          simp only [scope, Tree.node.injEq] at opened
          obtain ⟨rfl, opened⟩ := opened
          match xs, opened with
          | [b₁], opened =>
              simp only [openAtList, List.cons.injEq, and_true] at opened
              simp only [boundAt, multiTag, unmark_code, natOf?_writeNat, Option.getD_some] at opened
              obtain ⟨w, rfl⟩ := ih (d + n) b₁ opened
              exact ⟨.multiLambda n names w, rfl⟩
          | [], opened => simp [openAtList] at opened
          | _ :: _ :: _, opened => simp [openAtList] at opened
  | hsubst body repl ihb ihr =>
      intro d b opened
      cases b with
      | leaf b => exact absurd opened openAt_leaf_ne_node
      | node tg xs =>
          rw [openAt_node] at opened
          simp only [scope, Tree.node.injEq] at opened
          obtain ⟨rfl, opened⟩ := opened
          match xs, opened with
          | [b₁, b₂], opened =>
              simp only [openAtList, List.cons.injEq, and_true] at opened
              simp only [boundAt, substTag, unmark_code, natOf?_writeNat] at opened
              obtain ⟨w₁, rfl⟩ := ihb (d + 1) b₁ (by simpa using opened.1)
              obtain ⟨w₂, rfl⟩ := ihr d b₂ (by simpa using opened.2)
              exact ⟨.subst w₁ w₂, rfl⟩
          | [], opened => simp [openAtList] at opened
          | [_], opened => simp [openAtList] at opened
          | _ :: _ :: _ :: _, opened => simp [openAtList] at opened
  | hcollection ct elems rest ih =>
      intro d b opened
      cases b with
      | leaf b => exact absurd opened openAt_leaf_ne_node
      | node tg xs =>
          rw [openAt_node] at opened
          simp only [scope, Tree.node.injEq, scopeList_eq_map] at opened
          obtain ⟨rfl, opened⟩ := opened
          rw [openAtList_unbound (boundAt_collTag ct rest)] at opened
          obtain ⟨ws, rfl⟩ := lift_list (fun q mem b => ih q mem d b) opened
          exact ⟨.collection ct ws rest, by simp [scope, scopeList_eq_map]⟩

/-! ## Opening at several names -/

/-- **Open bound variables `d, d + 1, …` at names**, one name each. -/
def openNamesAt : Nat → List String → Tree → Tree
  | _, [], t => t
  | d, x :: xs, t => openAt x d (openNamesAt (d + 1) xs t)

/-- **Opening a scoped value at several names is opening the pattern.** -/
theorem openNamesAt_scope : ∀ (xs : List String) (d : Nat) (p : Pattern),
    openNamesAt d xs (scope p) = scope (openNames d xs p)
  | [], _, _ => rfl
  | x :: xs, d, p => by
      rw [openNamesAt, openNamesAt_scope xs (d + 1) p, openAt_scope]
      rfl

/-- A tree that opens at several names to a scoped value is a scoped value. -/
theorem scope_of_openNamesAt : ∀ (xs : List String) (d : Nat) (b : Tree) (v : Pattern),
    openNamesAt d xs b = scope v → ∃ w, b = scope w
  | [], _, b, v, opened => ⟨v, opened⟩
  | x :: xs, d, b, v, opened => by
      obtain ⟨w, same⟩ := scope_of_openAt x v d _ opened
      exact scope_of_openNamesAt xs (d + 1) b w same

/-! ## How scoped values scope the scoped step -/

/-- The collection and rest variable of a collection's tag. -/
def collOf (tg : BinString) : Option (CollType × Option String) :=
  match unmark tg with
  | some (k :: c :: restFields) =>
      if natOf? k = some 5 then
        match (natOf? c).bind collType?, hint? restFields with
        | some ct, some rest => some (ct, rest)
        | _, _ => none
      else none
  | _ => none

@[simp] theorem collOf_collTag (ct : CollType) (rest : Option String) :
    collOf (collTag ct rest) = some (ct, rest) := by
  simp [collOf, collTag]

@[simp] theorem collOf_tag (c : String) : collOf (tag c) = none := by simp [collOf]

@[simp] theorem collOf_lambdaTag (h : Option String) : collOf (lambdaTag h) = none := by
  cases h <;> simp [collOf, lambdaTag]

@[simp] theorem collOf_multiTag (n : Nat) (names : List String) : collOf (multiTag n names) = none := by
  simp [collOf, multiTag]

@[simp] theorem collOf_substTag : collOf substTag = none := by simp [collOf, substTag]

/-- The number of variables a binder's tag binds. -/
def binderArity (tg : BinString) : Option Nat :=
  match kindOf tg with
  | some 2 => some 1
  | some 3 => some (boundAt tg 0)
  | _ => none

/-- The tag of a part of a carrier: its collection, without a rest. -/
def partTag (tg : BinString) : BinString :=
  match collOf tg with
  | some (ct, _) => collTag ct none
  | none => tg

@[simp] theorem partTag_collTag (ct : CollType) (rest : Option String) :
    partTag (collTag ct rest) = collTag ct none := by
  simp [partTag]

/-- A constant, as the unit of a carrier. -/
def unitTree (label : String) : Tree := .node (tag label) []

@[simp] theorem scope_unit (label : String) : scope (.apply label []) = unitTree label := by
  simp [unitTree]

/-- Whether a tree is a carrier's unit. -/
def isUnit : Option Tree → Tree → Bool
  | some (.node utg []), .node tg [] => utg == tg
  | _, _ => false

/-- **A part of a carrier**, under its unit: the unit when empty, the member when single, a part
of the collection, without its rest, otherwise. -/
def packTree (tg : BinString) (unit : Option Tree) : List Tree → Tree
  | [] => unit.getD (.node (partTag tg) [])
  | [x] => x
  | x :: y :: more => .node (partTag tg) (x :: y :: more)

/-- **A contractum merged into a carrier**, under its unit: a part of the same collection gives its
members, the unit none, any other tree itself. -/
def mergeTree (tg : BinString) (unit : Option Tree) : Tree → List Tree
  | .node tg' ys => if tg' = partTag tg then ys else if isUnit unit (.node tg' ys) then [] else [.node tg' ys]
  | .leaf b => [.leaf b]

/-- **The scopes of scoped values**: applications are constructor tags, one-variable binders and
collections are marked, and a set is a collection of the set type. -/
def patternScopes : Scopes where
  application tg := (name tg).isSome
  binder := binderArity
  opening xs t := openNamesAt 0 xs t
  carrier tg := (collOf tg).isSome
  set tg := match collOf tg with
    | some (.hashSet, _) => true
    | _ => false
  ordered tg := match collOf tg with
    | some (.vec, _) => true
    | _ => false
  pack := packTree
  merge := mergeTree

@[simp] theorem application_tag (c : String) : patternScopes.application (tag c) = true := by
  simp [patternScopes]

@[simp] theorem binder_lambdaTag (h : Option String) : patternScopes.binder (lambdaTag h) = some 1 := by
  cases h <;> simp [patternScopes, binderArity, kindOf, lambdaTag]

@[simp] theorem binder_multiTag (n : Nat) (names : List String) :
    patternScopes.binder (multiTag n names) = some n := by
  simp [patternScopes, binderArity, kindOf, boundAt, multiTag]

@[simp] theorem carrier_collTag (ct : CollType) (rest : Option String) :
    patternScopes.carrier (collTag ct rest) = true := by
  simp [patternScopes]

@[simp] theorem set_collTag (rest : Option String) : patternScopes.set (collTag .hashSet rest) = true := by
  simp [patternScopes]

@[simp] theorem set_collTag_hashBag (rest : Option String) :
    patternScopes.set (collTag .hashBag rest) = false := by
  simp [patternScopes]

theorem set_collTag_eq (ct : CollType) (rest : Option String) :
    patternScopes.set (collTag ct rest) = (ct == .hashSet) := by
  cases ct <;> simp [patternScopes]

theorem ordered_collTag (ct : CollType) (rest : Option String) :
    patternScopes.ordered (collTag ct rest) = (ct == .vec) := by
  cases ct <;> simp [patternScopes]

theorem opening_scope (xs : List String) (p : Pattern) :
    patternScopes.opening xs (scope p) = scope (openNames 0 xs p) :=
  openNamesAt_scope xs 0 p

/-- **Merging an encoded contractum is splicing it** under the collection's laws. -/
theorem mergeTree_scope (ct : CollType) (rest unit : Option String) (y : Pattern) :
    mergeTree (collTag ct rest) (unit.map unitTree) (scope y) = (splice ⟨ct, unit⟩ y).map scope := by
  have collNe : ∀ {ct' : CollType} {r : Option String}, collTag ct' r = collTag ct none → ct' = ct ∧ r = none :=
    fun same => by
      have := congrArg collOf same
      simp only [collOf_collTag, Option.some.injEq, Prod.mk.injEq] at this
      exact this
  cases y with
  | collection ct' ys r =>
      simp only [scope_collection, mergeTree, partTag_collTag]
      by_cases same : collTag ct' r = collTag ct none
      · obtain ⟨rfl, rfl⟩ := collNe same
        simp [splice]
      · simp only [same, ↓reduceIte]
        have notUnit : isUnit (unit.map unitTree) (.node (collTag ct' r) (ys.map scope)) = false := by
          cases unit with
          | none => rfl
          | some label =>
              cases ys with
              | nil =>
                  simp only [Option.map_some, unitTree, isUnit, List.map_nil, beq_eq_false_iff_ne, ne_eq]
                  intro tagSame
                  have := congrArg collOf tagSame
                  simp at this
              | cons _ _ => rfl
        rw [notUnit]
        cases r with
        | none =>
            have : ct' ≠ ct := fun h => same (by rw [h])
            simp [splice, this]
        | some _ => simp [splice]
  | apply label args =>
      simp only [scope_apply, mergeTree, partTag_collTag]
      have notPart : tag label ≠ collTag ct none := fun same => by
        have := congrArg collOf same
        simp at this
      simp only [notPart, ↓reduceIte]
      cases args with
      | nil =>
          cases unit with
          | none => simp [isUnit, splice]
          | some u =>
              by_cases same : u = label
              · subst same
                simp [isUnit, unitTree, splice]
              · have : tag u ≠ tag label := fun h => same (by
                  have := congrArg name h
                  simpa [name_tag] using this)
                simp [isUnit, unitTree, splice, this, same]
      | cons a as =>
          cases unit <;> simp [isUnit, unitTree, splice]
  | lambda h body =>
      have notPart : lambdaTag h ≠ collTag ct none := fun same => by
        have := congrArg collOf same
        simp at this
      simp only [scope_lambda, mergeTree, partTag_collTag, notPart, ↓reduceIte]
      cases unit <;> simp [isUnit, unitTree, splice]
  | multiLambda n names body =>
      have notPart : multiTag n names ≠ collTag ct none := fun same => by
        have := congrArg collOf same
        simp at this
      simp only [scope, mergeTree, partTag_collTag, notPart, ↓reduceIte]
      cases unit <;> simp [isUnit, unitTree, splice, scope]
  | subst body repl =>
      have notPart : substTag ≠ collTag ct none := fun same => by
        have := congrArg collOf same
        simp at this
      simp only [scope, mergeTree, partTag_collTag, notPart, ↓reduceIte]
      cases unit <;> simp [isUnit, unitTree, splice, scope]
  | bvar n => simp [mergeTree, splice]
  | fvar x => simp [mergeTree, splice]

/-- **An encoded application node is an application.** -/
theorem application_of_scope {s : Pattern} {tg : BinString} {xs : List Tree}
    (same : scope s = .node tg xs) (application : patternScopes.application tg = true) :
    ∃ c args, s = .apply c args ∧ tg = tag c ∧ xs = args.map scope := by
  cases s with
  | apply c args =>
      simp only [scope_apply, Tree.node.injEq] at same
      exact ⟨c, args, rfl, same.1.symm, same.2.symm⟩
  | lambda h body =>
      simp only [scope_lambda, Tree.node.injEq] at same
      simp [patternScopes, ← same.1, lambdaTag] at application
  | multiLambda n names body =>
      simp only [scope, Tree.node.injEq] at same
      simp [patternScopes, ← same.1, multiTag] at application
  | subst body repl =>
      simp only [scope, Tree.node.injEq] at same
      simp [patternScopes, ← same.1, substTag] at application
  | collection ct elems rest =>
      simp only [scope_collection, Tree.node.injEq] at same
      simp [patternScopes, ← same.1, collTag] at application
  | bvar n => simp at same
  | fvar x => simp at same

/-- **An encoded binder node is a binder**: a one-variable `λ`, or a binder of `n` variables. -/
theorem binder_of_scope {x : Pattern} {btag : BinString} {a : Tree} {n : Nat}
    (same : scope x = .node btag [a]) (binder : patternScopes.binder btag = some n) :
    (∃ h body, x = .lambda h body ∧ btag = lambdaTag h ∧ a = scope body ∧ n = 1) ∨
      ∃ names body, x = .multiLambda n names body ∧ btag = multiTag n names ∧ a = scope body := by
  cases x with
  | lambda h body =>
      simp only [scope_lambda, Tree.node.injEq, List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [binder_lambdaTag, Option.some.injEq] at binder
      exact .inl ⟨h, body, rfl, rfl, rfl, binder.symm⟩
  | multiLambda k names body =>
      simp only [scope, Tree.node.injEq, List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [binder_multiTag, Option.some.injEq] at binder
      subst binder
      exact .inr ⟨names, body, rfl, rfl, rfl⟩
  | apply c args =>
      simp only [scope_apply, Tree.node.injEq] at same
      simp [patternScopes, binderArity, kindOf, ← same.1] at binder
  | subst body repl =>
      simp only [scope, Tree.node.injEq] at same
      simp [patternScopes, binderArity, kindOf, ← same.1, substTag] at binder
  | collection ct elems rest =>
      simp only [scope_collection, Tree.node.injEq] at same
      simp [patternScopes, binderArity, kindOf, ← same.1, collTag] at binder
  | bvar n => simp at same
  | fvar y => simp at same

/-- **An encoded collection node is a collection.** -/
theorem carrier_of_scope {s : Pattern} {tg : BinString} {xs : List Tree}
    (same : scope s = .node tg xs) (carrier : patternScopes.carrier tg = true) :
    ∃ ct elems rest, s = .collection ct elems rest ∧ tg = collTag ct rest ∧ xs = elems.map scope := by
  cases s with
  | collection ct elems rest =>
      simp only [scope_collection, Tree.node.injEq] at same
      exact ⟨ct, elems, rest, rfl, same.1.symm, same.2.symm⟩
  | apply c args =>
      simp only [scope_apply, Tree.node.injEq] at same
      simp [patternScopes, ← same.1] at carrier
  | lambda h body =>
      simp only [scope_lambda, Tree.node.injEq] at same
      cases h <;> simp [patternScopes, collOf, ← same.1, lambdaTag] at carrier
  | multiLambda n names body =>
      simp only [scope, Tree.node.injEq] at same
      simp [patternScopes, collOf, ← same.1, multiTag] at carrier
  | subst body repl =>
      simp only [scope, Tree.node.injEq] at same
      simp [patternScopes, collOf, ← same.1, substTag] at carrier
  | bvar n => simp at same
  | fvar x => simp at same

/-! ## Axiom audit -/

#print axioms unscope_scope
#print axioms scope_injective
#print axioms openAt_scope
#print axioms scope_of_openAt
#print axioms openNamesAt_scope
#print axioms scope_of_openNamesAt
#print axioms mergeTree_scope
#print axioms application_of_scope
#print axioms binder_of_scope
#print axioms carrier_of_scope

end Mettapedia.GSLT.Compilation.EvaluationScopedValues
