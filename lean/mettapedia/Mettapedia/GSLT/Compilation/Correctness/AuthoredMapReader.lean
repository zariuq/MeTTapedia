module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredEventSpan

/-!
# Checking a finite map of declarations

Each namespace has its own finite table, with all other names fixed.
Rewrite labels and declaration positions are independent. In particular
two equal declarations can be transported to different occurrences.
The checker reads both actual presentations. Acceptance yields a map
that acts on issued proof trees and on the entire event span.

The executable profile here uses the built-in equality, unrestricted
positions and the declared conversions. Other providers or strategies
can supply the corresponding structural proofs directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeDecl mapGrammarRule mapEquation
  mapRewriteRule)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Reserved Providers PresentationMap Terms)
open Control (FrameAction ReflectsUnit)
open ContextualReduction (compatible)

abbrev Names := List (String × String)

namespace Names

def rename (table : Names) (x : String) : String := (table.lookup x).getD x

theorem elsewhere {table : Names} {x} (missing : x ∉ table.map Prod.fst) : rename table x = x := by
  have unseen : table.lookup x = none := List.lookup_eq_none_iff.mpr fun p hp =>
    bne_iff_ne.mpr fun eq => missing (List.mem_map.mpr ⟨p,hp,eq.symm⟩)
  rw [rename,unseen]
  rfl

/-- Only table keys and the image itself can belong to this fibre. -/
def unique (table : Names) (x : String) : Bool :=
  (rename table x :: table.map Prod.fst).all fun y =>
    decide (rename table y = rename table x → y = x)

theorem unique_iff (table : Names) (x : String) :
    unique table x = true ↔ ∀ y, rename table y = rename table x → y = x := by
  rw [unique,List.all_eq_true]
  constructor
  · intro test y eq
    exact of_decide_eq_true (test y (by
      by_cases inside : y ∈ table.map Prod.fst
      · exact List.mem_cons_of_mem _ inside
      · exact List.mem_cons.mpr (.inl ((elsewhere inside).symm.trans eq)))) eq
  · exact fun all y _ => decide_eq_true (all y)

/-- Keep the source labels in the table. Only constructor keys and
their images pass through the object-language spelling. Sorts, relation
names, rule labels and metavariables have separate namespaces. -/
def codes (table : Names) : Names :=
  table.map (Prod.map Pattern.literalHead Pattern.literalHead)

theorem at_literal (table : Names) (x : String) :
    rename (codes table) (Pattern.literalHead x) = Pattern.literalHead (rename table x) := by
  induction table with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨key,value⟩ := row
    by_cases h : x = key
    · subst x
      simp [rename,codes]
    · have diff := Pattern.literalHead_injective.ne h
      simpa [rename,codes,List.lookup,beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr diff] using ih

theorem away (table : Names) (x k : String) (separate : ∀ s, Pattern.literalHead s ≠ k) :
    rename (codes table) x = k ↔ x = k := by
  induction table with
  | nil => exact Iff.rfl
  | cons row rest ih =>
    obtain ⟨key,value⟩ := row
    by_cases h : x = Pattern.literalHead key
    · subst x
      simp [rename,codes,separate]
    · simpa [rename,codes,List.lookup,beq_eq_false_iff_ne.mpr h] using ih

end Names

structure Table where
  sorts : Names := []
  constructors : Names := []
  relations : Names := []
  equations : Names := []
  rewrites : Names := []
  positions : List Nat := []

namespace Table

variable (d : Table)

def symbols : LanguageDefSymbolMap :=
  ⟨d.sorts.rename,d.constructors.codes.rename,d.relations.rename,d.equations.rename,d.rewrites.rename⟩

def position (i : Nat) := (d.positions[i]?).getD i

theorem label (x : String) :
    d.symbols.constructor (Pattern.literalHead x) = Pattern.literalHead (d.constructors.rename x) :=
  Names.at_literal _ _

theorem operations (x : String) :
    (d.symbols.constructor x = Pattern.zipHead ↔ x = Pattern.zipHead) ∧
    (d.symbols.constructor x = Pattern.mapHead ↔ x = Pattern.mapHead) ∧
    (d.symbols.constructor x = Pattern.evalHead ↔ x = Pattern.evalHead) :=
  ⟨Names.away _ _ _ (fun s => (Pattern.literalHead_ordinary s).1),
    Names.away _ _ _ (fun s => (Pattern.literalHead_ordinary s).2.1),
    Names.away _ _ _ (fun s => (Pattern.literalHead_ordinary s).2.2)⟩

theorem reserved : Reserved d.symbols := by
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  exact (d.operations x).2.2

def checkGroup (l k : Syntax.LanguageDef.Source) (kind : CollType) :=
  match (compatible l).group () kind [] none with
  | none => true
  | some (unit,_) =>
    decide ((compatible k).group () kind [] none = some (unit.map d.symbols.constructor,())) &&
      unit.all d.constructors.codes.unique

theorem reflects_iff (unit : Option String) :
    unit.all d.constructors.codes.unique = true ↔ ReflectsUnit d.symbols unit := by
  cases unit with
  | none => simp [ReflectsUnit]
  | some u =>
    simp only [Option.all_some,Names.unique_iff,ReflectsUnit,Option.map_some,Option.some.injEq]
    exact ⟨fun ok c eq => (ok _ eq.symm).symm,fun ok c eq => (ok _ eq.symm).symm⟩

theorem group_iff (l k : Syntax.LanguageDef.Source) (kind : CollType) :
    d.checkGroup l k kind = true ↔ ∀ unit,
      (compatible l).group () kind [] none = some (unit,()) →
      (compatible k).group () kind [] none = some (unit.map d.symbols.constructor,()) ∧
        ReflectsUnit d.symbols unit := by
  unfold checkGroup
  cases (compatible l).group () kind [] none with
  | none => simp
  | some p =>
    obtain ⟨u,⟨⟩⟩ := p
    simp [reflects_iff]

def groups (l k : Syntax.LanguageDef.Source) :=
  [CollType.vec,.hashBag,.hashSet].all (d.checkGroup l k)

theorem groups_iff (l k : Syntax.LanguageDef.Source) :
    d.groups l k = true ↔ FrameAction d.symbols id (compatible l) (compatible k) := by
  rw [groups,List.all_eq_true]
  constructor
  · intro accepts
    have ok (kind : CollType) :=
      (d.group_iff l k kind).mp (accepts kind (by cases kind <;> simp))
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro _ _ _ _ ⟨⟩ _; rfl
    · intro _ _ _ _ opened h
      exact congrArg some (Subsingleton.elim _ _)
    · rintro _ _ _ _ _ ⟨⟩ _; rfl
    · rintro _ kind _ _ unit ⟨⟩ h
      exact (ok kind unit h).1
    · rintro _ kind _ _ unit ⟨⟩ h
      exact (ok kind unit h).2
  · intro m kind _
    exact (d.group_iff l k kind).mpr fun _ h => ⟨m.group h,m.units h⟩

def included {α : Type} [DecidableEq α] (f : α → α) (xs ys : List α) :=
  xs.all fun x => ys.any fun y => decide (f x = y)

theorem included_iff {α : Type} [DecidableEq α] (f : α → α) (xs ys : List α) :
    included f xs ys ↔ ∀ x, List.Mem x xs → List.Mem (f x) ys := by
  change _ ↔ ∀ x ∈ xs, f x ∈ ys
  simp [included]

def positionsOk (l k : Syntax.LanguageDef.Source) :=
  (List.finRange l.rewrites.length).all fun i =>
    decide (k.rewrites[d.position i.val]? = some (mapRewriteRule d.symbols (l.rewrites.get i)))

theorem positions_iff (l k : Syntax.LanguageDef.Source) :
    d.positionsOk l k ↔ ∀ i r, l.rewrites[i]? = some r →
      k.rewrites[d.position i]? = some (mapRewriteRule d.symbols r) := by
  simp only [positionsOk,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  constructor
  · intro ok i r seen
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp seen
    exact ok ⟨i,bound⟩
  · exact fun ok i => ok _ _ (List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩)

def verify (l k : Syntax.LanguageDef.Source) :=
  decide (d.symbols.relation "eq" = "eq") &&
    d.groups l k &&
    included (mapTypeDecl d.symbols) l.types k.types &&
    included (mapGrammarRule d.symbols) l.terms k.terms &&
    included (mapEquation d.symbols) l.equations k.equations &&
    d.positionsOk l k

structure Admitted (l k : Syntax.LanguageDef.Source) : Prop where
  fixed : d.symbols.relation "eq" = "eq"
  frames : FrameAction d.symbols id (compatible l) (compatible k)
  types : ∀ t, List.Mem t l.types → List.Mem (mapTypeDecl d.symbols t) k.types
  terms : Terms d.symbols l k
  equations : ∀ e ∈ l.equations, mapEquation d.symbols e ∈ k.equations
  sites : ∀ i r, l.rewrites[i]? = some r →
    k.rewrites[d.position i]? = some (mapRewriteRule d.symbols r)

theorem verify_iff (l k : Syntax.LanguageDef.Source) :
    d.verify l k = true ↔ d.Admitted l k := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,groups_iff,included_iff,positions_iff]
  exact ⟨fun ⟨⟨⟨⟨⟨b,c⟩,e⟩,g⟩,h⟩,i⟩ => ⟨b,c,e,g,h,i⟩,
    fun h => ⟨⟨⟨⟨⟨h.fixed,h.frames⟩,h.types⟩,h.terms⟩,h.equations⟩,h.sites⟩⟩

def Admitted.presentation {d : Table} {l k : Syntax.LanguageDef.Source} (a : d.Admitted l k) :
    PresentationMap Engine.RelationEnv.empty Engine.RelationEnv.empty l k :=
  ⟨d.symbols,⟨d.reserved,.empty a.fixed,d.position,a.sites⟩,a.types,a.terms,a.equations⟩

def read (l k : Syntax.LanguageDef.Source) :
    Option (PresentationMap Engine.RelationEnv.empty Engine.RelationEnv.empty l k) :=
  if ok : d.verify l k then
    some ((d.verify_iff l k).mp ok).presentation
  else none

/-- Choose the unrestricted equational observation at an authored entry. -/
def unrestricted (A : Stage) : Stage :=
  {A with provider := .empty, reading := .equational, places := compatible A.definition}

def interpret (A B : Stage) : Option (unrestricted A ⟶ unrestricted B) :=
  if ok : d.verify A.definition B.definition then
    let a := (d.verify_iff _ _).mp ok
    some ⟨a.presentation,id,a.frames⟩
  else none

theorem accepted_iff (A B : Stage) :
    (d.interpret A B).isSome ↔ d.Admitted A.definition B.definition := by
  rw [← verify_iff]
  unfold interpret
  split <;> simp_all

#print axioms label
#print axioms operations
#print axioms reserved
#print axioms verify_iff
#print axioms accepted_iff

end Table
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural
