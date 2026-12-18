module

public import Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings

/-!
# Ambiguous collection notation at a declaration

Two successful formations can expose different implicit operations at one
literal endpoint. Structural values and explicitly marked operations are
intentional alternatives. Each reported ambiguity has two checked visits
at the same source position. Conversely any such pair is eventually seen
together. A finite search without a pair only settles the question when
the formation table is known to be exhaustive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.LiteralAmbiguity

open Mettapedia.OSLF.MeTTaIL.Syntax
open AuthoredCompilation (Family)

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

def Side.select : Side → Pattern → Pattern → Pattern
  | .left, a, _ => a
  | .right, _, b => b

def unmarked (marked : List String) : Pattern → Pattern → Option String
  | .collection .., .apply name _ => if name ∈ marked then none else some name
  | _, _ => none

variable {α : Type}

/-- Retain the names of all competing operations in declaration order. -/
def report (head : α → Option String) (rows : List α) : Option (List String) :=
  let names := (rows.filterMap head).eraseDups
  if names.any (fun x => names.any (· != x)) then some names else none

def Competing (head : α → Option String) (present : α → Prop) : Prop :=
  ∃ x y, present x ∧ present y ∧
    ∃ a b, head x = some a ∧ head y = some b ∧ a ≠ b

theorem report_iff (head : α → Option String) (rows : List α) :
    (report head rows).isSome ↔ Competing head (· ∈ rows) := by
  let names := (rows.filterMap head).eraseDups
  have two : (report head rows).isSome ↔ ∃ x ∈ names, ∃ y ∈ names, y ≠ x := by
    change (if names.any (fun x => names.any (· != x)) then some names else none).isSome ↔ _
    split <;> rename_i test <;> simp only [List.any_eq_true, bne_iff_ne] at test
    · exact iff_of_true rfl test
    · exact iff_of_false (by decide) test
  rw [two]
  simp only [names, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨a,⟨x,hx,ax⟩,b,⟨y,hy,by'⟩,ne⟩
    exact ⟨x,y,hx,hy,a,b,ax,by',ne.symm⟩
  · rintro ⟨x,y,hx,hy,a,b,ax,by',ne⟩
    exact ⟨a,⟨x,hx,ax⟩,b,⟨y,hy,by'⟩,ne.symm⟩

theorem names_iff {head : α → Option String} {rows : List α} {names : List String}
    (seen : report head rows = some names) (op : String) :
    op ∈ names ↔ ∃ x ∈ rows, head x = some op := by
  simp only [report] at seen
  split at seen <;> cases seen
  simp only [List.mem_eraseDups,List.mem_filterMap]

private theorem eventual (head : α → Option String) (present : α → Prop) (rows : Nat → List α)
    (origin : ∀ n, ∀ x ∈ rows n, present x)
    (appears : ∀ x, present x → ∃ k, ∀ n ≥ k, x ∈ rows n) :
    (∃ n, (report head (rows n)).isSome) ↔ Competing head present := by
  constructor
  · rintro ⟨n,found⟩
    obtain ⟨x,y,hx,hy,h⟩ := (report_iff ..).mp found
    exact ⟨x,y,origin n x hx,origin n y hy,h⟩
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨i,u⟩ := appears x hx
    obtain ⟨j,v⟩ := appears y hy
    exact ⟨max i j,(report_iff ..).mpr ⟨x,y,u _ (le_max_left ..),v _ (le_max_right ..),h⟩⟩

def endpoints (view : Side → α → Option String) (rows : List α) : Option (Side × List String) :=
  [Side.left, .right].findSome? fun side => (report (view side) rows).map (side, ·)

theorem endpoints_iff (view : Side → α → Option String) (rows : List α) :
    (endpoints view rows).isSome ↔ ∃ side, Competing (view side) (· ∈ rows) := by
  rw [endpoints,List.findSome?_isSome_iff]
  simp only [Option.isSome_map, report_iff]
  exact ⟨fun ⟨s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨s,by cases s <;> simp,h⟩⟩

variable (a : Family) (side : Side)

def rewriteHead (v : ResolvedCollections.Visit a.source.literals a.reading) : Option String :=
  let written := a.signature.rewrites.get v.offer.position
  let chosen := v.result.source
  unmarked a.source.value.declaredBare (side.select written.left written.right)
    (side.select chosen.left chosen.right)

def equationHead (v : a.LawVisit) : Option String :=
  unmarked a.source.value.declaredBare (side.select v.source.left v.source.right)
    (side.select v.law.left v.law.right)

theorem rewrite_eventual (i : Fin a.signature.rewrites.length) :
    (∃ n, (report (rewriteHead a side)
      (ResolvedCollections.atLevel a.source.literals a.reading i n)).isSome) ↔
      Competing (rewriteHead a side) (fun v => v.offer.position = i) := by
  apply eventual
  · exact fun _ _ h => ResolvedCollections.at_origin _ _ h
  · rintro v rfl
    exact ResolvedCollections.eventually _ _ v

theorem equation_eventual (i : Fin a.signature.equations.length) :
    (∃ n, (report (equationHead a side)
      (ResolvedEquations.atLevel a.source.literals a.reading i n)).isSome) ↔
      Competing (equationHead a side) (fun v => v.offer.position = i) := by
  apply eventual
  · exact fun _ _ h => ResolvedEquations.at_origin _ _ h
  · rintro v rfl
    exact ResolvedEquations.eventually _ _ v

theorem rewrite_exact {i rows}
    (known : DeterminedReadings.rewrites a.source.literals a.reading i = some rows) :
    (report (rewriteHead a side) rows).isSome ↔
      Competing (rewriteHead a side) (fun v => v.offer.position = i) := by
  rw [← rewrite_eventual]
  simp only [DeterminedReadings.rewrites_exact _ _ known, exists_const]

theorem equation_exact {i rows}
    (known : DeterminedReadings.equations a.source.literals a.reading i = some rows) :
    (report (equationHead a side) rows).isSome ↔
      Competing (equationHead a side) (fun v => v.offer.position = i) := by
  rw [← equation_eventual]
  simp only [DeterminedReadings.equations_exact _ _ known, exists_const]

#print axioms names_iff
#print axioms endpoints_iff
#print axioms rewrite_eventual
#print axioms equation_eventual
#print axioms rewrite_exact
#print axioms equation_exact

end Mettapedia.GSLT.Compilation.Correctness.LiteralAmbiguity
