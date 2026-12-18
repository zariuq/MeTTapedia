module

public import Mettapedia.GSLT.Compilation.Correctness.TypedWitnessSupport
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofFiles
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-!
# Enumerating maps between finite proof tables

The finite description consists of scoped templates, a sort table,
a rule-position table and one receiving slot per source occurrence.
The source determines which queries to the interpretation suffice.
Any larger interpretation, including one changing infinitely many
operator names, has the same effect on these queries as a finite one.

The numbering only gives the order of search. A returned map has
passed the ordinary proof-table reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open scoped PatternEnumeration
open Control (Alphabet SyntaxAction)
open Control.OperatorTemplates (Action Rule term)
open RuleObservations (positions)

namespace Code

section Entries

variable {α : Type} [BEq α] [LawfulBEq α]

def lookup (xs : List (α × α)) (x : α) := (xs.lookup x).getD x

omit [BEq α] [LawfulBEq α] in
def entries (xs : List α) (f : α → α) := xs.map fun k => (k,f k)

theorem found (f : α → α) {xs : List α} {x : α} (member : x ∈ xs) :
    lookup (entries xs f) x = f x := by
  induction xs with
  | nil => cases member
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [lookup,entries]
    · simpa [lookup,entries,List.lookup,beq_eq_false_iff_ne.mpr h] using
        ih ((List.mem_cons.mp member).resolve_left h)

end Entries

abbrev Template := String × Nat × Pattern
abbrev Data := List Template × List (String × String) × List (Nat × Nat) × List Nat

def written (r : Rule) : Template := (r.symbol,r.arity,r.image)

def template (t : Template) : Option Rule :=
  if h : t.2.2.isWellScopedAt t.2.1 then some ⟨t.1,t.2.1,t.2.2,h⟩ else none

theorem template_written (r : Rule) : template (written r) = some r := by
  simp [template,written,r.admitted]

theorem templates (rs : Action) : (rs.map written).mapM template = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.mapM_cons,template_written,ih]

def interpret (d : Data) : Option Specification := do
  let ops ← d.1.mapM template
  return ⟨⟨ops,lookup d.2.1,lookup d.2.2.1⟩,d.2.2.2⟩

variable (A : Object)

def syntaxOf := Alphabet.ofPatterns ((List.ofFn A.rows).flatMap Reads.patterns)
def sortsOf := (List.ofFn A.rows).flatMap Reads.sorts
def positionsOf := (List.ofFn A.rows).flatMap fun p => positions p.data.proof

variable {f : Pattern → Pattern} (action : SyntaxAction f)
    (sort : String → String) (index : Nat → Nat)

def restriction : Interpretation :=
  ⟨action.images (syntaxOf A),lookup (entries (sortsOf A) sort),
    lookup (entries (positionsOf A) index)⟩

theorem at_pattern (i : Fin A.size) {p : Pattern} (member : p ∈ Reads.patterns (A.rows i)) :
    term (restriction A action sort index).images p = f p :=
  action.realize (Alphabet.within (Alphabet.included
    (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,member⟩)))

theorem at_sort (i : Fin A.size) {x : String} (member : x ∈ Reads.sorts (A.rows i)) :
    (restriction A action sort index).sort x = sort x :=
  found sort (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,member⟩)

theorem at_rule (i : Fin A.size) {j : Nat} (member : j ∈ positions (A.rows i).data.proof) :
    (restriction A action sort index).index j = index j :=
  found index (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,member⟩)

variable {A} {B : Object}

def encode (a : A ⟶ B) : Data :=
  ((action.images (syntaxOf A)).map written,entries (sortsOf A) sort,entries (positionsOf A) index,
    (List.finRange A.size).map (fun i => (value a i).val))

theorem interpreted (a : A ⟶ B) :
    interpret (encode action sort index a) = some (spelling a (restriction A action sort index)) := by
  simp only [interpret,encode,templates,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

def check (A B : Object) (d : Data) :=
  (interpret d).bind fun spec => read A B spec 0

def trial (A B : Object) (k : Nat) :=
  (Encodable.decode k : Option Data).bind (check A B)

theorem check_iff (a : A ⟶ B) (m : Interpretation) :
    (∃ h : Support a, check A B (encode (SyntaxAction.templates m.images) m.sort m.index a) =
      some ⟨a,h⟩) ↔ Acts m a.hom.pick := by
  unfold check
  rw [interpreted,Option.bind_some,read_iff]
  apply forall_congr'
  intro p
  let q := B.rows (a.hom.pick p).val
  let r := restriction A (SyntaxAction.templates m.images) m.sort m.index
  have tests : Record.check r (A.rows p.val) q ↔ Record.check m (A.rows p.val) q :=
    Reads.check_iff _ _ (fun _ h => at_pattern A _ _ _ p.val h)
      (fun _ h => at_sort A _ _ _ p.val h) (fun _ h => at_rule A _ _ _ p.val h)
  exact (Record.check_iff r _ _).symm.trans (tests.trans (Record.check_iff m _ _))

theorem complete (a : A ⟶ B) :
    ∃ (k : Nat) (h : Support a), trial A B k = some ⟨a,h⟩ := by
  obtain ⟨m,acts⟩ := a.hom.valid
  obtain ⟨h,ok⟩ := (check_iff a m).mpr acts
  refine ⟨Encodable.encode (encode (SyntaxAction.templates m.images) m.sort m.index a),h,?_⟩
  rw [trial,Encodable.encodek,Option.bind_some,ok]

theorem possible (A B : Object) :
    (∃ n, (trial A B n).isSome) ↔ Nonempty (A ⟶ B) := by
  constructor
  · rintro ⟨n,seen⟩
    obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp seen
    exact ⟨a.1⟩
  · rintro ⟨a⟩
    obtain ⟨k,h,ok⟩ := complete a
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,ok⟩⟩

#print axioms at_pattern
#print axioms check_iff
#print axioms complete
#print axioms possible

end Code
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table
