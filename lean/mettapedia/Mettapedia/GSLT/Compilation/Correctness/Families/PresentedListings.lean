module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveDiagrams

/-!
# Equations between words in an effective diagram

An author refers to generator i by its position, even when two
arrows have identical declarations. Internally a generator is named by
a pair of that position and the first successful formation rank.
Translate both words using that numbering. Check the two endpoints
and compare the resulting actions on the full source signature.

Changing the relations changes the quotient of the category of paths.
The languages, generators and search for representatives stay the same.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Listing

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} (L : Listing r lookup)

/-- A finite diagram can be installed before asking for a cone. Resolve
each position using its first successful formation trial. The trial
number then belongs to the installation and no longer affects the
number of the edge in later proposals. -/
def installedAt (k : Nat) : Listing r lookup where
  language := L.language
  stands := L.stands
  stages := L.stages
  row := L.row
  check i _ := (L.number k i).bind L.found
  check_ends := by
    intro i _ s h
    obtain ⟨n,here,found⟩ := Option.bind_eq_some_iff.mp h
    rw [← (L.number_sound here).1]
    exact L.check_ends (L.found_check found)

/-- The installed position recovers exactly the checked interpretation
of the original occurrence. -/
theorem installedAt_edge {k i : Nat} {s : Step r L.language} :
    (L.installedAt k).found (Nat.pair i 0) = some s ↔
      ∃ n, L.number k i = some n ∧ L.found n = some s := by
  simp [found,installedAt,Option.bind_eq_some_iff]

def parallel (e : Equation L.graph.Index) : Bool :=
  TypedDiagram.compareWords L.graph.presentation e.source e.target e.left e.right fun u v =>
    OpenAction.agree (L.family.input e.source).program.root.entry
      (L.family.action u).val (L.family.action v).val

abbrev Law := {e : Equation L.graph.Index // L.parallel e}

abbrev Laws := Nat → Option L.Law

def equations (laws : L.Laws) (n : Nat) : Option (Equation L.graph.Index) :=
  (laws n).map Subtype.val

def presentation (laws : L.Laws) : Presentation L.graph.Index :=
  L.graph.withEquations (L.equations laws)

theorem respects (laws : L.Laws) {i j : L.graph.Index} (u v : i ⟶ j)
    (rel : (L.presentation laws).relation u v) (q : (L.family.input i).Claim) :
    (L.family.action u).claim q = (L.family.action v).claim q := by
  obtain ⟨index,x,y,decl,left,right⟩ := rel
  obtain ⟨⟨e,ok⟩,_,eq⟩ := Option.map_eq_some_iff.mp decl
  change e = _ at eq
  subst e
  obtain ⟨a,b,ha,hb,same⟩ := TypedDiagram.compared ok
  cases Option.some.inj (left.symm.trans ha)
  cases Option.some.inj (right.symm.trans hb)
  exact Subtype.ext (OpenAction.Agreement.sequent same q.property)

def familyWith (laws : L.Laws) : Positive.Family (L.presentation laws) where
  input := L.family.input
  action := L.family.action
  unit := L.family.unit
  compose := L.family.compose
  agree := L.respects laws
  localImages := L.family.localImages

def receiving (laws : L.Laws) : Receiver r lookup where
  J := L.graph.Index
  shape := L.presentation laws
  free := L.graph.free_withEquations _
  family := L.familyWith laws
  language := L.language
  stands := L.stands
  place := L.place
  placed := L.placed
  number := L.number

theorem receiving_open (laws : L.Laws) (opens : L.Open) : (L.receiving laws).family.Open :=
  L.family_open opens

def letter (k i : Nat) : Decode Nat :=
  match L.number k i with
  | none => .error "an equation names an arrow with no checked interpretation at this rank"
  | some n => .ok n

def address (k : Nat) (x : Atom) : Decode L.graph.Index := do
  let some i := L.place k (← vertex x) | throw "an equation names a stage outside the diagram"
  return i

def renumber (k : Nat) (e : Equation L.graph.Index) : Decode (Equation L.graph.Index) := do
  return ⟨e.source,e.target,← e.left.mapM (L.letter k),← e.right.mapM (L.letter k)⟩

def lawAt (k : Nat) (x : Atom) : Decode L.Law := do
  let e ← L.renumber k (← readEquation (L.address k) x)
  if ok : L.parallel e then return ⟨e,ok⟩
  else throw "the two routes must have the declared endpoints and give the same action"

theorem original_word {k : Nat} {xs ys : List Nat} (ok : xs.mapM (L.letter k) = .ok ys) :
    ys.map (fun n => n.unpair.1) = xs := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨n,here,ok⟩ := bind_ok ok
    obtain ⟨ns,rest,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    unfold letter at here
    split at here
    · contradiction
    · rename_i number
      cases Except.ok.inj here
      rw [List.map_cons,(L.number_sound number).1,ih rest]

/-- Every equation keeps precisely the two words that were written.
Forgetting the formation ranks recovers even two parallel occurrences
of one and the same map. -/
theorem law_written {k : Nat} {x : Atom} {e : L.Law} (ok : L.lawAt k x = .ok e) :
    readEquation (L.address k) x = .ok ⟨e.val.source,e.val.target,
      e.val.left.map (fun n => n.unpair.1),e.val.right.map (fun n => n.unpair.1)⟩ := by
  obtain ⟨word,read,ok⟩ := bind_ok ok
  obtain ⟨row,found,ok⟩ := bind_ok ok
  split at ok
  · cases Except.ok.inj ok
    obtain ⟨l,left,found⟩ := bind_ok found
    obtain ⟨r,right,found⟩ := bind_ok found
    cases Except.ok.inj found
    simp only [L.original_word left,L.original_word right]
    exact read
  · contradiction

/-- All equations of a finite presentation have to pass. -/
def lawsAt (k : Nat) (rows : List Atom) : Decode L.Laws := do
  let es ← rows.mapM (L.lawAt k)
  return fun n => es[n]?

/-- No law can disappear or move to the position of another law. -/
theorem law_positions {k : Nat} {xs : List Atom} {laws : L.Laws}
    (ok : L.lawsAt k xs = .ok laws) (n : Nat) (e : L.Law) :
    laws n = some e ↔ ∃ x, xs[n]? = some x ∧ L.lawAt k x = .ok e := by
  obtain ⟨es,found,h⟩ := bind_ok ok
  cases Except.ok.inj h
  have paired := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ found
  clear ok h found
  change es[n]? = some e ↔ _
  induction paired generalizing n with
  | nil => simp
  | cons first _ ih =>
    cases n with
    | zero => simp [first,eq_comm]
    | succ n => exact ih n

#print axioms law_positions
#print axioms installedAt_edge
#print axioms respects
#print axioms receiving_open
#print axioms law_written

end Mettapedia.GSLT.FamilyInterpretation.Listing
