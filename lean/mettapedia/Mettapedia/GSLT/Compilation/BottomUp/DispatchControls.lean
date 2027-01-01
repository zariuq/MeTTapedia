module

public import Mettapedia.GSLT.Compilation.BottomUp.Dispatch
public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# Separating examples for structural admission

The public entry dispatches through a private helper. Non-interference at
the entry alone misses a wildcard or a law on the helper. Even adding a
second copy of the *same* clause changes a bag. Distinct presentations of
the original module and an unrelated extra head are safe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Dispatch.Controls

open AnswerSearch AnswerSearch.PortUse AnswerSearch.Stream

inductive Label where
  | entry | helper | extra
  deriving DecidableEq

open Label

def extraRow (head : Option Label) (value : Bool) : Row Label Label Bool :=
  ⟨head,fun q => if head = none ∨ head = some q then [.give value] else []⟩

def table (answer : Bool) (later : List (Row Label Label Bool)) (aliasing : Bool) :
    Table Label Label Bool where
  key := id
  core := ⟨fun
    | entry => [.use helper .give]
    | helper => [.give answer]
    | extra => [.give (!answer)]⟩
  earlier := []
  later := later
  law i j := aliasing = true ∧ i = helper ∧ j = extra
  normal i := if aliasing && i == helper then extra else i
  path i := by
    split
    · rename_i h
      exact .rel _ _ (by simpa using h)
    · exact .refl _

def left := table true [] false
def right := table false [extraRow (some extra) false] false

def reverse : Bool ≃ Bool := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩

private theorem isolation (a : Bool) (more : List (Row Label Label Bool)) (i : Label) :
    Isolated (table a more false).law i := by simp [Isolated,table]

def protectedPorts (x y : Label) (_ : Need) := x = y ∧ x ≠ extra

def selection : Selection left right reverse where
  ports := protectedPorts
  noLawOrOverlap i j _ h := by
    obtain ⟨rfl,ne⟩ := h
    exact ⟨⟨isolation true [] i,by simp [Table.Covered,Row.Covers,left,table],
      by simp [Row.Clear,left,table],by simp [Row.Clear,left,table]⟩,
      ⟨isolation false [extraRow (some extra) false] i,
        by simp [Table.Covered,Row.Covers,right,table,extraRow,Ne.symm ne],
        by simp [Row.Clear,right,table],
        by simp [Row.Clear,right,table,Row.applies,extraRow,Ne.symm ne]⟩⟩
  rows i j n h := by
    obtain ⟨rfl,ne⟩ := h
    cases i with
    | extra => exact (ne rfl).elim
    | helper => exact .cons .quote .nil
    | entry =>
      refine .cons (.bind (.ask ⟨rfl, by decide⟩) ?_) .nil
      intro b
      cases b <;> exact .quote

theorem private_change (o : Order) (b : Multiset Bool) :
    right.language.Ends o entry (b.map reverse) ↔ left.language.Ends o entry b :=
  selection.iff_ends (i := entry) (j := entry) ⟨rfl, by decide⟩ o b

theorem different_outside :
    (compile left.language).runs .written extra (.done [false]) ∧
    (compile right.language).runs .written extra (.done [true,false]) := by
  constructor <;> exact (end_iff ..).mpr ⟨2,rfl⟩

def overlap := table true [extraRow (some helper) true] false
def wildcard := table true [extraRow none false] false
def convert := table true [] true

theorem changed_answers :
    (compile left.language).runs .written entry (.done [true]) ∧
    (compile overlap.language).runs .written entry (.done [true,true]) ∧
    (compile wildcard.language).runs .written entry (.done [true,false,false]) ∧
    (compile convert.language).runs .written entry (.done [false]) := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact (end_iff ..).mpr ⟨3,rfl⟩

theorem root_alone :
    overlap.Clean entry ∧ ¬overlap.Clean helper ∧
    convert.Clean entry ∧ ¬convert.Clean helper ∧ ¬wildcard.Clean entry := by
  simp [Table.Clean,Table.Covered,Row.Covers,Isolated,Row.Clear,Row.applies,extraRow,table,overlap,wildcard,convert]

theorem loses_multiplicity :
    ¬Bags.Included ((compile left.language).runs .written entry)
      ((compile overlap.language).runs .written entry) := by
  intro pass
  obtain ⟨a,b,_⟩ := changed_answers
  obtain ⟨xs,g,eq⟩ := pass _ ⟨[true],a,rfl⟩
  rw [unique_end _ _ g b] at eq
  have wrong := congrArg Multiset.card eq
  cases wrong

theorem private_index (o : Order) (b : Multiset Bool) :
    right.indexed.Ends o entry (b.map reverse) ↔ left.language.Ends o entry b :=
  selection.indexed_iff (i := entry) (j := entry) ⟨rfl, by decide⟩ o b

/-- A false key promises that only the extra head can match.
Its actual clause contributes at the entry as well. -/
def misleading : Table Label Label Bool :=
  table true [⟨some extra,fun _ => [.give false]⟩] false

theorem bad_key :
    Row.Clear misleading.key misleading.later entry ∧
    ¬misleading.Covered entry ∧
    (compile misleading.language).runs .written entry (.done [true,false,false]) ∧
    (compile misleading.indexed).runs .written entry (.done [true]) := by
  refine ⟨?_,?_,(end_iff ..).mpr ⟨3,rfl⟩,(end_iff ..).mpr ⟨3,rfl⟩⟩
  · simp [misleading,table,Row.Clear,Row.applies]
  · simp [misleading,table,Table.Covered,Row.Covers,Row.applies]

end Mettapedia.GSLT.Compilation.BottomUp.Dispatch.Controls
