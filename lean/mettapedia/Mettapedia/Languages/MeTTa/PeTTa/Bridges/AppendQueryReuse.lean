module

public import Mettapedia.GSLT.Dynamics.RegionReuse
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Columns
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Permissions

/-!
# Reusing a query after a sequence of insertions

An append permission supplies a boundary between the old and new rows.
Only the new rows have to be matched. Keeping an ordered answer or a
count requires the same check. Keeping a first answer or an existing
witness is cheaper. A client asking for a unique answer must account for
every additional match, including another copy of that very answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.AppendQueryReuse

open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open SpaceSemantics (Program)
open Serial (rowsAt selected selected_append Columns Returns selection)

structure Query where
  slot : NamedSpaces.Name
  bindings : Subst
  pattern : Atom
  column : Atom

def read (s : State) (q : Query) :=
  selected q.bindings q.pattern q.column (rowsAt s q.slot)

def suffix (s t : State) (k : NamedSpaces.Name) :=
  (rowsAt t k).drop (rowsAt s k).length

def added (s t : State) (q : Query) :=
  selected q.bindings q.pattern q.column (suffix s t q.slot)

variable {s t : State} {q : Query} {k : NamedSpaces.Name} {p : Program}

theorem split_rows (grows : (rowsAt s k).IsPrefix (rowsAt t k)) :
    rowsAt t k = rowsAt s k ++ suffix s t k := by
  obtain ⟨more,eq⟩ := grows
  simp [suffix,← eq]

theorem extend (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot)) :
    read t q = read s q ++ added s t q := by
  unfold read added
  rw [split_rows grows, selected_append]

theorem frame {perm : Serial.FrameRule.Permission}
    (ok : Serial.FrameRule.Preserved perm s t) (keep : q.slot.val ∉ perm.removable) :
    read t q = read s q ++ added s t q :=
  extend (ok.grows q.slot keep)

theorem source (cols : Columns p q.column)
    (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot)) :
    Returns p t q.bindings (selection q.slot q.pattern q.column)
      t [.expression (read s q ++ added s t q)] := by
  rw [← extend grows]
  exact cols.query t q.bindings q.slot q.pattern

theorem ordered (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot)) :
    read t q = read s q ↔ added s t q = [] := by
  rw [extend grows]
  simp

theorem counted (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot)) :
    (read t q).length = (read s q).length ↔ added s t q = [] := by
  rw [extend grows]
  simp

theorem first (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot)) :
    (read t q).head? = (read s q).head? ↔ read s q ≠ [] ∨ added s t q = [] := by
  rw [extend grows]
  cases read s q <;> simp

theorem witness (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot)) :
    (read t q).isEmpty = (read s q).isEmpty ↔ read s q ≠ [] ∨ added s t q = [] := by
  rw [extend grows]
  cases read s q <;> simp

theorem singleton {v w : Atom} (grows : (rowsAt s q.slot).IsPrefix (rowsAt t q.slot))
    (prior : read s q = [v]) :
    read t q = [w] ↔ w = v ∧ added s t q = [] := by
  rw [extend grows,prior]
  simp only [List.cons_append, List.nil_append, List.cons.injEq]
  exact and_congr (eq_comm) Iff.rfl

abbrev Replies (_ : Query) := List Atom

def before (i : State × State) (q : Query) : Replies q := read i.1 q

def after (i : State × State) (q : Query) : Replies q := read i.2 q

/-- A plan can decide by the query and its saved ordered answer.
The two observers have equal sets of applicable plans on these changes,
even though an arbitrary permutation could separate them. -/
theorem plans (cases : Set (State × State)) (asked : Set Query)
    (growth : ∀ i ∈ cases, ∀ q ∈ asked,
      (rowsAt i.1 q.slot).IsPrefix (rowsAt i.2 q.slot)) :
    available (Reuse.run before after) after (Reuse.observe Replies asked) cases =
    available (Reuse.run before after) after
      (Reuse.observeAs (Reply := Replies) (View := fun _ => Nat) (fun _ xs => xs.length) asked)
      cases := by
  ext keep
  rw [Reuse.applicable_iff, Reuse.projected_iff]
  constructor
  · intro ok entry retained requested i hi prev
    have same := ok retained requested i hi prev
    exact congrArg List.length same
  · intro ok entry retained requested i hi prev
    have grow := growth i hi entry.1 requested
    have same : (read i.2 entry.1).length = entry.2.length := ok retained requested i hi prev
    change read i.1 entry.1 = entry.2 at prev
    rw [← prev] at same
    exact ((ordered grow).mpr ((counted grow).mp same)).trans prev

namespace Controls

def row (v : String) := Serial.form "entry" [.symbol v]
def choose := selected [] (Serial.form "entry" [.var "x"]) (.var "x")

theorem duplicate :
    let a := row "a"
    let one := choose [a]
    let two := choose [a,a]
    one.head? = two.head? ∧ one.isEmpty = two.isEmpty ∧
      one = [.symbol "a"] ∧ two = [.symbol "a",.symbol "a"] ∧ one.length ≠ two.length := by
  decide +kernel

theorem permutation :
    let a := row "a"
    let b := row "b"
    let ab := choose [a,b]
    let ba := choose [b,a]
    ab.length = ba.length ∧ ab ≠ ba ∧ ¬ ab.IsPrefix ba := by
  decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.AppendQueryReuse
