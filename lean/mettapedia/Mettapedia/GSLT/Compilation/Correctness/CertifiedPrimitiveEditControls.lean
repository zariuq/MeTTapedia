module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveLineage
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveCollisions
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNestedImages
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Reuse, deletion and ambiguous insertions

Two increasing maps can explain one list edit when the inserted
proof is identical to an old proof. The saved record identifies the
same proof contents under either explanation. A chosen history
determines which copy continues the old occurrence.

The nested authored program also admits deletion of an unused rival.
The larger batch depends on that rival and fails the same edit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

namespace Crossing

def beforeFirst : Addresses := fun _ i => i + 1
def afterFirst : Addresses := fun _ i => if i = 0 then 0 else i + 1

theorem inserted (p : Addresses) (first : p .path 0 = 0 ∨ p .path 0 = 1)
    (last : p .path 1 = 2) : Preserves both.offers another.offers p := by
  refine ⟨?_,?_,?_⟩
  · intro i x h
    change ([] : List Paths.Lines)[i]? = some x at h
    simp at h
  · intro i x h
    change ([] : List Paths.Lines)[i]? = some x at h
    simp at h
  · intro i x h
    change [rival,Paths.Example.full][i]? = some x at h
    change [rival,rival,Paths.Example.full][p .path i]? = some x
    cases i with
    | zero => rcases first with eq | eq <;> rw [eq] <;> exact h
    | succ i =>
      cases i with
      | zero => rw [last]; exact h
      | succ => simp at h

def left : Growth both.offers another.offers where
  position := beforeFirst
  keeps := inserted beforeFirst (.inr rfl) rfl
  order _ := fun _ _ _ _ h => Nat.succ_lt_succ h

def right : Growth both.offers another.offers where
  position := afterFirst
  keeps := inserted afterFirst (.inl rfl) rfl
  order _ := by
    intro i _ j _ h
    simp only [afterFirst]
    split <;> split <;> omega

theorem ambiguous :
    both.issue competitor = some out ∧
    Primitive.retained another.offers left.position competitor ∧
    Primitive.retained another.offers right.position competitor ∧
    another.issue (left.send competitor) = some out ∧
    another.issue (right.send competitor) = some out ∧
    left.send competitor = copied ∧ right.send competitor = competitor ∧
    ¬ tracks left right.position competitor ∧ tracks left right.position retained := by
  have issued : both.issue competitor = some out := by kernel_reflexivity
  have seen := ((both.issue_iff ..).mp issued).1
  have first := left.keeps.selected later (r := competitor) seen
  have second := right.keeps.selected later (r := competitor) seen
  refine ⟨issued,first,second,?_,?_,?_,?_,?_,?_⟩
  · exact (issue_iff later both.offers another.offers left.position (r := competitor) issued).mpr first
  · exact (issue_iff later both.offers another.offers right.position (r := competitor) issued).mpr second
  · kernel_reflexivity
  · kernel_reflexivity
  · exact Bool.eq_false_iff.mp (by kernel_reflexivity)
  · kernel_reflexivity

theorem no_unique_origin :
    ¬ ∃ x, ∀ h : Growth both.offers another.offers, h.send competitor = x := by
  rintro ⟨x,unique⟩
  have eq := (unique right).trans (unique left).symm
  exact ambiguous.2.2.2.2.2.2.2.1 ((tracks_iff left right.position competitor).mpr eq)

end Crossing

namespace Transfers

open Paths (Mode)

def reduced : Mode.Offers .presentation :=
  ([witness 1],[reflexive C],[chain C 1])
def move : Addresses := fun c i => if c = .path then 0 else i
def current := offered (Phase.late.setup Phase.late.program) reduced

def retry (ps : List (Record .presentation)) :=
  transport .rows appearance current (shift.comp (relocate move)) ps operation

def one := [record 0 0 0]

theorem chosen : Acts .rows appearance receiving shift one operation := by
  apply transport_iff.mp
  kernel_reflexivity

theorem reuse_one :
    retry one = (one.map shift.send).all (Primitive.retained reduced move) :=
  through (Phase.late.setup Phase.late.program) Phase.late.offers reduced move chosen

theorem reuse_batch :
    retry batch = (batch.map shift.send).all (Primitive.retained reduced move) :=
  through (Phase.late.setup Phase.late.program) Phase.late.offers reduced move carried

theorem changed : retry one = true ∧ retry batch = false := by
  rw [reuse_one,reuse_batch]
  constructor <;> kernel_reflexivity

theorem checked_independently : retry one = true ∧ retry batch = false := by
  constructor <;> kernel_reflexivity

end Transfers

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
