module

public import Mettapedia.Languages.MeTTa.HE.ReturnDelivery
public import Mettapedia.Languages.MeTTa.HE.LiteralListFold

/-!
# When every returned alternative can serve as a literal list

The analysis sees the origin of an answer. Scalar integers are good
fields, and cannot by themselves serve as tails. A tuple can be ready
for projection even if a different caller would still need to complete
it. This gives a largest uniform region for the list consumer in this
domain. More detailed information about one binding can justify reads
outside that region.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open LiteralList (Literals Inactive Named)
open TupleProjection (tuple)

/-- All fields may become operators after projections. -/
def ListValue (d : GroundedDispatch) (a : Atom) :=
  ∃ xs, a = tuple xs ∧ Literals d xs

/-- At the boundary, a completed call need not have literal fields.
Only the two list origins have that property without separate evidence. -/
inductive Origin (d : GroundedDispatch) : Atom → Info → Prop where
  | scalar (x : GroundedValue) : Origin d (.grounded x) (.flag .scalar)
  | symbol (s : String) : Origin d (.symbol s) (.flag .scalar)
  | variableValue (s : String) : Origin d (.var s) (.flag .variableValue)
  | unit : Origin d (tuple []) (.flag .emptyTuple)
  | literal {xs} (ok : Literals d xs) : Origin d (tuple xs) (.marked .literal)
  | exact {xs} (ok : Literals d xs) : Origin d (tuple xs) (.marked .exact)
  | other {m : Mark} (ordinary : m ≠ .literal ∧ m ≠ .exact ∧ m ≠ .absent)
      (xs : List Atom) : Origin d (.expression xs) (.marked m)

def Possible (d : GroundedDispatch) (q : Info) (a : Atom) :=
  ∃ src, Origin d a src ∧ src ≤ q

def listLimit := Info.flag .emptyTuple ⊔ Info.marked .literal

theorem limit_form :
    listLimit = .cases (fun j => decide (Flag.emptyTuple = j)) .literal := by
  change Info.cases (_ ⊔ ⊥) .literal = _
  rw [sup_bot_eq]

theorem list_iff (f : Flag → Bool) (m : Mark) :
    Info.cases f m ≤ listLimit ↔
      f .scalar = false ∧ f .variableValue = false ∧
        (m = .absent ∨ m = .literal ∨ m = .exact) := by
  rw [limit_form]
  change (f ≤ (fun j => decide (Flag.emptyTuple = j)) ∧ m.fits .literal) ↔ _
  have sub : (f ≤ (fun j => decide (Flag.emptyTuple = j))) ↔
      f .scalar = false ∧ f .variableValue = false := by
    constructor
    · exact fun h => ⟨le_bot_iff.mp (h .scalar), le_bot_iff.mp (h .variableValue)⟩
    · rintro ⟨a,b⟩ x
      cases x <;> simp [a,b]
  rw [sub]
  simp [Mark.fits,and_assoc,or_assoc]

variable {q : Info} {d : GroundedDispatch} {a : Atom}

theorem Possible.weaken (h : Possible d q a) {r : Info} (sub : q ≤ r) :
    Possible d r a := by
  obtain ⟨src,origin,le⟩ := h
  exact ⟨src,origin,le.trans sub⟩

theorem Possible.branch {qs : List Info} (h : Possible d q a) (used : q ∈ qs) :
    Possible d (Info.summarize qs) a :=
  h.weaken ((Info.least qs _).mp le_rfl _ used)

theorem list_value (bound : q ≤ listLimit) (h : Possible d q a) : ListValue d a := by
  obtain ⟨src,origin,sub⟩ := h.weaken bound
  cases origin with
  | unit => exact ⟨[],rfl,fun x h => (List.not_mem_nil h).elim⟩
  | literal ok | exact ok => exact ⟨_,rfl,ok⟩
  | scalar _ | symbol _ => cases ((list_iff _ _).mp sub).1
  | variableValue _ => cases ((list_iff _ _).mp sub).2.1
  | other ordinary _ =>
    rcases ((list_iff _ _).mp sub).2.2 with i | i | i
    · exact (ordinary.2.2 i).elim
    · exact (ordinary.1 i).elim
    · exact (ordinary.2.1 i).elim

private theorem exposes_symbol (d : GroundedDispatch) :
    ¬ ListValue d (.expression [.symbol "f"]) := by
  rintro ⟨xs,eq,_⟩
  cases xs <;> cases eq

/-- Necessity uses only an integer, an unresolved variable and one
tuple with a symbol in head position. -/
theorem greatest (d : GroundedDispatch) (q : Info) :
    (∀ a, Possible d q a → ListValue d a) ↔ q ≤ listLimit := by
  refine ⟨?_,fun bound _ => list_value bound⟩
  intro valid
  have int : ¬ Info.flag .scalar ≤ q := by
    intro sub
    obtain ⟨_,eq,_⟩ := valid _ ⟨_,.scalar (.int 42),sub⟩
    cases eq
  have var : ¬ Info.flag .variableValue ≤ q := by
    intro sub
    obtain ⟨_,eq,_⟩ := valid _ ⟨_,.variableValue "x",sub⟩
    cases eq
  cases q with
  | unknown => exact (int le_top).elim
  | cases f m =>
    rw [list_iff]
    have test (x : Flag) (yes : f x = true) : Info.flag x ≤ .cases f m := by
      refine ⟨?_,by simp [Mark.fits]⟩
      intro y
      by_cases same : x = y
      · subst y; simp [yes]
      · simp [same]
    refine ⟨Bool.eq_false_iff.mpr (int ∘ test _), Bool.eq_false_iff.mpr (var ∘ test _), ?_⟩
    by_contra clash
    have ordinary : m ≠ .literal ∧ m ≠ .exact ∧ m ≠ .absent := by grind
    exact exposes_symbol d (valid _ ⟨_,.other ordinary _,bot_le,Mark.reflexive _⟩)

theorem all_paths (d : GroundedDispatch) (paths : List Info) :
    (∀ a, Possible d (Info.summarize paths) a → ListValue d a) ↔
      ∀ p ∈ paths, p ≤ listLimit := by rw [greatest,Info.least]

end Mettapedia.Languages.MeTTa.HE.Returns
