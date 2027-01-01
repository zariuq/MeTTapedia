module

public import Mettapedia.Languages.MeTTa.HE.ReturnValidation

/-!
# Rejecting a recursive return trial before running it

Checking the candidate that wins establishes delivery. Skipping another
candidate has a different obligation. A single equation that still gives
an incompatible result rules out the trial. Its other equations can make
arbitrary, even nonmonotone, use of their recursive assumptions.

The saved reads below belong to that one equation. If the sole changing
key is the loop being tried, the comparison reduces to a consulted bit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns.Trial

open Mettapedia.Machines.ReadOnlyQuery (Program)
open Mettapedia.Machines.VariableCells (addresses answer answer_congr)

variable {I : Type} {d : GroundedDispatch}

def fits : Info → Info → Bool
  | _, .unknown => true
  | .unknown, _ => false
  | .cases f m, .cases g n =>
    decide (f .scalar ≤ g .scalar) && decide (f .variableValue ≤ g .variableValue) &&
    decide (f .emptyTuple ≤ g .emptyTuple) && (m == .absent || m == n)

theorem fits_iff (x y : Info) : fits x y ↔ Layer.subset x y := by
  cases x <;> cases y <;> simp only [fits, Layer.subset, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,e⟩ => ⟨by intro i; cases i <;> assumption, e⟩,
    fun ⟨h,e⟩ => ⟨⟨⟨h _, h _⟩, h _⟩,e⟩⟩

structure Arm (I : Type) (d : GroundedDispatch) where
  layer : Layer I d
  query : Program I Info Info
  computes : ∀ g, answer g query = layer.read g

def equations (arms : List (Arm I d)) : Layer I d :=
  arms.foldr (fun a l => a.layer.choice l) .empty

theorem arm_le {arms : List (Arm I d)} {a : Arm I d}
    (mem : a ∈ arms) (g : I → Info) :
    a.layer.read g ≤ (equations arms).read g := by
  induction arms with
  | nil => simp at mem
  | cons b as ih =>
    change _ ≤ b.layer.read g ⊔ (equations as).read g
    rcases List.mem_cons.mp mem with rfl | m
    · exact le_sup_left
    · exact (ih m).trans le_sup_right

structure Reading (I : Type) where
  target : I
  result : Info
  reads : List (I × Info)

def record (i : I) (a : Arm I d) (old : I → Info) : Reading I :=
  ⟨i, a.layer.read old, (addresses old a.query).map fun j => (j, old j)⟩

/-- An empty intersection with the changed keys suffices even for a
query whose later choices depend on what it saw earlier. -/
def unchanged (r : Reading I) (g : I → Info) : Bool :=
  r.reads.all fun p => Mask.write p.2 == Mask.write (g p.1)

theorem same {i : I} {a : Arm I d} {old g : I → Info}
    (h : unchanged (record i a old) g) :
    a.layer.read old = a.layer.read g := by
  rw [← a.computes, ← a.computes]
  apply answer_congr
  intro j hj
  apply Mask.injective
  exact beq_iff_eq.mp (List.all_eq_true.mp h (j,old j) (List.mem_map.mpr ⟨j,hj,rfl⟩))

/-- The order on information permits an exact packet under either of
two markings. A rejection must respect that order too. -/
def incompatible : Info → Info → Bool
  | _, .unknown => false
  | .unknown, _ => true
  | .cases f m, .cases g n =>
    !(decide (f .scalar ≤ g .scalar) && decide (f .variableValue ≤ g .variableValue) &&
      decide (f .emptyTuple ≤ g .emptyTuple) && m.fits n)

theorem incompatible_iff (x y : Info) : incompatible x y ↔ ¬x ≤ y := by
  change _ ↔ ¬Info.below x y
  cases x <;> cases y <;> simp only [incompatible, Info.below, Bool.not_eq_true',
    Bool.false_eq_true] <;> try tauto
  rw [Bool.eq_false_iff]
  apply not_congr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,e⟩ => ⟨by intro i; cases i <;> assumption, e⟩,
    fun ⟨h,e⟩ => ⟨⟨⟨h _, h _⟩, h _⟩,e⟩⟩

def rejects (r : Reading I) (g : I → Info) : Bool :=
  unchanged r g && incompatible r.result (g r.target)

abbrev Family (I : Type) (d : GroundedDispatch) := I → List (Arm I d)

def Saved (body : Family I d) (rs : List (Reading I)) :=
  ∀ r ∈ rs, ∃ i a old, a ∈ body i ∧ r = record i a old

theorem excludes {body : Family I d} {rs : List (Reading I)}
    (saved : Saved body rs) {g : I → Info}
    (blocked : rs.any (fun r => rejects r g)) :
    ¬ Layer.Valid (equations ∘ body) g := by
  obtain ⟨r, mem, bad⟩ := List.any_eq_true.mp blocked
  obtain ⟨i,a,old,h,rfl⟩ := saved r mem
  obtain ⟨keep,no⟩ := Bool.and_eq_true _ _ |>.mp bad
  intro passes
  apply (incompatible_iff _ _).mp no
  change a.layer.read old ≤ g i
  rw [same keep]
  exact (arm_le h g).trans (passes i)

def accepts (body : Family I d) (keys : List I) (g : I → Info) : Bool :=
  keys.all fun i => fits ((equations (body i)).read g) (g i)

theorem passes {body : Family I d} {keys : List I} (allKeys : ∀ i, i ∈ keys)
    {g : I → Info} (ok : accepts body keys g) : Layer.Valid (equations ∘ body) g :=
  fun i => Layer.subset_safe _ _ ((fits_iff _ _).mp (List.all_eq_true.mp ok i (allKeys i)))

/-- The first success, including its precise summary, is unchanged. -/
theorem first {body : Family I d} {keys : List I} (allKeys : ∀ i, i ∈ keys)
    {rs : List (Reading I)} (saved : Saved body rs) (trials : List (I → Info)) :
    (trials.filter (fun g => !(rs.any fun r => rejects r g))).find? (accepts body keys) =
      trials.find? (accepts body keys) := by
  induction trials with
  | nil => rfl
  | cons g gs ih =>
    cases h : rs.any (fun r => rejects r g) with
    | false => simp [h,List.find?_cons,ih]
    | true =>
      have no : accepts body keys g = false := Bool.eq_false_iff.mpr fun ok =>
        excludes saved h (passes allKeys ok)
      simp [h,no,ih]

/-- A monotone arm can reuse a lower bound even when a read changed. -/
theorem increasing {body : Family I d} {i : I} {a : Arm I d} (mem : a ∈ body i)
    (mono : Monotone a.layer.read) {old g : I → Info} (wider : old ≤ g)
    (refused : ¬ a.layer.read old ≤ g i) : ¬ Layer.Valid (equations ∘ body) g :=
  fun ok => refused ((mono wider).trans ((arm_le mem g).trans (ok i)))

end Mettapedia.Languages.MeTTa.HE.Returns.Trial
