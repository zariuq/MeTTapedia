module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionEquations

/-!
# The inductive type of the major premise

The permission that determines the shape of the recursor belongs to
the new block. A second permission at *use* belongs to the family
of the major argument. A restored auxiliary recursor takes an
application of the earlier container. Its own record can therefore
contain a valid constructor rule that does not reduce.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Recursors

open Expr
open _root_.Lean (Name)

variable (d : InductDecl)

def majorName (j : Nat) : Name :=
  match d.containerOf j with
  | none => d.typeName j
  | some c => c.name

/-- Skip the parameter, motive, minor and index binders. -/
def inspectMajor : Nat → Expr → Option Name
  | 0,.forallE A _ => A.appHead
  | n+1,.forallE _ B => inspectMajor n B
  | _,_ => none

theorem inspect_forallTel (ds : List Expr) (b : Expr) :
    inspectMajor ds.length (forallTel ds b) = inspectMajor 0 b := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem major_application (j k : Nat) (xs : List Expr) (ls : List Lean4Lean.VLevel) :
    ((d.typeApp j k xs).instL ls).appHead = some (majorName d j) := by
  unfold InductDecl.typeApp majorName
  cases d.containerOf j <;> simp only [instL_appN,appHead_appN] <;> rfl

theorem selected_major (q : Policy) (j : Nat) :
    inspectMajor ((q.prefixTel d).length + (d.indicesOf j).length)
      (q.signature d j) = some (majorName d j) := by
  unfold Policy.signature
  simp only
  let ds := q.prefixTel d ++
    liftTel (d.ntypes + d.nminors) 0 ((d.indicesOf j).map (q.liftLevels d))
  have count : ds.length = (q.prefixTel d).length + (d.indicesOf j).length := by
    simp [ds]
  rw [← count,inspect_forallTel,inspectMajor]
  exact major_application ..

/-- Preserve constructor order and pair each computation with the
actual family read from the signature of its corresponding recursor. -/
def Policy.tagged (q : Policy) (risk : Bool) : List (Name × Equation) :=
  if q.computes then
    d.ctors.zipIdx.map fun ((j,c),m) =>
      (majorName d j,{ q.equation d m j c with isUnsafe := risk })
  else []

theorem erase_tags (q : Policy) (risk : Bool) :
    (q.tagged d risk).map Prod.snd = q.equations d risk := by
  unfold Policy.tagged Policy.equations
  split <;> simp [List.map_map,Function.comp_def]

theorem from_record {q : Policy} {risk : Bool} {n : Name} {df : Equation}
    (mem : (n,df) ∈ q.tagged d risk) :
    ∃ (j m : Nat) (c : Constructor),
      ((j,c),m) ∈ d.ctors.zipIdx ∧
      inspectMajor ((q.prefixTel d).length + (d.indicesOf j).length)
        (q.signature d j) = some n ∧
      df = { q.equation d m j c with isUnsafe := risk } ∧
      ⟨c.name,c.fields.length,df.rhs⟩ ∈ q.rules d j := by
  unfold Policy.tagged at mem
  split at mem
  · rename_i computes
    obtain ⟨⟨⟨j,c⟩,m⟩,whereAt,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨j,m,c,whereAt,selected_major d q j,rfl,?_⟩
    rw [Policy.rules,ite_eq_left computes]
    exact List.mem_map.mpr ⟨((j,c),m),List.mem_filter.mpr ⟨whereAt,by simp⟩,rfl⟩
  · contradiction

end Mettapedia.Languages.Lean.Spec.Recursors
