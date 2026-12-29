module

public import Mettapedia.Languages.Lean.Spec.Versions.MotiveTemplate

/-!
# Specialization of the motive universe

Two recursor policies need not have the same number of universe
parameters. For the signature we need only agreement on the instantiated
parameters of the family and on the sort of the motive. Computation
rules require additional permissions and are treated separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace MotiveSpecialization

open Lean4Lean (VLevel)
open Expr Recursors MotiveTemplate

theorem liftTel_map (ls : List VLevel) (n k : Nat) (xs : List Expr) :
    (liftTel n k xs).map (·.instL ls) = liftTel n k (xs.map (·.instL ls)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ xs ih => simp only [liftTel,List.map_cons,instL_liftN,ih]

theorem indepTel_map (ls : List VLevel) (k : Nat) (xs : List Expr) :
    (indepTel k xs).map (·.instL ls) = indepTel k (xs.map (·.instL ls)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ xs ih => simp only [indepTel,List.map_cons,instL_liftN,ih]

structure Agreement (d : InductDecl) (p q : Policy) (ls us : List VLevel) : Prop where
  levels : (p.levels d).map (VLevel.inst ls) = (q.levels d).map (VLevel.inst us)
  target : p.target.instL ls = q.target.instL us

variable {d : InductDecl} {p q : Policy} {ls us : List VLevel}

namespace Agreement

variable (ok : Agreement d p q ls us)
include ok

theorem lift (x : Expr) :
    (p.liftLevels d x).instL ls = (q.liftLevels d x).instL us := by
  rw [Policy.liftLevels,Policy.liftLevels,instL_instL,instL_instL,ok.levels]

theorem motive (j : Nat) :
    (p.motive d j).instL ls = (q.motive d j).instL us := by
  simp only [Policy.motive,instL_forallTel,List.length_map,List.map_map,Function.comp_def,
    instL,ok.lift,ok.target]

theorem motives : (p.motives d).map (·.instL ls) = (q.motives d).map (·.instL us) := by
  simp only [Policy.motives,indepTel_map,List.map_map,Function.comp_def,ok.motive]

/-- An induction hypothesis has a bound motive at its head.
No global level vector for a recursive call occurs in it. -/
theorem hypothesis (n : Nat) (pos : Nat × List Expr × Nat × List Expr) :
    (p.recursiveField d false n pos).instL ls = (q.recursiveField d false n pos).instL us := by
  rcases pos with ⟨i,xs,j,is⟩
  simp only [Policy.recursiveField,Bool.false_eq_true,ite_false,List.length_map,instL_forallTel,
    liftTel_map,instL_appN,map_instL_bvarsFrom,instL,List.map_map,Function.comp_def,instL_liftN,ok.lift]

theorem minor (j : Nat) (c : Constructor) :
    (p.minor d j c).instL ls = (q.minor d j c).instL us := by
  simp only [Policy.minor,instL_forallTel,List.map_append,liftTel_map,indepTel_map,instL,
    instL_appN,List.map_map,Function.comp_def,instL_liftN,ok.lift,ok.hypothesis]

theorem prefixTel : (p.prefixTel d).map (·.instL ls) = (q.prefixTel d).map (·.instL us) := by
  simp only [Policy.prefixTel,List.map_append,indepTel_map,List.map_map,Function.comp_def,
    ok.lift,ok.motives,ok.minor]

theorem signature (j : Nat) :
    (p.signature d j).instL ls = (q.signature d j).instL us := by
  simp only [Policy.signature,instL_forallTel,List.length_map,List.map_append,ok.prefixTel,liftTel_map,
    instL,instL_appN,map_instL_bvarsFrom,List.map_map,Function.comp_def,ok.lift]

end Agreement

/-- Caller levels occupy their original positions unless the
motive itself is polymorphic. -/
def arguments (d : InductDecl) (p : Policy) (l : VLevel) :=
  if p.large then l :: VLevel.params d.uvars else VLevel.params d.uvars

def target (p : Policy) (l : VLevel) := if p.large then l else .zero

theorem count (d : InductDecl) (p : Policy) (l : VLevel) :
    (arguments d p l).length = p.arity d := by
  unfold arguments Policy.arity
  split <;> simp

theorem reindex (d : InductDecl) (p : Policy) (l : VLevel) :
    (p.levels d).map (VLevel.inst (arguments d p l)) = VLevel.params d.uvars := by
  unfold Policy.levels arguments
  split
  · rw [List.map_map,VLevel.params]
    apply List.map_congr_left
    intro i member
    have old := List.mem_range.mp member
    simp [VLevel.inst,List.getD_eq_getElem?_getD,old]
  · exact VLevel.inst_map_id VLevel.params_length

theorem destination (d : InductDecl) (p : Policy) (l : VLevel) :
    p.target.instL (arguments d p l) = .sort (target p l) := by
  unfold Policy.target arguments target
  split <;> rfl

theorem agrees (d : InductDecl) (p q : Policy) (l m : VLevel)
    (same : target p l = target q m) :
    Agreement d p q (arguments d p l) (arguments d q m) :=
  ⟨(reindex _ _ _).trans (reindex _ _ _).symm, by rw [destination,destination,same]⟩

theorem signature (d : InductDecl) (used : d.types ≠ []) (p : Policy) (l : VLevel) (j : Nat) :
    (p.signature d j).instL (arguments d p l) =
      ((template d).recType j).instL (BlockNames.pull (template d) (target p l)) := by
  rw [signature_at d ⟨true,false,true⟩ used rfl,BlockNames.pull,abstracted d used]
  exact (agrees d p ⟨true,false,true⟩ l (target p l) rfl).signature j


theorem full_levels (d : InductDecl) (used : d.types ≠ []) {p : Policy} (large : p.large = true)
    (l : VLevel) :
    arguments d p l = BlockNames.pull (template d) l := by
  rw [arguments,large,BlockNames.pull,abstracted d used]
  rfl

theorem computation (d : InductDecl) (used : d.types ≠ []) {p : Policy}
    (large : p.large = true) (m j : Nat) (c : Constructor) :
    p.equation d m j c = (template d).iotaRule m j c := by
  rw [equation_at d p used large]

theorem generated (d : InductDecl) (used : d.types ≠ []) {p : Policy}
    (large : p.large = true) (active : p.computes = true) (flag : Bool) :
    p.equations d flag = (template d).iotaRules.map fun e => {e with isUnsafe := flag} := by
  rw [Policy.equations,active,ite_eq_left rfl,InductDecl.iotaRules,template,constructors]
  rw [List.mapIdx_eq_zipIdx_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨j,c⟩,m⟩ _
  exact congrArg (fun e : Equation => {e with isUnsafe := flag}) (computation d used large m j c)

theorem inactive (d : InductDecl) {p : Policy} (off : p.computes = false) (flag : Bool) :
    p.equations d flag = [] := by simp [Policy.equations,off]

end MotiveSpecialization
end Mettapedia.Languages.Lean.Spec.Revision
