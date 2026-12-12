module

public import Mettapedia.GSLT.Causality.SemiringFactChoices

/-! # An occurrence-labelled proof forest for the weighted stages
A seed is an occurrence; a rule occurrence and each of its equal output
ports can supply different proofs. Only an actually matched ground
instance is an entry. Products range over the premise choices of that
*same* instance, not over independently projected variable marginals. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Proofs
open Choices (joins delta mass tariff)
variable {R K : Type*}

inductive Witness (K : Type*) where
  | seed (occurrence : Nat) (coefficient : K)
  | fire (rule port : Nat) (coefficient : K) (children : List (Witness K))
  deriving Repr

def weigh [Monoid K] : Witness K → K
  | .seed _ w => w
  | .fire _ _ w xs => w*(xs.attach.map (fun x => weigh x.val)).prod
termination_by p => sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem x.property) (by simp_wf)

@[simp] theorem weigh_fire [Monoid K] (i j : Nat) (w : K) (xs : List (Witness K)) :
    weigh (.fire i j w xs)=w*(xs.map weigh).prod := by rw [weigh,List.attach_map_val]

structure Presentation (S : System R) extends Layout S where
  makes : S.Entry → List R
  ports : ∀ e, (makes e : Multiset R)=S.produce e.2

variable [DecidableEq R]
def given (seeds : List (R × K)) (r : R) : List (Witness K) :=
  seeds.zipIdx.filterMap (fun ((a,w),i) => if a=r then some (.seed i w) else none)

def placed (r : R) (outs : List R) (at_ i : Nat) (w : K) (choices : List (List (Witness K))) :=
  (outs.zipIdx at_).flatMap (fun (a,j) => if a=r then choices.map (Witness.fire i j w) else [])

variable (S : System R) (p : Presentation S) (rules : List S.Entry) (weight : S.Entry → K)
def emitted (choices : S.Entry → List (List (Witness K))) (r : R) :=
  rules.zipIdx.flatMap (fun (e,i) => placed r (p.makes e) 0 i (weight e) (choices e))

def step (seeds : List (R × K)) (current : R → List (Witness K)) (r : R) :=
  given seeds r ++ emitted S p rules weight (fun e => joins current (p.args e)) r

def full (seeds : List (R × K)) : Nat → R → List (Witness K)
  | 0,_ => []
  | n+1,r => step S p rules weight seeds (full seeds n) r

section Weights
variable [CommSemiring K]

private theorem placed_mass (r : R) (outs : List R) (at_ i : Nat) (w : K) (xs : List (List (Witness K))) :
    mass weigh (placed r outs at_ i w xs)=(outs.count r : K)*(w*mass (tariff weigh) xs) := by
  induction outs generalizing at_ with
  | nil => simp [placed,mass]
  | cons a rest ih =>
    rw [placed,List.zipIdx_cons,List.flatMap_cons]
    by_cases same : a=r
    · subst a
      simp only [ite_true,mass,List.map_append,List.sum_append,List.map_map,Function.comp_def,weigh_fire,
        List.count_cons_self,Nat.cast_succ,add_mul,one_mul]
      change (xs.map (fun t => w*tariff weigh t)).sum + mass weigh (placed r rest (at_+1) i w xs)=_
      rw [ih,List.sum_map_mul_left]; apply add_comm
    · simpa [same,placed] using ih (at_+1)

theorem emitted_mass (choices : S.Entry → List (List (Witness K))) (r : R) :
    mass weigh (emitted S p rules weight choices r)=
      (rules.map fun e => ((S.produce e.2).count r : K)*(weight e*mass (tariff weigh) (choices e))).sum := by
  have work (es : List S.Entry) (offset : Nat) :
      mass weigh ((es.zipIdx offset).flatMap fun (e,i) => placed r (p.makes e) 0 i (weight e) (choices e))=
        (es.map fun e => ((S.produce e.2).count r : K)*(weight e*mass (tariff weigh) (choices e))).sum := by
    induction es generalizing offset with
    | nil => rfl
    | cons e es ih =>
      rw [List.zipIdx_cons,List.flatMap_cons,List.map_cons,List.sum_cons]
      simp only [mass,List.map_append,List.sum_append]
      change mass weigh (placed r (p.makes e) 0 offset _ _) + mass weigh _ = _
      rw [placed_mass,ih,← p.ports,Multiset.coe_count]; rfl
  exact work rules 0

def seedValue (seeds : List (R × K)) (r : R) := mass weigh (given seeds r)

theorem one_mass (seeds : List (R × K)) (current : R → List (Witness K)) (r : R) :
    mass weigh (step S p rules weight seeds current r)=S.kStep rules (seedValue seeds) weight (mass weigh ∘ current) r := by
  simp only [step,mass,List.map_append,List.sum_append,System.kStep]
  congr 1
  change mass weigh (emitted _ _ _ _ _ r)=_
  rw [emitted_mass]
  apply congrArg List.sum; apply List.map_congr_left; intro e _
  rw [Choices.full_mass,System.firingValue,← p.exact e,Multiset.map_coe,Multiset.prod_coe]

theorem full_mass (seeds : List (R × K)) (n : Nat) :
    (mass weigh ∘ full S p rules weight seeds n)=S.kStage rules (seedValue seeds) weight n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext r
    change mass weigh (step S p rules weight seeds _ r)=_
    rw [one_mass,ih,System.kStage_succ]

end Weights
end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Proofs

