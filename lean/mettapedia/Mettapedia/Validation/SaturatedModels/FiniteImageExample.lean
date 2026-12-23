module

public import Mettapedia.Logic.SaturatedModels.ModelCompression
public import Mettapedia.Logic.SaturatedModels.FiniteModelReflected

/-! # A separating finite image that loses a second distinction (STAMP 1279/203) -/
@[expose] public section

namespace Mettapedia.Validation.SaturatedModels.FiniteImageExample

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels TermOrders Ordered OrderedCompletion
open OrderedReflected OrderedDirect FiniteModelReflected Compression

abbrev Sig := MagmaSig 1
def mul (x y : Term Sig) : Term Sig := .app 0 ![x, y]
def x : Term Sig := .var 0
def y : Term Sig := .var 1
def z := mul (mul (mul x x) (mul y y)) (mul y y)
def step (s t : GroundTerm Sig) : GroundTerm Sig := .app 0 ![s, t]
def a : GroundTerm Sig := .const 0
def s := step (step a a) (step a a)
def t := step (step a (step a a)) a

def premise := mul y (mul (mul (mul x x) y) y)
def diagonal := mul x x
def E : List (Equation Sig) := [
  ⟨mul z (mul x z), y⟩,
  ⟨premise, x⟩,
  ⟨mul (mul (mul (mul diagonal diagonal) diagonal) diagonal) diagonal, x⟩]
def inc : SigInclusion Sig Sig where
  mapConst := id
  mapFunc := id
  mapFunc_arity := fun _ => rfl
  mapVar := id

def rank : SymId Sig → ℕ
  | .inl _ => 0
  | .inr _ => 1

def ord : KBOSpec Sig := (mkKBOSpec? 1 (fun _ => 1) rank).get (by decide)
theorem low_ok : checkMinConstKBO ord 0 = true := by decide
theorem accepted : verifyOrderedModelDirect inc natDisjointVarSplit E
    (kboGroundGtBool ord) (kboGtBool ord) 0 [⟨x, premise⟩] [(a,t)] 120 = true := by decide +kernel
theorem ray : checkPumpingRayMin E (kboGroundGtBool ord) (kboGtBool ord)
    0 a 0 ![a, a] 1 = true := by decide +kernel
theorem second : checkGroundDirectDiseq E (kboGroundGtBool ord) 0 120 s t = true := by decide

theorem collapsed_goal_refused : verifyOrderedModelDirect inc natDisjointVarSplit E
    (kboGroundGtBool ord) (kboGtBool ord) 0 [⟨x, premise⟩] [(a,a)] 120 = false := by decide +kernel

def op (i j : Fin 11) : Fin 11 := ⟨(i.val + 7 * j.val) % 11, by omega⟩
local instance : (language Sig).Structure (Fin 11) := magmaFinStruct op (fun _ => 1)

theorem table_laws : ∀ e ∈ ({e | e ∈ E} : Set (Equation Sig)), e.Valid (Fin 11) := by
  have h : ∀ i j : Fin 11,
      (let b := op (op (op i i) (op j j)) (op j j)
       op b (op i b) = j) ∧
      op j (op (op (op i i) j) j) = i ∧
      (let b := op i i
       op (op (op (op b b) b) b) b = i) := by decide +kernel
  intro e he v
  simp only [Set.mem_ofPred, E, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact (h (v 0) (v 1)).1
  · exact (h (v 0) (v 1)).2.1
  · exact (h (v 0) (v 1)).2.2

def along : ℕ → GroundTerm Sig
  | 0 => a
  | n+1 => step (along n) a

abbrev Carrier := TermModel {e | e ∈ E}
def q : Carrier → Fin 11 := factor table_laws

theorem onto : Function.Surjective q := by
  apply (factor_surjective_iff table_laws).mpr
  intro d
  refine ⟨along (((d.val + 10) * 8) % 11), ?_⟩
  fin_cases d <;> rfl

/-- The example compresses onto eleven elements without reflecting equality. -/
theorem finite_image :
    Infinite Carrier ∧ Function.Surjective q ∧
    q ⟦a⟧ ≠ q ⟦t⟧ ∧ (⟦s⟧ : Carrier) ≠ ⟦t⟧ ∧ q ⟦s⟧ = q ⟦t⟧ := by
  have h := verifyOrderedModelDirect_sound inc Function.injective_id natDisjointVarSplit E
    ord.toReductionOrder (fun u v => kboGroundGtBool_iff ord u v)
    (fun u v h γ => kboGt_ground_subst ord (kboGtBool_sound ord h) γ)
    (checkMinConstKBO_sound ord 0 low_ok) [⟨x, premise⟩] [(a,t)] 120 accepted
  have inf := checkPumpingRayMin_infinite (O := ord.toReductionOrder)
    (fun u v => kboGroundGtBool_iff ord u v)
    (fun u v h γ => kboGt_ground_subst ord (kboGtBool_sound ord h) γ)
    (checkMinConstKBO_sound ord 0 low_ok) h.1 ray
  obtain ⟨_, _, hs, ht, hu, hv, hne⟩ := checkGroundDirectDiseq_sound
    (O := ord.toTotalGroundOrder) (fun u v => kboGroundGtBool_iff ord u v)
    (checkMinConstKBO_sound ord 0 low_ok) second
  refine ⟨inf, onto, ?_, ?_, rfl⟩
  · change (1 : Fin 11) ≠ 9
    decide
  · exact fun he => ordered_not_groundCongruent_of_distinct_normalForms h.1 hs ht hu hv hne
      (Quotient.exact he)

#print axioms finite_image
#print axioms collapsed_goal_refused

end Mettapedia.Validation.SaturatedModels.FiniteImageExample
