module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPortPossibility

/-! # Searching constructor choices one constraint at a time
The full finite product is the independent reference. The search below
does not materialize it: it solves the endpoint equations once, shares
their principal solution, and drops an entire inconsistent prefix.
The count measures attempted constructor equations, not unifier cost. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortChoiceSearch
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart PortEquationPlans
variable {σ : LPSignature} {X E : Type}

structure Result where
  found : Bool
  probes : Nat
  deriving DecidableEq, Repr

def first (test : E → Result) : List E → Result
  | [] => ⟨false,0⟩
  | e::es =>
    let r := test e
    if r.found then r else
      let tail := first test es
      ⟨tail.found,r.probes + tail.probes⟩

theorem first_found (test : E → Result) (es : List E) :
    (first test es).found = true ↔ ∃ e ∈ es, (test e).found = true := by
  induction es with
  | nil => simp [first]
  | cons e es ih =>
    cases h : (test e).found <;> simp [first,h,ih]

private theorem product_length (xs : List E) (ys : List (List E)) :
    (xs.flatMap fun e => ys.map (e :: ·)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons e xs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

/-- Candidate vectors materialized by the full product, not runtime. -/
theorem choice_count (menu : X → List E) (xs : List X) (width : Nat)
    (uniform : ∀ x ∈ xs, (menu x).length = width) : (choices menu xs).length = width ^ xs.length := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices,product_length,uniform x (.head _),ih (fun a h => uniform a (.tail _ h))]
    simp [pow_succ,Nat.mul_comm]

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def visit (menu : X → List (Eqn σ)) (θ : Subst σ) : List X → Result
  | [] => ⟨true,0⟩
  | x::xs => first (fun e =>
    match IncrementalPartAdmission.extend θ [e] with
    | none => ⟨false,1⟩
    | some μ => let r := visit menu μ xs; ⟨r.found,r.probes + 1⟩) (menu x)

def solve (menu : X → List (Eqn σ)) (k : Knowledge σ) (xs : List X) :=
  match unifyTotalStructural k with
  | none => (⟨false,0⟩ : Result)
  | some θ => visit menu θ xs

theorem visit_exact (menu : X → List (Eqn σ)) (xs : List X) {θ : Subst σ} {k : Knowledge σ}
    (mgu : IsMGU θ k) :
    (visit menu θ xs).found = true ↔ ∃ es ∈ choices menu xs, Unifiable (k++es) := by
  induction xs generalizing θ k with
  | nil => simp [visit,choices,show Unifiable k from ⟨θ,mgu.1⟩]
  | cons x xs ih =>
    rw [visit,first_found]
    constructor
    · rintro ⟨e,mem,hit⟩
      cases h : IncrementalPartAdmission.extend θ [e] with
      | none => simp [h] at hit
      | some μ =>
        obtain ⟨es,branch,ok⟩ := (ih (IncrementalPartAdmission.extended mgu h)).mp (by simpa [h] using hit)
        exact ⟨e::es,List.mem_flatMap.mpr ⟨e,mem,List.mem_map.mpr ⟨es,branch,rfl⟩⟩,by simpa using ok⟩
    · rintro ⟨es,branch,ok⟩
      obtain ⟨e,mem,t⟩ := List.mem_flatMap.mp branch
      obtain ⟨ys,path,rfl⟩ := List.mem_map.mp t
      have later : Unifiable ((k++[e])++ys) := by simpa using ok
      refine ⟨e,mem,?_⟩
      cases h : IncrementalPartAdmission.extend θ [e] with
      | none =>
        have refused := (IncrementalPartAdmission.no_extension (es := [e]) mgu).mp h
        rw [unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff] at refused
        obtain ⟨δ,model⟩ := later
        exact False.elim (refused ⟨δ,(unifies_append.mp model).1⟩)
      | some μ =>
        simpa [h] using (ih (IncrementalPartAdmission.extended mgu h)).mpr ⟨ys,path,later⟩

theorem solve_exact (menu : X → List (Eqn σ)) (k : Knowledge σ) (xs : List X) :
    (solve menu k xs).found = true ↔ ∃ es ∈ choices menu xs, Unifiable (k++es) := by
  cases h : unifyTotalStructural k with
  | none =>
    have no := unifyTotal_eq_none_iff.mp ((unifyTotalStructural_eq_unifyTotal _).symm.trans h)
    simp only [solve,h,Bool.false_eq_true,false_iff]
    rintro ⟨es,_,δ,model⟩
    exact no ⟨δ,(unifies_append.mp model).1⟩
  | some θ =>
    exact (by simpa [solve,h] using (visit_exact menu xs
      (isMGU_of_unifyTotal ((unifyTotalStructural_eq_unifyTotal _).symm.trans h))))

theorem no_probes (menu : X → List (Eqn σ)) (xs : List X) {k : Knowledge σ}
    (impossible : ¬Unifiable k) : solve menu k xs = ⟨false,0⟩ := by
  simp [solve,unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff.mpr impossible]

variable {O : Type} [DecidableEq O]
open JointPartRequests SharedPortSkeleton

def inspect (fs : Addr O → List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) : Result :=
  if qs.isEmpty then ⟨(unifyTotalStructural k).isSome,0⟩ else if qs.all (fun q => (w q.occurrence).isSome) then
    let ns := edges qs
    solve (fun a => options (fs a) ns a) (JointPortPossibility.base w k qs) (parents ns)
  else ⟨false,0⟩

theorem agrees (fs : Addr O → List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) : (inspect fs w k qs).found = JointPortPossibility.check fs w k qs := by
  apply Bool.eq_iff_iff.mpr
  cases qs with
  | nil => rfl
  | cons q qs =>
    simp only [JointPortPossibility.check,inspect,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    split
    · rename_i live
      simp only [live,Bool.true_and,List.any_eq_true,solve_exact,branches]
      apply exists_congr; intro es
      apply and_congr_right; intro _
      exact (JointPortPossibility.succeeds _).symm
    · rename_i no
      simp [Bool.eq_false_iff.mpr no]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortChoiceSearch
