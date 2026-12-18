module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionFocus

public import Mettapedia.Logic.LP.TermEquality
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-!
# Finite generation for ordered non-ground superposition

Each candidate chooses a distinguished occurrence or pair, and in
superposition a non-variable position. Unify just those terms. The
ordering constraints on the residual literals factor pointwise. One
orientation per residual literal suffices; the conclusion retains the
original multiplicity. Structural unification computes in the kernel;
its equality with the total solver transports the principal-answer theorem.
The lists below are executable when the two
comparisons and the standardizing-apart maps are executable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda

open Mettapedia.Logic.LP
open Resolution (A)
open Focus

variable {sig : LPSignature}
variable [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
variable (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]

instance litEq : DecidableEq (NLit sig)
  | ⟨neg,l,r⟩,⟨neg',l',r'⟩ =>
      decidable_of_iff (neg = neg' ∧ l = l' ∧ r = r') (by simp)

local instance gtAt (s t : Term sig) (μ : Subst sig) : Decidable (ord.geAt s t μ) := by
  unfold StableOrder.geAt StableOrder.ge
  infer_instance

local instance litGeAt (s t : NLit sig) (μ : Subst sig) :
    Decidable (ord.litGeAt s t μ) := by
  unfold StableOrder.litGeAt StableOrder.litGe
  infer_instance

local instance litGtAt (s t : NLit sig) (μ : Subst sig) :
    Decidable (ord.litGtAt s t μ) := by
  unfold StableOrder.litGtAt
  infer_instance

local instance nonvar (s : Term sig) : Decidable (∀ x, s ≠ .var x) :=
  match s with
  | .var y => isFalse fun h => h y rfl
  | .const _ => isTrue fun _ h => by contradiction
  | .app _ _ => isTrue fun _ h => by contradiction

local instance supD (u l r : Term sig) (D : NClause sig) (L : NLit sig) (C : NClause sig)
    (μ : Subst sig) : Decidable (supConditions ord u l r D L C μ) := by
  unfold supConditions
  infer_instance

local instance resD (L : NLit sig) (C : NClause sig) (μ : Subst sig) :
    Decidable (eqResConditions ord L C μ) := by
  unfold eqResConditions
  infer_instance

local instance factD (L K : NLit sig) (C : NClause sig) (μ : Subst sig) :
    Decidable (eqFactConditions ord L K C μ) := by
  unfold eqFactConditions
  infer_instance

/-- Weak maximality at a negative main literal or for factoring. -/
def weak (L : NLit sig) (μ : Subst sig) : NLit sig → Prop :=
  fun M => ¬ ord.litGtAt M L μ

/-- Strict maximality for the positive side and positive main literals. -/
def strict (L : NLit sig) (μ : Subst sig) : NLit sig → Prop :=
  fun M => ¬ ord.litGeAt M L μ

def mainTest (L : NLit sig) (μ : Subst sig) : NLit sig → Prop :=
  if L.negative then weak ord L μ else strict ord L μ

local instance weakD (L : NLit sig) (μ : Subst sig) : DecidablePred (weak ord L μ) :=
  fun M => inferInstanceAs (Decidable (¬ ord.litGtAt M L μ))

local instance strictD (L : NLit sig) (μ : Subst sig) : DecidablePred (strict ord L μ) :=
  fun M => inferInstanceAs (Decidable (¬ ord.litGeAt M L μ))

local instance mainD (L : NLit sig) (μ : Subst sig) : DecidablePred (mainTest ord L μ) := by
  unfold mainTest
  split <;> infer_instance

def weakTail (L : NLit sig) (μ : Subst sig) (C : NClause sig) : NClause sig :=
  orient (weak ord L μ) C

def strictTail (L : NLit sig) (μ : Subst sig) (C : NClause sig) : NClause sig :=
  orient (strict ord L μ) C

def mainTail (L : NLit sig) (μ : Subst sig) (C : NClause sig) : NClause sig :=
  orient (mainTest ord L μ) C

section Tail

omit [DecidableRel ord.gt]

omit [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols] in
theorem weak_reorients (L : NLit sig) (μ : Subst sig) (C : NClause sig) :
    Reorient (weakTail ord L μ C) C := reorients _ _

theorem strict_reorients (L : NLit sig) (μ : Subst sig) (C : NClause sig) :
    Reorient (strictTail ord L μ C) C := reorients _ _

theorem main_reorients (L : NLit sig) (μ : Subst sig) (C : NClause sig) :
    Reorient (mainTail ord L μ C) C := reorients _ _

end Tail

def resolve (L : NLit sig) (R : NClause sig) : Option (NClause sig) := do
  let μ ← unifyTotalStructural [(L.lhs,L.rhs)]
  let C := weakTail ord L μ R
  if eqResConditions ord L C μ then some (C.subst μ) else none

def factor (L K : NLit sig) (R : NClause sig) : Option (NClause sig) := do
  let μ ← unifyTotalStructural [(L.lhs,K.lhs)]
  let C := weakTail ord L μ R
  if eqFactConditions ord L K C μ then some ((eqFactConclusion L K C).subst μ) else none

open FirstOrderRewriting (Context)

def overlap (S L : NLit sig) (D C : NClause sig) (c : Context sig) (u : Term sig) :
    Option (NClause sig) := do
  if S.negative then none else
    let μ ← unifyTotalStructural [(S.lhs,u)]
    let D' := strictTail ord S μ D
    let C' := mainTail ord L μ C
    if supConditions ord u S.lhs S.rhs D' L C' μ then
      some ((supConclusion c S.rhs D' L C').subst μ)
    else none

def unary (C : NClause sig) :=
  (single C).filterMap (fun p => resolve ord p.1 p.2) ++
  (pairs C).filterMap (fun p => factor ord p.1 p.2.1 p.2.2)

def binary (D C : NClause sig) :=
  (single D).flatMap fun s => (single C).flatMap fun m =>
    (spots m.1.lhs).filterMap fun spot => overlap ord s.1 m.1 s.2 m.2 spot.1 spot.2

variable {C D E : NClause sig}

theorem unary_inference (h : E ∈ unary ord C) :
    ∃ B μ, Reorient B C ∧ NInference ord none B μ E := by
  rw [unary,List.mem_append] at h
  rcases h with res | fact
  · obtain ⟨⟨L,R⟩,mem,e⟩ := List.mem_filterMap.mp res
    simp only [resolve,unifyTotalStructural_eq_unifyTotal] at e
    obtain ⟨μ,sol,yes⟩ := Option.bind_eq_some_iff.mp e
    split at yes
    next ok =>
      cases yes
      exact ⟨_,μ,present mem (weak_reorients ord L μ R),
        .eqRes _ _ _ (FirstOrder.accepted_principal _ _ sol) ok⟩
    contradiction
  obtain ⟨⟨L,K,R⟩,mem,e⟩ := List.mem_filterMap.mp fact
  obtain ⟨_,head,second⟩ := mem_pairs.mp mem
  simp only [factor,unifyTotalStructural_eq_unifyTotal] at e
  obtain ⟨μ,sol,yes⟩ := Option.bind_eq_some_iff.mp e
  split at yes
  next ok =>
    cases yes
    exact ⟨_,μ,present head (present second (weak_reorients ord L μ R)),
      .eqFact _ _ _ _ (FirstOrder.accepted_principal _ _ sol) ok⟩
  contradiction

theorem binary_inference (h : E ∈ binary ord D C) :
    ∃ B M μ, Reorient B D ∧ Reorient M C ∧ NInference ord (some B) M μ E := by
  obtain ⟨⟨⟨negative,l,r⟩,DR⟩,ds,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨L,CR⟩,cs,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨c,u⟩,atPos,e⟩ := List.mem_filterMap.mp h
  have pos : L.lhs = c.fill u := filled _ atPos
  cases negative
  · simp only [overlap,unifyTotalStructural_eq_unifyTotal,Bool.false_eq_true,↓reduceIte] at e
    obtain ⟨μ,sol,yes⟩ := Option.bind_eq_some_iff.mp e
    split at yes
    next ok =>
      cases yes
      exact ⟨_,_,μ,present ds (strict_reorients ord _ μ DR),
        present cs (main_reorients ord L μ CR),
        .sup _ _ _ _ _ _ _ _ pos (FirstOrder.accepted_principal _ _ sol) ok⟩
    contradiction
  simp [overlap] at e

/-- Switching to the solver's chosen principal answer loses none of
the ground conclusion. A co-stable guard passes at the chosen answer
whenever it passed at another unifier. -/
theorem solve_at {l r : Term sig} {μ : Subst sig} {G : Subst sig → Prop}
    (principal : (A sig).Principal [(l,r)] μ) (valid : G μ)
    (stable : CoStable (A sig) G)
    {ν θ : Grounding sig} (same : groundAfter ν μ = θ) :
    ∃ m τ, unifyTotal [(l,r)] = some m ∧ G m ∧ groundAfter τ m = θ := by
  obtain ⟨m,sol⟩ := (FirstOrder.accepted_iff_consistent [(l,r)]).mpr ⟨_,principal.sound⟩
  have ok := FirstOrder.accepted_principal _ _ sol
  obtain ⟨δ,f⟩ := ok.factors _ principal.sound
  have factors : μ = δ ∘ₛ m := funext fun v => f (.var v)
  refine ⟨m,groundAfter ν δ,sol,stable δ m (show G (δ ∘ₛ m) by rwa [← factors]),?_⟩
  rw [← same,factors]
  funext v
  exact (groundTerm_applyTerm ν δ (m v)).symm

section Coverage

variable [LinearOrder (GroundTerm sig)] {θ : Grounding sig} {T : Clause (GroundTerm sig)}

theorem resolve_lift (w : EqResLift ord θ C T) :
    ∃ B ∈ unary ord C, ∃ ν, NClause.ground ν B = T := by
  obtain ⟨R,mem,rest⟩ := select w.main_reorient
  obtain ⟨m,ν,sol,pass,factors⟩ := solve_at w.principal w.conditions
    (eqResConditions_coStable ord _ _) w.factors
  let chosen := weakTail ord w.L m R
  have ok : eqResConditions ord w.L chosen m :=
    ⟨pass.1,accepts (weak ord w.L m) rest pass.2⟩
  refine ⟨chosen.subst m,List.mem_append_left _ (List.mem_filterMap.mpr ?_),ν,?_⟩
  · exact ⟨(w.L,R),mem,by simp [resolve,unifyTotalStructural_eq_unifyTotal,sol,show eqResConditions ord w.L
      (weakTail ord w.L m R) m from ok,chosen]⟩
  rw [NClause.ground_subst,factors]
  exact ((weak_reorients ord w.L m R).ground θ).trans
    ((rest.ground θ).symm.trans w.conclusion)

theorem factor_lift (w : EqFactLift ord θ C T) :
    ∃ B ∈ unary ord C, ∃ ν, NClause.ground ν B = T := by
  obtain ⟨U,first,tail⟩ := select w.main_reorient
  obtain ⟨R,second,rest⟩ := select tail
  obtain ⟨m,ν,sol,pass,factors⟩ := solve_at w.principal w.conditions
    (eqFactConditions_coStable ord _ _ _) w.factors
  let chosen := weakTail ord w.L m R
  have ok : eqFactConditions ord w.L w.L' chosen m := by
    refine ⟨pass.1,pass.2.1,pass.2.2.1,?_⟩
    intro M h
    rcases List.mem_cons.mp h with rfl|e
    · exact pass.2.2.2 _ List.mem_cons_self
    exact accepts (weak ord w.L m) rest
      (fun a ha => pass.2.2.2 a (List.mem_cons_of_mem _ ha)) M e
  refine ⟨(eqFactConclusion w.L w.L' chosen).subst m,
    List.mem_append_right _ (List.mem_filterMap.mpr ?_),ν,?_⟩
  · exact ⟨(w.L,w.L',R),mem_pairs.mpr ⟨U,first,second⟩,
      by simp [factor,unifyTotalStructural_eq_unifyTotal,sol,show eqFactConditions ord w.L w.L'
        (weakTail ord w.L m R) m from ok,chosen]⟩
  have eq : NClause.ground θ chosen = NClause.ground θ w.C' :=
    ((weak_reorients ord w.L m R).ground θ).trans (rest.ground θ).symm
  rw [NClause.ground_subst,factors]
  refine Eq.trans ?_ w.conclusion
  simp only [eqFactConclusion,NClause.ground_cons,eq]

theorem overlap_lift (w : SupLift ord θ D C T) :
    ∃ B ∈ binary ord D C, ∃ ν, NClause.ground ν B = T := by
  obtain ⟨DR,side,dr⟩ := select w.side_reorient
  obtain ⟨CR,main,cr⟩ := select w.main_reorient
  obtain ⟨c,site,fill⟩ := located w.c w.u
  rw [← w.at_position] at site
  obtain ⟨m,ν,sol,pass,factors⟩ := solve_at w.principal w.conditions
    (supConditions_coStable ord _ _ _ _ _ _) w.factors
  let S := posLit w.l w.r
  let DS := strictTail ord S m DR
  let CS := mainTail ord w.L m CR
  obtain ⟨nv,left,right,sd,neg,pos⟩ := pass
  have main_ok : ∀ M ∈ CS, mainTest ord w.L m M := by
    refine accepts (mainTest ord w.L m) cr ?_
    cases e : w.L.negative
    · simpa only [mainTest,strict,e,Bool.false_eq_true,↓reduceIte] using (pos e).1
    simpa only [mainTest,weak,e,↓reduceIte] using neg e
  have ok : supConditions ord w.u w.l w.r DS w.L CS m := by
    refine ⟨nv,left,right,accepts (strict ord S m) dr sd,?_,?_⟩
    · intro e
      simpa only [mainTest,weak,e,↓reduceIte] using main_ok
    intro e
    exact ⟨by simpa only [mainTest,strict,e,Bool.false_eq_true,↓reduceIte] using main_ok,(pos e).2⟩
  refine ⟨(supConclusion c w.r DS w.L CS).subst m,?_,ν,?_⟩
  · refine List.mem_flatMap.mpr ⟨(_,DR),side,List.mem_flatMap.mpr
      ⟨(_,CR),main,List.mem_filterMap.mpr ⟨(c,w.u),site,?_⟩⟩⟩
    simp only [overlap,unifyTotalStructural_eq_unifyTotal,posLit,Bool.false_eq_true,↓reduceIte,sol]
    change (if supConditions ord w.u w.l w.r DS w.L CS m then _ else _) = _
    rw [ite_eq_left ok]
    rfl
  have de : NClause.ground θ DS = NClause.ground θ w.D' :=
    ((strict_reorients ord S m DR).ground θ).trans (dr.ground θ).symm
  have ce : NClause.ground θ CS = NClause.ground θ w.C' :=
    ((main_reorients ord w.L m CR).ground θ).trans (cr.ground θ).symm
  rw [NClause.ground_subst,factors]
  refine Eq.trans ?_ w.conclusion
  simp only [supConclusion,NClause.ground_cons,NClause.ground_append,fill,de,ce]

end Coverage

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda
