module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionInstanceCoverage

/-!
# Generating a batch of guarded firings

Retain the equation and the uninstantiated conclusion until the
corresponding firing is checked. Projecting the result to child clauses
recovers the exact list used by search, including repeated occurrences.
The unification problem is local to one inference, not a global assignment
to the variables of a universally quantified input clause.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda

open Mettapedia.Logic.LP
open Resolution (A)
open Focus
open FirstOrderRewriting (Context)

variable {sig : LPSignature}

/-- An inference instruction, with its distinguished literals and,
for superposition, the chosen context. The separate occurrence labels
at execution name the stored clauses, not the standardized copies. -/
inductive Instruction (sig : LPSignature)
  | resolution (L : NLit sig) (rest : NClause sig)
  | factoring (L K : NLit sig) (rest : NClause sig)
  | superpose (S L : NLit sig) (D C : NClause sig) (z : Context sig) (u : Term sig)

def singles (C : NClause sig) : List (Instruction sig) :=
  (single C).map (fun p => .resolution p.1 p.2) ++
  (pairs C).map (fun p => .factoring p.1 p.2.1 p.2.2)

def doubles (D C : NClause sig) : List (Instruction sig) :=
  (single D).flatMap fun s => (single C).flatMap fun m =>
    (spots m.1.lhs).map fun spot => .superpose s.1 m.1 s.2 m.2 spot.1 spot.2

namespace Instruction

def equation : Instruction sig → Term sig × Term sig
  | .resolution l _ => (l.lhs,l.rhs)
  | .factoring l k _ => (l.lhs,k.lhs)
  | .superpose s _ _ _ _ u => (s.lhs,u)

variable [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]

def written (μ : Subst sig) : Instruction sig → NClause sig
  | .resolution l r => weakTail ord l μ r
  | .factoring l k r => eqFactConclusion l k (weakTail ord l μ r)
  | .superpose s l d c z _ =>
      supConclusion z s.rhs (strictTail ord s μ d) l (mainTail ord l μ c)

/-- The tail orientation is frozen at the principal answer. The
resulting predicate still has a separate substitution argument. -/
def guard (μ : Subst sig) : Instruction sig → Subst sig → Prop
  | .resolution l r => eqResConditions ord l (weakTail ord l μ r)
  | .factoring l k r => eqFactConditions ord l k (weakTail ord l μ r)
  | .superpose s l d c _ u =>
      supConditions ord u s.lhs s.rhs (strictTail ord s μ d) l (mainTail ord l μ c)

omit [DecidableRel ord.gt] in
theorem co_stable (μ : Subst sig) (i : Instruction sig) :
    CoStable (A sig) (guard ord μ i) := by
  cases i with
  | resolution => exact eqResConditions_coStable ord _ _
  | factoring => exact eqFactConditions_coStable ord _ _ _
  | superpose => exact supConditions_coStable ord _ _ _ _ _ _

attribute [local instance] resD factD supD

instance guardD (μ : Subst sig) (i : Instruction sig) : Decidable (guard ord μ i μ) := by
  cases i <;> unfold guard <;> infer_instance

def positive : Instruction sig → Bool
  | .superpose s _ _ _ _ _ => !s.negative
  | _ => true

structure Checked (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt] where
  focus : Instruction sig
  μ : Subst sig
  principal : (A sig).Principal [focus.equation] μ
  positiveSide : focus.positive = true
  passes : guard ord μ focus μ

def check (i : Instruction sig) : Option (Checked ord) :=
  if p : i.positive then
    match h : unifyTotalStructural [i.equation] with
    | none => none
    | some μ =>
      if g : guard ord μ i μ then
        some ⟨i,μ,FirstOrder.accepted_principal _ _ (by rwa [unifyTotalStructural_eq_unifyTotal] at h),
          p,g⟩
      else none
  else none

variable {ord} in
def Checked.child (b : Checked ord) := (written ord b.μ b.focus).subst b.μ

end Instruction

open Instruction

variable [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]

def batch (offers : List (Instruction sig)) := offers.filterMap (check ord)

theorem project (i : Instruction sig) :
    (check ord i).map Checked.child =
    (if i.positive then do
      let μ ← unifyTotalStructural [i.equation]
      if Instruction.guard ord μ i μ then some ((written ord μ i).subst μ) else none
     else none) := by
  unfold check
  split
  · split
    next h => simp [h]
    next μ h =>
      split
      · next g => simp [h,g,Checked.child]
      · next g => simp [h,g]
  · simp_all

theorem unary_projection (c : NClause sig) :
    (batch ord (singles c)).map Checked.child = unary ord c := by
  rw [batch,List.map_filterMap]
  simp only [singles,List.filterMap_append,List.filterMap_map,
    Function.comp_def,project,positive,equation,Instruction.guard,written,↓reduceIte,
    unary,resolve,factor]

theorem overlap_projection (S L : NLit sig) (D C : NClause sig)
    (z : Context sig) (u : Term sig) :
    (check ord (.superpose S L D C z u)).map Checked.child = overlap ord S L D C z u := by
  rw [project]
  cases e : S.negative <;>
    simp only [positive,e,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      equation,Instruction.guard,written,overlap]

theorem binary_projection (d c : NClause sig) :
    (batch ord (doubles d c)).map Checked.child = binary ord d c := by
  rw [batch,List.map_filterMap]
  simp only [doubles,List.filterMap_flatMap,List.filterMap_map,
    Function.comp_def,overlap_projection,binary]

variable {ord} {c d : NClause sig} {b : Checked ord}

theorem belongs {xs : List (Instruction sig)} (h : b ∈ batch ord xs) : b.focus ∈ xs := by
  obtain ⟨i,m,e⟩ := List.mem_filterMap.mp h
  unfold check at e
  split at e
  · split at e
    · contradiction
    split at e
    · cases e; exact m
    contradiction
  contradiction

/-- Soundness keeps this instruction's very substitution, not just
some other derivation of the projected child. -/
theorem unary_valid (h : b ∈ batch ord (singles c)) :
    ∃ B, Reorient B c ∧ NInference ord none B b.μ b.child := by
  have src := belongs h
  clear h
  obtain ⟨i,μ,principal,_,ok⟩ := b
  change i ∈ singles c at src
  rcases List.mem_append.mp src with res|fact
  · obtain ⟨⟨L,R⟩,mem,rfl⟩ := List.mem_map.mp res
    exact ⟨_,present mem (weak_reorients ord L μ R),.eqRes _ _ _ principal ok⟩
  obtain ⟨⟨L,K,R⟩,mem,rfl⟩ := List.mem_map.mp fact
  obtain ⟨_,head,second⟩ := mem_pairs.mp mem
  exact ⟨_,present head (present second (weak_reorients ord L μ R)),.eqFact _ _ _ _ principal ok⟩

theorem binary_valid (h : b ∈ batch ord (doubles d c)) :
    ∃ D C, Reorient D d ∧ Reorient C c ∧ NInference ord (some D) C b.μ b.child := by
  have src := belongs h
  clear h
  obtain ⟨i,μ,principal,pos,ok⟩ := b
  change i ∈ doubles d c at src
  obtain ⟨⟨⟨negative,l,r⟩,DR⟩,ds,rest⟩ := List.mem_flatMap.mp src
  obtain ⟨⟨L,CR⟩,cs,m⟩ := List.mem_flatMap.mp rest
  obtain ⟨⟨z,u⟩,hit,rfl⟩ := List.mem_map.mp m
  have atPos : L.lhs = z.fill u := filled _ hit
  cases negative
  · exact ⟨_,_,present ds (strict_reorients ord _ μ DR),
      present cs (main_reorients ord L μ CR),
      .sup _ _ _ _ _ _ _ _ atPos principal ok⟩
  contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda
