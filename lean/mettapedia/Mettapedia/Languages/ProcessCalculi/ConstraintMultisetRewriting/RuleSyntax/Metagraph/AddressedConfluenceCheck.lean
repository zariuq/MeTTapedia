module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCriticalPairs

/-! # A decision procedure for the finite rank-decreasing literal fragment
Rank is additive across children. The checker returns "unranked" separately
from a genuine nonjoinable fork. On the ranked fragment, a passing result
is equivalent to confluence on every finite input, not just on the finite
catalogue tested. Neither firing histories nor their costs are identified. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedConfluenceCheck
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open Mettapedia.Logic.Relation (Confluent confluent_of_accessible_forks)
open AddressedCriticalPairs RulePositions Relation
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

structure Weights where
  atom : BinString → Nat
  link : BinString → Nat

def rank (w : Weights) : Tree → Nat
  | .leaf n => w.atom n
  | .node tag xs => w.link tag + (xs.map (rank w)).sum

def ranked (w : Weights) (rs : List AddressedCriticalPairs.Rule) := rs.all fun r => decide (rank w r.2 < rank w r.1)

private theorem component (w : Weights) (xs : List Tree) (i : Nat) (a b : Tree)
    (get : xs[i]? = some a) (lt : rank w b < rank w a) :
    ((xs.set i b).map (rank w)).sum < (xs.map (rank w)).sum := by
  induction xs generalizing i with
  | nil => simp at get
  | cons x xs ih =>
    cases i with
    | zero => cases get; simpa using lt
    | succ i => simpa using ih i get

theorem falls {mu : Map} {w : Weights} {rs : List AddressedCriticalPairs.Rule} (ok : ranked w rs = true)
    {s t : Tree} (h : AddressedCriticalPairs.Step mu rs s t) : rank w t < rank w s := by
  obtain ⟨_,h⟩ := h
  induction h with
  | root mem => exact of_decide_eq_true ((List.all_eq_true.mp ok) _ mem)
  | child get _ _ ih => simpa [rank] using component w _ _ _ _ get ih

def reach (mu : Map) (rs : List AddressedCriticalPairs.Rule) : Nat → Tree → List Tree
  | 0,s => [s]
  | n+1,s => s :: (next mu rs s).flatMap (reach mu rs n)

theorem reach_sound {mu : Map} {rs : List AddressedCriticalPairs.Rule} {n : Nat} {s t : Tree} (h : t ∈ reach mu rs n s) :
    ReflTransGen (AddressedCriticalPairs.Step mu rs) s t := by
  induction n generalizing s with
  | zero => obtain rfl := List.mem_singleton.mp h; exact .refl
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact .refl
    · obtain ⟨u,nx,tail⟩ := List.mem_flatMap.mp hm
      exact .head ((next_exact ..).mp nx) (ih tail)

theorem reach_complete {mu : Map} {rs : List AddressedCriticalPairs.Rule} {w : Weights} (ok : ranked w rs = true)
    (n : Nat) {s t : Tree} (bound : rank w s ≤ n) (h : ReflTransGen (AddressedCriticalPairs.Step mu rs) s t) : t ∈ reach mu rs n s := by
  induction n generalizing s with
  | zero =>
    rcases h.cases_head with rfl|⟨u,step,_⟩
    · exact .head _
    · have lt := falls ok step; omega
  | succ n ih =>
    rcases h.cases_head with rfl|⟨u,step,tail⟩
    · exact .head _
    · have lt := falls ok step
      exact .tail _ (List.mem_flatMap.mpr ⟨u,(next_exact ..).mpr step,ih (by omega) tail⟩)

def meet (mu : Map) (w : Weights) (rs : List AddressedCriticalPairs.Rule) (a b : Tree) :=
  (reach mu rs (rank w a) a).any fun t => decide (t ∈ reach mu rs (rank w b) b)

theorem meet_exact {mu : Map} {w : Weights} {rs : List AddressedCriticalPairs.Rule} (ok : ranked w rs = true) (a b : Tree) :
    meet mu w rs a b = true ↔ Together mu rs a b := by
  simp only [meet,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨t,l,r⟩ => ⟨t,reach_sound l,reach_sound r⟩,
    fun ⟨t,l,r⟩ => ⟨t,reach_complete ok _ (Nat.le_refl _) l,reach_complete ok _ (Nat.le_refl _) r⟩⟩

structure Peak where
  outer : AddressedCriticalPairs.Rule
  path : Path
  inner : AddressedCriticalPairs.Rule
  afterInner : Tree
  deriving Repr, DecidableEq

def peaks (mu : Map) (rs : List AddressedCriticalPairs.Rule) : List Peak :=
  rs.flatMap fun r => (choices mu rs r.1).map (fun c => ⟨r,c.1,c.2.1,c.2.2⟩)

theorem peaks_exact (mu : Map) (rs : List AddressedCriticalPairs.Rule) (r : AddressedCriticalPairs.Rule) (p : Path) (inner : AddressedCriticalPairs.Rule) (after : Tree) :
    Peak.mk r p inner after ∈ peaks mu rs ↔ r ∈ rs ∧ (p,inner,after) ∈ choices mu rs r.1 := by
  constructor
  · intro hm
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨q,j,v⟩,hj,e⟩ := List.mem_map.mp h
    cases e; exact ⟨hs,hj⟩
  · rintro ⟨mem,found⟩
    exact List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr ⟨(p,inner,after),found,rfl⟩⟩

inductive Verdict where
  | unranked
  | confluent
  | conflict (witness : Peak)
  deriving Repr, DecidableEq

def diagnose (mu : Map) (w : Weights) (rs : List AddressedCriticalPairs.Rule) : Verdict :=
  if ranked w rs then
    match (peaks mu rs).find? (fun p => !(meet mu w rs p.outer.2 p.afterInner)) with
    | none => .confluent
    | some overlap => .conflict overlap
  else .unranked

theorem unranked_exact (mu : Map) (w : Weights) (rs : List AddressedCriticalPairs.Rule) :
    diagnose mu w rs = .unranked ↔ ranked w rs = false := by
  unfold diagnose; split <;> simp_all; split <;> simp

theorem confluent_exact (mu : Map) (w : Weights) (rs : List AddressedCriticalPairs.Rule) :
    diagnose mu w rs = .confluent ↔ ranked w rs = true ∧ Confluent (AddressedCriticalPairs.Step mu rs) := by
  by_cases ok : ranked w rs = true
  · simp only [diagnose,ok,ite_true,true_and]
    cases hit : (peaks mu rs).find? (fun p => !(meet mu w rs p.outer.2 p.afterInner)) with
    | none =>
      simp only [true_iff]
      apply confluent_of_accessible_forks
      · intro s; exact (Subrelation.wf (fun h => falls ok h) (measure (rank w)).wf).apply s
      · rintro s x y ⟨p,l⟩ ⟨q,r⟩
        apply local_of_critical _ l r
        intro u hu b hb
        obtain ⟨⟨ix,v,result⟩,found,rfl⟩ := List.mem_map.mp hb
        have safe := List.find?_eq_none.mp hit ⟨u,ix,v,result⟩ ((peaks_exact ..).mpr ⟨hu,found⟩)
        apply (meet_exact ok ..).mp; simpa using safe
    | some peak =>
      simp only [reduceCtorEq,false_iff]
      intro conf
      obtain ⟨r,p,v,n⟩ := peak
      have ⟨mem,found⟩ := (peaks_exact ..).mp (List.mem_of_find?_eq_some hit)
      have join := conf r.1 r.2 n (.single ⟨[],.root mem⟩) (.single ((next_exact ..).mp
        (List.mem_map.mpr ⟨(p,v,n),found,rfl⟩)))
      have fail := List.find?_some hit
      simp [(meet_exact ok ..).mpr join] at fail
  · simp [diagnose,ok]

theorem conflict_exact_evidence {mu : Map} {w : Weights} {rs : List AddressedCriticalPairs.Rule} {p : Peak}
    (result : diagnose mu w rs = .conflict p) :
    ranked w rs = true ∧ p.outer ∈ rs ∧ p.inner ∈ rs ∧
    probe (replacementMap mu) p.outer.1 p.path = some p.inner.1 ∧ Edit p.outer.1 p.path p.inner.2 p.afterInner ∧
    ¬ Together mu rs p.outer.2 p.afterInner := by
  unfold diagnose at result
  split at result
  · rename_i ok
    split at result
    · contradiction
    · rename_i witness found
      cases result
      obtain ⟨r,path,v,t⟩ := p
      obtain ⟨mem,at_⟩ := (peaks_exact ..).mp (List.mem_of_find?_eq_some found)
      obtain ⟨inside,look,edit⟩ := (choices_exact ..).mp at_
      exact ⟨ok,mem,inside,look,edit,fun joined => by
        have fail := List.find?_some found
        simp [(meet_exact ok ..).mpr joined] at fail⟩
  · contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedConfluenceCheck
