module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCheck
public import Mettapedia.GSLT.Compilation.Correctness.VisitAnnotations

/-!
# Exact images of typed proofs

Given an operation interpretation, a rule index map and a proposed
receiving judgment, compute the unique possible unannotated proof.
The typed images of that proof can still be many. Both sets of
annotations have to survive replay at their respective declarations.
No global property of the interpretation is assumed.

This is a criterion for one proof. A successful instance does not
by itself make the proposed map a morphism of theories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages (Stage)
open Control.OperatorTemplates (Action term)
open ContextualReduction (Judgment)

variable {A B : Stage} (f : Action) (index : Nat → Nat) (p : A.Visit)
  (j : Judgment) (q : B.Visit)

def sends :=
  p.observed ∧ q.observed ∧ Carries f index p.proof q.proof ∧
  q.question = j ∧ q.before = term f p.before ∧ q.after = term f p.after

variable (B)

def images (n : Nat) : List B.Visit :=
  if p.verify n then
    match receive f index B.definition B.provider p.before p.proof p.after with
    | none => []
    | some d => B.recover j (term f p.before) d (term f p.after) n
  else []

variable {B}

theorem image {n : Nat} (hit : q ∈ images B f index p j n) : sends f index p j q := by
  unfold images at hit
  split at hit
  · rename_i ok
    split at hit
    · contradiction
    · rename_i d hd
      obtain ⟨pick,start,proved,last,valid⟩ := B.recovered _ _ _ _ _ q hit
      subst d
      have how := (receive_iff ..).mp hd
      exact ⟨ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ ok,valid,how.1,pick,start,last⟩
  · contradiction

theorem annotated (ok : sends f index p j q) : ∃ k, ∀ n ≥ k, q ∈ images B f index p j n := by
  obtain ⟨start,finish,how,pick,x,y⟩ := ok
  obtain ⟨s,one⟩ := p.eventually start
  have fires : StepValid B.provider B.definition q.before q.proof q.after := by
    obtain ⟨tr,_⟩ := finish
    exact tr.valid (fun _ => rfl)
  rw [x,y] at fires
  have seen := (receive_iff ..).mpr ⟨how,fires⟩
  obtain ⟨t,two⟩ := B.supplied j (term f p.before) q.proof (term f p.after) q
    ⟨pick,x,rfl,y,finish⟩
  refine ⟨max s t,fun n le => ?_⟩
  rw [images,ite_eq_left (one _ (le_trans (le_max_left ..) le)),seen]
  exact two n (le_trans (le_max_right ..) le)

variable (B)

def alternatives : FormationOptions (sends (B := B) f index p j) :=
  ⟨images B f index p j,fun _ {_} => image _ _ _ _ _,fun {_} => annotated _ _ _ _ _⟩

theorem simultaneous {I : Type*} [Finite I]
    (source : I → A.Visit) (asked : I → Judgment) (target : I → B.Visit) :
    (∀ i, sends f index (source i) (asked i) (target i)) ↔
      ∃ k, ∀ n ≥ k, A.Offered n A.result ∧ B.Offered n B.result ∧
        ∀ i, target i ∈ images B f index (source i) (asked i) n := by
  constructor
  · intro yes
    obtain ⟨m,left⟩ := (A.joint source).mp (fun i => (yes i).1)
    obtain ⟨n,right⟩ := (B.joint target).mp (fun i => (yes i).2.1)
    let _ := Fintype.ofFinite I
    choose bounds enough using fun i => annotated _ _ _ _ _ (yes i)
    refine ⟨max (max m n) (Finset.univ.sup bounds),fun d le =>
      ⟨(left d (by omega)).1,(right d (by omega)).1,fun i => enough i d ?_⟩⟩
    exact le_trans (Finset.le_sup (f := bounds) (Finset.mem_univ _))
      (le_trans (le_max_right ..) le)
  · rintro ⟨k,ready⟩ i
    exact image _ _ _ _ _ ((ready k le_rfl).2.2 i)

#print axioms alternatives
#print axioms simultaneous

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback
