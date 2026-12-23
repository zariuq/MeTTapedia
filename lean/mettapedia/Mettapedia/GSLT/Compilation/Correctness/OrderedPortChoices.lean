module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortAlternatives

/-!
# The two legal orders of the generated Pair conversion

Checking the two component rewrites in the reverse order is another
valid derivation of the same receiving equality. Its intermediate
term and its first position differ. The exact ordered certificate
selected by the field compiler excludes that alternative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Converting (Ledger Proof check)
open Native.Copying.Fields (receive)

def rightFirst := Proof.trans (pairTerm d c) (edge [1] d c) (edge [0] d c)
def other : Ledger := [(1,rightFirst),(2,edge [0,0,1] d c),(3,edge [] d c)]

theorem distinct : other ≠ (generated false).drop 1 := by
  rw [exact_proof]
  decide +kernel

abbrev goal := received false
abbrev provider := middle d

def comparison (proofs : Ledger) :=
  check provider receiver.definition 0 goal.proof.ports.equalities proofs

theorem pairs :
    goal.proof.ports.equalities =
      [(blue,blue),(pairTerm d d,pairTerm c c),(field d,field c),(d,c)] := by
  rw [← (Native.Copying.Fields.rebuilt (initial_link false).1).2.1.symm]
  rfl

theorem admitted : comparison (newProof false) := by
  have yes := first_eq false
  simp only [first,receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at yes
  obtain ⟨_,_,_,_,_,_,_,check,rfl⟩ := yes
  have seen := passed check
  simp only [Bool.and_eq_true,Native.Copying.Fields.replay] at seen
  exact seen.2.2

theorem direct_edge :
    (edge [] d c).verify provider receiver.definition (.conv d c) := by
  have h := admitted
  rw [comparison,pairs] at h
  simp [newProof,check] at h
  exact h.2.2

theorem reversed : comparison other := by
  have first := Proof.under_valid
    (DerivedContexts.OneHoleContext.apply "Pair" [d] .hole []) _ direct_edge
  have second := Proof.under_valid
    (DerivedContexts.OneHoleContext.apply "Pair" [] .hole [c]) _ direct_edge
  have yes : rightFirst.verify provider receiver.definition (.conv (pairTerm d d) (pairTerm c c)) :=
    (Proof.trans_iff ..).mpr ⟨first,second⟩
  have old := admitted
  rw [comparison,pairs] at old ⊢
  simp [other,newProof,check] at old ⊢
  exact ⟨yes,old.2⟩

theorem same_record :
    receive (input b) (sites caller.entry) provider (sites receiver.entry)
      many (fun _ => picks.issued) (sourceJob false) question (oldProof false) other 0 =
      some goal := by
  have known := first_eq false
  simp only [first,receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at known ⊢
  obtain ⟨_,hit,u,valid,v,same,_,test,rfl⟩ := known
  have seen := passed test
  simp only [Bool.and_eq_true,Native.Copying.Fields.replay] at seen
  refine ⟨_,hit,u,valid,v,same,(),?_,rfl⟩
  have yes : (Native.Copying.Fields.replay (input b) (sites caller.entry)
      (sourceJob false) (oldProof false) 0 &&
    Native.Copying.Fields.replay provider (sites receiver.entry) goal other 0) := by
    simp only [Bool.and_eq_true,Native.Copying.Fields.replay]
    exact ⟨seen.1,seen.2.1,reversed⟩
  exact ite_eq_left yes

#print axioms distinct
#print axioms reversed
#print axioms same_record

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
