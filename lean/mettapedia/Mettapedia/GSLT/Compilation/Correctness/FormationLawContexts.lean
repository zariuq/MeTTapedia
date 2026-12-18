module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawReplay

/-!
# Following a chosen premise through a formation receipt
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

namespace Replay

open Judgments.Meaning (Model Assign signature weakening Leaf names slots leavesList readCall)
open InferenceSearch (Goal Tests)

variable {M : Model} [DecidableEq M.Val] {test : Tests M}
  {ds : List Declaration} {rs : List Inference} {q : Goal M ds}
  {i n : Nat} {a : Assign M.Val} {cs : List (Receipt M)} {r : Inference}

theorem conclusion (accepted : verify test ds rs (.rule i a n cs) q)
    (position : rs[i]? = some r) :
    readCall M ds [] a r.conclusion = some q.concl := by
  obtain ⟨h,u,rfl,_⟩ := entered accepted
  rw [List.getElem?_eq_getElem h] at position
  cases position
  exact u.concl

theorem ordered {qs : List (Goal M ds)}
    (ok : sequence test ds rs cs qs) :
    List.Forall₂ (fun c q => verify test ds rs c q = true) cs qs := by
  induction cs generalizing qs with
  | nil => cases qs <;> simp [sequence] at ok ⊢
  | cons c cs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [sequence] at ok
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons first (ih rest)

/-- Follow a specific premise of the checked receipt, without replacing
the child by some other proof of the same question. -/
theorem linked {l : Leaf} {k : Nat} {c : Receipt M}
    (accepted : verify test ds rs (.rule i a n cs) q)
    (position : rs[i]? = some r)
    (slot : (slots r)[k]? = some l) (child : cs[k]? = some c) :
    ∃ z : Goal M ds, verify test ds rs c z ∧
      readCall M ds (names l.scope) a l.call = some z.concl := by
  obtain ⟨hi,u,checked,kids⟩ := selected accepted
  have assign : u.assign = a := by
    unfold InferenceSearch.check at checked
    dsimp only at checked
    split at checked
    · cases checked
      rfl
    · contradiction
  rw [List.getElem?_eq_getElem hi] at position
  cases position
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp slot
  obtain ⟨hc,rfl⟩ := List.getElem?_eq_some_iff.mp child
  let ps := fun j : Fin (slots rs[i]).length =>
    TelescopeCalls.atPort (S := signature M ds rs) weakening q ⟨i,hi⟩ u j
  have listed : sequence test ds rs cs (List.ofFn ps) := kids
  have valid := (ordered listed).get hc (by simpa only [List.length_ofFn] using hk)
  rw [List.get_ofFn] at valid
  refine ⟨_,valid,?_⟩
  rw [← assign]
  exact Option.some_get _ |>.symm

variable {p : Program} {law : Record} {q : Goal M p.declarations}

def guardCount (r : Record) := (leavesList [] [] r.guards).length

theorem left_slot (r : Record) :
    (slots r.inference)[guardCount r]? = some ⟨[],[],r.call r.rule.left r.rule.left⟩ := by
  rw [slots,Record.inference,leaf_at_end,guardCount,List.getElem?_append_right le_rfl]
  simp

theorem right_slot (r : Record) :
    (slots r.inference)[guardCount r + 1]? = some ⟨[],[],r.call r.rule.right r.rule.right⟩ := by
  rw [slots,Record.inference,leaf_at_end,guardCount,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- Both original child receipts prove the required diagonals.
The common index tuple is read back from the requested conclusion. -/
theorem exact_children {x y : M.Val} {is : List M.Val} {first last : Receipt M}
    (accepted : verify test p.declarations p.inferences (.rule i a n cs) q)
    (included : law ∈ p.conversions) (position : p.inferences[i]? = some law.inference)
    (args : q.concl.2 = x :: y :: is)
    (lhs : cs[guardCount law]? = some first)
    (rhs : cs[guardCount law + 1]? = some last) :
    ∃ l r : Goal M p.declarations,
      verify test p.declarations p.inferences first l ∧
      verify test p.declarations p.inferences last r ∧
      l.concl = (q.concl.1,x :: x :: is) ∧ r.concl = (q.concl.1,y :: y :: is) := by
  obtain ⟨_,v,w,js,shape,_,askLeft,askRight⟩ :=
    diagonals included (conclusion accepted position)
  obtain ⟨rfl,same⟩ := List.cons.inj (args.symm.trans shape)
  obtain ⟨rfl,rfl⟩ := List.cons.inj same
  obtain ⟨l,okL,cL⟩ := linked accepted position (left_slot law) lhs
  obtain ⟨r,okR,cR⟩ := linked accepted position (right_slot law) rhs
  exact ⟨l,r,okL,okR,Option.some.inj (cL.symm.trans askLeft),
    Option.some.inj (cR.symm.trans askRight)⟩

#print axioms linked
#print axioms exact_children

end Replay

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
