module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionScripts

/-!
# Transport of a selected inference and both diagonal receipts
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Assign)
open DirectedEventually (Eventually)
open Replay (guardCount)

namespace Stage

variable (P : Stage)

def number (i : Fin P.promoted.length) := P.original.length + i.val

theorem at_number (i : Fin P.promoted.length) :
    P.rules[P.number i]? = some (P.promoted.get i).inference := by
  change (P.original ++ P.promoted.map Record.inference)[P.original.length + i.val]? = _
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

/-- An authored visit and its entire validated inference scheme at the
specified ordinal. Repeated declaration names do not identify sites. -/
def Compiled (i : Nat) (r : Record) :=
  (∃ row ∈ P.program.rows, row.result = some r ∧
    Issued P.program.input.proof P.program.input.family row.visit r) ∧
  ∃ k : FamilyFormation.Site P.program.signature, k.position.val = i ∧
    JudgmentFormation.inference (ParametricDecode.heads P.program.typed.context.families)
      r.inference = .ok (P.program.signature.rules.get k.position)

theorem compiled {i : Nat} {r : Record} (included : r ∈ P.promoted)
    (position : P.rules[i]? = some r.inference) : P.Compiled i r := by
  obtain ⟨bound,index⟩ := List.getElem?_eq_some_iff.mp position
  obtain ⟨k,location,chosen⟩ := P.program.at_original P.literal ⟨i,bound⟩
  have found : P.program.inferences.get ⟨i,bound⟩ = r.inference := index
  rw [found] at chosen
  exact ⟨P.program.generated included,k,location,chosen⟩

end Stage

theorem guard_count (s : LanguageDefSymbolMap) (i : Nat → Nat) (r : Record) :
    guardCount (law s i r) = guardCount r := by
  have ordered := all s [] [] r.guards
  change (Judgments.Meaning.leavesList [] [] (r.guards.map (premise s))).length = _
  exact (congrArg List.length ordered).trans (List.length_map _)

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q)

/-- The target position comes from the chosen map. The ordered guards,
both endpoints and every index are the structural image of this very
record. Both compiled schemes are rooted at their own source visits. -/
theorem compiled_at (i : Fin P.promoted.length) :
    let r := P.promoted.get i
    P.Compiled (P.number i) r ∧
    ∃ j : Fin Q.promoted.length,
      f.index (P.number i) = Q.number j ∧
      Q.promoted.get j = law f.symbols f.address r ∧
      Q.Compiled (f.index (P.number i)) (law f.symbols f.address r) := by
  obtain ⟨j,atJ,moved⟩ := f.promoted i
  refine ⟨P.compiled (List.get_mem _ i) (P.at_number i),j,atJ,moved,?_⟩
  apply Q.compiled
  · rw [← moved]
    exact List.get_mem _ j
  · rw [law_inference]
    exact f.rule (P.at_number i)

theorem included {r : Record} (member : r ∈ P.promoted) :
    law f.symbols f.address r ∈ Q.promoted := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
  obtain ⟨j,_,eq⟩ := f.promoted i
  rw [← eq]
  exact List.get_mem _ j

/-- A receipt accepted at a promoted rule sends its two original
diagonal subproofs to the corresponding ports. The target requests
share the same pointwise image of the caller's index tuple. -/
theorem diagonals (i : Fin P.promoted.length) {q : P.goal}
    {a : Assign Pattern} {n : Nat} {cs : List P.receipt}
    {x y : Pattern} {is : List Pattern} {l r : P.receipt}
    (seen : P.replay (.rule (P.number i) a n cs) q)
    (permit : f.enabled (.rule (P.number i) a n cs))
    (args : q.concl.2 = x :: y :: is)
    (lhs : cs[guardCount (P.promoted.get i)]? = some l)
    (rhs : cs[guardCount (P.promoted.get i) + 1]? = some r) :
    Eventually fun m =>
      Q.replay (.rule (f.index (P.number i)) (assignment f.symbols a) m
        (cs.map (f.forward m))) (f.goal q) ∧
      ∃ L R : Q.goal, Q.replay (f.forward m l) L ∧ Q.replay (f.forward m r) R ∧
        L.concl = (f.head q.concl.1,f.term x :: f.term x :: is.map f.term) ∧
        R.concl = (f.head q.concl.1,f.term y :: f.term y :: is.map f.term) := by
  apply (f.replay_image seen permit).mono
  intro m moved
  erw [forward] at moved
  have position := f.rule (P.at_number i)
  rw [← law_inference f.symbols f.address] at position
  refine ⟨moved,?_⟩
  refine Replay.exact_children (p := Q.program) (q := f.goal q) (test := Q.tests)
    (x := f.term x) (y := f.term y) (is := is.map f.term)
    moved (f.included (List.get_mem P.promoted i)) position ?_ ?_ ?_
  · change q.concl.2.map f.term = _
    erw [args,List.map_cons,List.map_cons]
    rfl
  · erw [guard_count,List.getElem?_map,lhs]; rfl
  · erw [guard_count,List.getElem?_map,rhs]; rfl

#print axioms compiled_at
#print axioms diagonals

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
