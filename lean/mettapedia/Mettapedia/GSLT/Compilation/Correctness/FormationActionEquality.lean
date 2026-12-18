module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionFunctor

/-!
# Exact comparison of normalized scoped proof receipts
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

namespace Certified

open Judgments.Meaning (Assign Leaf)
open Patterns.Closed (Proposal values issue_checked)

variable {P Q : Stage}

/-- Every assignment is empty off the formal domain of its own
inference. Arbitrary functions on names need not have this property. -/
inductive FiniteAt (P : Stage) : P.receipt → Prop where
  | localAt (i) : FiniteAt P (.localAt i)
  | rule {i a n cs r}
      (selected : P.rules[i]? = some r)
      (outside : ∀ x, x ∉ r.context.map Prod.fst → a x = none)
      (below : ∀ c ∈ cs, FiniteAt P c) :
      FiniteAt P (.rule i a n cs)

def Supported (x : Certified P) := FiniteAt P x.proof

private theorem off (r : Inference) (xs : List Pattern) (x : String)
    (missing : x ∉ r.context.map Prod.fst) : values r xs x = none := by
  unfold values
  have empty : ((r.context.zip xs).find? fun pair => pair.1.1 == x) = none := by
    apply List.find?_eq_none.mpr
    intro b mem eq
    exact missing (List.mem_map.mpr ⟨b.1,(List.of_mem_zip mem).1,beq_iff_eq.mp eq⟩)
  rw [empty]
  rfl

mutual
theorem issued {Γ : List TypeExpr} {n : Nat} {s : Proposal} {c : P.receipt}
    (built : Patterns.Closed.issue P.program .empty n Γ s = some c) : FiniteAt P c := by
  cases s with
  | hyp => cases built; exact .localAt _
  | unresolved => contradiction
  | apply i xs ss =>
    rw [Patterns.Closed.issue] at built
    obtain ⟨r,selected,rest⟩ := Option.bind_eq_some_iff.mp built
    simp only [bind,pure,Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,_,_,_,_,_,children,eq⟩ := rest
    cases eq
    exact .rule selected (off r xs) (issued_list children)
termination_by sizeOf s

theorem issued_list {Γ : List TypeExpr} {n : Nat} {ss : List Proposal} {ls : List Leaf}
    {cs : List P.receipt} (built : Patterns.Closed.issueList P.program .empty n Γ ss ls = some cs) :
    ∀ c ∈ cs, FiniteAt P c := by
  cases ss with
  | nil => cases ls <;> cases built; simp
  | cons s ss =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      rw [Patterns.Closed.issueList] at built
      obtain ⟨c,first,rest⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,later,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact List.forall_mem_cons.mpr ⟨issued first,issued_list later⟩
termination_by sizeOf ss
end

theorem FiniteAt.forward (f : Arrow P Q) (n : Nat) {c : P.receipt} (h : FiniteAt P c) :
    FiniteAt Q (f.forward n c) := by
  induction h with
  | localAt => rw [Arrow.forward]; exact .localAt _
  | @rule i a k cs r atI outside _ ih =>
    rw [Arrow.forward]
    refine .rule (f.rule atI) ?_ ?_
    · intro x missing
      have names : (inference f.symbols r).context.map Prod.fst = r.context.map Prod.fst := by
        simp [inference,mapTypeContext,Function.comp_def]
      rw [names] at missing
      unfold assignment
      erw [outside x missing]
      rfl
    · intro t member
      obtain ⟨s,mem,rfl⟩ := List.mem_map.mp member
      exact ih s mem

theorem supported_of_issue {S : Stage} {Γ : List TypeExpr} {q : S.goal} {level : Nat}
    {s : Proposal} {c : S.receipt}
    (built : Patterns.Closed.issue S.program .empty level Γ s = some c)
    (size : q.vars = Γ.length) (valid : S.replay c q) :
    (ofReceipt Γ q c size (issue_checked built) valid).Supported :=
  (issued (P := S) built).forward (Arrow.identity S) 0

theorem Supported.move {f : Arrow P Q} {x : Certified P} {y : Certified Q}
    (hx : x.Supported) (moved : x.move f = some y) : y.Supported := by
  unfold Certified.move at moved
  split at moved <;> try contradiction
  cases moved
  exact FiniteAt.forward f 0 hx

mutual
def sameTree (P : Stage) : P.receipt → P.receipt → Bool
  | .localAt i,.localAt j => i == j
  | .rule i a n cs,.rule j b m ds =>
    i == j && n == m &&
      P.rules[i]?.any (fun r => r.context.all fun v => a v.1 == b v.1) &&
      sameChildren P cs ds
  | _,_ => false
termination_by structural c _ => c

def sameChildren (P : Stage) : List P.receipt → List P.receipt → Bool
  | [],[] => true
  | c :: cs,d :: ds => sameTree P c d && sameChildren P cs ds
  | _,_ => false
termination_by structural cs _ => cs
end

theorem sameTree_iff {c : P.receipt} (hc : FiniteAt P c) {d : P.receipt} (hd : FiniteAt P d) :
    sameTree P c d ↔ c = d := by
  induction hc generalizing d with
  | localAt i => cases hd <;> simp [sameTree]
  | @rule i a n cs r atI outside children ih =>
    cases hd with
    | localAt => simp [sameTree]
    | @rule j b m ds t atJ extra below =>
      have kids : sameChildren P cs ds ↔ cs = ds := by
        induction cs generalizing ds with
        | nil => cases ds <;> simp [sameChildren]
        | cons e es rest =>
          cases ds with
          | nil => simp [sameChildren]
          | cons u us =>
            rw [sameChildren,Bool.and_eq_true_iff,List.cons.injEq]
            exact and_congr (ih e List.mem_cons_self (below u List.mem_cons_self))
              (rest (fun c h => children _ (List.mem_cons_of_mem _ h))
                (fun c h => ih _ (List.mem_cons_of_mem _ h))
                (fun c h => below _ (List.mem_cons_of_mem _ h)))
      rw [sameTree,atI]
      simp only [Bool.and_eq_true,beq_iff_eq,kids]
      constructor
      · rintro ⟨⟨⟨rfl,rfl⟩,fields⟩,rfl⟩
        cases Option.some.inj (atI.symm.trans atJ)
        have eq : a = b := by
          funext x
          by_cases h : x ∈ r.context.map Prod.fst
          · obtain ⟨v,member,rfl⟩ := List.mem_map.mp h
            exact beq_iff_eq.mp (List.all_eq_true.mp fields v member)
          · rw [outside _ h,extra _ h]
        rw [eq]
      · intro same
        cases same
        exact ⟨⟨⟨rfl,rfl⟩,List.all_eq_true.mpr (fun _ _ => beq_iff_eq.mpr rfl)⟩,rfl⟩

def sameGoal (x y : P.goal) : Bool :=
  ((show Nat from x.vars),(show List P.value from x.hyps),(show P.value from x.concl)) ==
  ((show Nat from y.vars),(show List P.value from y.hyps),(show P.value from y.concl))

private theorem goal_iff (x y : P.goal) : sameGoal (P := P) x y ↔ x = y := by
  unfold sameGoal
  rw [beq_iff_eq]
  cases x
  cases y
  constructor
  · intro eq
    obtain ⟨rfl,more⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj more
    rfl
  · intro eq
    cases eq
    rfl

def same (x y : Certified P) : Bool :=
  x.context == y.context && sameGoal (P := P) x.goal y.goal && sameTree P x.proof y.proof

theorem same_iff {x y : Certified P} (hx : x.Supported) (hy : y.Supported) :
    x.same y ↔ x = y := by
  rw [same,Bool.and_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq,goal_iff,sameTree_iff hx hy]
  exact ⟨fun h => ext h.1.1 h.1.2 h.2,by rintro rfl; exact ⟨⟨rfl,rfl⟩,rfl⟩⟩

def imageMatches (f : Arrow P Q) (x : Certified P) (y : Certified Q) :=
  (x.move f).any (·.same y)

theorem imageMatches_iff {f : Arrow P Q} {x : Certified P} {y : Certified Q}
    (hx : x.Supported) (hy : y.Supported) : x.imageMatches f y ↔ x.move f = some y := by
  unfold imageMatches
  cases moved : x.move f with
  | none => simp
  | some z => exact (same_iff (hx.move moved) hy).trans ⟨congrArg some,Option.some.inj⟩

#print axioms supported_of_issue
#print axioms Supported.move
#print axioms same_iff
#print axioms imageMatches_iff

end Certified

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
