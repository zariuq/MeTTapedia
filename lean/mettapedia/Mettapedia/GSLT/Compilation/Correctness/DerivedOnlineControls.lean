module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineBoxes
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineCost
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTrials
import all Init.Data.List.Sort.Basic

/-!
# Two occurrences and three policies

One added pair makes the service possible. A further pair permits
every receiving alternative to be retained. On the retry language
the two possible cuts survive even with online service.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace TwoBoxes

def unrestrictedSecond : Table Exchange.Box.installed Exchange.Box.installed :=
  (both .body .body,both (.port "x") .body) :: flexible

def testing (t : Table Exchange.Box.installed Exchange.Box.installed) :=
  let (out,k) := Backward.prepare identity t
  (out.isSome,preservesAll identity t,k)

def respond (t : Table Exchange.Box.installed Exchange.Box.installed) (n : Mode) :
    Option (List (List (List String))) :=
  match (Backward.prepare identity t).1 with
  | none => none
  | some u =>
    (u.image (both .body n)).map fun answer : History Exchange.Box.installed =>
      (word answer.block.val).map fun e : Event => e.focus.openings

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

private theorem depth_first (m : Mode) (q : History Exchange.Box.installed) :
    Backward.depth (firstBox m,q) = 1 := rfl

private theorem depth_second (m n : Mode) (q : History Exchange.Box.installed) :
    Backward.depth (both m n,q) = 2 := rfl

private theorem sort_demand : Backward.ordered demand = demand := by
  apply List.mergeSort_of_pairwise
  decide +kernel

private theorem sort_flexible :
    Backward.ordered flexible =
      (firstBox .body,firstBox .body) :: (firstBox .body,firstBox (.port "x")) ::
      (both .body (.port "y"),both .body (.port "y")) :: demand.drop 2 := by
  simp [Backward.ordered,flexible,demand,List.mergeSort,List.MergeSort.Internal.splitInTwo,
    List.splitAt_eq,depth_first,depth_second]

private theorem sort_full :
    Backward.ordered unrestrictedSecond =
      (firstBox .body,firstBox .body) :: (firstBox .body,firstBox (.port "x")) ::
      (both .body .body,both (.port "x") .body) ::
      (both .body (.port "y"),both .body (.port "y")) :: demand.drop 2 := by
  simp [Backward.ordered,unrestrictedSecond,flexible,demand,List.mergeSort,
    List.MergeSort.Internal.splitInTwo,List.splitAt_eq,depth_first,depth_second]

theorem three_cases :
    testing demand = (false,false,28) ∧ testing flexible = (true,false,65) ∧
      testing unrestrictedSecond = (true,true,114) := by
  simp only [testing,Backward.prepare,sort_demand,sort_flexible,sort_full]
  decide +kernel

theorem named :
    respond flexible .body = some [[],[]] ∧
      respond flexible (.port "y") = some [[],[["y"]]] ∧
      respond flexible (.port "z") = none := by
  simp only [respond,Backward.prepare,sort_flexible]
  decide +kernel

/-- A strategy can serve all inputs while losing a permitted outcome.
Adding both continuations for the earlier alternative restores it. -/
theorem one_option_lost :
    decideTable identity flexible = true ∧
      ¬ admitted (allows flexible) identity (firstBox .body) (firstBox (.port "x")) ∧
      admitted (allows unrestrictedSecond) identity (firstBox .body) (firstBox (.port "x")) := by
  refine ⟨controls.2.2,?_,?_⟩
  · rw [← available]
    have none : plansFor identity flexible (firstBox .body) (firstBox (.port "x")) = [] := by
      kernel_reflexivity
    simp [none]
  · have yes := congrArg (fun r : Bool × Bool × ℕ => r.2.1) three_cases.2.2
    rw [(preservesAll_iff ..).mp (show preservesAll identity unrestrictedSecond = true from yes)]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

end

end TwoBoxes

namespace RetryTrial

open Trials (h L missing either)

def sizes (t : Table L L) :=
  (plansFor (id : State L → State L) t (h 1) (h 2)).map fun rs =>
    rs.map fun r => (word r.output.val).length

def count (t : Table L L) :=
  let (out,k) := Backward.prepare (id : State L → State L) t
  (out.isSome,k)

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

theorem cuts :
    sizes missing = [] ∧ sizes Trials.first = [[2,1]] ∧ sizes either = [[1,2],[2,1]] := by
  decide +kernel

theorem work :
    count missing = (false,3) ∧ count Trials.first = (true,11) ∧ count either = (true,24) := by
  have a : Backward.ordered missing = missing := List.mergeSort_of_pairwise (by decide +kernel)
  have b : Backward.ordered Trials.first = Trials.first := List.mergeSort_of_pairwise (by decide +kernel)
  have c : Backward.ordered either = either := List.mergeSort_of_pairwise (by decide +kernel)
  simp only [count,Backward.prepare,a,b,c]
  decide +kernel

end

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
