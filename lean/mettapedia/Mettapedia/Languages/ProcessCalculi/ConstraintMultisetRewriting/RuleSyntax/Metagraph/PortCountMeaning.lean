module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountRegularPorts

/-! # What each regular path count observes
One count is one *address*. Multiple automaton derivations are not multiple
answers, and different ports that lead to the same interned node are.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCounts
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)
open Mettapedia.Computability.RegularLanguages
open RulePositions RegularParts
variable {n : Nat}
private theorem below_mem (g : Query n) (tag : BinString) (q : Fin n) (i : Nat)
    (xs : List (Fin n → List Path)) (p : Path) :
    p ∈ pathsBelow g tag q i xs ↔ ∃ j f tail, xs[j]? = some f ∧ p = (i+j)::tail ∧
      g.port tag (i+j) = true ∧ tail ∈ f (g.machine.step q (tag,i+j)) := by
  induction xs generalizing i with
  | nil => simp [pathsBelow]
  | cons x xs ih =>
    rw [pathsBelow,List.mem_append,ih]
    constructor
    · rintro (now | later)
      · split at now
        · rename_i ok
          obtain ⟨tail,mem,rfl⟩ := List.mem_map.mp now
          exact ⟨0,x,tail,rfl,by simp,by simpa using ok,by simpa using mem⟩
        · contradiction
      · obtain ⟨j,f,tail,get,rfl,ok,mem⟩ := later
        have eq : i+(j+1) = i+1+j := by omega
        exact ⟨j+1,f,tail,get,by rw [eq],by rwa [eq],by rwa [eq]⟩ 
    · rintro ⟨j,f,tail,get,rfl,ok,mem⟩
      cases j with
      | zero => cases get; left; simp_all
      | succ j =>
        right
        have eq : i+1+j = i+(j+1) := by omega
        exact ⟨j,f,tail,get,by rw [eq],by rwa [eq],by rwa [eq]⟩

def endpoint (g : Query n) : Tree → Bool
  | .leaf bs => g.leaf bs
  | .node tag _ => g.node tag

theorem mem_enumerate (g : Query n) (t : Tree) (q : Fin n) (p : Path) :
    p ∈ enumerate g t q ↔ ∃ w v, trace (replacementMap g.port) t p = some (w,v) ∧
      g.machine.evalFrom q w ∈ g.machine.accept ∧ endpoint g v = true := by
  induction p generalizing q t with
  | nil =>
    cases t with
    | leaf bs => simp [enumerate,fold,listLeaf,rootPaths,trace,endpoint,g.accepts]
    | node tag xs =>
      simp [enumerate,fold,listNode,rootPaths,below_mem,trace,endpoint,g.accepts]
  | cons k p ih =>
    cases t with
    | leaf bs =>
      simp [enumerate,fold,listLeaf,rootPaths,trace]
    | node tag xs =>
      simp only [enumerate,fold,listNode,List.mem_append,below_mem,List.getElem?_map]
      have miss (b : Bool) : k :: p ∉ rootPaths b := by cases b <;> simp [rootPaths]
      simp only [miss,false_or,Nat.zero_add,List.cons.injEq]
      cases ok : g.port tag k <;> cases get : xs[k]? <;> simp_all [trace,replacementMap]
      rename_i child
      change p ∈ enumerate g child (g.machine.step q (tag,k)) ↔ _
      rw [ih]
      cases trace (replacementMap g.port) child p with
      | none => simp
      | some z => rcases z with ⟨w,v⟩; simp [DFA.evalFrom_cons]

private theorem below_nodup (g : Query n) (tag q i) (xs : List (Fin n → List Path))
    (ok : ∀ f ∈ xs, ∀ q', (f q').Nodup) : (pathsBelow g tag q i xs).Nodup := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    rw [pathsBelow]
    apply List.Nodup.append
    · split
      · exact (ok x (.head _) _).map (fun _ _ h => (List.cons.inj h).2)
      · exact .nil
    · exact ih _ (fun f mem => ok f (.tail _ mem))
    · intro p first second
      split at first
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp first
        obtain ⟨j,f,tail,_,eq,_,_⟩ := (below_mem ..).mp second
        have := (List.cons.inj eq).1; omega
      · contradiction

theorem enumerate_nodup (g : Query n) (t : Tree) (q : Fin n) : (enumerate g t q).Nodup := by
  cases t with
  | leaf bs => cases test : g.final q && g.leaf bs <;> simp [enumerate,fold,listLeaf,rootPaths,test]
  | node tag xs =>
    change (fold (listLeaf g) (listNode g) (.node tag xs) q).Nodup
    rw [fold,listNode]
    apply List.Nodup.append
    · cases g.final q && g.node tag <;> simp [rootPaths]
    · apply below_nodup
      intro f mem r
      obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
      exact enumerate_nodup g c r
    · intro p mem bad
      obtain ⟨_,_,_,_,rfl,_,_⟩ := (below_mem ..).mp bad
      cases test : g.final q && g.node tag <;> simp [rootPaths,test] at mem
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hit; simp_all +arith; omega

/-- If the supplied automaton recognizes the expression, its count is the
cardinality of the declarative address query, filtered by the endpoint test. -/
theorem count_regex (g : Query n) (r : Regex Letter) (agrees : g.machine.accepts = language r)
    (t : Tree) :
    ((find (replacementMap g.port) r t).filter fun p =>
      (probe (replacementMap g.port) t p).any (endpoint g)).card =
        (enumerate g t g.machine.start).length := by
  rw [← List.toFinset_card_of_nodup (enumerate_nodup ..)]
  congr 1
  ext p
  simp only [Finset.mem_filter,List.mem_toFinset,mem_enumerate,find_exact,trace_exact]
  rw [← trace_probe]
  cases hit : trace (replacementMap g.port) t p with
  | none => simp
  | some z =>
    rcases z with ⟨w,v⟩
    have mem : g.machine.evalFrom g.machine.start w ∈ g.machine.accept ↔ w ∈ language r := by
      change w ∈ g.machine.accepts ↔ _; rw [agrees]
    simp [mem]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortCounts
