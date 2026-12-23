module

public import Mettapedia.GSLT.Compilation.Correctness.RuleSearch

/-!
# One search over a listing of rule programs

Each choice supplies a program and a batch of requests in its own language. A
failed reading contributes no alternative. For a successful reading
the machine queues its requests together and keeps looking for others.

A local move selects just one instance of a rule in the chosen program.
The machine never waits for a complete answer to an earlier request.
A tag on each premise keeps different readings from supplying one
another's premises.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleSearch

structure Alternatives (I : Type) (C : I → Type) where
  offer : Nat → Option I
  program : ∀ i, Program (C i)
  asks : ∀ i, List (C i)

namespace Alternatives

variable {I : Type} {C : I → Type} (a : Alternatives I C)

inductive Request (C : I → Type) where
  | start
  | localCall (i : I) (x : C i)

def next : Request C → Nat → Option (List (Request C))
  | .start, n => (a.offer n).map fun i => (a.asks i).map (.localCall i)
  | .localCall i x, n => ((a.program i).attempt x n).map (List.map (.localCall i))

/-- The selected program determines which variables and rule sites are
available at this request. A single natural number lists their choices. -/
def dispatch : Rule (Request C) where
  Vars := Nat
  values := some
  complete n := ⟨n,rfl⟩
  read := a.next

def compile : Program (Request C) := .ofList [a.dispatch]

instance : Finite a.compile.Site := inferInstanceAs (Finite (Program.ofList _).Site)

theorem fires (q : Request C) (ps : List (Request C)) :
    a.compile.system.rule q ps ↔ ∃ n, a.next q n = some ps := by
  rw [compile,Program.ofList_rule]
  simp only [List.mem_singleton,exists_eq_left]
  rfl

/-- All premises of one firing keep the same index, including repeated
occurrences of a premise. -/
def push (i : I) : InferenceTheory.Translation (a.program i).system a.compile.system where
  map := Request.localCall i
  realize := by
    intro x ps step Γ each
    obtain ⟨n,read⟩ := ((a.program i).attempt_iff x ps).mpr step
    refine .infer ((a.fires _ (ps.map (.localCall i))).mpr ⟨n,?_⟩) ?_
    · exact Option.map_eq_some_iff.mpr ⟨ps,read,rfl⟩
    · intro p mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      exact each q hq

def Meaning : Request C → Prop
  | .start => ∃ n i, a.offer n = some i ∧ ∀ x ∈ a.asks i, (a.program i).system.Holds x
  | .localCall i x => (a.program i).system.Holds x

theorem sound {q : Request C} (proof : a.compile.system.Holds q) : a.Meaning q := by
  change a.compile.system.Judgment at q
  induction proof with
  | hyp h => exact h.elim
  | @infer q ps step _ ih =>
    obtain ⟨n,read⟩ := (a.fires _ _).mp step
    cases q with
    | start =>
      obtain ⟨i,offered,rfl⟩ := Option.map_eq_some_iff.mp read
      exact ⟨n,i,offered,fun _ mem => ih _ (List.mem_map_of_mem mem)⟩
    | localCall i x =>
      obtain ⟨qs,attempt,rfl⟩ := Option.map_eq_some_iff.mp read
      exact InferenceTheory.Derives.infer (((a.program i).attempt_iff x qs).mp ⟨n,attempt⟩)
        (fun y mem => ih _ (List.mem_map_of_mem mem))

theorem search :
    (∃ n, a.compile.search .start n) ↔
      ∃ k i, a.offer k = some i ∧ ∀ x ∈ a.asks i, ∃ n, (a.program i).search x n := by
  rw [Program.search_iff]
  constructor
  · intro proof
    obtain ⟨k,i,offered,found⟩ := a.sound proof
    exact ⟨k,i,offered,fun x mem => ((a.program i).search_iff x).mpr (found x mem)⟩
  · rintro ⟨k,i,offered,found⟩
    refine .infer ((a.fires _ ((a.asks i).map (.localCall i))).mpr ⟨k,?_⟩) ?_
    · exact Option.map_eq_some_iff.mpr ⟨i,offered,rfl⟩
    · intro y mem
      obtain ⟨x,asked,rfl⟩ := List.mem_map.mp mem
      exact (a.push i).holds (((a.program i).search_iff _).mp (found x asked))

#print axioms search

section

open Examples

/-- The first program loops. The second program is available at just
one position, after a gap of arbitrary length. -/
private def delayed (k : Nat) (allow : Bool) : Alternatives Bool (fun _ => Question) where
  offer n := if n = 0 then some false else if allow && n == k + 1 then some true else none
  program b := if b then answered else circular
  asks _ := [.again,.known,.again]

example (k : Nat) : ∃ n, (delayed k true).compile.search .start n := by
  refine ((delayed k true).search).mpr ⟨k+1,true,by simp [delayed],?_⟩
  intro x mem
  simp only [delayed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨106,again_known 0⟩
  · exact ⟨11,show answered.search .known 11 by decide +kernel⟩
  · exact ⟨106,again_known 0⟩

example (k n : Nat) : ¬ (delayed k false).compile.search .start n := by
  intro found
  obtain ⟨m,i,offered,all⟩ := ((delayed k false).search).mp ⟨_,found⟩
  have eq : i = false := by
    simp [delayed] at offered
    exact offered.2
  subst i
  obtain ⟨j,seen⟩ := all .again List.mem_cons_self
  exact circular_silent .again j seen

end
end Alternatives
end Mettapedia.GSLT.Compilation.Correctness.RuleSearch
