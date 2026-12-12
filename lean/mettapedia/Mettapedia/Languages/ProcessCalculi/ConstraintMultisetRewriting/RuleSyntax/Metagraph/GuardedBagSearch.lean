module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedBagWitnesses
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.DynamicCountRuns

/-! # A concrete walk of the guarded bag, with every take and read witness
Rule data has meaning over atom values; physical selections use the supplied
occurrence identities. Every guard is evaluated on entry. The list walk
implements the occurrence semantics up to permutation, including repeats. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedBagSearch
open CollectionMembers GuardedBagWitnesses
open StableCountRuns (Law Full)
variable {I A : Type} [DecidableEq I] [DecidableEq A]

def reads (lab : I → A) (s : List I) : List A → List (List I)
  | [] => [[]]
  | a::ps => (s.filter (fun i => decide (lab i = a))).flatMap fun i => (reads lab s ps).map (i::·)

omit [DecidableEq I] in
theorem reads_exact (lab : I → A) (s : List I) (ports : List A) :
    (reads lab s ports : Multiset _) = WeightedMembers.readWords lab s ports := by
  induction ports with
  | nil => rfl
  | cons a ps ih =>
    rw [reads,WeightedMembers.readWords,← Multiset.coe_bind,Multiset.filter_coe]
    apply Multiset.bind_congr; intro i _; rw [← ih,Multiset.map_coe]

structure Pick (I : Type) where
  takes : List I
  reads : List I
  rest : List I
  deriving DecidableEq, Repr

def Pick.ticket (p : Pick I) : Ticket I := ⟨p.takes,p.reads,p.rest⟩

def walk (lab : I → A) (s : List I) (r : Law A) : List (Pick I) :=
  if r.guard.eval (s.map lab).count && decide ((r.body.atLeast : Multiset A) ≤ (s.map lab : Multiset A)) then
    ((search r.body.take.length s).filter fun z => decide (z.1.map lab = r.body.take)).flatMap fun (tk,left) =>
      (reads lab left r.body.read).map (fun rd => ⟨tk,rd,left⟩)
  else []

theorem walk_exact (lab : I → A) (s : List I) (r : Law A) :
    ((walk lab s r).map Pick.ticket : Multiset _) =
      if r.guard.eval (s.map lab).count then tickets lab s r.body else 0 := by
  cases hg : r.guard.eval (s.map lab).count <;> simp only [walk,hg,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,List.map_nil,
    Multiset.coe_nil,ite_true]
  by_cases ok : (r.body.atLeast : Multiset A) ≤ (s.map lab : Multiset A)
  · simp only [tickets,Multiset.map_coe,ok,decide_true,ite_true]
    rw [← search_exact r.body.take.length s,← Multiset.map_coe observe,Multiset.filter_map,Multiset.bind_map]
    rw [← Multiset.map_coe,← Multiset.coe_bind,Multiset.map_bind,Multiset.filter_coe]
    apply Multiset.bind_congr
    rintro ⟨tk,left⟩ _
    dsimp only [observe,Function.comp_apply]
    rw [← reads_exact lab left r.body.read,Multiset.map_coe,Multiset.map_coe,List.map_map]
    rfl
  · simp [tickets,ok]

theorem endpoint (lab : I → A) (s : List I) (r : Law A) (out : Multiset A) :
    (∃ p ∈ walk lab s r, out = (r.body.make : Multiset A)+(p.rest.map lab : Multiset A)) ↔
      r.guard.eval (s.map lab).count = true ∧ PositiveBagOverlaps.Runs r.body (s.map lab : Multiset A) out := by
  have eq := walk_exact lab s r
  cases g : r.guard.eval (s.map lab).count with
  | false =>
    rw [g,ite_eq_right (by decide)] at eq
    have empty : walk lab s r = [] := by simpa using eq
    simp [empty]
  | true =>
    rw [g,ite_eq_left rfl] at eq
    simp only [true_and]
    rw [← Multiset.map_coe,← GuardedBagWitnesses.endpoint_exact,← eq]
    simp [Pick.ticket]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedBagSearch
