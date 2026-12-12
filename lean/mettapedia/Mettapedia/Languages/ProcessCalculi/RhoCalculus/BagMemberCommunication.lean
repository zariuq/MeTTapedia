module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction
/-! # COMM inside a bag, without heating a child to the top of the space
The executable search uses the exact-name COMM redex. The source relation
also permits structural congruence, so completeness below is for this redex
modulo permutation, not all of EQUIV. A result retains every unchosen peer. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.BagMemberCommunication
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
open Reduction

def output (n sent : Pattern) := Pattern.apply "POutput" [n,sent]
def input (n body : Pattern) := Pattern.apply "PInput" [n,.lambda none body]
def par (xs : List Pattern) := Pattern.collection .hashBag xs none

def firePair : List Pattern → Option Pattern
  | [.apply "POutput" [n,sent],.apply "PInput" [m,.lambda none body]] =>
      if n = m then some (semanticCommSubst body sent) else none
  | _ => none

def outcomes (xs : List Pattern) : List (List Pattern) :=
  (search 2 xs).filterMap fun (vs,rest) => (firePair vs).map (·::rest)

/-- The observer erases representation order, never duplicate derivations. -/
theorem outcome_bag (xs : List Pattern) :
    ((outcomes xs).map Multiset.ofList : Multiset _) =
      (selections 2 (xs : Multiset Pattern)).filterMap
        (fun (vs,r) => (firePair vs).map (· ::ₘ r)) := by
  rw [← search_exact]
  rw [Multiset.filterMap_coe]
  apply congrArg Multiset.ofList
  simp only [outcomes,List.map_filterMap,List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨vs,r⟩ _
  cases step : firePair vs <;> simp [observe,step]

theorem permutation_preserves_outcomes {xs ys : List Pattern} (perm : xs.Perm ys) :
    ((outcomes xs).map Multiset.ofList).Perm ((outcomes ys).map Multiset.ofList) := by
  apply Multiset.coe_eq_coe.mp
  rw [outcome_bag,outcome_bag,Multiset.coe_eq_coe.mpr perm]

theorem pair_exact (vs : List Pattern) (v : Pattern) : firePair vs = some v ↔
    ∃ n sent body, vs = [output n sent,input n body] ∧ v = semanticCommSubst body sent := by
  constructor
  · intro step
    unfold firePair at step
    split at step
    · split at step
      · cases step; subst_vars; exact ⟨_,_,_,rfl,rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨_,_,_,rfl,rfl⟩; simp [output,input,firePair]

/-- A direct selection is exactly the source COMM rule with a bag frame. -/
theorem outcome_exact (xs : List Pattern) (answer : Multiset Pattern) :
    answer ∈ (outcomes xs).map Multiset.ofList ↔ ∃ (n sent body : Pattern) (rest : Multiset Pattern),
      (xs : Multiset Pattern) = output n sent ::ₘ input n body ::ₘ rest ∧
      answer = semanticCommSubst body sent ::ₘ rest := by
  change answer ∈ Multiset.ofList _ ↔ _
  rw [outcome_bag,Multiset.mem_filterMap]
  constructor
  · rintro ⟨⟨vs,r⟩,sel,eq⟩
    cases hit : firePair vs with
    | none => simp [hit] at eq
    | some v =>
      obtain ⟨n,s,b,rfl,rfl⟩ := (pair_exact ..).mp hit
      obtain ⟨_,decomp⟩ := (selections_mem ..).mp sel
      exact ⟨n,s,b,r,by simpa only [← Multiset.cons_coe,Multiset.coe_nil,Multiset.cons_add,zero_add] using decomp,
        by simpa [hit] using eq.symm⟩
  · rintro ⟨n,s,b,r,src,rfl⟩
    refine ⟨([output n s,input n b],r),(selections_mem ..).mpr ⟨rfl,?_⟩,?_⟩
    · simpa only [← Multiset.cons_coe,Multiset.coe_nil,Multiset.cons_add,zero_add] using src
    · simp [output,input,firePair]

theorem source_step {xs ys : List Pattern} (go : ys ∈ outcomes xs) :
    Nonempty (Reduces (par xs) (par ys)) := by
  obtain ⟨n,s,b,r,source,result⟩ := (outcome_exact xs (ys : Multiset Pattern)).mp (List.mem_map_of_mem go)
  let rest := r.toList
  have before : xs.Perm (output n s :: input n b :: rest) := Multiset.coe_eq_coe.mp (by
    simpa [rest,← Multiset.cons_coe] using source)
  have after : ys.Perm (semanticCommSubst b s :: rest) := Multiset.coe_eq_coe.mp (by
    simpa [rest,← Multiset.cons_coe] using result)
  exact ⟨.equiv (.par_perm _ _ before) (.comm (rest := rest)) (.par_perm _ _ after.symm)⟩

/-- Only contexts of parallel compositions, not quotations or waiting input
bodies, carry the direct contraction upwards. Every sibling is retained. -/
def enclose : List (List Pattern × List Pattern) → Pattern → Pattern
  | [],p => p
  | (before,after)::outer,p => enclose outer (par (before ++ p :: after))

theorem nested {xs ys : List Pattern} (go : ys ∈ outcomes xs) (context : List (List Pattern × List Pattern)) :
    Nonempty (Reduces (enclose context (par xs)) (enclose context (par ys))) := by
  obtain ⟨step⟩ := source_step go
  suffices lift_ : ∀ (cs : List (List Pattern × List Pattern)) (p q : Pattern), Reduces p q →
      Nonempty (Reduces (enclose cs p) (enclose cs q)) from lift_ context _ _ step
  intro cs; induction cs with
  | nil => exact fun _ _ h => ⟨h⟩
  | cons pair _ ih =>
    rcases pair with ⟨l,r⟩
    intro p q h
    exact ih _ _ (by simpa [par,List.append_assoc] using (Reduces.par_any (before := l) (after := r) h))

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.BagMemberCommunication
