module

public import Mettapedia.Languages.MeTTa.HE.EquationBatchAllocation
public import Mettapedia.Languages.MeTTa.HE.QueryBindingProjection

/-!
# Finite execution of an HE equation frontier

Visit the actual stored occurrences in order. Each resolved row contributes at most one
principal binding record, regardless of how many presentations the matcher can produce.
A failed coverage check declines the entire query; it cannot masquerade as a semantic miss.
The allocation is a parameter so evaluating one fresh-name convention does not change the
independent frontier judgment or identify independent equality patterns.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Steps
open QueryBindingProjection.AliasReadout (unifyReadouts unifyReadouts_source covered_unifyReadouts_iff_source
  unifyReadouts_nonVariable)
open EquationBatchAllocation (Allocation protectedNames allocate instanceOf legal_instance)

def candidate (query : Atom) (incoming : Bindings) (budget position : Nat)
    (left right pattern body : Atom) : Option (List EquationWork) :=
  if unifyMatchesCovered query pattern incoming budget then
    match unifyReadouts query pattern incoming budget with
    | [] => some []
    | (bindings, _) :: _ => some [⟨position, left, right, pattern, body, bindings⟩]
  else none

theorem candidate_sound {space : Space} {live : List Atom} {query : Atom} {incoming : Bindings}
    {budget position : Nat} {left right pattern body : Atom} {work : List EquationWork}
    (stored : space.atoms[position]? = some (.expression [.symbol "=", left, right]))
    (variant : AlphaVariantRel live query incoming left right pattern body)
    (accepted : candidate query incoming budget position left right pattern body = some work) :
    EquationRowResultsRel live query incoming position (.expression [.symbol "=", left, right]) work := by
  unfold candidate at accepted
  split at accepted
  · rename_i covered
    cases read : unifyReadouts query pattern incoming budget with
    | nil =>
      rw [read] at accepted
      have same : work = [] := (Option.some.inj accepted).symm
      subst work
      apply EquationFreshening.row_miss_of_instance stored variant
      intro matched output possible
      obtain ⟨heOutput, heMerge⟩ :=
        (Spec.Eval.Steps.HEMergeRel.exists_iff_logical matched incoming).mpr ⟨output, possible.2⟩
      obtain ⟨entry, found⟩ :=
        (covered_unifyReadouts_iff_source covered).mpr ⟨heOutput, matched, possible.1, heMerge⟩
      rw [read] at found
      cases found
    | cons first tail =>
      rcases first with ⟨bindings, table⟩
      rw [read] at accepted
      obtain rfl := (Option.some.inj accepted).symm
      have found : (bindings, table) ∈ unifyReadouts query pattern incoming budget := read ▸ (by simp)
      obtain ⟨matched, derivation, solutions, inhabited, _, _⟩ := unifyReadouts_source (.refl incoming) found
      exact .hit position left right pattern body matched bindings variant derivation
        ⟨⟨solutions, inhabited⟩, unifyReadouts_nonVariable found⟩
  · cases accepted

/-- The form of a stored rule is checked before matching; unrelated atoms are not renumbered. -/
def asEquation : Atom → Option (Atom × Atom)
  | .expression [.symbol "=", left, right] => some (left, right)
  | _ => none

theorem asEquation_sound {atom left right : Atom} (parsed : asEquation atom = some (left, right)) :
    atom = .expression [.symbol "=", left, right] := by
  unfold asEquation at parsed
  split at parsed
  · cases parsed
    rfl
  · cases parsed

def scanRow (instantiate : Nat → Atom → Atom) (query : Atom) (incoming : Bindings) (budget : Nat)
    (entry : Atom × Nat) : Option (List EquationWork) :=
  match asEquation entry.1 with
  | some (left, right) =>
    candidate query incoming budget entry.2 left right (instantiate entry.2 left) (instantiate entry.2 right)
  | none => some []

def scan (instantiate : Nat → Atom → Atom) (space : Space) (query : Atom) (incoming : Bindings) (budget : Nat) :
    Option (List EquationWork) :=
  (space.atoms.zipIdx.mapM (scanRow instantiate query incoming budget)).map List.flatten

/-- Every accepted scan constructs a complete source frontier, including the misses. This uses
only the per-rule name-avoidance law, not a premise about which equations ought to match. -/
theorem scan_sound {instantiate : Nat → Atom → Atom} {space : Space} {live : List Atom}
    {query : Atom} {incoming : Bindings} {budget : Nat} {work : List EquationWork}
    (variants : ∀ position left right, space.atoms[position]? = some (.expression [.symbol "=", left, right]) →
      AlphaVariantRel live query incoming left right (instantiate position left) (instantiate position right))
    (accepted : scan instantiate space query incoming budget = some work) :
    EquationFrontierRel space live query incoming work := by
  have row_sound (stored : Atom × Nat) (included : stored ∈ space.atoms.zipIdx) (out : List EquationWork)
      (checked : scanRow instantiate query incoming budget stored = some out) :
      EquationRowResultsRel live query incoming stored.2 stored.1 out := by
    rcases stored with ⟨atom, position⟩
    have atPosition := List.mem_zipIdx_iff_getElem?.mp included
    cases parsed : asEquation atom with
    | none =>
      have empty : some [] = some out := by simpa only [scanRow, parsed] using checked
      obtain rfl := Option.some.inj empty.symm
      apply EquationRowResultsRel.irrelevant
      intro left right equality
      change atom = .expression [.symbol "=", left, right] at equality
      rw [equality] at parsed
      cases parsed
    | some pair =>
      obtain ⟨left, right⟩ := pair
      obtain rfl := asEquation_sound parsed
      exact candidate_sound atPosition (variants position left right atPosition) checked
  have all (entries : List (Atom × Nat)) (known : ∀ entry ∈ entries, entry ∈ space.atoms.zipIdx)
      (found : List (List EquationWork))
      (computed : entries.mapM (scanRow instantiate query incoming budget) = some found) :
      List.Forall₂ (fun entry decision => EquationRowResultsRel live query incoming entry.2 entry.1 decision) entries found := by
    induction entries generalizing found with
    | nil =>
      have same : some [] = some found := computed
      cases same
      exact .nil
    | cons head tail ih =>
      rw [List.mapM_cons] at computed
      cases gotHead : scanRow instantiate query incoming budget head with
      | none => simp [gotHead] at computed
      | some first =>
        cases gotTail : tail.mapM (scanRow instantiate query incoming budget) with
        | none => simp [gotHead, gotTail] at computed
        | some later =>
          have same : first :: later = found := by simpa [gotHead, gotTail] using computed
          subst found
          exact .cons (row_sound head (known head List.mem_cons_self) first gotHead)
            (ih (fun _ member => known _ (List.mem_cons_of_mem _ member)) later gotTail)
  unfold scan at accepted
  cases path : space.atoms.zipIdx.mapM (scanRow instantiate query incoming budget) with
  | none => simp [path] at accepted
  | some blocks =>
    have exactWork : blocks.flatten = work := Option.some.inj (by simpa only [path, Option.map_some] using accepted)
    subst work
    exact .completed (all _ (fun _ known => known) _ path)

def query (space : Space) (retained : List String) (live : List Atom) (value : Atom)
    (incoming : Bindings) (seed budget : Nat) : Option (List EquationWork) :=
  let fresh := allocate space (protectedNames retained live value incoming) seed
  scan (fun _ => instanceOf fresh) space value incoming budget

theorem query_sound {space : Space} {retained : List String} {live : List Atom} {value : Atom}
    {incoming : Bindings} {seed budget : Nat} {work : List EquationWork}
    (computed : query space retained live value incoming seed budget = some work) :
    EquationFrontierRel space live value incoming work := by
  apply scan_sound (instantiate := fun _ => instanceOf (allocate space (protectedNames retained live value incoming) seed))
    (budget := budget) (accepted := computed)
  intro position left right stored
  exact legal_instance retained live value incoming _ left right

end Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier
