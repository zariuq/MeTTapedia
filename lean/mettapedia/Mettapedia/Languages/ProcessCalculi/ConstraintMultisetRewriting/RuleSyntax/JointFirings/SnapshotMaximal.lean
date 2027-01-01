module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotKeys

/-!
# Maximality against arbitrary openings

An independently generated firing need not use the same local names
as the catalogue. It can still compete with its chosen representative.
Maximality is checked against every jointly admitted distinct bag.
For ordered match identity this recovers the program's usual notion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut

open OneFrame (Terms frames ext)
open Mettapedia.Machines.Cursor.JointChoices (Plan)

universe u v w z

variable {T : Type u} {S : Type v} {O : Type w} [DecidableEq O]
    {A : SubstitutionAction T S} {P : Program (Terms T)}
    {s : State (Terms T) O}

def MaximalBy (s : State (Terms T) O) (identity : MatchIdentity O (ext A) P)
    (b : Bag O (ext A) P s.frame) :=
  b.Admits (frames A) s ∧ b.DistinctBy identity ∧
  ∀ d : Bag O (ext A) P s.frame, d.Admits (frames A) s → d.DistinctBy identity →
    (∀ i ∈ b.keysBy identity, i ∈ d.keysBy identity) →
      ∀ i ∈ d.keysBy identity, i ∈ b.keysBy identity

theorem ordered (b : Bag O (ext A) P s.frame) :
    MaximalBy s MatchIdentity.ordered b ↔ b.AdmitsMaximal (frames A) s := by
  rfl

variable {identity : MatchIdentity O (ext A) P}
    [DecidableEq identity.Key] {atKey : identity.Key → OneMember A O P}
    {ids : List identity.Key}

theorem Complete.competitor (c : Complete s identity atKey ids)
    (d : Bag O (ext A) P s.frame) (admitted : d.Admits (frames A) s) :
    (d.keysBy identity).toFinset ⊆ ids.toFinset ∧
      (plan atKey).Feasible (d.keysBy identity).toFinset := by
  cases d with
  | mk x l =>
    cases x
    exact c.subset admitted

theorem Complete.key_set (c : Complete s identity atKey ids)
    {t : Finset identity.Key} (le : t ⊆ ids.toFinset) (i : identity.Key) :
    i ∈ (selection (identity := identity) atKey ids t).keysBy identity ↔ i ∈ t := by
  rw [c.names_of,← List.mem_toFinset,members_of_chosen le]

theorem Complete.exactly (c : Complete s identity atKey ids)
    {t : Finset identity.Key} (live : t.Nonempty) (le : t ⊆ ids.toFinset) :
    MaximalBy s identity (selection (identity := identity) atKey ids t) ↔
      t ∈ (plan atKey).search ids.toFinset ∅ := by
  constructor
  · rintro ⟨admit,_,all⟩
    refine ((c.toCatalogue.maximal t).mp ⟨⟨live,le,admit⟩,?_⟩).2
    rintro u inc ⟨_,inside,larger⟩ i mem
    have includes := fun i h => (c.key_set inside i).mpr (inc ((c.key_set le i).mp h))
    exact (c.key_set le i).mp (all (selection (identity := identity) atKey ids u) larger
      c.distinct_selection includes i ((c.key_set inside i).mpr mem))
  · intro selected
    have full := (c.toCatalogue.maximal t).mpr ⟨live,selected⟩
    refine ⟨full.1.2.2,c.distinct_selection,fun d valid _ extendsAll i hi => ?_⟩
    obtain ⟨inside,fit⟩ := c.competitor d valid
    have includes : t ⊆ (d.keysBy identity).toFinset :=
      fun j hj => List.mem_toFinset.mpr (extendsAll j ((c.key_set le j).mpr hj))
    exact (c.key_set le i).mpr (full.2 _ includes
      ((c.step _).mpr ⟨live.mono includes,inside,fit⟩) (List.mem_toFinset.mpr hi))

theorem Complete.parts {B : Type*} [DecidableEq B] (c : Complete s identity atKey ids)
    {t : Finset identity.Key} (live : t.Nonempty) (le : t ⊆ ids.toFinset)
    {key : identity.Key → B} (apart : (plan atKey).Separates ids.toFinset key) :
    MaximalBy s identity (selection (identity := identity) atKey ids t) ↔
      ∀ k, Plan.part key t k ∈ (plan atKey).search (Plan.part key ids.toFinset k) ∅ := by
  rw [c.exactly live le,Plan.split_maximal _ apart]

/-- Even for a differently opened representative, the graph tests
maximality exactly. Only the match resources appear in this test. -/
theorem Complete.any_bag (c : Complete s identity atKey ids)
    (b : Bag O (ext A) P s.frame) (admitted : b.Admits (frames A) s)
    (distinct : b.DistinctBy identity) (live : (b.keysBy identity).toFinset.Nonempty) :
    MaximalBy s identity b ↔
      (b.keysBy identity).toFinset ∈ (plan atKey).search ids.toFinset ∅ := by
  obtain ⟨le,fit⟩ := c.competitor b admitted
  rw [Plan.search_exact,Plan.maximal_iff]
  constructor
  · rintro ⟨_,_,largest⟩
    refine ⟨le,fit,fun t more inside ok i mem => ?_⟩
    have step := (c.step t).mpr ⟨live.mono more,inside,ok⟩
    have includes := fun i h => (c.key_set inside i).mpr (more (List.mem_toFinset.mpr h))
    exact List.mem_toFinset.mpr (largest (selection (identity := identity) atKey ids t)
      step.2.2 c.distinct_selection includes i ((c.key_set inside i).mpr mem))
  · rintro ⟨_,_,largest⟩
    refine ⟨admitted,distinct,fun d valid _ more i hi => ?_⟩
    obtain ⟨inside,ok⟩ := c.competitor d valid
    exact List.mem_toFinset.mp (largest _
      (fun j hj => List.mem_toFinset.mpr (more j (List.mem_toFinset.mp hj))) inside ok
      (List.mem_toFinset.mpr hi))

/-- When all vertices fit, the actual every step exists, and every
maximal step has exactly those keys, including their multiplicities. -/
theorem Complete.conflict_free (c : Complete s identity atKey ids)
    (active : ids ≠ []) (ok : (plan atKey).Feasible ids.toFinset)
    {b : Bag O (ext A) P s.frame} (valid : MaximalBy s identity b)
    (live : (b.keysBy identity).toFinset.Nonempty) :
    (bagOf A (ids.map atKey)).AdmitsEveryBy (frames A) s identity (fun k => k ∈ ids) ∧
      (b.keysBy identity).Perm ids := by
  have found := (c.any_bag b valid.1 valid.2.1 live).mp valid
  rw [Plan.search_exact,((plan atKey).independent ok).2] at found
  refine ⟨c.every active ok,(List.perm_ext_iff_of_nodup valid.2.1 c.distinct).mpr ?_⟩
  intro i
  rw [← List.mem_toFinset,found,List.mem_toFinset]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut
