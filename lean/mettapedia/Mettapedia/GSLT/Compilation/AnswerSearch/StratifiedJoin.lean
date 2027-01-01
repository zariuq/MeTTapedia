module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedMeaning

/-!
# Conservative joins of range-restricted schemata

The head footprint lists the judgments a component can extend.
The protected footprint also has to cover the judgments read by
its rules, including the negative premises. Local checks survive
concatenation when the assignments of levels agree.

Only the reference model forgets proof multiplicities. Equality of
finite observations below retains the order, repetitions and prefixes
of the original computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Schema

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

variable {H : Type} {L R : List (Rule H)} {region : H → Prop} {level : H → Nat}

def heads (rules : List (Rule H)) : Set H :=
  {h | ∃ r ∈ rules, r.head = h}

theorem heads_append : heads (L ++ R) = heads L ∪ heads R := by
  ext h
  simp only [heads,Set.mem_ofPred,Set.mem_union,List.mem_append]
  constructor
  · rintro ⟨r,left|right,e⟩
    · exact Or.inl ⟨_,left,e⟩
    · exact Or.inr ⟨_,right,e⟩
  · rintro (⟨r,left,e⟩|⟨r,right,e⟩)
    · exact ⟨_,Or.inl left,e⟩
    · exact ⟨_,Or.inr right,e⟩

theorem avoids_iff : avoids R region ↔ ∀ i ∈ heads R, ¬region i := by
  constructor
  · rintro no _ ⟨r,mem,rfl⟩
    exact no r mem
  · exact fun no r mem => no _ ⟨r,mem,rfl⟩

theorem safe_append :
    safe (L ++ R) = true ↔ safe L = true ∧ safe R = true := by
  simp [safe]

theorem levels_append :
    levels (L ++ R) level ↔ levels L level ∧ levels R level := by
  simp only [levels,List.forall_mem_append]

theorem closed_append :
    closed (L ++ R) region ↔ closed L region ∧ closed R region := by
  simp only [closed,List.forall_mem_append]

theorem avoids_append :
    avoids (L ++ R) region ↔ avoids L region ∧ avoids R region := by
  simp only [avoids,List.forall_mem_append]

/-- A common *predicate* ranking is one sufficient check. The joint
result below also accepts ranks on actual input values. -/
structure Checked (rules : List (Rule H)) (level : H → Nat) : Prop where
  range : safe rules = true
  ranks : levels rules level

theorem checked_append :
    Checked (L ++ R) level ↔ Checked L level ∧ Checked R level := by
  constructor
  · intro together
    obtain ⟨r,s⟩ := safe_append.mp together.range
    obtain ⟨l,m⟩ := levels_append.mp together.ranks
    exact ⟨⟨r,l⟩,⟨s,m⟩⟩
  · rintro ⟨left,right⟩
    exact ⟨safe_append.mpr ⟨left.range,right.range⟩,
      levels_append.mpr ⟨left.ranks,right.ranks⟩⟩

variable [DecidableEq H]

/-- A protected lookup sees the same model and the very same reports.
This statement applies even if some of those reports have no end. -/
theorem conservative {rank joined : Query H → Nat}
    (own : closed L region) (away : avoids R region)
    (base : Ranked (block L).definition rank)
    (full : Ranked (block (L ++ R)).definition joined)
    (q : Query H) (inside : region q.1) :
    model (block L).definition rank q = model (block (L ++ R)).definition joined q ∧
      ∀ o, (compile (block L).definition).runs o q =
        (compile (block (L ++ R)).definition).runs o q := by
  rw [append] at full ⊢
  exact Block.conservative (disjoint_heads away) (protected_heads own) full base q inside

/-- All conclusions are about the compiled union. It may read old
predicates but acquires no right to change their defining rows. -/
theorem Checked.join (left : Checked L level) (right : Checked R level)
    (own : closed L region) (away : avoids R region) :
    let both := (block (L ++ R)).definition
    let l := fun q : Query H => level q.1
    safe (L ++ R) = true ∧ Ranked both l ∧ Grounded (model both l) ∧
    ∀ q : Query H, region q.1 →
      model (block L).definition l q = model both l q ∧
      ∀ o, (compile (block L).definition).runs o q = (compile both).runs o q := by
  have check := checked_append.mpr ⟨left,right⟩
  have rankedBoth := ranked check.ranks
  exact ⟨check.range,rankedBoth,grounded check.range rankedBoth,
    conservative own away (ranked left.ranks) rankedBoth⟩

/-- Joining disjoint heads cannot alter a completed answer bag at
a closed port, including the number of copies of every answer. -/
theorem Checked.same_counts (left : Checked L level) (right : Checked R level)
    (own : closed L region) (away : avoids R region) (o : Order) (q : Query H)
    (inside : region q.1) (b : Multiset Atom) :
    (compile (block L).definition).Returns o q b ↔
      (compile (block (L ++ R)).definition).Returns o q b := by
  have same := ((left.join right own away).2.2.2 q inside).2 o
  rw [Equations.Returns,Equations.Returns,same]

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Schema
