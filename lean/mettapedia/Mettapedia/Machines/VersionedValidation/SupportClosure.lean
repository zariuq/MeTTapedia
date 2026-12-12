module

public import Mettapedia.Machines.VersionedValidation.ReadReceipts
import all Batteries.Data.Except

/-!
# Preparing transitive support for a new publication

The input relation records support already closed at each cited theorem.
Publishing a new theorem copies the support of each citation into one
destination. Ordered copies and saturation have the same least result
for a fixed destination, even with repeated citations or self copies.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.SupportClosure

variable {Key Item : Type}

abbrev Support (Key Item : Type) := Key → Item → Prop

def copy (support : Support Key Item) (dst src : Key) : Support Key Item :=
  fun key item => support key item ∨ key = dst ∧ support src item

def prepare (support : Support Key Item) (dst : Key) (cites : List Key) : Support Key Item :=
  cites.foldl (fun pending src => copy pending dst src) support

def extend (support : Support Key Item) (dst : Key) (cites : List Key) : Support Key Item :=
  fun key item => support key item ∨ key = dst ∧ ∃ src ∈ cites, support src item

theorem prepare_iff (support : Support Key Item) (dst : Key) (cites : List Key)
    (key : Key) (item : Item) :
    prepare support dst cites key item ↔ extend support dst cites key item := by
  induction cites generalizing support with
  | nil => simp [prepare, extend]
  | cons src more ih =>
    change prepare (copy support dst src) dst more key item ↔ _
    rw [ih]
    simp only [extend, copy, List.mem_cons]
    constructor
    · rintro ((existing | ⟨atDst, found⟩) | ⟨atDst, other, cited, found | ⟨_, found⟩⟩)
      · exact Or.inl existing
      · exact Or.inr ⟨atDst, src, Or.inl rfl, found⟩
      · exact Or.inr ⟨atDst, other, Or.inr cited, found⟩
      · exact Or.inr ⟨atDst, src, Or.inl rfl, found⟩
    · rintro (existing | ⟨atDst, other, rfl | cited, found⟩)
      · exact Or.inl (Or.inl existing)
      · exact Or.inl (Or.inr ⟨atDst, found⟩)
      · exact Or.inr ⟨atDst, other, cited, Or.inl found⟩

def includes (first final : Support Key Item) : Prop :=
  ∀ key item, first key item → final key item

def closed (final : Support Key Item) (dst : Key) (cites : List Key) : Prop :=
  ∀ src ∈ cites, ∀ item, final src item → final dst item

/-- The result contains the base support, is closed under the citation
rules, and is contained in every closed extension of the base. -/
theorem prepare_least (support : Support Key Item) (dst : Key) (cites : List Key) :
    let prepared := prepare support dst cites
    includes support prepared ∧ closed prepared dst cites ∧
      ∀ final, includes support final → closed final dst cites → includes prepared final := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro key item found
    exact (prepare_iff support dst cites key item).mpr (Or.inl found)
  · intro src cited item found
    rcases (prepare_iff support dst cites src item).mp found with existing | ⟨rfl, _⟩
    · exact (prepare_iff support dst cites dst item).mpr (Or.inr ⟨rfl, src, cited, existing⟩)
    · exact found
  · intro final includesBase complete key item found
    rcases (prepare_iff support dst cites key item).mp found with existing | ⟨rfl, src, cited, known⟩
    · exact includesBase key item existing
    · exact complete src cited item (includesBase src item known)

def publish {Source Stamp : Type} [DecidableEq Stamp] (reads : List (ReadReceipts.Admission.Read Source Stamp))
    (support : Support Key Item) (dst : Key) (cites : List Key) : Support Key Item :=
  match ReadReceipts.Admission.verify reads with
  | .error _ => support
  | .ok () => prepare support dst cites

theorem publish_current {Source Stamp : Type} [DecidableEq Stamp]
    {reads : List (ReadReceipts.Admission.Read Source Stamp)}
    (licensed : ReadReceipts.Admission.verify reads = .ok ()) (support : Support Key Item)
    {dst : Key} {cites : List Key} (key : Key) (item : Item) :
    publish reads support dst cites key item ↔ extend support dst cites key item := by
  simpa only [publish, licensed] using prepare_iff support dst cites key item

theorem publish_stale_or_unavailable {Source Stamp : Type} [DecidableEq Stamp]
    {reads : List (ReadReceipts.Admission.Read Source Stamp)} {reason : ReadAuthority.Failure}
    (failure : ReadReceipts.Admission.verify reads = .error reason) (support : Support Key Item)
    (dst : Key) (cites : List Key) : publish reads support dst cites = support := by
  simp only [publish, failure]

section Controls

private def known (key item : Nat) : Prop := key = 0 ∧ item = 9

example : prepare known 1 [0, 1, 0] 1 9 := by
  rw [prepare_iff]
  exact Or.inr ⟨rfl, 0, by decide, rfl, rfl⟩

example : ¬ publish [⟨0, some 1, some 2⟩] known 1 [0] 1 9 := by
  rw [publish_stale_or_unavailable (reason := .stale) (by decide)]
  simp [known]

/-- Across several destinations, a single pass in reverse edge order
can miss a newly reachable citation. -/
example : ¬ copy (copy known 2 1) 1 0 2 9 ∧ copy (copy known 1 0) 2 1 2 9 := by
  simp [copy, known]

end Controls

#print axioms prepare_least
#print axioms publish_current
#print axioms publish_stale_or_unavailable

end Mettapedia.Machines.VersionedValidation.SupportClosure
