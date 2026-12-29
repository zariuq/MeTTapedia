module

public import Mettapedia.OSLF.Syntax.FieldSearch

/-!
# Finite operator bases for scoped inhabitation

Infinitely many operations can present a signature on finitely many sorts.
For existence, an operation only asks for a set of field states. A smaller
set suffices. The exact criterion below ranges over all possible sets of
field answers, including intermediate stages of discovery. It preserves
neither the number of terms nor their observations.

The existence theorem chooses representatives classically. To run search
one supplies actual lists, for example the empty and nonempty collection
bases in CollectionInhabitants.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Inhabitation

variable {S : Signature} {s : S.Srt} (P : Policy S)
    (choices : (s : S.Srt) → List (S.Op s))

/-- The selected operations and the full signature give exactly the same
positive answers at a root for every possible table of field answers. -/
theorem sufficient_iff :
    Sufficient P choices ↔ ∀ (U : Set S.Srt) (s : S.Srt) (known : Set (State S)),
      (∃ o : S.Op s, demands P U o ⊆ known) ↔
        ∃ o ∈ choices s, demands P U o ⊆ known := by
  constructor
  · intro cover U t known
    constructor
    · rintro ⟨o, h⟩
      obtain ⟨r, mem, sub⟩ := cover U t o
      exact ⟨r, mem, sub.trans h⟩
    · rintro ⟨o, _, h⟩
      exact ⟨o, h⟩
  · intro exactAt U t o
    exact (exactAt U t (demands P U o)).mp ⟨o, Set.Subset.rfl⟩

/-- An operation with no fields contributes the least possible demand. -/
theorem demands_empty {o : S.Op s} (h : S.arity o = []) (U : Set S.Srt) :
    demands P U o = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨a, i, _⟩
  rw [h] at i
  exact nomatch i

/-- Every sufficient list must realize each minimal field demand exactly. -/
def Boundary (U : Set S.Srt) (s : S.Srt) (D : Set (State S)) : Prop :=
  Minimal (fun K => ∃ op : S.Op s, demands P U op = K) D

theorem Sufficient.includes_minimal (h : Sufficient P choices)
    {U : Set S.Srt} {D : Set (State S)} (hd : Boundary P U s D) :
    ∃ r ∈ choices s, demands P U r = D := by
  obtain ⟨o, ho⟩ := hd.1
  obtain ⟨r, mem, sub⟩ := h U s o
  rw [ho] at sub
  exact ⟨r, mem, Set.Subset.antisymm sub (hd.2 ⟨r, rfl⟩ sub)⟩

theorem Sufficient.lower_bound (h : Sufficient P choices) (U : Set S.Srt) (s : S.Srt) :
    Nat.card {D // Boundary P U s D} ≤ (choices s).length := by
  have represented (D : {K // Boundary P U s K}) :
      ∃ i : Fin (choices s).length, demands P U ((choices s).get i) = D.val := by
    obtain ⟨r, mem, eq⟩ := h.includes_minimal P choices D.property
    obtain ⟨i, hi⟩ := List.get_of_mem mem
    exact ⟨i, by rw [hi, eq]⟩
  choose i hi using represented
  have inj : Function.Injective i := by
    intro D E e
    apply Subtype.ext
    rw [← hi D, ← hi E, e]
  simpa using Nat.card_le_card_of_injective i inj

variable [Finite S.Srt]

theorem minimal_below (U : Set S.Srt) (op : S.Op s) :
    ∃ D ⊆ demands P U op, Boundary P U s D :=
  exists_minimal_le_of_wellFoundedLT (fun K => ∃ r : S.Op s, demands P U r = K)
    (demands P U op) ⟨op, rfl⟩

theorem sufficient_iff_minimal :
    Sufficient P choices ↔ ∀ (U : Set S.Srt) (t : S.Srt) (D : Set (State S)),
      Boundary P U t D → ∃ r ∈ choices t, demands P U r = D := by
  constructor
  · exact fun h _ _ _ hd => h.includes_minimal P choices hd
  · intro covers U t op
    obtain ⟨D, sub, hd⟩ := minimal_below P U op
    obtain ⟨r, mem, eq⟩ := covers U t D hd
    exact ⟨r, mem, by rw [eq]; exact sub⟩

/-- One operator can have different obligations as the surrounding
context changes. Keep this dependence when choosing representatives. -/
def profile (op : S.Op s) : Set S.Srt → Set (State S) := fun U => demands P U op

def Relevant (s : S.Srt) : Set (Set S.Srt → Set (State S)) :=
  {p | (∃ op : S.Op s, profile P op = p) ∧ ∃ U, Boundary P U s (p U)}

noncomputable def representative (p : Relevant P s) : S.Op s :=
  Classical.choose p.property.1

omit [Finite S.Srt] in
theorem profile_representative (p : Relevant P s) :
    profile P (representative P p) = p.val :=
  Classical.choose_spec p.property.1

noncomputable def representatives (s : S.Srt) : List (S.Op s) :=
  letI : Fintype (Relevant P s) := Fintype.ofFinite _
  Finset.univ.toList.map (representative P)

theorem representatives_sufficient : Sufficient P (representatives P) := by
  apply (sufficient_iff_minimal P _).mpr
  intro U t D hd
  obtain ⟨o, ho⟩ := hd.1
  let p : Relevant P t := ⟨profile P o, ⟨o, rfl⟩, U, by rwa [show profile P o U = D from ho]⟩
  refine ⟨representative P p, List.mem_map.mpr ⟨p, ?_, rfl⟩, ?_⟩
  · simp
  · exact (congrFun (profile_representative P p) U).trans ho

theorem representatives_distinct (s : S.Srt) :
    ((representatives P s).map (profile P)).Nodup := by
  unfold representatives
  rw [List.map_map]
  apply List.Nodup.map
  · intro x y he
    simpa [Function.comp_def, profile_representative, Subtype.ext_iff] using he
  · exact Finset.nodup_toList _

/-- Every signature on finitely many sorts admits a finite basis.
No finiteness hypothesis on the collection of operators is required. -/
noncomputable def Catalogue.ofFiniteSorts (S : Signature) [Finite S.Srt] : Catalogue S where
  sorts :=
    letI : Fintype S.Srt := Fintype.ofFinite _
    Finset.univ.toList
  covers _ := by simp
  operators P := representatives P
  sufficient P := representatives_sufficient P

end Mettapedia.OSLF.Binding.FieldScopes.Inhabitation
