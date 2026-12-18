module

public import Mettapedia.Logic.TheoryModel.Withdrawal
public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathMemory

/-!
# Grouped substitution and cancellation of open requests

A model is a permitted, typed substitution. A sentence asks if
reselection is sound on one request. The client sees equality of
untagged answer supports for the remaining batch, not a vector of
per-request answers. Only named requests can be withdrawn.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathWithdrawal

open _root_.CategoryTheory
open Mettapedia.Logic.TheoryModel
open OpenPathMemory ReviewPolicySieve
open DependentMotiveDemand (openMotive)

variable {n : ℕ}

abbrev Action (n : ℕ) := Loop ⟶ space n

def resolved (τ : Action n) (i : Fin n) := bit openMotive (τ ≫ task i) = true

variable (A : Set (Action n))

def sat (τ : A) (i : Fin n) := resolved τ.val i

open Classical in
noncomputable def testBatch (S : Set (Fin n)) (τ : Action n) :=
  pool S.toFinset τ .revisit = pool S.toFinset τ .renew

theorem model (S : Set (Fin n)) (τ : A) :
    τ ∈ models (sat A) S ↔ testBatch S τ.val := by
  classical
  rw [testBatch,exact_pool]
  simp only [Set.mem_toFinset,mem_models,sat,resolved]

variable (K S T : Set (Fin n))

def Equivalent :=
  ∀ D ⊆ K, ∀ τ ∈ A, testBatch (S \ D) τ ↔ testBatch (T \ D) τ

theorem exact_iff :
    Equivalent A K S T ↔ Withdrawal.key (sat A) K S = Withdrawal.key (sat A) K T := by
  rw [Withdrawal.exact_iff]
  constructor
  · intro test D permitted
    exact Set.ext fun τ => (model ..).trans
      ((test D permitted τ τ.property).trans (model ..).symm)
  intro same D ok τ mem
  rw [← model A (S \ D) ⟨τ,mem⟩,← model A (T \ D) ⟨τ,mem⟩,same D ok]

variable {G : Type*} (group : Fin n → G)

/-- All and only the allowed tests needed for the comparison:
coordinates in a group agree on whether renewal is safe. -/
def grouped : Set (Action n) :=
  {τ | ∀ i j, group i = group j → (resolved τ i ↔ resolved τ j)}

theorem exact_probe :
    ∃ τ : grouped group, ∀ i, sat (grouped group) τ i ↔ group i ∈ group '' S := by
  classical
  obtain ⟨visit,h⟩ := realizes_bits fun i => decide (group i ∈ group '' S)
  have read (i : Fin n) : resolved visit i ↔ group i ∈ group '' S := by
    rw [resolved,h,decide_eq_true_eq]
  exact ⟨⟨visit,fun i j eq => by rw [read,read,eq]⟩,read⟩

theorem consequences (j : Fin n) :
    j ∈ theoryOf (sat (grouped group)) (models (sat (grouped group)) S) ↔
      group j ∈ group '' S := by
  constructor
  · intro yes
    obtain ⟨τ,h⟩ := exact_probe S group
    exact (h j).mp ((mem_theoryOf.mp yes) (m := τ) (fun i hi => (h i).mpr ⟨i,hi,rfl⟩))
  · rintro ⟨i,hi,eq⟩ τ all
    exact (τ.property i j eq).mp (all hi)

theorem model_eq :
    models (sat (grouped group)) S = models (sat (grouped group)) T ↔
      group '' S = group '' T := by
  constructor
  · intro eq
    apply Set.Subset.antisymm
    · rintro _ ⟨i,h,rfl⟩
      rw [← consequences, ← eq,consequences]
      exact ⟨_,h,rfl⟩
    · rintro _ ⟨i,h,rfl⟩
      rw [← consequences,eq,consequences]
      exact ⟨_,h,rfl⟩
  · intro eq
    rw [← models_theoryOf_models (Sat := sat (grouped group)) S,
      ← models_theoryOf_models (Sat := sat (grouped group)) T]
    apply congrArg
    ext i
    rw [consequences,consequences,eq]

def liveNames := (S ∩ K) \ (group ⁻¹' (group '' (S \ K)))

def summary := (group '' (S \ K),liveNames K S group)

theorem summary_iff :
    Equivalent (grouped group) K S T ↔ summary K S group = summary K T group := by
  have eq (X : Set (Fin n)) :
      Withdrawal.undetermined (sat (grouped group)) K X = liveNames K X group := by
    ext i
    simp only [Withdrawal.undetermined,Withdrawal.permanent,liveNames,
      Set.mem_sdiff,Set.mem_preimage,consequences]
  rw [exact_iff,Withdrawal.key,Withdrawal.key,Prod.mk.injEq,eq,eq,Withdrawal.permanent,
    Withdrawal.permanent,model_eq]
  rw [summary,summary,Prod.mk.injEq]

open scoped Classical

abbrev Name (g : G) := {i : Fin n // group i = g ∧ i ∈ K}

def HasAnchor (g : G) := ∃ i, group i = g ∧ i ∉ K

abbrev Cell (g : G) := Set (Name K group g) ⊕ Subtype (fun _ : Unit => HasAnchor K group g)

abbrev Memory := ∀ g, Cell K group g

noncomputable def compress : Memory K group := fun g =>
  if h : g ∈ group '' (S \ K) then
    .inr ⟨(),by
      obtain ⟨i,hi,eq⟩ := h
      exact ⟨i,eq,hi.2⟩⟩
  else .inl {i | i.1 ∈ S}

def disclose (g : G) : Cell K group g → Set (Fin n)
  | .inl ids => Subtype.val '' ids
  | .inr _ => {i | group i = g ∧ i ∉ K}

def expand (memory : Memory K group) :=
  {i : Fin n | ∃ g, group i = g ∧ i ∈ disclose K group g (memory g)}

variable (memory : Memory K group)

theorem at_cell {i : Fin n} {g : G} (eq : group i = g) :
    i ∈ expand K group memory ↔ i ∈ disclose K group g (memory g) := by
  constructor
  · rintro ⟨k,same,h⟩
    rwa [eq.symm.trans same]
  exact fun h => ⟨g,eq,h⟩

theorem anchored (g : G) :
    g ∈ group '' (expand K group memory \ K) ↔ (memory g).isRight := by
  constructor
  · rintro ⟨i,⟨hit,named⟩,eq⟩
    rw [at_cell K group memory eq] at hit
    cases h : memory g with
    | inr => rfl
    | inl ids =>
      rw [h] at hit
      obtain ⟨j,_,rfl⟩ := hit
      exact (named j.property.2).elim
  · intro yes
    cases h : memory g with
    | inl ids => rw [h] at yes; contradiction
    | inr flag =>
      obtain ⟨i,eq,ok⟩ := flag.property
      refine ⟨i,⟨?_,ok⟩,eq⟩
      rw [at_cell K group memory eq,h]
      exact ⟨eq,ok⟩

theorem roundtrip : compress K (expand K group memory) group = memory := by
  funext g
  by_cases fixed : g ∈ group '' (expand K group memory \ K)
  · have right := (anchored K group memory g).mp fixed
    rw [compress,dite_eq_left fixed]
    cases h : memory g with
    | inl => rw [h] at right; contradiction
    | inr flag => congr 1
  rw [compress,dite_eq_right fixed]
  have no := mt (anchored K group memory g).mpr fixed
  cases h : memory g with
  | inr => rw [h] at no; contradiction
  | inl ids =>
    congr 1
    ext i
    change i.1 ∈ expand K group memory ↔ i ∈ ids
    rw [at_cell K group memory i.2.1,h]
    exact ⟨fun ⟨_,mem,eq⟩ => Subtype.ext eq ▸ mem,fun mem => ⟨i,mem,rfl⟩⟩

theorem compression_eq :
    compress K S group = compress K T group ↔ Equivalent (grouped group) K S T := by
  rw [summary_iff,summary,summary,Prod.mk.injEq]
  constructor
  · intro h
    have anchors (U : Set (Fin n)) (g : G) :
        g ∈ group '' (U \ K) ↔ (compress K U group g).isRight := by
      unfold compress
      split <;> simp_all
    have eq : group '' (S \ K) = group '' (T \ K) := by
      ext g
      rw [anchors,h,anchors]
    refine ⟨eq,?_⟩
    ext i
    by_cases named : i ∈ K
    · by_cases hidden : group i ∈ group '' (T \ K)
      · simp [liveNames,eq,hidden]
      have same := congrFun h (group i)
      rw [compress,compress,dite_eq_right hidden,
        dite_eq_right (show group i ∉ group '' (S \ K) by rwa [eq])] at same
      have atI := Set.ext_iff.mp (Sum.inl.inj same) (⟨i,rfl,named⟩ : Name K group (group i))
      simp only [liveNames, Set.mem_sdiff,Set.mem_inter_iff,named,eq,Set.mem_preimage,hidden]
      simpa using atI
    · simp [liveNames,named]
  rintro ⟨eq,names⟩
  funext g
  by_cases fixed : g ∈ group '' (S \ K)
  · rw [compress,compress,dite_eq_left fixed,dite_eq_left (show g ∈ group '' (T \ K) by rwa [← eq])]
  rw [compress,compress,dite_eq_right fixed,dite_eq_right (show g ∉ group '' (T \ K) by rwa [← eq])]
  congr 1
  ext i
  have x := Set.ext_iff.mp names i.1
  simpa [liveNames,i.2.1,i.2.2,← eq,fixed] using x

theorem card_cell (g : G) :
    Fintype.card (Cell K group g) =
      2 ^ Fintype.card (Name K group g) + if HasAnchor K group g then 1 else 0 := by
  unfold Cell
  rw [Fintype.card_sum,Fintype.card_set]
  split <;> simp_all

section Counting

variable [Fintype G]

noncomputable def cost := ∏ g : G,
  (2 ^ Fintype.card (Name K group g) + if HasAnchor K group g then 1 else 0)

theorem states : Fintype.card (Memory K group) = cost K group := by
  unfold Memory cost
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun g _ => card_cell K group g

theorem lower_bound {B : Type*} [Fintype B] (record : Set (Fin n) → B)
    (sufficient : ∀ S T, record S = record T → Equivalent (grouped group) K S T) :
    cost K group ≤ Fintype.card B := by
  rw [← states]
  apply Fintype.card_le_of_injective (fun m => record (expand K group m))
  intro i j eq
  have same := (compression_eq K _ _ group).mpr (sufficient _ _ eq)
  rwa [roundtrip,roundtrip] at same

theorem attained :
    ∃ record : Set (Fin n) → Fin (cost K group),
      ∀ S T, record S = record T ↔ Equivalent (grouped group) K S T := by
  let e := Fintype.equivFinOfCardEq (states K group)
  exact ⟨fun S => e (compress K S group),fun S T =>
    e.injective.eq_iff.trans (compression_eq K S T group)⟩

end Counting

def collective (_ : Fin n) : Unit := ()

theorem together :
    cost K collective = 2 ^ Fintype.card K + if (∃ i, i ∉ K) then 1 else 0 := by
  simp [cost,Name,collective,HasAnchor]

theorem two_states (n : ℕ) :
    cost (∅ : Set (Fin (n+1))) collective = 2 := by
  rw [together]
  simp

theorem full_cost (n : ℕ) :
    cost (Set.univ : Set (Fin n)) collective = 2 ^ n := by
  rw [together]
  simp

variable {H : Type*} (L : Set (Fin n)) (new : Fin n → H)

def Changes :=
  ∃ change : Memory K group → Memory L new,
    ∀ S, change (compress K S group) = compress L S new

theorem hull (S : Set (Fin n)) : Withdrawal.hull (sat (grouped group)) K S =
    S ∪ group ⁻¹' (group '' (S \ K)) := by
  ext i
  simp only [Withdrawal.hull,Withdrawal.permanent,Set.mem_union,Set.mem_preimage,consequences]

theorem compression_hull :
    compress K S group = compress K T group ↔
      Withdrawal.hull (sat (grouped group)) K S = Withdrawal.hull (sat (grouped group)) K T := by
  rw [compression_eq,exact_iff,Withdrawal.hull_eq]

theorem changes_hull : Changes K group L new ↔
    ∀ S, Withdrawal.hull (sat (grouped group)) K S ⊆
      Withdrawal.hull (sat (grouped new)) L S := by
  constructor
  · rintro ⟨change,rule⟩ S
    apply Withdrawal.maximal
    rw [← exact_iff,← compression_eq,← rule,← rule]
    apply congrArg change
    rw [compression_hull,Withdrawal.hull_idem]
  intro le
  refine ⟨fun m => compress L (expand K group m) new,fun S => ?_⟩
  let T := expand K group (compress K S group)
  have old := (compression_hull K T S group).mp (roundtrip ..)
  have x : T ⊆ Withdrawal.hull (sat (grouped new)) L S :=
    (Set.subset_union_left (s := T)).trans (old.le.trans (le S))
  have y : S ⊆ Withdrawal.hull (sat (grouped new)) L T :=
    (Set.subset_union_left (s := S)).trans (old.ge.trans (le T))
  apply (compression_hull L T S new).mpr
  exact Set.Subset.antisymm
    ((Withdrawal.hull_mono _ x).trans (Withdrawal.hull_idem ..).le)
    ((Withdrawal.hull_mono _ y).trans (Withdrawal.hull_idem ..).le)

/-- A permanent request hides every different member of its group.
The transfer works exactly when every old such masking pair remains
a masking pair. No order between the two groupings is assumed. -/
theorem changes_iff : Changes K group L new ↔
    ∀ i ∉ K, ∀ j, j ≠ i → group i = group j → i ∉ L ∧ new i = new j := by
  rw [changes_hull]
  simp only [hull]
  constructor
  · intro incl i permanent j diff same
    have mem : j ∈ ({i} : Set _) ∪ new ⁻¹' (new '' ({i} \ L)) :=
      incl {i} (Or.inr (show group j ∈ group '' ({i} \ K) from ⟨i,⟨rfl,permanent⟩,same⟩))
    obtain ⟨k,⟨atI,notL⟩,eq⟩ := mem.resolve_left diff
    obtain rfl : k = i := atI
    exact ⟨notL,eq⟩
  rintro ok S j (present|hidden)
  · exact .inl present
  obtain ⟨i,⟨inside,permanent⟩,same⟩ := hidden
  by_cases eq : j = i
  · exact .inl (eq.symm ▸ inside)
  obtain ⟨fixed,moved⟩ := ok i permanent j eq same
  exact Or.inr (show new j ∈ new '' (S \ L) from ⟨i,⟨inside,fixed⟩,moved⟩)

theorem no_late_split :
    ¬ Changes (∅ : Set (Fin 2)) collective ∅ id := by
  intro h
  have eq := ((changes_iff ..).mp h 0 (by simp) 1 (by decide) rfl).2
  exact (by decide : (0 : Fin 2) ≠ 1) eq

theorem no_late_release :
    ¬ Changes (∅ : Set (Fin 2)) collective {0} collective := by
  intro h
  exact ((changes_iff ..).mp h 0 (by simp) 1 (by decide) rfl).1 rfl

theorem from_individual : Changes K id L new :=
  (changes_iff ..).mpr fun _ _ _ ne eq => (ne eq.symm).elim

theorem from_cancellable : Changes Set.univ group L new :=
  (changes_iff ..).mpr fun _ impossible => (impossible (Set.mem_univ _)).elim

end Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathWithdrawal
