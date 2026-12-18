module

public import Mettapedia.Logic.TheoryModel.CommitmentFrontier
public import Mathlib.Topology.Compactness.Compact

/-!
# Disjunctive answers and individual witnesses

A set of proposed replies covers a class of models if each model accepts
some reply in the set. It need not accept every reply in the set. The
disjunction property asks for *some one* of them accepted everywhere.

The equivalence with materialization is the topological version of
the compactness argument for query answering (Lutz and Wolter, LMCS
2017, §3.2). Here validity of each individual reply is open on the
given model space. No effective enumeration of models is presumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.DisjunctiveAnswers

open Set CommitmentFrontier

variable {M A : Type*} (sat : M → A → Prop) (K : Set M)

def covers (S : Set A) := ∀ w ∈ K, ∃ a ∈ S, sat w a

def certainMember (S : Set A) := ∃ a ∈ S, a ∈ theoryOf sat K

def disjunctionProperty :=
  ∀ S : Set A, S.Finite → covers sat K S → certainMember sat K S

def materializable := theoryOf sat K ∈ profiles sat K

theorem materializable_iff :
    materializable sat K ↔ ∀ S, covers sat K S → certainMember sat K S := by
  constructor
  · rintro ⟨w,inK,eq⟩ S h
    obtain ⟨a,mem,ok⟩ := h w inK
    exact ⟨a,mem,eq ▸ (show a ∈ profile sat w from ok)⟩
  intro select
  by_contra no
  have extras : covers sat K (theoryOf sat K)ᶜ := by
    intro w inK
    by_contra! h
    apply no
    refine ⟨w,inK,Set.Subset.antisymm ?_ (fun _ known => known inK)⟩
    intro a ha
    by_contra fail
    exact h a fail ha
  obtain ⟨_,outside,inside⟩ := select _ extras
  exact outside inside

variable {sat K}

/-- In a compact class with open tests any covering family has a
finite covering subfamily. -/
theorem finite_cover [TopologicalSpace M] (compact : IsCompact K)
    (op : ∀ a, IsOpen {w | sat w a}) {S : Set A} (valid : covers sat K S) :
    ∃ B ⊆ S, B.Finite ∧ covers sat K B := by
  obtain ⟨s,h⟩ := compact.elim_finite_subcover (fun a : S => {w | sat w a.val})
    (fun a => op _) (by
      intro w hw
      obtain ⟨a,mem,ok⟩ := valid w hw
      exact mem_iUnion.mpr ⟨⟨a,mem⟩,ok⟩)
  refine ⟨Subtype.val '' (s : Set S),image_subset_iff.mpr (fun a _ => a.property),
    s.finite_toSet.image _,?_⟩
  intro w hw
  obtain ⟨a,ma,ok⟩ := mem_iUnion₂.mp (h hw)
  exact ⟨a,⟨a,ma,rfl⟩,ok⟩

theorem compact_iff [TopologicalSpace M] (compact : IsCompact K)
    (op : ∀ a, IsOpen {w | sat w a}) :
    disjunctionProperty sat K ↔ materializable sat K := by
  rw [materializable_iff]
  refine ⟨?_,fun all S _ => all S⟩
  intro small S valid
  obtain ⟨B,sub,fin,ok⟩ := finite_cover compact op valid
  obtain ⟨a,ma,yes⟩ := small _ fin ok
  exact ⟨a,sub ma,yes⟩

/-- A proof of a larger disjunction can contain arbitrary unused
replies. Taking an arbitrary member of every such proof is safe only
in the degenerate case where every possible reply is certain. -/
theorem arbitrary_iff {S : Set A} (fin : S.Finite) (ok : covers sat K S) :
    (∀ T : Set A, T.Finite → covers sat K T → T ⊆ theoryOf sat K) ↔
      theoryOf sat K = univ := by
  constructor
  · intro all
    refine eq_univ_of_forall fun a => ?_
    have more : covers sat K (insert a S) := by
      intro w hw
      obtain ⟨b,hb,yes⟩ := ok w hw
      exact ⟨b,mem_insert_of_mem _ hb,yes⟩
    exact all _ (fin.insert a) more (mem_insert _ _)
  intro eq _ _ _
  rw [eq]
  exact subset_univ _

theorem single (a : A) :
    covers sat K {a} ↔ a ∈ theoryOf sat K := by
  constructor
  · intro h w hw
    obtain ⟨_,rfl,yes⟩ := h w hw
    exact yes
  exact fun h _ hw => ⟨a,rfl,h hw⟩

/-- Minimal means inclusion-minimal, not necessarily minimum cardinality.
An empty answer records inconsistency and cannot supply a witness. -/
theorem minimal_iff (sat : M → A → Prop) (K : Set M) :
    disjunctionProperty sat K ↔
      ∀ S : Set A, S.Finite → Minimal (covers sat K) S → ∃ a, S = {a} := by
  constructor
  · intro dp S fin least
    obtain ⟨a,ma,yes⟩ := dp _ fin least.1
    have le := singleton_subset_iff.mpr ma
    exact ⟨a,Set.Subset.antisymm (least.2 ((single _).mpr yes) le) le⟩
  intro small S fin hit
  let P := {B : Set A | B ⊆ S ∧ covers sat K B}
  have few : P.Finite := fin.powerset.subset (fun _ h => h.1)
  obtain ⟨B,⟨sub,good⟩,minimal⟩ := few.exists_minimal ⟨S,Subset.rfl,hit⟩
  obtain ⟨a,e⟩ := small _ (fin.subset sub) ⟨good,fun C h le =>
    minimal ⟨Set.Subset.trans le sub,h⟩ le⟩
  subst B
  exact ⟨a,sub (mem_singleton _),(single _).mp good⟩

/-- Exactly the information about possible worlds seen by all
finite disjunctive queries. Ordinary certain answers see only their
intersection. No inclusion between the classes themselves is required. -/
theorem transfer_iff [TopologicalSpace M] (compact : IsCompact K)
    (op : ∀ a, IsOpen {w | sat w a}) (L : Set M) :
    (∀ S : Set A, S.Finite → covers sat K S → covers sat L S) ↔
      ∀ y ∈ L, ∃ x ∈ K, profile sat x ⊆ profile sat y := by
  constructor
  · intro all y hy
    by_contra fail
    have extras : covers sat K (profile sat y)ᶜ := by
      intro w hw
      by_contra! h
      exact fail ⟨w,hw,fun a ma => by_contra fun no => h a no ma⟩
    obtain ⟨B,sub,fin,ok⟩ := finite_cover compact op extras
    obtain ⟨a,ma,yes⟩ := all B fin ok y hy
    exact sub ma yes
  intro small S _ hit y hy
  obtain ⟨w,hw,le⟩ := small _ hy
  obtain ⟨a,ma,yes⟩ := hit w hw
  exact ⟨a,ma,le yes⟩

def nested (sat : M → A → Prop) (K : Set M) :=
  ∀ x ∈ K, ∀ y ∈ K, profile sat x ⊆ profile sat y ∨ profile sat y ⊆ profile sat x

/-- In a nested family each finite menu can be tested at one of
the actual worlds. This does not claim a least world for all menus. -/
theorem nested.menu (chain : nested sat K) (someWorld : K.Nonempty)
    {S : Set A} (fin : S.Finite) :
    ∃ x ∈ K, ∀ a ∈ S, sat x a → a ∈ theoryOf sat K := by
  classical
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x,h⟩ := someWorld
    exact ⟨x,h,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨x,hx,work⟩ := ih
    by_cases h : a ∈ theoryOf sat K
    · exact ⟨x,hx,by
        rintro b (rfl|hb)
        · exact fun _ => h
        exact work b hb⟩
    rw [mem_theoryOf] at h
    push Not at h
    obtain ⟨y,hy,fail⟩ := h
    rcases chain x hx y hy with sub|sub
    · refine ⟨x,hx,?_⟩
      rintro b (rfl|hb) ok
      · exact (fail (sub ok)).elim
      exact work b hb ok
    refine ⟨y,hy,?_⟩
    rintro b (rfl|hb) ok
    · exact (fail ok).elim
    exact work b hb (sub ok)

theorem nested.dp (chain : nested sat K) (someWorld : K.Nonempty) :
    disjunctionProperty sat K := by
  intro S fin hit
  obtain ⟨x,hx,test⟩ := chain.menu someWorld fin
  obtain ⟨a,ma,yes⟩ := hit x hx
  exact ⟨a,ma,test a ma yes⟩

theorem crossing (bad : ¬ nested sat K) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ a b, sat x a ∧ ¬ sat y a ∧ sat y b ∧ ¬ sat x b := by
  unfold nested at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,left,right⟩ := bad
  obtain ⟨a,xa,ya⟩ := not_subset.mp left
  obtain ⟨b,yb,xb⟩ := not_subset.mp right
  exact ⟨x,hx,y,hy,a,b,xa,ya,yb,xb⟩

/-- Requiring extraction also after restricting the possible worlds
is exactly the Ferrers condition. The obstruction uses just two worlds
and two candidate answers. -/
theorem hereditary_iff (sat : M → A → Prop) (K : Set M) :
    (∀ L ⊆ K, L.Nonempty → disjunctionProperty sat L) ↔ nested sat K := by
  constructor
  · intro all
    by_contra fail
    obtain ⟨x,hx,y,hy,a,b,xa,ya,yb,xb⟩ := crossing fail
    have test := all {x,y} (by rintro w (rfl|rfl); exact hx; exact hy) ⟨x,by simp⟩
    obtain ⟨c,mc,ok⟩ := test {a,b} (by simp) (by
      rintro w (rfl|rfl)
      · exact ⟨a,by simp,xa⟩
      exact ⟨b,by simp,yb⟩)
    rcases mc with rfl|rfl
    · exact ya (mem_theoryOf.mp ok (m := y) (by simp))
    exact xb (mem_theoryOf.mp ok (m := x) (by simp))
  intro chain L sub nonempty
  exact nested.dp (fun x hx y hy => chain x (sub hx) y (sub hy)) nonempty

namespace Controls

/-- All finite disjunctions admit extraction; there is no materialization.
The nonzero answers are an infinite cover but have no finite subcover. -/
def tail (n a : ℕ) := a = 0 ∨ n < a

theorem finite_only :
    disjunctionProperty tail univ ∧ ¬ materializable tail univ := by
  constructor
  · have le {m n : ℕ} (h : m ≤ n) : profile tail n ⊆ profile tail m :=
      fun _ ok => ok.imp_right (lt_of_le_of_lt h)
    exact nested.dp (fun x _ y _ => (le_total y x).imp le le) univ_nonempty
  intro mat
  obtain ⟨a,nonzero,eq⟩ := (materializable_iff ..).mp mat {k | k ≠ 0}
    (fun n _ => ⟨n+1,by simp,Or.inr (by omega)⟩)
  exact (lt_irrefl a) ((mem_theoryOf.mp eq (m := a) (mem_univ _)).resolve_left nonzero)

end Controls

end Mettapedia.Logic.TheoryModel.DisjunctiveAnswers
