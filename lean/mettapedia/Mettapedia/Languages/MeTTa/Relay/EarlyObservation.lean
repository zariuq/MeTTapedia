module

public import Mettapedia.Languages.MeTTa.Relay.ScopedFrontier
public import Mettapedia.Logic.WorldModel.RefinedCounts

/-!
# Inspecting matches and inspecting their answers

Each alternative owns a scoped equation problem and a request program.
An alternative counts once if some possible completion satisfies its
test, even if its continuation returns multiple results. Distinct
occurrences of the same alternative count separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EarlyObservation

open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualResidual ContextualFrameWorklist ContextualAnswerRefinement
open Handler AllResults RetainedAnswers ScopedFrontier
open Mettapedia.Logic.WorldModel.ConditionalCounts

variable {S : Signature} {V W A : Type} {source : V → MetaArity S} {next : W → MetaArity S}

structure Alternative (source : V → MetaArity S) (next : W → MetaArity S) (A : Type) where
  problem : Problem source
  saved : Result problem
  before : Known (Reply source next)
  program : Program V (Reply source next) A

variable (after : Known (Reply source next))
    (rows : Multiset (Alternative source next A))
    (now : Set (Assignment source next))

def matched (r : Alternative source next A) : Set (Assignment source next) :=
  {w | Recovered r.saved w ∧ Extends after w}

def observed (test : Multiset A → Prop) (r : Alternative source next A) :
    Set (Assignment source next) :=
  {w | w ∈ matched after r ∧ test (complete w (RetainedAnswers.run r.before r.program))}

theorem observed_iff (r : Alternative source next A) (test : Multiset A → Prop)
    (safe : Preserves r.before after r.program) (w : Assignment source next) :
    w ∈ observed after test r ↔ Models w r.problem ∧ Extends after w ∧
      test (play (fun _ => w) r.program []) := by
  change (Recovered r.saved w ∧ Extends after w) ∧ _ ↔ _
  rw [recovered_iff,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun on => by
    rw [complete_preserves _ safe w on]

open Classical in
theorem observed_count (test : Multiset A → Prop)
    (safe : ∀ r ∈ rows, Preserves r.before after r.program) :
    hits (rows.map (observed after test)) now =
    rows.countP (fun r => ∃ w ∈ now, Models w r.problem ∧ Extends after w ∧
        test (play (fun _ => w) r.program [])) := by
  rw [hits,Multiset.countP_map,← Multiset.countP_eq_card_filter]
  apply Multiset.countP_congr rfl
  intro r hr
  apply propext
  constructor
  · rintro ⟨w,ok,here⟩
    exact ⟨w,here,(observed_iff after r test (safe r hr) w).mp ok⟩
  rintro ⟨w,here,ok⟩
  exact ⟨w,(observed_iff after r test (safe r hr) w).mpr ok,here⟩

theorem any_hit {B : Type*} (xs : Multiset B) (supports : B → Set (Assignment source next)) :
    0 < hits (xs.map supports) now ↔ ∃ w ∈ now, ∃ r ∈ xs, w ∈ supports r := by
  classical
  rw [hits,Multiset.countP_pos]
  constructor
  · rintro ⟨set,inRows,w,member,hw⟩
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp inRows
    exact ⟨w,hw,r,hr,member⟩
  rintro ⟨w,hw,r,hr,member⟩
  exact ⟨_,Multiset.mem_map.mpr ⟨r,hr,rfl⟩,w,member,hw⟩

/-- Testing for an empty match and testing for an empty set of
successful alternatives agree under every restriction exactly when
each world admitting a match admits a successful continuation. It need
not be the same continuation in each world. -/
theorem move_empty_iff (safe : ∀ r ∈ rows, Preserves r.before after r.program) :
    (∀ later ⊆ now, hits (rows.map (matched after)) later = 0 ↔
      hits (rows.map (observed after (· ≠ 0))) later = 0) ↔
    ∀ w ∈ now, Extends after w → (∃ r ∈ rows, Models w r.problem) →
      ∃ r ∈ rows, Models w r.problem ∧ play (fun _ => w) r.program [] ≠ 0 := by
  constructor
  · rintro same w hw answers ⟨r,hr,guard⟩
    have matching := (any_hit {w} rows (matched after)).mpr
      ⟨w,rfl,r,hr,(recovered_iff r.saved w).mpr guard,answers⟩
    have success := Nat.pos_of_ne_zero (fun no => matching.ne'
      ((same {w} (Set.singleton_subset_iff.mpr hw)).mpr no))
    obtain ⟨u,hu,b,hb,ok⟩ := (any_hit _ _ _).mp success
    cases Set.mem_singleton_iff.mp hu
    obtain ⟨holds,_,good⟩ := (observed_iff after b _ (safe b hb) _).mp ok
    exact ⟨b,hb,holds,good⟩
  intro enough later sub
  rw [← Nat.le_zero, ← Nat.le_zero, ← Nat.not_lt, ← Nat.not_lt, any_hit, any_hit]
  apply not_congr
  constructor
  · rintro ⟨w,here,r,hr,ok⟩
    obtain ⟨b,hb,proof,good⟩ := enough w (sub here) ok.2
      ⟨r,hr,(recovered_iff r.saved w).mp ok.1⟩
    exact ⟨w,here,b,hb,(observed_iff after b _ (safe b hb) _).mpr ⟨proof,ok.2,good⟩⟩
  rintro ⟨w,here,r,hr,ok⟩
  exact ⟨w,here,r,hr,ok.1⟩

/-- Committing to the match test *before* learning is stronger.
If there is a possible match now, every remaining world must already
have a successful alternative. Matching and succeeding only in the
same subset of worlds would not suffice. -/
theorem early_empty_iff (safe : ∀ r ∈ rows, Preserves r.before after r.program) :
    (∀ later ⊆ now, later.Nonempty →
      (hits (rows.map (matched after)) now = 0 ↔
       hits (rows.map (observed after (· ≠ 0))) later = 0)) ↔
    ((∃ w ∈ now, Extends after w ∧ ∃ r ∈ rows, Models w r.problem) →
      ∀ w ∈ now, Extends after w ∧
        ∃ r ∈ rows, Models w r.problem ∧ play (fun _ => w) r.program [] ≠ 0) := by
  constructor
  · rintro early ⟨v,hv,agree,r,hr,guard⟩ w hw
    have present := (any_hit now rows (matched after)).mpr
      ⟨v,hv,r,hr,(recovered_iff r.saved v).mpr guard,agree⟩
    have found := Nat.pos_of_ne_zero (fun no => present.ne'
      ((early {w} (Set.singleton_subset_iff.mpr hw) (Set.singleton_nonempty w)).mpr no))
    obtain ⟨u,hu,b,hb,ok⟩ := (any_hit _ _ _).mp found
    cases Set.mem_singleton_iff.mp hu
    obtain ⟨holds,on,good⟩ := (observed_iff after b _ (safe b hb) _).mp ok
    exact ⟨on,b,hb,holds,good⟩
  rintro cover later sub ⟨w,hw⟩
  rw [← Nat.le_zero, ← Nat.le_zero, ← Nat.not_lt, ← Nat.not_lt, any_hit, any_hit]
  apply not_congr
  constructor
  · rintro ⟨u,here,r,hr,ok⟩
    obtain ⟨on,b,hb,holds,good⟩ := cover
      ⟨u,here,ok.2,r,hr,(recovered_iff r.saved u).mp ok.1⟩ w (sub hw)
    exact ⟨w,hw,b,hb,(observed_iff after b _ (safe b hb) _).mpr ⟨holds,on,good⟩⟩
  rintro ⟨u,here,r,hr,ok⟩
  exact ⟨u,sub here,r,hr,ok.1⟩

end Mettapedia.Languages.MeTTa.Relay.EarlyObservation
