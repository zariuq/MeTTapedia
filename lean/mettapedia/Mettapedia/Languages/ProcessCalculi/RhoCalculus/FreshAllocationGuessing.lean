module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocationPool
public import Mettapedia.ProbabilityTheory.FiniteGuessing

/-! # Guessing an allocated ρ name by structural equality

Fix the visible world, pool and observer strategy. A probe is an arbitrary
ρ expression. The reply tells the observer whether the expression denotes
the hidden atom modulo the established structural congruence. All negative
replies are identical, so a strategy determines one all-misses branch.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation.Pool

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.ProbabilityTheory.FiniteGuessing (Strategy attempts attempts_length)
open scoped ENNReal

/-- Even a compound spelling can denote at most one distinct atom. -/
theorem denotes_unique {expression : Pattern} {a b : String}
    (first : StructuralCongruence expression (.fvar a))
    (second : StructuralCongruence expression (.fvar b)) : a = b := by
  by_contra different
  have count := (Reduction.nameCount_SC [a] first).symm.trans (Reduction.nameCount_SC [a] second)
  simp [Reduction.nameCount, Ne.symm different] at count

/-- Stop on success and continue only on a miss. The history contains
the actual expressions previously tried, most recent first. -/
inductive Won (policy : Strategy Pattern) (atom : String) : Nat → List Pattern → Prop
  | hit {n history query} : policy history = some query → StructuralCongruence query (.fvar atom) →
      Won policy atom (n+1) history
  | miss {n history query} : policy history = some query → ¬ StructuralCongruence query (.fvar atom) →
      Won policy atom n (query :: history) → Won policy atom (n+1) history

theorem won_iff (policy : Strategy Pattern) (a : String) (q : Nat) (history : List Pattern) :
    Won policy a q history ↔ ∃ expr ∈ attempts policy q history, StructuralCongruence expr (.fvar a) := by
  induction q generalizing history with
  | zero => constructor <;> intro impossible
            · cases impossible
            · simp [attempts] at impossible
  | succ n ih =>
    cases decision : policy history with
    | none =>
      constructor
      · intro w; cases w <;> simp_all
      · simp [attempts, decision]
    | some e =>
      simp only [attempts, decision, List.mem_cons]
      constructor
      · intro w
        cases w with
        | hit picked hit =>
          obtain rfl := Option.some.inj (picked.symm.trans decision)
          exact ⟨_, Or.inl rfl, hit⟩
        | miss picked _ rest =>
          obtain rfl := Option.some.inj (picked.symm.trans decision)
          obtain ⟨term, mem, eq⟩ := (ih _).mp rest
          exact ⟨term, Or.inr mem, eq⟩
      · rintro ⟨term, rfl | mem, eq⟩
        · exact .hit decision eq
        · by_cases found : StructuralCongruence e (.fvar a)
          · exact .hit decision found
          · exact .miss decision found ((ih _).mpr ⟨term, mem, eq⟩)

open scoped Classical in
/-- The support of all queries on the miss branch contains at most q
successful secrets, even with repeats, early withdrawal or compound probes. -/
theorem winning_card (eligible : Finset String) (policy : Strategy Pattern) (q : Nat) :
    (eligible.filter (fun a => Won policy a q [])).card ≤ q := by
  classical
  let tried := (attempts policy q []).toFinset
  let accepts := fun e : Pattern => eligible.filter (fun a => StructuralCongruence e (.fvar a))
  have event : eligible.filter (fun a => Won policy a q []) = tried.biUnion accepts := by
    ext a
    simp only [Finset.mem_filter, won_iff, Finset.mem_biUnion, accepts, tried, List.mem_toFinset]
    constructor
    · rintro ⟨ha, e, he, eq⟩; exact ⟨e, he, ha, eq⟩
    · rintro ⟨e, he, ha, eq⟩; exact ⟨ha, e, he, eq⟩
  have atMostOne (e : Pattern) : (accepts e).card ≤ 1 := Finset.card_le_one.mpr fun _ h _ k =>
    denotes_unique (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2
  rw [event]
  have combined := Finset.card_biUnion_le_card_mul tried accepts 1 fun e _ => atMostOne e
  rw [Nat.mul_one] at combined
  exact combined.trans ((attempts policy q []).toFinset_card_le.trans (attempts_length policy q []))

/-- Uniform conditional law over the eligible atoms. The tested
relation is structural congruence on ρ expressions. -/
theorem adaptive_bound {pool : List String} {reserved : Finset String}
    (live : (available pool reserved).Nonempty) (policy : Strategy Pattern) (q : Nat) :
    (law pool reserved live).toOuterMeasure {a | Won policy a q []} ≤
      min 1 (q / ((available pool reserved).card : ℝ≥0∞)) := by
  classical
  rw [law_event]
  apply le_min
  · calc
      _ ≤ (available pool reserved).card / ((available pool reserved).card : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast Finset.card_filter_le _ _) _
      _ ≤ 1 := ENNReal.div_self_le_one
  · exact ENNReal.div_le_div_right (by exact_mod_cast winning_card (available pool reserved) policy q) _

/-- First draw the public history, then allocate from the pool still
available at that history. The observer may use the history when
choosing its strategy and budget. Its success probability is bounded
by the average of the corresponding one-world bounds. -/
theorem public_history_bound {View : Type*} (prior : PMF View)
    (pool : View → List String) (reserved : View → Finset String)
    (live : ∀ v, (available (pool v) (reserved v)).Nonempty)
    (policy : View → Strategy Pattern) (budget : View → Nat) :
    (prior.bind fun v => (law (pool v) (reserved v) (live v)).map (Prod.mk v)).toOuterMeasure
      {p | Won (policy p.1) p.2 (budget p.1) []} ≤
      ∑' v, prior v * min 1 (budget v / ((available (pool v) (reserved v)).card : ℝ≥0∞)) := by
  rw [PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro v
  dsimp only
  rw [PMF.toOuterMeasure_map_apply]
  exact mul_le_mul_right (adaptive_bound (live v) (policy v) (budget v)) _

/-- The same distribution supports actual firings of the authored root
rule. This ties the probability bound to the allocated handle. -/
theorem replay_and_bound {pool : List String} {world : Pattern} {reserved : Finset String}
    (snapshot : support? world = some reserved) (live : (available pool reserved).Nonempty)
    (body : Pattern) (policy : Strategy Pattern) (q : Nat) :
    (∀ a ∈ (law pool reserved live).support,
      config (reserve world a) (Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar (.fvar a) body) ∈
        Mettapedia.OSLF.MeTTaIL.Engine.rewriteStepWithPremisesUsing (allocator pool) language
          (config world (restrict body))) ∧
    (law pool reserved live).toOuterMeasure {a | Won policy a q []} ≤
      min 1 (q / ((available pool reserved).card : ℝ≥0∞)) :=
  ⟨fun a ha => authored_allocation snapshot body ((supported_iff live a).mp ha), adaptive_bound live policy q⟩

/-- With a support-restricted name language, no guess can reach outside
the observer's authority. This holds for each eligible atom. -/
theorem authorized_never_wins {pool : List String} {held reserved : Finset String}
    {policy : Strategy Pattern} {q : Nat} {a : String} (restricted : held ⊆ reserved)
    (allowed : ∀ e ∈ attempts policy q [], Authorized held e)
    (eligible : a ∈ available pool reserved) : ¬ Won policy a q [] := by
  intro hit
  obtain ⟨e, tried, eq⟩ := (won_iff _ _ _ _).mp hit
  have occurs := Reduction.nameCount_SC [a] eq
  have heldAtom := allowed e tried a (by rw [occurs]; simp [Reduction.nameCount])
  exact (Finset.mem_sdiff.mp eligible).2 (restricted heldAtom)

/-- Once the handle has been disclosed, a legal single query succeeds
even using a quote/drop spelling. -/
theorem disclosed_wins {held : Finset String} {a : String} (has : a ∈ held) :
    let query : Pattern := .apply "NQuote" [.apply "PDrop" [.fvar a]]
    Authorized held query ∧ Won (fun _ => some query) a 1 [] :=
  ⟨(after_disclosure has).1, .hit rfl (after_disclosure has).2⟩

/-- A diagnostic interface exposing the entire successor configuration
reveals the last reservation directly. -/
def lastReservation? : Pattern → Option Pattern
  | .apply "Config" [.apply "WorldExtend" [_, .fvar a], _] => some (.fvar a)
  | _ => none

/-- An observer with this extra interface recovers every draw in one
guess. The public snapshot in the guessing bound precedes allocation. -/
theorem fullConfiguration_wins {pool : List String} {reserved : Finset String}
    (live : (available pool reserved).Nonempty) (world body : Pattern) :
    (law pool reserved live).toOuterMeasure
      {a | Won (fun _ => lastReservation? (config (reserve world a) body)) a 1 []} = 1 := by
  have all : {a | Won (fun _ => lastReservation? (config (reserve world a) body)) a 1 []} =
      Set.univ := Set.eq_univ_of_forall fun _ => .hit rfl (.refl _)
  rw [all, PMF.toOuterMeasure_apply]
  simp

/-- Under the unrevealed uniform draw, a single well-chosen quote/drop
probe attains the one-guess bound exactly. -/
theorem one_probe_probability {pool : List String} {reserved : Finset String} {a : String}
    (eligible : a ∈ available pool reserved) :
    let query : Pattern := .apply "NQuote" [.apply "PDrop" [.fvar a]]
    (law pool reserved ⟨a,eligible⟩).toOuterMeasure
      {b | Won (fun _ => some query) b 1 []} = ((available pool reserved).card : ℝ≥0∞)⁻¹ := by
  dsimp only
  have event : {b | Won (fun _ => some (.apply "NQuote" [.apply "PDrop" [.fvar a]])) b 1 []} = {a} := by
    ext b
    constructor
    · rintro h
      obtain ⟨q, tried, eq⟩ := (won_iff _ b 1 []).mp h
      simp only [attempts, List.mem_singleton] at tried
      subst q
      exact denotes_unique eq (.quote_drop _)
    · rintro rfl
      exact .hit rfl (.quote_drop _)
  rw [event, PMF.toOuterMeasure_apply_singleton]
  exact law_apply_of_mem _ eligible

/-- With the first handle publicly known, the second allocation draws
from a pool smaller by one. Its conditional guessing bound uses that
remaining cardinality. -/
theorem bound_after_draw {pool : List String} {reserved : Finset String} {world : Pattern}
    (snapshot : support? world = some reserved) {a : String} (first : a ∈ available pool reserved)
    (live : (available pool (insert a reserved)).Nonempty) (policy : Strategy Pattern) (q : Nat) :
    (law pool (insert a reserved) live).toOuterMeasure {b | Won policy b q []} ≤
      min 1 (q / (((available pool reserved).card - 1 : Nat) : ℝ≥0∞)) := by
  have count := congrArg Finset.card (remaining snapshot first).2
  rw [Finset.card_erase_of_mem first] at count
  simpa only [count] using adaptive_bound live policy q

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation.Pool
