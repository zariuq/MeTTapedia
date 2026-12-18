module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairExecutions
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Nat.Pairing

/-!
# When the fairness quantifier is inhabited

The bound concerns commits that can actually become enabled. Neither
the ambient set of objects nor the syntax of an action is required to
be countable. Given an enumeration the scheduler below tries each
candidate infinitely often; a failed check is an idle step. Deriving
an enumeration from abstract countability uses choice and is not an
effective presentation theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairEnumeration

open OccurrenceCommits OccurrenceCommits.Liveness Settlement FairExecutions

variable {O R : Type*} [DecidableEq O] (label : O → R) (sys : Commit O R → Prop) (s : Finset O)

def reachable : Set (Commit O R) :=
  {c | sys c ∧ ∃ t, Reaches label sys s t ∧ Enabled label t c}

variable {label sys s}
variable (enumerate : ℕ → Option (reachable label sys s))

def pick (n : ℕ) (w : Finset O) : Option (Commit O R) :=
  match enumerate (Nat.unpair n).1 with
  | none => none
  | some c => if Enabled label w c.val then some c.val else none

def states : ℕ → Finset O
  | 0 => s
  | n+1 => (commitSystem label sys).withIdle.next (states n) (pick enumerate n (states n))

def scan : Run (commitSystem label sys).withIdle where
  state := states enumerate
  label n := pick enumerate n (states enumerate n)
  allowed n := by
    unfold pick
    split
    · trivial
    next c _ =>
      split
      · exact ⟨c.property.1,by assumption⟩
      · trivial
  step _ := rfl

theorem scan_fair (total : ∀ c, ∃ i, enumerate i = some c) : fair (scan enumerate) := by
  intro c hc always
  obtain ⟨m,on⟩ := always
  have ready (t : ℕ) (le : m ≤ t) : Enabled label ((scan enumerate).state t) c := by
    obtain ⟨a,yes,ok⟩ := on t le
    rw [liftTask_eq_iff.mp yes] at ok
    exact ok.2
  obtain ⟨ok,endAt⟩ := history (scan enumerate) m
  have offered : c ∈ reachable label sys s := ⟨hc,_,⟨_,ok,endAt⟩,ready m le_rfl⟩
  obtain ⟨i,listed⟩ := total ⟨c,offered⟩
  intro n
  let t := Nat.pair i (max n m)
  have late : max n m ≤ t := Nat.right_le_pair ..
  refine ⟨t,(le_max_left ..).trans late,liftTask_eq_iff.mpr ?_⟩
  have running : Enabled label (states enumerate t) c := ready t ((le_max_right ..).trans late)
  change pick enumerate t _ = some c
  simp only [pick,show (Nat.unpair t).1 = i by simp [t],listed,running,↓reduceIte]

theorem exists_fair (few : (reachable label sys s).Countable) :
    ∃ r : Run (commitSystem label sys).withIdle, r.state 0 = s ∧ fair r := by
  let _ : Encodable (reachable label sys s) := few.toEncodable
  exact ⟨scan Encodable.decode,rfl,scan_fair _ fun c => ⟨Encodable.encode c,Encodable.encodek _⟩⟩

theorem countable_of_cover (r : Run (commitSystem label sys).withIdle) (full : enough r) :
    (reachable label sys (r.state 0)).Countable := by
  have count := Set.countable_range r.label
  apply (count.preimage (Option.some_injective _)).mono
  rintro c ⟨hc,t,⟨p,ok,rfl⟩,on⟩
  have legal : IsRun label sys (r.state 0) (p ++ [c]) :=
    isRun_append_iff.mpr ⟨ok,isRun_cons_iff.mpr ⟨hc,on,IsRun.nil _⟩⟩
  exact appears r full legal (c := c) (by simp)

theorem inhabited (free : ConflictFree label sys s) :
    (∃ r : Run (commitSystem label sys).withIdle, r.state 0 = s ∧ fair r) ↔
      (reachable label sys s).Countable := by
  refine ⟨?_,exists_fair⟩
  rintro ⟨r,rfl,live⟩
  exact countable_of_cover r (enough_of_cofinal _ (cofinal_of_fair _ free live))

theorem may_iff_must (free : ConflictFree label sys s)
    (few : (reachable label sys s).Countable) (test : R → Bool) :
    MayPass label sys test s ↔ MustPass label sys test s := by
  refine ⟨must_of_may free,?_⟩
  obtain ⟨r,rfl,live⟩ := exists_fair few
  intro all
  obtain ⟨n,ok⟩ := all r rfl live
  exact ⟨_,⟨_,history r n⟩,ok⟩

namespace Examples

/-- Each publication is independent and can happen only once. -/
def publish (x : O) : Commit O O := ⟨∅,∅,{x},[]⟩

theorem independent (allowed : Set O) :
    ConflictFree id (· ∈ publish '' allowed) ∅ := by
  apply conflictFree_of_monotone
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨rfl,rfl⟩
  rintro _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩ diff
  have ne : x ≠ y := fun e => diff (congrArg publish e)
  simpa [publish]

theorem rights (allowed : Set O) :
    reachable id (· ∈ publish '' allowed) ∅ = publish '' allowed := by
  refine Set.Subset.antisymm (fun _ h => h.1) ?_
  rintro _ ⟨x,h,rfl⟩
  exact ⟨⟨x,h,rfl⟩,_,Reaches.refl _,by constructor <;> simp [publish]⟩

theorem can_serve (allowed : Set O) :
    (∃ r : Run (commitSystem id (· ∈ publish '' allowed)).withIdle, r.state 0 = ∅ ∧ fair r) ↔
      allowed.Countable := by
  rw [inhabited (independent allowed),rights]
  have injective : Function.Injective (publish (O := O)) := by
    intro x y e
    simpa [publish] using congrArg Commit.made e
  exact ⟨Set.countable_of_injective_of_countable_image injective.injOn,fun h => h.image _⟩

open scoped Classical

theorem finite_sets :
    ∃ r : Run (commitSystem id (· ∈ publish '' {x : Set ℕ | x.Finite})).withIdle,
      r.state 0 = ∅ ∧ fair r :=
  (can_serve _).mpr Set.Countable.ofPred_finite

theorem all_sets :
    ¬ ∃ r : Run (commitSystem id (· ∈ publish '' (Set.univ : Set (Set ℕ)))).withIdle,
        r.state 0 = ∅ ∧ fair r := by
  intro h
  have few := Set.countable_univ_iff.mp ((can_serve _).mp h)
  obtain ⟨f,onto⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f onto

end Examples

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairEnumeration
