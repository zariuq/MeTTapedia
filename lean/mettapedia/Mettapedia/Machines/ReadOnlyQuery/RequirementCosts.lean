module

public import Mettapedia.Machines.ReadOnlyQuery.RemainingRequirements

/-!
# Sharp read counts for a question retained across extensions

The preparation knows the starting store, the tests and the whole list.
Later the only way to observe a slot is to read it. We count those reads,
including repeated addresses. All competing programs must be correct on
every extension, and their choice of address may depend on earlier answers.

After a pending result, every newly successful check has to inspect
every original hole. If each such key can be filled wrongly the same
bound holds for a still pending answer. A conflict can be witnessed by
one read, as can a remaining hole when every supplied value is allowed.
A one-read optimum on individual inputs can require different first keys.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Requirements

variable {K V : Type} {a b : Store K V} {allow : K → V → Bool} {ks : List K}
  {p : Program K (Option V) Answer}

def Solves (allow : K → V → Bool) (a : Store K V) (ks : List K)
    (p : Program K (Option V) Answer) : Prop :=
  ∀ b, Grows a b → (run b p).answer = ask allow b ks

def Optimum (allow : K → V → Bool) (a : Store K V) (ks : List K)
    (b : Store K V) (n : Nat) : Prop :=
  (∃ p, Solves allow a ks p ∧ (run b p).reads.length = n) ∧
  ∀ p, Solves allow a ks p → n ≤ (run b p).reads.length

variable [DecidableEq K]

theorem solves : Solves allow a ks (residual allow a ks) :=
  fun _ more => recovers more

theorem zero (old : ask allow a ks ≠ .pending) : Optimum allow a ks b 0 :=
  ⟨⟨_,solves,by rw [settled_cost b old]; rfl⟩,fun _ _ => Nat.zero_le _⟩

private theorem reads_key (ok : Solves allow a ks p) (more : Grows a b)
    {k : K} (gap : a k = none) (v : Option V)
    (different : ask allow b ks ≠ ask allow (Function.update b k v) ks) :
    k ∈ (run b p).reads.map Prod.fst := by
  by_contra absent
  let c := Function.update b k v
  have extends_a : Grows a c := by
    intro i x seen
    have ne : i ≠ k := fun he => by subst i; rw [gap] at seen; contradiction
    rw [show c i = b i from Function.update_of_ne ne _ _]
    exact more seen
  have eq : run c p = run b p := by
    apply run_eq_of_agrees
    intro r hr
    have ne : r.1 ≠ k := fun he => absent (List.mem_map.mpr ⟨r, hr, he⟩)
    exact (Function.update_of_ne ne _ _).trans (run_agrees b p r hr)
  exact different ((ok b more).symm.trans ((congrArg Observation.answer eq.symm).trans (ok c extends_a)))

private theorem sharp
    (necessary : ∀ p, Solves allow a ks p → ∀ k ∈ holes a ks, k ∈ (run b p).reads.map Prod.fst) :
    Optimum allow a ks b (holes a ks).length := by
  have least (q) (ok : Solves allow a ks q) :
      (holes a ks).length ≤ (run b q).reads.length := by
    have included : holes a ks ⊆ (run b q).reads.map Prod.fst := fun k h => necessary q ok k h
    simpa only [List.length_map] using
      (show (holes a ks).Nodup from List.nodup_dedup _).length_le_of_subset included
  exact ⟨⟨_,solves,Nat.le_antisymm (costs b) (least _ solves)⟩,least⟩

theorem complete_cost (more : Grows a b) (done : ask allow b ks = .ready) :
    Optimum allow a ks b (holes a ks).length := by
  apply sharp
  intro q ok k old
  obtain ⟨needed,absent⟩ := hole.mp old
  apply reads_key ok more absent none
  intro same
  obtain ⟨x,hit,_⟩ := ready.mp (same.symm.trans done) k needed
  simp at hit

theorem pending_cost (more : Grows a b) (still : ask allow b ks = .pending)
    (can_fail : ∀ k ∈ holes a ks, ∃ x, allow k x = false) :
    Optimum allow a ks b (holes a ks).length := by
  apply sharp
  intro q ok k old
  obtain ⟨x,bad⟩ := can_fail k old
  obtain ⟨needed,absent⟩ := hole.mp old
  apply reads_key ok more absent (some x)
  intro same
  have changed : ask allow (Function.update b k (some x)) ks = .blocked :=
    blocked.mpr ⟨k,needed,x,Function.update_self ..,bad⟩
  rw [← same,still] at changed
  contradiction

/-- Two inputs giving different answers force every program to make
at least one read on every input. An identified deciding slot attains it. -/
private theorem single (old : ask allow a ks = .pending)
    (different : ∃ c, Grows a c ∧ ask allow c ks ≠ .pending)
    (k : K) (test : Option V → Bool) (hit : test (b k) = true)
    (certain : ∀ c, Grows a c → test (c k) = true → ask allow c ks = ask allow b ks) :
    Optimum allow a ks b 1 := by
  constructor
  · refine ⟨.read k (fun v => if test v then .pure (ask allow b ks) else residual allow a ks),
      ?_, by simp [run,hit]⟩
    intro c more
    cases checked : test (c k) with
    | true => simpa [run,checked] using (certain c more checked).symm
    | false => simpa [run,checked] using (recovers (ks := ks) (allow := allow) more)
  · intro q ok
    cases q with
    | read => simp [run]
    | pure x =>
      obtain ⟨c,more,change⟩ := different
      exact False.elim (change ((ok c more).symm.trans ((ok a (fun _ _ h => h)).trans old)))

theorem conflict_cost (more : Grows a b) (old : ask allow a ks = .pending)
    (bad : ask allow b ks = .blocked) : Optimum allow a ks b 1 := by
  obtain ⟨k,present,x,seen,rejected⟩ := blocked.mp bad
  refine single old ⟨b,more,by simp [bad]⟩ k (fun v => v.any fun z => !(allow k z))
    (by simp [seen,rejected]) ?_
  intro c _ hit
  rw [bad,blocked]
  cases found : c k with
  | none => simp [found] at hit
  | some z => exact ⟨k,present,z,found,by simpa [found] using hit⟩

theorem presence_cost (old : ask allow a ks = .pending) (still : ask allow b ks = .pending)
    (possible : ∀ k ∈ ks, ∃ x, allow k x = true)
    (any : ∀ k ∈ ks, ∀ v, allow k v = true) : Optimum allow a ks b 1 := by
  obtain ⟨c,more,yes,_⟩ := fill possible (pending.mp old).2
  obtain ⟨k,needed,gap⟩ : ∃ k ∈ ks, b k = none := by
    by_contra no
    apply (pending.mp still).1
    intro k hk
    cases seen : b k with
    | none => exact False.elim (no ⟨k,hk,seen⟩)
    | some x => exact ⟨x,rfl,any k hk x⟩
  refine single old ⟨c,more,by simp [ready.mpr yes]⟩ k Option.isNone (by simp [gap]) ?_
  intro store _ missing
  rw [still,pending]
  constructor
  · intro all
    obtain ⟨x,value,_⟩ := all k needed
    simp [value] at missing
  · rintro ⟨j,hj,z,_,bad⟩
    simp [any j hj z] at bad

end Mettapedia.Machines.ReadOnlyQuery.Requirements
