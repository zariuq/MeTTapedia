module

public import Mettapedia.Machines.ImageDecision
public import Mettapedia.Machines.Places.CanonicalIndexRegion

/-!
# Deciding a bound argument when sort equality is exact

Without knowing how the application service works, stop at the first
call. The resulting partial test is complete for answers common to
all services. The bounded worker compares the two delayed views and
can answer either way. Failure to expose a difference is inconclusive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index.Question

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement

variable {N State : Type} {q : Question N} {units rest : Nat} {b : Bool}

def ready (q : Question N) : Bool :=
  quiet q.args 0 q.template && q.context[q.index]?.all (fun t => !hasCall t)

def compare (q : Question N) (test : Tree N → Tree N → Bool) : Bool :=
  match q.context[q.index]? with
  | none => false
  | some raw => test (form (Term.lift 0 (q.index+1) raw)) (form (fill q.args 0 q.template))

theorem independent (test : Tree N → Tree N → Bool) :
    q.usual stop test units = some (b,rest) →
      units = rest + 1 ∧ q.ready = true ∧ q.compare test = b := by
  intro answer
  have clear : hasCall (fill q.args 0 q.template) = false := by
    by_contra active
    simp [usual,ordinary,compute,stop_call _ _ _ (Bool.eq_true_of_not_eq_false active)] at answer
  have pureTarget := (both_keys stop 0 units _ clear).1
  have clean := (quiet_iff ..).mpr clear
  cases units with
  | zero => simp [usual,ordinary,pureTarget] at answer
  | succ n =>
    cases bound : q.context[q.index]? with
    | none =>
      simp [usual,ordinary,pureTarget,bound] at answer
      simp [ready,compare,bound,clean,answer]
    | some raw =>
      have inert : hasCall raw = false := by
        by_contra active
        have active' : hasCall (Term.lift 0 (q.index+1) raw) = true := by
          rw [lift_calls]
          exact Bool.eq_true_of_not_eq_false active
        simp only [usual,ordinary,pureTarget,bound] at answer
        simp [compute,stop_call _ _ _ active'] at answer
      rw [usual,ordinary_quiet _ _ bound inert clean] at answer
      obtain ⟨eq,rfl⟩ := Prod.mk.inj (Option.some.inj answer)
      simp [ready,compare,bound,clean,inert,eq]

theorem common (test : Tree N → Tree N → Bool) :
    (∀ call, q.usual call test units = some (b,rest)) ↔
      units = rest + 1 ∧ q.ready = true ∧ q.compare test = b := by
  constructor
  · intro all
    exact independent test (all stop)
  · rintro ⟨rfl,clean,rfl⟩ call
    obtain ⟨target,context⟩ := Bool.and_eq_true _ _ |>.mp clean
    cases bound : q.context[q.index]? with
    | none =>
      have pureTarget := (both_keys call 0 (rest+1) _ ((quiet_iff ..).mp target)).1
      simp [usual,ordinary,pureTarget,bound,compare]
    | some raw =>
      have inert : hasCall raw = false := by simpa [bound] using context
      rw [usual,ordinary_quiet _ _ bound inert target]
      simp [compare,bound]

/-- With no restrictions except reflexivity a negative answer about
two known types cannot be shared. An unbound index is different. -/
theorem common_no :
    (∀ call test, (∀ t, test t t = true) → q.usual call test units = some (false,rest)) ↔
      units = rest + 1 ∧ quiet q.args 0 q.template = true ∧ q.context[q.index]? = none := by
  constructor
  · intro always
    obtain ⟨paid,clean,refused⟩ := (common (fun _ _ => true)).mp
      (fun call => always call _ fun _ => rfl)
    refine ⟨paid,(Bool.and_eq_true _ _ |>.mp clean).1,?_⟩
    cases bound : q.context[q.index]? with
    | none => rfl
    | some => simp [compare,bound] at refused
  · rintro ⟨paid,clean,bound⟩ call test _
    exact (common test).mpr ⟨paid,by simp [ready,bound,clean],by simp [compare,bound]⟩ call

variable [DecidableEq N] (cache : History (Canonical.Request N) State)
  (safe : cache.hits ⊆ Canonical.machine.earlyRegion)

def probe (limit : Nat) (q : Question N) : Option Bool :=
  match q.context[q.index]? with
  | none => some false
  | some raw => Canonical.machine.verdict cache limit limit
      (true,weakened q.index raw) (true,domain q.args q.template)

def trial (limit units : Nat) (q : Question N) : Option (Bool × Nat) :=
  match units with
  | 0 => none
  | n+1 => if q.ready then (probe cache limit q).map (·,n) else none

include safe in
theorem probe_iff :
    (∃ limit, probe cache limit q = some b) ↔ q.compare Images.same = b := by
  unfold probe compare
  cases h : q.context[q.index]? with
  | none => simp
  | some raw =>
    dsimp only
    rw [Canonical.machine.eventually cache safe]
    conv_rhs => rw [Bool.eq_iff_iff,Images.same_iff]
    exact Iff.comm

include safe in
theorem trial_iff :
    (∃ limit, trial cache limit units q = some (b,rest)) ↔
      ∀ call, q.usual call Images.same units = some (b,rest) := by
  rw [common]
  cases units with
  | zero => simp [trial]
  | succ n =>
    cases h : q.ready with
    | false => simp [trial,h]
    | true =>
      simp only [trial,h,↓reduceIte,Option.map_eq_some_iff,Prod.mk.injEq,
        Nat.succ.injEq,true_and]
      rw [← probe_iff cache safe]
      constructor
      · rintro ⟨limit,_,hit,rfl,rfl⟩
        exact ⟨rfl,limit,hit⟩
      · rintro ⟨rfl,limit,hit⟩
        exact ⟨limit,_,hit,rfl,rfl⟩

end Mettapedia.Machines.SortSpelling.Index.Question
