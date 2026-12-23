module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentExecution

/-!
# Executing a finite local policy online

A preferred sequence distinguishes repeated offers by position. The
controller rechecks each preference on the actual next event. In the
absence of that offer it uses another allowed branch. Strict replay
of a specified receipt uses play, which never substitutes a branch.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Menu

variable (m : Menu f)

def picked (e : Firing A) (hint : Option ℕ) :=
  match hint.bind (atIndex m e) with
  | some b => some b
  | none => (indices m e).head?.bind (atIndex m e)

theorem picked_allowed {e : Firing A} {hint : Option ℕ} {b : Output f e}
    (hit : picked m e hint = some b) : permits m ⟨e,b⟩ := by
  apply (offered ..).mpr
  unfold picked at hit
  split at hit
  · rename_i h
    cases hit
    obtain ⟨i,_,read⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨i,read⟩
  · obtain ⟨i,_,read⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨i,read⟩

theorem picks (e : Firing A) (hint : Option ℕ)
    (ok : enabled (permits m) e.val) : ∃ b, picked m e hint = some b := by
  obtain ⟨⟨d,b⟩,eq,h⟩ := ok
  have same : d = e := Subtype.ext eq
  subst d
  obtain ⟨i,found⟩ := (offered ..).mp h
  have inside := (index_iff m e i).mpr ⟨b,found⟩
  unfold picked
  split
  · exact ⟨_,rfl⟩
  cases k : (indices m e).head? with
  | none =>
    rw [List.head?_eq_none_iff.mp k] at inside
    cases inside
  | some j =>
    have mem := List.mem_of_mem_head? k
    exact (index_iff ..).mp mem

def next (is : List ℕ) : Online.Next f :=
  fun rs e => picked m e is[rs.length]?

def safe (rs : List (Row f)) : Prop := ∀ r ∈ rs, permits m r

theorem resolves (is : List ℕ) :
    Online.Resolves (policy (permits m)) (safe m) (next m is) where
  sound rs old e b pick := by
    intro r mem
    rcases List.mem_append.mp mem with prev|last
    · exact old _ prev
    obtain rfl := List.mem_singleton.mp last
    exact picked_allowed m pick
  serves rs _ e d := by
    obtain ⟨p,q,h,pre⟩ := d
    exact picks m e _ ((domain _ _).mp ⟨q,h⟩ e.val
      (pre.subset (List.mem_append_right _ List.mem_cons_self)))

def controller (is : List ℕ) := Online.machine (next m is)

theorem selects (is : List ℕ) :
    Online.Selects (policy (permits m)) (controller m is) :=
  (resolves m is).selects (by intro r h; cases h)
    (fun _ ok p q fit => (words ..).mpr ⟨_,fit,ok⟩)

theorem follows {es : List (Firing A)} {is : List ℕ} {rs : List (Row f)}
    (compiled : rows m es is = some rs) :
    Follows (controller m is) [] rs rs := by
  suffices more : ∀ (start : List (Row f)) (hints : List ℕ), hints.drop start.length = is →
      Follows (controller m hints) start rs (start ++ rs) from
    more [] is rfl
  induction es generalizing is rs with
  | nil =>
    cases is <;> cases compiled
    intro start hints _
    exact (List.append_nil _).symm
  | cons e es ih =>
    cases is with
    | nil => cases compiled
    | cons i is =>
      simp only [rows,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at compiled
      obtain ⟨b,hit,rs,run,rfl⟩ := compiled
      intro start hints eq
      let r : Row f := ⟨e,b⟩
      have head : hints[start.length]? = some i := by
        simpa using congrArg List.head? eq
      have tail : hints.drop (start ++ [r]).length = is := by
        simp only [List.length_append,List.length_singleton]
        rw [← List.drop_drop,eq];rfl
      refine ⟨start ++ [r],(Online.read_iff (next m hints) start _ r).mpr ⟨?_,rfl⟩,?_⟩
      · change picked m e hints[start.length]? = some b
        rw [head,picked,Option.bind_some,hit]
      · simpa [r] using ih run (start ++ [r]) hints tail

theorem implements (p : History A) (q : History B) (is : List ℕ) (hit : (is,q) ∈ issue m p) :
    (controller m is).image p = some q := by
  obtain ⟨rs,compiled,seg⟩ := (play_iff ..).mp ((issued_iff ..).mp hit)
  exact (realizes ..).mpr ⟨_,_,follows m compiled,seg⟩

theorem implemented_iff (p : History A) (q : History B) :
    (∃ is, (controller m is).image p = some q) ↔ (lift (permits m)).carries p q := by
  constructor
  · rintro ⟨is,hit⟩
    exact (selects m is).sound p q hit
  · intro step
    obtain ⟨is,h⟩ := (exact ..).mpr step
    exact ⟨is,implements m p q is h⟩

end Menu

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
