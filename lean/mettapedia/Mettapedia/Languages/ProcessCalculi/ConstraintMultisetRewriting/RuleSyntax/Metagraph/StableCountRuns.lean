module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountGuards

/-! # Runs with possibly negative tests on invariant counts
The source and the specialized positive rules have identical transitions
in the chosen class. Conversely a fork found by the positive checker
outside the class can be replayed inside it: change only the protected
counts, preserving every enabled transition of the specialized program. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountRuns
open StableCountGuards (Agrees balanced watched residual counts_exact)
open Relation
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]
abbrev Law := StableCountGuards.Rule
abbrev Bag (A : Type) := Multiset A
abbrev Full (rs : List (Law A)) := StableCountGuards.Step rs
abbrev Bare (rs : List (Law A)) (env : A → Nat) := GroundBagConfluence.Step (residual rs env)

def mix (ws : List A) (fixed dynamic : Bag A) :=
  fixed.filter (fun a => a ∈ ws) + dynamic.filter (fun a => a ∉ ws)

theorem mix_count (ws : List A) (bank s : Bag A) (a : A) :
    (mix ws bank s).count a = if a ∈ ws then bank.count a else s.count a := by
  by_cases h : a ∈ ws <;> simp [mix,Multiset.count_add,h]

theorem agrees_mix (ws : List A) (bank s : Bag A) : Agrees ws bank.count (mix ws bank s) := by
  intro a ha; simp [mix_count,ha]

theorem restore (ws : List A) (x bank s : Bag A) (same : Agrees ws x.count s) :
    mix ws x (mix ws bank s) = s := by
  ext a; by_cases h : a ∈ ws <;> simp [mix_count,h]; exact same a h

theorem bare_mix {rs : List (Law A)} {env : A → Nat} {s t : Bag A} (h : Bare rs env s t) (bank : Bag A) :
    Bare rs env (mix (watched rs) bank s) (mix (watched rs) bank t) := by
  obtain ⟨low,mem,rest,h1,h2⟩ := h
  have sp := (counts_exact low s t).mp ⟨rest,h1,h2⟩
  refine ⟨low,mem,(counts_exact ..).mpr ?_⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  intro a; by_cases h : a ∈ watched rs
  · have empty (xs : List A) : (xs.filter fun x => decide (x ∉ watched rs)).count a = 0 := by
      apply List.count_eq_zero.mpr; simp [h]
    simp only [StableCountGuards.strip,empty,mix_count,ite_eq_left h,Nat.zero_le,Nat.add_zero,and_self]
  · simpa only [mix_count,ite_eq_right h] using sp a

theorem bare_mix_run {rs : List (Law A)} {env : A → Nat} {s t : Bag A} (h : ReflTransGen (Bare rs env) s t) (bank : Bag A) :
    ReflTransGen (Bare rs env) (mix (watched rs) bank s) (mix (watched rs) bank t) := by
  induction h with | refl => exact .refl | tail _ e ih => exact ih.tail (bare_mix e bank)

theorem project {rs : List (Law A)} (ok : balanced rs = true) {env : A → Nat} {s t : Bag A}
    (mode : Agrees (watched rs) env s) (h : ReflTransGen (Full rs) s t) :
    ReflTransGen (Bare rs env) s t ∧ Agrees (watched rs) env t := by
  induction h with
  | refl => exact ⟨.refl,mode⟩
  | tail _ step ih => exact ⟨ih.1.tail ((StableCountGuards.fibre_step rs ok env _ _ ih.2).mp step),
      fun a ha => (ih.2 a ha).trans (StableCountGuards.preserves ok step a ha)⟩

theorem lift {rs : List (Law A)} (ok : balanced rs = true) {env : A → Nat} {s t : Bag A}
    (mode : Agrees (watched rs) env s) (h : ReflTransGen (Bare rs env) s t) :
    ReflTransGen (Full rs) s t ∧ Agrees (watched rs) env t := by
  induction h with
  | refl => exact ⟨.refl,mode⟩
  | tail _ step ih => exact ⟨ih.1.tail ((StableCountGuards.fibre_step rs ok env _ _ ih.2).mpr step),
      fun a ha => (ih.2 a ha).trans (StableCountGuards.stripped_keeps rs env step a ha)⟩

def ConfluentAt (rs : List (Law A)) (env : A → Nat) : Prop :=
  ∀ s l r, Agrees (watched rs) env s → ReflTransGen (Full rs) s l →
    ReflTransGen (Full rs) s r → Join (ReflTransGen (Full rs)) l r

theorem mode_exact (rs : List (Law A)) (ok : balanced rs = true) (bank : Bag A) :
    Confluent (Bare rs bank.count) ↔ ConfluentAt rs bank.count := by
  constructor
  · intro conf s l r mode lrun rrun
    obtain ⟨ls,lc⟩ := project ok mode lrun
    obtain ⟨rr,rc⟩ := project ok mode rrun
    obtain ⟨z,lz,rz⟩ := conf _ _ _ ls rr
    exact ⟨z,(lift ok lc lz).1,(lift ok rc rz).1⟩
  · intro conf s l r ls rr
    let W := watched rs
    have left := bare_mix_run ls bank
    have right := bare_mix_run rr bank
    obtain ⟨z,lz,rz⟩ := conf _ _ _ (agrees_mix W bank s) (lift ok (agrees_mix W bank s) left).1 (lift ok (agrees_mix W bank s) right).1
    have lback := bare_mix_run (project ok (agrees_mix W bank l) lz).1 s
    have rback := bare_mix_run (project ok (agrees_mix W bank r) rz).1 s
    have keeps {x y : Bag A} (h : ReflTransGen (Bare rs bank.count) x y) : Agrees W x.count y := by
      induction h with
      | refl => intro a _; rfl
      | tail _ e ih => exact fun a ha => (ih a ha).trans (StableCountGuards.stripped_keeps _ _ e a ha)
    rw [restore W s bank l (keeps ls)] at lback
    rw [restore W s bank r (keeps rr)] at rback
    exact ⟨_,lback,rback⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountRuns
