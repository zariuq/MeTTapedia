module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardAdmissions

/-! # Program-wide count-guard checking and counterexamples
A changing observed count, an insufficient rank, and a nonjoinable fork
are three different outcomes. A negative verdict includes actual source
bags for the guarded program, not just a failed specialized rule pair. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedOverlapCheck
open StableCountGuards (balanced watched residual Agrees)
open StableCountRuns (Law Bag Bare Full mix bare_mix_run)
open CountGuardBoundaries (Mode value materialize)
open CountGuardAdmissions (modes)
open Relation
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]
abbrev Plain (A : Type) := GroundBagConfluence.Rule A

structure Fork (A : Type) where
  entry : Bag A
  left : Bag A
  right : Bag A
  deriving DecidableEq

def peaks (ps : List (Plain A)) := ps.flatMap fun u => ps.map fun v =>
  let m := GroundBagConfluence.minimum u v
  Fork.mk m (GroundBagConfluence.issue u m) (GroundBagConfluence.issue v m)

theorem arms {ps : List (Plain A)} {f : Fork A} (h : f ∈ peaks ps) :
    GroundBagConfluence.Step ps f.entry f.left ∧ GroundBagConfluence.Step ps f.entry f.right := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  apply And.intro
  · apply (GroundBagConfluence.next_exact ..).mp
    exact List.mem_filterMap.mpr ⟨u,hu,by rw [ite_eq_left (show (u.1 : Bag A) ≤ GroundBagConfluence.minimum u v from le_sup_left)]⟩
  · apply (GroundBagConfluence.next_exact ..).mp
    exact List.mem_filterMap.mpr ⟨v,hv,by rw [ite_eq_left (show (v.1 : Bag A) ≤ GroundBagConfluence.minimum u v from le_sup_right)]⟩

def rankEverywhere (w : A → Nat) (rs : List (Law A)) :=
  (modes rs).all (fun bank => GroundBagConfluence.decreasesBy w (residual rs (value bank)))

def firstBad (w : A → Nat) (rs : List (Law A)) :=
  (modes rs).findSome? fun bank =>
    let ps := residual rs (value bank)
    ((peaks ps).find? fun f => !(GroundBagConfluence.joinableBy w ps f.left f.right)).map (bank,·)

theorem firstBad_none (w : A → Nat) (rs : List (Law A)) :
    firstBad w rs = none ↔ ∀ m ∈ modes rs, ∀ u ∈ residual rs (value m), ∀ v ∈ residual rs (value m),
      let ps := residual rs (value m)
      let min_ := GroundBagConfluence.minimum u v
      GroundBagConfluence.joinableBy w ps (GroundBagConfluence.issue u min_) (GroundBagConfluence.issue v min_) = true := by
  simp [firstBad,List.findSome?_eq_none_iff,List.find?_eq_none,peaks]

def actual (rs : List (Law A)) (m : Bag A) (f : Fork A) : Fork A :=
  ⟨mix (watched rs) m f.entry,mix (watched rs) m f.left,mix (watched rs) m f.right⟩

inductive Verdict (A : Type) where
  | changingGuard
  | unranked
  | confluent
  | conflict (fork : Fork A)
  deriving DecidableEq

def diagnose (w : A → Nat) (rs : List (Law A)) : Verdict A :=
  if !balanced rs then .changingGuard else if !rankEverywhere w rs then .unranked else
    match firstBad w rs with
    | none => .confluent
    | some (m,f) => .conflict (actual rs (materialize rs m) f)

theorem passes (w : A → Nat) (rs : List (Law A)) :
    diagnose w rs = .confluent ↔ balanced rs = true ∧ rankEverywhere w rs = true ∧ Confluent (Full rs) := by
  cases h : balanced rs with
  | false => simp [diagnose,h]
  | true =>
    cases ranked_ : rankEverywhere w rs with
    | false => simp [diagnose,h,ranked_]
    | true =>
      simp only [diagnose,h,ranked_,Bool.not_true,Bool.false_eq_true,ite_false,true_and]
      rw [← CountGuardAdmissions.all_modes rs h]
      have ranks := List.all_eq_true.mp ranked_
      have eq : firstBad w rs = none ↔ ∀ m ∈ modes rs, Confluent (Bare rs (value m)) := by
        rw [firstBad_none]
        constructor
        · intro all m hm
          apply ((GroundBagConfluence.check_by_exact w _).mp ?_).2
          simp only [GroundBagConfluence.checkBy,ranks m hm,Bool.true_and,List.all_eq_true]
          exact all _ hm
        · intro all m hm
          have ok := (GroundBagConfluence.check_by_exact w _).mpr ⟨ranks m hm,all m hm⟩
          simpa [GroundBagConfluence.checkBy,ranks m hm,List.all_eq_true] using ok
      rw [← eq]; cases firstBad w rs <;> simp

private theorem firstBad_some {w : A → Nat} {rs : List (Law A)} {m : Mode A} {f : Fork A}
    (h : firstBad w rs = some (m,f)) :
    m ∈ modes rs ∧ f ∈ peaks (residual rs (value m)) ∧ GroundBagConfluence.joinableBy w (residual rs (value m)) f.left f.right = false := by
  obtain ⟨bank,hit,found⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨peak,bad,e⟩ := Option.map_eq_some_iff.mp found
  cases e
  exact ⟨hit,List.mem_of_find?_eq_some bad,by simpa using List.find?_some bad⟩

theorem counterexample {w : A → Nat} {rs : List (Law A)} {f : Fork A} (out : diagnose w rs = .conflict f) :
    Full rs f.entry f.left ∧ Full rs f.entry f.right ∧ ¬ Join (ReflTransGen (Full rs)) f.left f.right := by
  cases ok : balanced rs <;> cases ranks : rankEverywhere w rs <;> simp [diagnose,ok,ranks] at out
  cases hb : firstBad w rs with
  | none => simp [hb] at out
  | some pair =>
    obtain ⟨m,raw⟩ := pair; simp [hb] at out; subst f
    obtain ⟨live,peak,bad⟩ := firstBad_some hb
    have ranked_ := List.all_eq_true.mp ranks m live
    obtain ⟨l,r⟩ := arms peak
    let W := watched rs
    let bank := materialize rs m
    have agrees (x : Bag A) : Agrees W (value m) (mix W bank x) := fun a ha =>
      (CountGuardBoundaries.materialize_counts rs m a ha).trans (StableCountRuns.agrees_mix W bank x a ha)
    have physical {x y : Bag A} (step : Bare rs (value m) x y) :
        Full rs (mix W bank x) (mix W bank y) :=
      (StableCountGuards.fibre_step rs ok (value m) _ _ (agrees x)).mpr
        (StableCountRuns.bare_mix step bank)
    refine ⟨physical l,physical r,?_⟩
    rintro ⟨z,lz,rz⟩
    have lhs := bare_mix_run (StableCountRuns.project ok (agrees raw.left) lz).1 raw.entry
    have rhs := bare_mix_run (StableCountRuns.project ok (agrees raw.right) rz).1 raw.entry
    rw [StableCountRuns.restore W raw.entry bank raw.left (StableCountGuards.stripped_keeps rs (value m) l)] at lhs
    rw [StableCountRuns.restore W raw.entry bank raw.right (StableCountGuards.stripped_keeps rs (value m) r)] at rhs
    have good := (GroundBagConfluence.joinable_exact _ ranked_ _ _).mpr ⟨_,lhs,rhs⟩
    rw [good] at bad; cases bad

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedOverlapCheck
