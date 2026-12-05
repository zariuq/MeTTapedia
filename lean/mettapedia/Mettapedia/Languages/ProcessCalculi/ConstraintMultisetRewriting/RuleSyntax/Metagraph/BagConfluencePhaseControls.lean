import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluencePhases

/-! # Affirmative and adverse schedules for code replacement
The edit below replaces one ruleset by another and keeps the data bag.
Both separate versions can be confluent while timing the edit before
or after one firing leaves distinct terminal bags. -/
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits.Phases.Controls
open GroundBagConfluence _root_.Relation
open Mettapedia.Logic.Relation (Confluent IsNormal)
open Mettapedia.Logic.Relation.TerminalPhase (Step.edit Step.fire)
private def edge (i j : Nat) : GroundBagConfluence.Rule Nat := ([i],[j])
private def rank_ (a : Nat) := 3-a
private def versions (before after : List (GroundBagConfluence.Rule Nat)) (phase : Fin 2) :=
  if phase=0 then after else before

private def fork_ := versions [edge 0 1] [edge 0 2]
private def joined := versions [edge 0 1] [edge 0 2,edge 1 2]
private def loop := versions [edge 0 0] []
private def bag (a : Nat) : Bag Nat := [a]
private theorem use {p : List (GroundBagConfluence.Rule Nat)} {x y : Nat} (h : edge x y ∈ p) :
    GroundBagConfluence.Step p (bag x) (bag y) :=
  ⟨_,h,0,by simp [bag,edge],by simp [bag,edge]⟩

theorem separate_green_timing_red :
    checkBy rank_ (fork_ 0)=true ∧ checkBy rank_ (fork_ 1)=true ∧
      Phases.check rank_ (List.finRange 2) 0 fork_=false := by decide +kernel

/-- Two actual schedules: the old firing then the edit, or the edit then
the new firing. Neither result has a successor in its reached phase. -/
theorem incompatible_schedules :
    let go := Runs countdown fork_
    ReflTransGen go (1,bag 0) (0,bag 1) ∧ ReflTransGen go (1,bag 0) (0,bag 2) ∧
      IsNormal go (0,bag 1) ∧ IsNormal go (0,bag 2) ∧ bag 1≠bag 2 := by
  let go := Runs countdown fork_
  have edit_ (a : Nat) : go (1,bag a) (0,bag a) := .edit rfl
  have early : go (1,bag 0) (1,bag 1) := .fire (use (by decide : edge 0 1 ∈ fork_ 1))
  have late : go (0,bag 0) (0,bag 2) := .fire (use (by decide : edge 0 2 ∈ fork_ 0))
  have normal (a : Nat) (ne : a ≠ 0) : IsNormal go (0,bag a) := by
    intro z move
    cases move with
    | edit h => change 0=_+1 at h; omega
    | fire h =>
      obtain ⟨r,mem,rest,hx,_⟩ := h
      obtain rfl : r=edge 0 2 := List.mem_singleton.mp mem
      have count := congrArg (Multiset.count 0) hx
      have zero : (bag a).count 0=0 := Multiset.count_eq_zero.mpr (by simp [bag,Ne.symm ne])
      rw [zero] at count; simp [edge] at count
  exact ⟨(ReflTransGen.single early).tail (edit_ 1),(ReflTransGen.single (edit_ 0)).tail late,
    normal 1 (by decide),normal 2 (by decide),by decide⟩

theorem repair_later : Confluent (Runs countdown joined) :=
  ((countdown_exact rank_ joined).mp (by decide +kernel)).2

/-- A transient self-loop never needed to decrease the final ranking.
A computation can stay there forever; the finite-run joining theorem
does not guarantee that it will request the edit. -/
theorem earlier_loop :
    Confluent (Runs countdown loop) ∧ decreasesBy rank_ (loop 1)=false ∧
      Runs countdown loop (1,bag 0) (1,bag 0) :=
  ⟨((countdown_exact rank_ loop).mp (by decide +kernel)).2,by decide,
    .fire (use (by decide : edge 0 0 ∈ loop 1))⟩

private def catalyst (x y : Nat) : PositiveBagOverlaps.Law Nat := ⟨[x],[3],[],[y]⟩
private def catalytic (i : Fin 2) := if i=0 then [catalyst 0 2,catalyst 1 2] else [catalyst 0 1]

/-- Without the catalyst the two outputs cannot meet. That apparent
conflict is impossible at a real firing: its read witness is present in
the minimum enabling bag and survives both paths. -/
theorem read_witness_matters :
    Confluent (Mettapedia.Logic.Relation.TerminalPhase.Step countdown
      (fun i => PositiveBagOverlaps.Step (catalytic i))) ∧
    joinableBy rank_ ((catalytic 0).map PositiveBagOverlaps.lower) (bag 0) (bag 1)=false := by
  exact ⟨((positive_schedule rank_ catalytic).mp (by decide +kernel)).2,by decide +kernel⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits.Phases.Controls
