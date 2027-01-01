module

public import Mettapedia.Machines.RegisterCode.PartialBlocks
public import Mettapedia.GSLT.Compilation.AnswerSearch.Reports

/-!
# Completed search and the empty exit

Read a graph of deterministic regions as search equations. The
ordinary continuation runs for each occurrence, in order. Only
completion with *zero* occurrences selects the absence arm. An
unsupported operation leaves the search open at the boundary of
the fragment. A surrounding evaluator can take over there.

The least finite reports of the equations agree in both directions
with the register machine's completed deliveries. The derivation
does not suppose that recursive calls terminate, or count an empty
prefix as evidence of completion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.PartialSearch

open AnswerSearch
open Mettapedia.Machines.RegisterCode
open Mettapedia.Machines.RegisterCode.Partial

variable {V K : Type} {act : Flow V K} {k : K} {xs : List V}

/-- On an ordinary bind, exhaustion contributes no answers. On a
case, the dialect determines which arm sees absence. -/
def branches (f : Frame V K) (ρ : Replies K V) : Report V → Search V
  | .done [] => match f.absent with
    | none => Search.exactList []
    | some next => ρ next
  | other => Search.feed (fun x => ρ (f.value x)) other

def step (act : Flow V K) (ρ : Replies K V) (x : K) : Search V :=
  match act x with
  | .finish .decline => fun r => r = .more []
  | .finish .empty => Search.exactList []
  | .finish (.one v) => Search.exactList [v]
  | .tail y => ρ y
  | .ask y f => fun r => ∃ s, ρ y s ∧ branches f ρ s r

theorem single (f : Frame V K) (ρ : Replies K V) (v : V) (xs : List V) :
    branches f ρ (.done [v]) (.done xs) ↔ ρ (f.value v) (.done xs) := by
  change (∃ front rest, ρ (f.value v) (.done front) ∧
    Report.done rest = Report.done [] ∧ xs = front ++ rest) ↔ _
  simp

/-- An empty visible list need not be a completed producer. -/
theorem suspended (f : Frame V K) (ρ : Replies K V) (vs xs : List V) :
    ¬ branches f ρ (.more vs) (.done xs) :=
  Search.series_no_end _ _ _

def Explains (act : Flow V K) (k : K) : Search V
  | .more vs => vs = []
  | .done vs => ∃ r n, Returns act k r n ∧ r.report = some vs

theorem single_prefix (f : Frame V K) (ρ : Replies K V) (v : V) (ys : List V) :
    branches f ρ (.done [v]) (.more ys) ↔ ρ (f.value v) (.more ys) := by
  change (_ ∨ ∃ u v', ρ (f.value v) (.done u) ∧
    Report.more v' = Report.done [] ∧ ys = u ++ v') ↔ _
  simp

theorem explains (act : Flow V K) : Reported (step act) ≤ Explains act := by
  apply Reported.least (D := Explains act) (fun _ => rfl)
  intro ρ child k report proof
  unfold step at proof
  cases eq : act k with
  | finish r =>
    cases r with
    | decline =>
      rw [eq] at proof
      cases proof
      rfl
    | empty =>
      rw [eq] at proof
      cases proof
      exact ⟨_,_,.finish eq,rfl⟩
    | one v =>
      rw [eq] at proof
      cases proof
      exact ⟨_,_,.finish eq,rfl⟩
  | tail x =>
    rw [eq] at proof
    have sub := child _ _ proof
    cases report with
    | more => exact sub
    | done =>
      obtain ⟨r,n,run,ok⟩ := sub
      exact ⟨r,_,.tail eq run,ok⟩
  | ask x f =>
    rw [eq] at proof
    obtain ⟨reported,produced,later⟩ := proof
    have sub := child _ _ produced
    cases reported with
    | more vs =>
      change vs = [] at sub
      subst vs
      change report = .more [] at later
      subst report
      rfl
    | done vs =>
      obtain ⟨r,n,run,published⟩ := sub
      cases r with
      | decline => cases published
      | empty =>
        have same := Option.some.inj published
        change [] = vs at same
        subst vs
        rw [branches] at later
        cases branch : f.absent with
        | none =>
          rw [branch] at later
          cases later
          exact ⟨_,_,.escape eq run branch,rfl⟩
        | some y =>
          rw [branch] at later
          have body := child y _ later
          cases report with
          | more => exact body
          | done =>
            obtain ⟨a,m,ret,ok⟩ := body
            exact ⟨a,_,.resume eq run branch ret,ok⟩
      | one v =>
        have same := Option.some.inj published
        change [v] = vs at same
        subst vs
        cases report with
        | more ys => exact child (f.value v) _ ((single_prefix ..).mp later)
        | done ys =>
          obtain ⟨a,m,ret,ok⟩ := child _ _ ((single ..).mp later)
          exact ⟨a,_,.resume eq run rfl ret,ok⟩

theorem produces {r : Reply V} {n : ℕ} (run : Returns act k r n)
    (published : r.report = some xs) : Reported (step act) k (.done xs) := by
  induction run generalizing xs with
  | @finish _ r eq =>
    refine .step (ρ := Reported (step act)) (fun _ _ h => h) ?_
    cases r <;> simp_all [Reply.report,step,Search.exactList]
  | tail eq _ ih =>
    refine .step (ρ := Reported (step act)) (fun _ _ h => h) ?_
    simpa only [step,eq] using ih published
  | @escape _ x f r _ eq _ exit ih =>
    refine .step (ρ := Reported (step act)) (fun _ _ h => h) ?_
    cases r with
    | decline => cases published
    | one => cases exit
    | empty =>
      change f.absent = none at exit
      rw [step,eq]
      exact ⟨.done [],ih rfl,by simp_all [branches,Reply.report,Search.exactList]⟩
  | @resume _ x f mid y _ _ _ eq _ branch _ ih rest =>
    refine .step (ρ := Reported (step act)) (fun _ _ h => h) ?_
    rw [step,eq]
    cases mid with
    | decline => cases branch
    | empty =>
      change f.absent = some y at branch
      exact ⟨.done [],ih rfl,by simpa only [branches,branch] using rest published⟩
    | one v =>
      change some (f.value v) = some y at branch
      cases branch
      exact ⟨.done [v],ih rfl,(single ..).mpr (rest published)⟩

/-- No cardinality assumption on the reported list is required. -/
theorem exact :
    Reported (step act) k (.done xs) ↔
      ∃ r n, Returns act k r n ∧ r.report = some xs :=
  ⟨explains act k (.done xs), fun ⟨_,_,h,done⟩ => produces h done⟩

theorem at_most_one (h : Reported (step act) k (.done xs)) : xs.length ≤ 1 := by
  obtain ⟨r,_,_,report⟩ := exact.mp h
  cases r <;> simp [Reply.report] at report <;> subst xs <;> simp

theorem bag (b : Multiset V) :
    Search.ends (Reported (step act) k) b ↔
      ∃ n r ys, slice act n (.run k (.root [])) = (.done r,n) ∧
        r.report = some ys ∧ (ys : Multiset V) = b := by
  constructor
  · rintro ⟨ys,h,rfl⟩
    obtain ⟨r,n,run,ok⟩ := exact.mp h
    exact ⟨n,r,ys,completes_iff.mpr ⟨run,le_rfl⟩,ok,rfl⟩
  · rintro ⟨n,r,ys,observed,ok,rfl⟩
    exact ⟨ys,exact.mpr ⟨r,n,(completes_iff.mp observed).1,ok⟩,rfl⟩

end Mettapedia.GSLT.Compilation.BottomUp.PartialSearch
