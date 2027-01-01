module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedSearch

/-!
# When a finite search has seen every answer

The test follows exactly the continuations reached by an answer. Every
invoked child must be complete, including children that produced no
answer. A request still ranging over unconstrained terms stays open.
This is sufficient for a finite decision even when some other part of
the same language has infinite search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedSearch

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence (Continuation Response answer Inspection)
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn (Body)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers)
open CallConversion (RequestAt Runs nested entries calls)

variable {size : Nat}

/-- A continuation is covered on all the replies it can receive. -/
def finished (ask : Replies) (done : RequestAt → Bool) : Continuation → Bool
  | .refuse | .fresh .. | .yield _ => true
  | .check e _ => e.elim
  | .invoke q next =>
    done (.inr q) && (ask (.inr q)).all fun v => finished ask done (next v)

theorem finished_covers {A : Answers} {ask : Replies} {done : RequestAt → Bool}
    (exactAt : ∀ q, done q = true → ∀ v, A q v → v ∈ ask q)
    (b : Continuation) (h : finished ask done b) (v : Response) (seen : Runs A (nested b) v) :
    v ∈ bodyAnswers (fun q => ask (.inr q)) b := by
  induction b with
  | refuse | fresh => exact False.elim seen
  | yield output => exact List.mem_singleton.mpr (show output = v from seen).symm
  | check e _ => exact e.elim
  | invoke q next ih =>
    rw [nested, CallConversion.invocation] at seen
    obtain ⟨r,got,rest⟩ := seen
    have parts := Bool.and_eq_true_iff.mp h
    have used := exactAt _ parts.1 r got
    exact List.mem_flatMap.mpr ⟨r,used,ih r (List.all_eq_true.mp parts.2 r used) rest⟩

/-- All representatives of a value, whenever that set is given finitely.
Soundness and exhaustiveness are separate conditions below. -/
abbrev Presentations := Pattern → List Pattern

variable (image : Image size) (present : Presentations) (hints : List Pattern)

def enough : Nat → RequestAt → Bool
  | 0, .inl s => (List.finRange size).all fun i =>
      (ScopedPatterns.run (image.rules.get i).left s).isEmpty
  | 0, .inr _ => false
  | n+1, .inl s =>
    (List.finRange size).all fun i =>
      let code := image.rules.get i
      (ScopedPatterns.run code.left s).all fun bs =>
        finished (levelWith image (fun _ => present) hints n)
          (enough n) (code.start i.val bs)
  | n+1, .inr (.inl (.step s)) =>
    (present s).all fun t => enough n (.inl t)
  | _+1, .inr (.inr (.supply _ names)) => names.isEmpty
  | _+1, .inr _ => true

variable {T : Setoid Pattern}
variable (all : ∀ x y, T.r x y → y ∈ present x)

include all in
private theorem lists {xs ys} (same : List.Forall₂ T.r xs ys) :
    ys ∈ List.sections (xs.map present) := by
  induction same with
  | nil => exact List.mem_singleton_self _
  | cons h _ ih =>
    rw [List.map_cons,List.sections]
    exact List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨_,all _ _ h,rfl⟩⟩

include all in
/-- A completed request lists every member of the least model, for
any exhaustive finite presentation of the conversion relation. -/
theorem enough_covers (n : Nat) (q : RequestAt) (h : enough image present hints n q)
    (v : Response) (seen : (calls T image).leastModel q v) :
    v ∈ levelWith image (fun _ => present) hints n q := by
  induction n generalizing q v with
  | zero =>
    obtain ⟨i,p,rfl,_⟩ := (CallConversion.one _ _ _ _).mp seen
    cases i with
    | child | read => cases h
    | root i =>
      simp only [enough, entries] at h
      have empty := List.isEmpty_iff.mp (List.all_eq_true.mp h i (List.mem_finRange i))
      have pos := Nat.zero_lt_of_lt p.2.isLt
      change 0 < (ScopedPatterns.run (image.rules.get i).left p.1).length at pos
      rw [empty] at pos
      exact False.elim ((Nat.lt_irrefl 0) pos)
  | succ n ih =>
    obtain ⟨i,p,rfl,good⟩ := (CallConversion.one _ _ _ _).mp seen
    rw [levelWith]
    cases i with
    | root i =>
      simp only [entries, enough, List.all_eq_true] at h
      -- Every binding selected by its ordinal is in the match list.
      have covered := h i (List.mem_finRange i) _ (List.get_mem _ p.2)
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
        ⟨_,List.get_mem _ p.2,finished_covers ih _ covered _ good⟩⟩
    | child =>
      obtain ⟨w,hit,rfl⟩ := (CallConversion.child_run T _ p _).mp good
      have left := all _ _ p.before
      have right := all _ _ p.after
      simp only [entries, enough] at h
      have earlier := ih _ (List.all_eq_true.mp h _ left) _ hit
      simp only [entries,advance,child]
      exact List.mem_flatMap.mpr ⟨_,left,List.mem_flatMap.mpr
        ⟨_,earlier,List.mem_map.mpr ⟨_,right,rfl⟩⟩⟩
    | read =>
      change p.response = v at good
      subst v
      cases p with
      | supply current names known selected =>
        change names.isEmpty = true at h
        rw [List.isEmpty_iff] at h
        subst names
        obtain ⟨proposal, entered⟩ := selected
        exact List.mem_map.mpr ⟨known, List.mem_eraseDups.mpr (List.mem_filterMap.mpr
          ⟨[], List.mem_append.mpr (.inl (List.mem_singleton_self _)), entered⟩), rfl⟩
      | fresh current x term result checked =>
        exact List.mem_map.mpr ⟨result,checked,rfl⟩
      | capture out raw shown same bs found =>
        exact List.mem_flatMap.mpr ⟨_,all _ _ same,List.mem_map.mpr ⟨_,found,rfl⟩⟩
      | relation name known args tuple shown actual same extra final matched merged =>
        exact List.mem_flatMap.mpr ⟨_,actual,List.mem_flatMap.mpr
          ⟨_,lists present all same,List.mem_filterMap.mpr
            ⟨_,matched,Option.map_eq_some_iff.mpr ⟨_,merged,rfl⟩⟩⟩⟩

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

/-- Keep the derivation together with the value. Two derivations of
the same edge may carry distinct labels or intermediate choices. -/
def witnesses (n : Nat) (s : Pattern) : List (Witness × Pattern) :=
  (levelWith (ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang) (fun _ => present) hints n (.inl s)).filterMap fun
    | .inl (.reduced result) => some result
    | _ => none

theorem mem_witnesses {n s w t} :
    (w,t) ∈ witnesses present hints env lang n s ↔
      answer (w,t) ∈ levelWith (ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang) (fun _ => present) hints n (.inl s) := by
  constructor
  · intro mem
    obtain ⟨v,h,e⟩ := List.mem_filterMap.mp mem
    rcases v with (pair | tuple) | bs <;> cases e
    exact h
  · intro h
    exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem witnesses_sound (valid : ∀ a b, b ∈ present a → T.r a b) {n s w t}
    (seen : (w,t) ∈ witnesses present hints env lang n s) :
    StepValid env lang s w t (.equational T) := by
  apply (CallConversion.returns_iff_valid_at T env lang .schematic s t w).mp
  rw [CallConversion.compile, CallFirings.Entry.returns_iff,
    ← Hosting.Premises.CallReturn.Program.leastModel_iff_derivable]
  exact sound_from (T := T) (present := fun _ => present)
    (fun t _ => valid t) _ _ _ _ _ ((mem_witnesses ..).mp seen)

include all in
theorem witnesses_complete {n s w t}
    (done : enough (ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang) present hints n (.inl s))
    (ok : StepValid env lang s w t (.equational T)) :
    (w,t) ∈ witnesses present hints env lang n s := by
  have yes := (CallConversion.returns_iff_valid_at T env lang .schematic s t w).mpr ok
  rw [CallConversion.compile, CallFirings.Entry.returns_iff,
    ← Hosting.Premises.CallReturn.Program.leastModel_iff_derivable] at yes
  exact (mem_witnesses ..).mpr (enough_covers _ present _ all n _ done _ yes)

/-- Identity presentations give the public step on syntax. One nested
rewrite adds two invocations, the request and its chosen rule.
Each unresolved request can use the proposals immediately. Enumeration
remains available regardless of which proposals were supplied. -/
def steps (n : Nat) (s : Pattern) (proposals : List Pattern := []) : List (Witness × Pattern) :=
  witnesses (fun x => [x]) proposals env lang (2 * n) s

def completeAt (n : Nat) (s : Pattern) (proposals : List Pattern := []) : Bool :=
  enough (ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang) (fun x => [x]) proposals (2 * n) (.inl s)

theorem steps_sound {n s w t proposals} (seen : (w,t) ∈ steps env lang n s proposals) :
    StepValid env lang s w t := by
  apply stepValid_presentation_of_equational (theory := ⊥) (fun _ _ => Iff.rfl) w
  exact witnesses_sound (fun x => [x]) proposals env lang
    (fun _ _ m => (List.mem_singleton.mp m).symm) seen

theorem steps_complete {n s w t proposals} (done : completeAt env lang n s proposals) (ok : StepValid env lang s w t) :
    (w,t) ∈ steps env lang n s proposals :=
  witnesses_complete (T := ⊥) (fun x => [x]) proposals (fun _ _ h => List.mem_singleton.mpr (Eq.symm h))
    env lang (n := 2 * n) done (stepValid_equational_of_presentation _ w ok)

/-- A finite absence is justified only by local coverage at this input. -/
theorem step_iff_of_complete {n s w t proposals} (done : completeAt env lang n s proposals) :
    StepValid env lang s w t ↔ (w,t) ∈ steps env lang n s proposals :=
  ⟨steps_complete env lang done, steps_sound env lang⟩

/-- Without a decision at any finite bound the same interpreter still
discovers each successful derivation. -/
theorem eventual_step {s w t} (proposals : List Pattern) :
    StepValid env lang s w t ↔ ∃ n, ∀ k ≥ n, (w,t) ∈ steps env lang k s proposals := by
  constructor
  · intro h
    have result := (CallConversion.returns_iff_checked env lang .schematic s t w).mpr
      ((checkStep_eq_some_iff env lang w).mpr h)
    obtain ⟨n,eventual⟩ := (answers_with unchanged_exact (ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang)
      proposals (.inl s)).complete _ result
    exact ⟨n, fun k hk => (mem_witnesses ..).mpr (eventual (2 * k) (by omega))⟩
  · rintro ⟨n,h⟩
    exact steps_sound env lang (h n le_rfl)

theorem step_iff {s w t} (proposals : List Pattern := []) :
    StepValid env lang s w t ↔ ∃ n, (w,t) ∈ steps env lang n s proposals := by
  constructor
  · intro h
    obtain ⟨n,seen⟩ := (eventual_step env lang proposals).mp h
    exact ⟨n,seen n le_rfl⟩
  · rintro ⟨_,seen⟩
    exact steps_sound env lang seen

#print axioms witnesses_complete
#print axioms step_iff_of_complete
#print axioms eventual_step
#print axioms step_iff

end Mettapedia.GSLT.Compilation.Correctness.ScopedSearch
