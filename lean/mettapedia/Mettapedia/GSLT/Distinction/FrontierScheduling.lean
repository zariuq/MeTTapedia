module

public import Mettapedia.GSLT.Distinction.FrontierOccurrences

/-!
# Selective progress of an ordered frontier

Withholding a turn retains the occurrence, emits nothing and does not
mark it halted. Independent selections can commute on states without
commuting on the ordered history of emissions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger

variable {S I : Type*} {d : Ledger S I} (p : Stage d) (take : S → Bool)

/-- Disabled occurrences stutter. Their halt test stays unchanged. -/
def restrict : Stage d where
  system := ⟨fun s => if take s then p.system.step s else [], p.system.halted⟩
  emit := fun s => if take s then p.emit s else []
  inert s h := by simp [p.inert s h]
  localLaw s := by
    cases h : take s
    · simp only [OrderedSystem.advance,h,Bool.false_eq_true,↓reduceIte]
      refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, by simp⟩
      · simp
      · simp
    · simpa only [OrderedSystem.advance,h,↓reduceIte] using p.localLaw s

theorem turn (s : S) :
    (restrict p take).system.advance s = if take s then p.system.advance s else [s] := by
  cases h : take s <;> simp [restrict,OrderedSystem.advance,h]

def Preserves (test : S → Bool) : Prop :=
  ∀ s t, t ∈ p.system.advance s → test t = test s

theorem on_block {ss : List S} (active : ∀ s ∈ ss, take s = true) :
    advance (restrict p take) ss = advance p ss := by
  simp only [advance,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s h
  rw [turn,active s h,ite_eq_left rfl]

theorem off_block {ss : List S} (skip : ∀ s ∈ ss, take s = false) :
    advance (restrict p take) ss = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [advance,List.flatMap_cons,turn,skip s (by simp)]
    exact congrArg (s :: ·) (ih (fun x hx => skip x (List.mem_cons_of_mem _ hx)))

theorem after_turn (q : Stage d) (other : S → Bool)
    (stable : Preserves p other) (apart : ∀ s, take s = true → other s = false)
    (s : S) :
    advance (restrict q other) ((restrict p take).system.advance s) =
      if take s then p.system.advance s else (restrict q other).system.advance s := by
  rw [turn]
  split
  · rename_i h
    exact off_block _ _ (fun t ht => (stable s t ht).trans (apart s h))
  · simp [advance]

theorem commute (q : Stage d) (other : S → Bool)
    (stable : Preserves p other) (back : Preserves q take)
    (apart : ∀ s, take s = true → other s = false) (ss : List S) :
    advance (restrict q other) (advance (restrict p take) ss) =
      advance (restrict p take) (advance (restrict q other) ss) := by
  have reverse : ∀ s, other s = true → take s = false := by
    intro s h
    cases t : take s
    · rfl
    · rw [apart s t] at h; contradiction
  unfold advance
  rw [List.flatMap_assoc,List.flatMap_assoc]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s _
  change advance (restrict q other) ((restrict p take).system.advance s) =
    advance (restrict p take) ((restrict q other).system.advance s)
  rw [after_turn _ _ _ _ stable apart,after_turn _ _ _ _ back reverse]
  cases h : take s with
  | true => simp [turn,h,apart s h]
  | false => simp [turn,h]

theorem turns (n : ℕ) (xs : List S) :
    resume (List.replicate n p) xs = (advance p)^[n] xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,resume,ih,Function.iterate_succ_apply]

theorem trace_perm {ss : List S} (ok : d.Valid ss) {a b : List (Stage d)}
    (same : resume a ss = resume b ss) :
    (trace a ss).Perm (trace b ss) := by
  refine (List.perm_ext_iff_of_nodup (trace_nodup a ok) (trace_nodup b ok)).mpr fun i => ?_
  have split : i ∈ d.archive (resume a ss) ↔ i ∈ d.archive (resume b ss) := by rw [same]
  rw [mem_resume,mem_resume] at split
  by_cases old : i ∈ d.archive ss
  · exact iff_of_false (trace_fresh a ok old) (trace_fresh b ok old)
  simpa only [old,false_or] using split

theorem independent (q : Stage d) (other : S → Bool)
    (stable : Preserves p other) (back : Preserves q take)
    (apart : ∀ s, take s = true → other s = false) {ss : List S} (ok : d.Valid ss)
    (m n : ℕ) :
    let a := List.replicate m (restrict p take)
    let b := List.replicate n (restrict q other)
    resume (a ++ b) ss = resume (b ++ a) ss ∧
      (trace (a ++ b) ss).Perm (trace (b ++ a) ss) := by
  have exchange : Function.Commute (advance (restrict q other)) (advance (restrict p take)) :=
    commute p take q other stable back apart
  have same :
      resume (List.replicate m (restrict p take) ++ List.replicate n (restrict q other)) ss =
      resume (List.replicate n (restrict q other) ++ List.replicate m (restrict p take)) ss := by
    simp only [resume_append,turns]
    exact exchange.iterate_iterate n m ss
  exact ⟨same,trace_perm ok same⟩

namespace TwoJobs

abbrev Job := Bool × Bool

def ledger : Ledger Job Bool where
  past s := if s.2 then [s.1] else []
  future s := {b | s.2 = false ∧ b = s.1}

def finish : Stage ledger where
  system := ⟨fun s => if s.2 then [] else [(s.1,true)],Prod.snd⟩
  emit := fun s => if s.2 then [] else [s.1]
  inert s h := by change s.2 = true at h; simp [h]
  localLaw s := by
    rcases s with ⟨label,_|_⟩ <;> constructor <;>
      simp [OrderedSystem.advance,ledger,Set.subset_def]

def jobs : List Job := [(false,false),(true,false)]

def left := restrict finish (fun s => !s.1)
def right := restrict finish Prod.fst

theorem ok : ledger.Valid jobs := by
  constructor
  · simp [jobs,Apart,ledger]
  · simp [jobs,archive,ledger]

theorem ordered_history :
    resume [left,right] jobs = resume [right,left] jobs ∧
    trace [left,right] jobs = [false,true] ∧ trace [right,left] jobs = [true,false] ∧
    trace [left,right] jobs ≠ trace [right,left] jobs := by
  decide +kernel

theorem paused :
    advance left jobs = [(false,true),(true,false)] ∧
    (advance left jobs).all left.system.halted = false ∧
    trace [left,left] jobs = [false] := by
  decide +kernel

end TwoJobs

end Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger
