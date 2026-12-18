module

public import Mettapedia.Logic.Metaphysics.ObservableReports
public import Mettapedia.GSLT.Dynamics.ExperimentalTransport
public import Mathlib.Data.List.MinMax

/-!
# When a question changes the world

A finite dialogue is the binary-response fragment of the free resumption
algebra. Here a probe may change the state. Snapshot answers, adaptive
interaction and replay of the actual sequence of replies are separate
observations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.InteractiveReports

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree
open ExperimentalTransport Mettapedia.InformationTheory

variable {S V W : Type}

def program : DecisionTree W → Client ℕ Bool W
  | answer w => ResumptionAlgebra.pure w
  | query i l r => ResumptionAlgebra.perform i fun b => cond b (program r) (program l)

def dialogue : Client ℕ Bool W → DecisionTree W :=
  ResumptionAlgebra.fold answer fun i k => query i (k false) (k true)

theorem section_program (d : DecisionTree W) : dialogue (program d) = d := by
  induction d with
  | answer => rfl
  | query i l r hl hr => exact congrArg₂ (query i) hl hr

theorem section_dialogue (p : Client ℕ Bool W) : program (dialogue p) = p := by
  induction p with
  | mk a k ih =>
    cases a with
    | inl w =>
      have empty : k = PEmpty.elim := by funext b; exact b.elim
      rw [empty]
      rfl
    | inr i =>
      let ask := @ResumptionAlgebra.perform ℕ (fun _ => Bool) W i
      change ask (fun b => cond b (program (dialogue (k true)))
        (program (dialogue (k false)))) = ask k
      apply congrArg ask
      funext b
      cases b
      · exact ih false
      · exact ih true

abbrev Instrument (S : Type) := ℕ → S → S × Bool

def interact (M : Instrument S) : DecisionTree W → S → S × W
  | answer w, s => (s, w)
  | query i l r, s =>
    let z := M i s
    if z.2 then interact M r z.1 else interact M l z.1

def snapshot (M : Instrument S) (s : S) (i : ℕ) := (M i s).2

theorem program_bind (d : DecisionTree V) (k : V → DecisionTree W) :
    program (d.bind k) =
      ResumptionAlgebra.bind (program d) (fun v => program (k v)) := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    apply congrArg (@ResumptionAlgebra.perform ℕ (fun _ => Bool) W i)
    funext b
    cases b
    · exact hl
    · exact hr

theorem interact_bind (M : Instrument S) (d : DecisionTree V)
    (k : V → DecisionTree W) (s : S) :
    interact M (d.bind k) s = interact M (k (interact M d s).2) (interact M d s).1 := by
  induction d generalizing s with
  | answer => rfl
  | query i l r hl hr =>
    cases h : (M i s).2 <;> simp [DecisionTree.bind, interact, h, hl, hr]

/-- Inline a sub-instrument at every question. This is valid for changing
worlds too: the next call receives the state left by the last one. -/
theorem interact_relay (M : Instrument S) (m : ℕ → DecisionTree Bool)
    (d : DecisionTree W) (s : S) :
    interact M (relay m d) s = interact (fun i => interact M (m i)) d s := by
  induction d generalizing s with
  | answer => rfl
  | query i l r hl hr =>
    rw [relay, interact_bind, interact]
    cases (interact M (m i) s).2 <;> simp [hl, hr]

/-- A deterministic instrument on a finite state space is a special case
of the stochastic experimental semantics. -/
theorem play_program [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    (M : Instrument S) (d : DecisionTree W) (s : S) :
    play (fun i z => Prob.dirac (M i z)) (program d) s = Prob.dirac (interact M d s) := by
  induction d generalizing s with
  | answer => rfl
  | query i l r hl hr =>
    let D : World ℕ S Bool := fun i z => Prob.dirac (M i z)
    change Prob.bind (Prob.dirac (M i s))
      (fun z => play D (cond z.2 (program r) (program l)) z.1) = _
    rw [Prob.bind_dirac, interact]
    cases h : (M i s).2
    · exact hl _
    · exact hr _

/-- Passivity is relative to the available questions. A counter or an
invisible log may still be changing. -/
def Passive (M : Instrument S) : Prop :=
  ∀ s i, snapshot M (M i s).1 = snapshot M s

theorem Passive.frozen {M : Instrument S} (h : Passive M) (d : DecisionTree W) (s : S) :
    (interact M d s).2 = d.run (snapshot M s) := by
  induction d generalizing s with
  | answer => rfl
  | query i l r hl hr =>
    rw [interact, run]
    change _ = cond (M i s).2 _ _
    cases (M i s).2 <;> simp [hl, hr, h s i]

/-- A two-question client is enough for the converse. Its first reply
is ignored; it returns the second. -/
theorem passive_iff (M : Instrument S) :
    Passive M ↔ ∀ (d : DecisionTree Bool) s, (interact M d s).2 = d.run (snapshot M s) := by
  refine ⟨fun h => h.frozen, ?_⟩
  intro all s i
  funext j
  let read : DecisionTree Bool := query j (.answer false) (.answer true)
  have he := all (.query i read read) s
  cases h : (M j (M i s).1).2 <;> simpa [interact, run, snapshot, read, h] using he

theorem log_is_passive (x : ℕ → Bool) :
    Passive (fun i (seen : List ℕ) => (i :: seen, x i)) := fun _ _ => rfl

theorem passivity_not_restoration (x : ℕ → Bool) :
    (interact (fun i (seen : List ℕ) => (i :: seen, x i))
      (.query 0 (.answer false) (.answer true)) []).1 ≠ [] := by
  cases h : x 0 <;> simp [interact, h]

/-- A script can challenge the next address as well as supply its reply.
A wrong address or a read past the script latches failure. -/
def script : Instrument (Option Tape)
  | i, some ((j, b)::rest) => if i = j then (some rest, b) else (none, false)
  | _, _ => (none, false)

theorem failed_script (d : DecisionTree W) :
    (interact script d none).1 = none := by
  induction d with
  | answer => rfl
  | query _ _ _ l => exact l

theorem script_checks (d : DecisionTree W) (log : Tape) (a : W) :
    interact script d (some log) = (some [], a) ↔ d.Derives log a := by
  induction d generalizing log with
  | answer w =>
    constructor
    · intro he
      change (some log, w) = (some [], a) at he
      obtain ⟨empty, rfl⟩ := Prod.mk.inj he
      rw [Option.some.inj empty]
      exact .answer _
    · intro h
      cases h
      rfl
  | query i l r hl hr =>
    constructor
    · intro ok
      cases log with
      | nil =>
        have bad : (interact script l none).1 = some [] := congrArg Prod.fst ok
        rw [failed_script] at bad
        contradiction
      | cons pair tail =>
        obtain ⟨j, b⟩ := pair
        by_cases ij : i = j
        · subst j
          cases b with
          | false => exact .left i ((hl tail).mp (by simpa [interact, script] using ok))
          | true => exact .right i ((hr tail).mp (by simpa [interact, script] using ok))
        · have bad : (interact script l none).1 = some [] := by
            simpa [interact, script, ij] using congrArg Prod.fst ok
          rw [failed_script] at bad
          contradiction
    · intro h
      cases h with
      | left _ rest => simpa [interact, script] using (hl _).mpr rest
      | right _ rest => simpa [interact, script] using (hr _).mpr rest

/-- Inclusion already forces equality: a deterministic binary dialogue
cannot have extra leaves without changing a previous complete script. -/
theorem record_ext (d e : DecisionTree W)
    (le : ∀ log a, d.Derives log a → e.Derives log a) : d = e := by
  induction d generalizing e with
  | answer a =>
    have h := le [] a (.answer _)
    cases h
    rfl
  | query i l r hl hr =>
    have h := le _ _ (.left i (trace_sound l (fun _ => false)).1)
    cases h with
    | left _ _ =>
      congr 1
      · apply hl
        intro log a ha
        cases le _ _ (.left i ha) with
        | left _ proof => exact proof
      · apply hr
        intro log a ha
        cases le _ _ (.right i ha) with
        | right _ proof => exact proof

/-- All state-passing instruments, including the script checker. Unlike
read-only worlds they detect every distinct finite interaction tree. -/
theorem all_instruments_iff (d e : DecisionTree W) :
    (∀ (T : Type) (M : Instrument T) s, interact M d s = interact M e s) ↔ d = e := by
  refine ⟨fun h => record_ext d e ?_, by rintro rfl; exact fun _ _ _ => rfl⟩
  intro log a path
  rw [← script_checks, ← h]
  exact (script_checks ..).mpr path

def scripts : DecisionTree W → List (Tape × W)
  | answer w => [([], w)]
  | query i l r =>
    (scripts l).map (fun z => ((i,false)::z.1, z.2)) ++
    (scripts r).map (fun z => ((i,true)::z.1, z.2))

theorem mem_scripts (d : DecisionTree W) (log : Tape) (a : W) :
    (log,a) ∈ scripts d ↔ d.Derives log a := by
  constructor
  · induction d generalizing log a with
    | answer w =>
      intro h
      cases List.mem_singleton.mp h
      exact .answer _
    | query i l r hl hr =>
      intro h
      rcases List.mem_append.mp h with left | right
      · obtain ⟨⟨t, x⟩, ht, eq⟩ := List.mem_map.mp left
        cases eq
        exact .left _ (hl _ _ ht)
      · obtain ⟨⟨t, x⟩, ht, eq⟩ := List.mem_map.mp right
        cases eq
        exact .right _ (hr _ _ ht)
  · intro h
    induction h with
    | answer => exact List.mem_singleton_self _
    | left _ _ ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    | right _ _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

/-- Replay against the *evolving* state, not the initial snapshot. -/
def Fits (M : Instrument S) : S → Tape → Prop
  | _, [] => True
  | s, (i,b)::tail => (M i s).2 = b ∧ Fits M (M i s).1 tail

def transcript (M : Instrument S) : DecisionTree W → S → Tape
  | answer _, _ => []
  | query i l r, s =>
    let z := M i s
    (i,z.2) :: (if z.2 then transcript M r z.1 else transcript M l z.1)

theorem transcript_sound (M : Instrument S) (d : DecisionTree W) (s : S) :
    d.Derives (transcript M d s) (interact M d s).2 ∧ Fits M s (transcript M d s) := by
  induction d generalizing s with
  | answer => exact ⟨.answer _, by simp [Fits, transcript]⟩
  | query i l r hl hr =>
    let next := (M i s).1
    cases h : (M i s).2
    · simp only [interact, transcript, h, Bool.false_eq_true, ↓reduceIte, Fits, true_and]
      exact ⟨.left _ (hl next).1, (hl next).2⟩
    · simp only [interact, transcript, h, ↓reduceIte, Fits, true_and]
      exact ⟨.right _ (hr next).1, (hr next).2⟩

theorem transcript_iff (M : Instrument S) (d : DecisionTree W) (s : S)
    (log : Tape) (a : W) :
    transcript M d s = log ∧ (interact M d s).2 = a ↔ d.Derives log a ∧ Fits M s log := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact transcript_sound M d s
  · rintro ⟨proof, fits⟩
    induction proof generalizing s with
    | answer => exact ⟨rfl, rfl⟩
    | left i proof ih =>
      rw [Fits] at fits
      obtain ⟨word, value⟩ := ih _ fits.2
      simp [transcript, interact, fits.1, word, value]
    | right i proof ih =>
      rw [Fits] at fits
      obtain ⟨word, value⟩ := ih _ fits.2
      simp [transcript, interact, fits.1, word, value]

theorem transcript_bind (M : Instrument S) (d : DecisionTree V)
    (k : V → DecisionTree W) (s : S) :
    transcript M (d.bind k) s =
      transcript M d s ++ transcript M (k (interact M d s).2) (interact M d s).1 := by
  induction d generalizing s with
  | answer => rfl
  | query i l r hl hr =>
    cases h : (M i s).2 <;> simp [DecisionTree.bind, transcript, interact, h, hl, hr]

variable [DecidableEq W]

def objections (d e : DecisionTree W) : List (Tape × W) :=
  (scripts d).filter fun z => decide (interact script e (some z.1) ≠ (some [], z.2))

def separate (d e : DecisionTree W) : Option (Tape × W) :=
  (objections d e).argmin (fun z => z.1.length)

theorem objection_iff {d e : DecisionTree W} {log : Tape} {a : W} :
    (log,a) ∈ objections d e ↔
      interact script d (some log) = (some [], a) ∧
      interact script e (some log) ≠ (some [], a) := by
  simp only [objections, List.mem_filter, decide_eq_true_eq, mem_scripts, script_checks]

theorem shortest {d e : DecisionTree W} {log : Tape} {a : W}
    (found : separate d e = some (log, a)) :
    interact script d (some log) = (some [], a) ∧
    interact script e (some log) ≠ (some [], a) ∧
    ∀ q b, interact script d (some q) = (some [], b) →
      interact script e (some q) ≠ (some [], b) → log.length ≤ q.length := by
  have mem : (log, a) ∈ (objections d e).argmin (fun z => z.1.length) := found
  obtain ⟨hl, hr⟩ := objection_iff.mp (List.argmin_mem mem)
  refine ⟨hl, hr, fun q b ok bad => ?_⟩
  have h := List.le_of_mem_argmin (objection_iff.mpr ⟨ok, bad⟩) mem
  exact h

theorem separate_none_iff (d e : DecisionTree W) :
    separate d e = none ↔ d = e := by
  rw [separate, List.argmin_eq_none]
  constructor
  · intro empty
    refine record_ext d e fun log a path => (script_checks ..).mp ?_
    by_contra bad
    have mem : (log, a) ∈ objections d e :=
      objection_iff.mpr ⟨(script_checks ..).mpr path, bad⟩
    rw [empty] at mem
    contradiction
  · rintro rfl
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨q,b⟩ h
    obtain ⟨hl,hr⟩ := objection_iff.mp h
    exact hr hl

theorem discovery (d e : DecisionTree W) :
    separate d e = none ↔
      ∀ (T : Type) (M : Instrument T) s, interact M d s = interact M e s := by
  rw [separate_none_iff, all_instruments_iff]

end Mettapedia.GSLT.Dynamics.InteractiveReports
