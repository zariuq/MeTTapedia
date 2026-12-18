module

public import Mettapedia.Logic.TierZero.Kernel

/-!
# Proof reconstruction by premise matching

An explicit node contains its rule, arguments and ordered premise references.
An implicit node retains just the rule and references. The presentation
determines which applications are legal. Reconstruction supplies arguments
for the existing checker and has no power to add rules.

For a fixed rule, the ordered judgments of its premises determine the
instantiated premises and conclusion. Different argument tuples may induce
the same instance. A matcher must find an instance whenever one exists.

For example, the Metamath presentation of modus ponens asks for formation
of both formulas, a proof of the antecedent and a proof of the implication.
Their judgments determine the conclusion. A proposed rule deriving A ∨ B
from A alone would need further evidence fixing B.

* `annotate` inserts arguments without changing any indices or duplicating nodes.
* `checkImplicit_eq_annotated` permits rechecking with the explicit checker.
* `checkImplicit_iff_derivable` characterizes the judgments with a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ProofReconstruction

open Mettapedia.Logic.TierZero

universe u

variable {P : Presentation.{u}}

/-- The premises a child discharges: those that are no side condition. -/
def judgmentPremises (P : Presentation.{u}) (ps : List P.J) : List P.J :=
  ps.filter (fun p => !P.side p)

/-- The kernel's matching, abstractly. -/
structure Matcher (P : Presentation.{u}) where
  solve : P.R → List P.J → Option P.A
  sound : ∀ r js a, solve r js = some a →
    ∃ ps c, P.inst r a = some (ps, c) ∧ judgmentPremises P ps = js
  complete : ∀ r a ps c, P.inst r a = some (ps, c) → (solve r (judgmentPremises P ps)).isSome
  determined : ∀ r a a' ps c ps' c', P.inst r a = some (ps, c) → P.inst r a' = some (ps', c') →
    judgmentPremises P ps = judgmentPremises P ps' → ps = ps' ∧ c = c'

/-- A rule and its ordered child references. -/
abbrev ImplicitNode (P : Presentation.{u}) := P.R × List Kid

variable [DecidableEq P.J]

/-- Match each rule against the judgments of the children it cites. -/
def replayImplicit (M : Matcher P) (hyps : List P.J) : List P.J → List (ImplicitNode P) → Option (List P.J)
  | done, [] => some done
  | done, (r, kids) :: rest =>
      match kids.mapM (lookup hyps done) with
      | none => none
      | some js =>
          match M.solve r js with
          | none => none
          | some a =>
              match P.inst r a with
              | none => none
              | some (ps, c) =>
                  if discharge (lookup hyps done) ps kids then replayImplicit M hyps (done ++ [c]) rest
                  else none

def checkImplicit (M : Matcher P) (hyps : List P.J) (proof : List (ImplicitNode P)) (root : Kid)
    (goal : P.J) : Bool :=
  match replayImplicit M hyps [] proof with
  | none => false
  | some done => decide (lookup hyps done root = some goal)

/-- Erase the explicit arguments, retaining the graph. -/
def erase (proof : List (Node P)) : List (ImplicitNode P) := proof.map fun (r, _, kids) => (r, kids)

/-- A successful discharge reads exactly the judgment premises from the children, in order. -/
theorem discharge_reads (look : Kid → Option P.J) :
    ∀ (ps : List P.J) (kids : List Kid), discharge look ps kids = true →
      kids.mapM look = some (judgmentPremises P ps)
  | [], [], _ => by simp [judgmentPremises]
  | [], _ :: _, h => by simp [discharge] at h
  | p :: ps, kids, h => by
      by_cases sp : P.side p = true
      · have rest : discharge look ps kids = true := by simpa [discharge, sp] using h
        have := discharge_reads look ps kids rest
        simpa [judgmentPremises, sp] using this
      · have sp' : P.side p = false := by simpa using sp
        cases kids with
        | nil => simp [discharge, sp'] at h
        | cons k ks =>
            simp only [discharge, sp', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at h
            have := discharge_reads look ps ks h.2
            simp only [List.mapM_cons, h.1, this, judgmentPremises, List.filter_cons, sp',
              Bool.not_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Recover the omitted arguments without issuing a verdict. The output
retains every rule and reference, including unused nodes. The receiver can
discard the matcher and run `TierZero.check` on the explicit proof. -/
def annotate (M : Matcher P) (hyps : List P.J) :
    (done : List P.J) → (proof : List (ImplicitNode P)) →
    Option {full : List (Node P) // erase full = proof}
  | _, [] => some ⟨[], rfl⟩
  | done, (r, kids) :: rest => do
    let js ← kids.mapM (lookup hyps done)
    let a ← M.solve r js
    let (_, c) ← P.inst r a
    let tail ← annotate M hyps (done ++ [c]) rest
    return ⟨(r,a,kids) :: tail.val, congrArg ((r,kids) :: ·) tail.property⟩

/-- A successful compact walk computes an explicit proof whose entire
conclusion list agrees with the walk of the argument-carrying checker. -/
theorem annotate_run (M : Matcher P) (hyps : List P.J) :
    ∀ (done : List P.J) (proof : List (ImplicitNode P)) (out : List P.J),
      replayImplicit M hyps done proof = some out →
        ∃ full, annotate M hyps done proof = some full ∧ run hyps done full.val = some out
  | done, [], out, h => by
      simp only [replayImplicit, Option.some.injEq] at h
      exact ⟨⟨[],rfl⟩, rfl, by simp [run, h]⟩
  | done, (r, kids) :: rest, out, h => by
      simp only [replayImplicit] at h
      cases hk : kids.mapM (lookup hyps done) with
      | none => simp [hk] at h
      | some js =>
          simp only [hk] at h
          cases hs : M.solve r js with
          | none => simp [hs] at h
          | some a =>
              simp only [hs] at h
              cases hi : P.inst r a with
              | none => simp [hi] at h
              | some pc =>
                  obtain ⟨ps, c⟩ := pc
                  simp only [hi] at h
                  by_cases hd : discharge (lookup hyps done) ps kids = true
                  · simp only [hd, ↓reduceIte] at h
                    obtain ⟨full, he, hr⟩ := annotate_run M hyps (done ++ [c]) rest out h
                    refine ⟨⟨(r, a, kids) :: full.val, congrArg ((r,kids) :: ·) full.property⟩, ?_, ?_⟩
                    · simp [annotate, hk, hs, hi, he]
                    · simp [run, hi, hd, hr]
                  · simp [hd] at h

theorem replayImplicit_sound (M : Matcher P) (hyps done : List P.J) (proof : List (ImplicitNode P))
    (out : List P.J) (h : replayImplicit M hyps done proof = some out) :
    ∃ full : List (Node P), erase full = proof ∧ run hyps done full = some out := by
  obtain ⟨full, _, ok⟩ := annotate_run M hyps done proof out h
  exact ⟨full.val, full.property, ok⟩

/-- Erasing the arguments of a successful walk preserves its conclusions. -/
theorem replayImplicit_complete (M : Matcher P) (hyps : List P.J) :
    ∀ (done : List P.J) (full : List (Node P)) (out : List P.J),
      run hyps done full = some out → replayImplicit M hyps done (erase full) = some out
  | done, [], out, h => by simpa [run, replayImplicit, erase] using h
  | done, (r, a, kids) :: rest, out, h => by
      simp only [run] at h
      cases hi : P.inst r a with
      | none => simp [hi] at h
      | some pc =>
          obtain ⟨ps, c⟩ := pc
          simp only [hi] at h
          by_cases hd : discharge (lookup hyps done) ps kids = true
          · simp only [hd, ↓reduceIte] at h
            have hk := discharge_reads (lookup hyps done) ps kids hd
            obtain ⟨a', hs⟩ := Option.isSome_iff_exists.mp (M.complete r a ps c hi)
            obtain ⟨ps', c', hi', hjp⟩ := M.sound r _ a' hs
            obtain ⟨rfl, rfl⟩ := M.determined r a a' ps c ps' c' hi hi' hjp.symm
            have hr := replayImplicit_complete M hyps (done ++ [c]) rest out h
            simp only [erase, List.map_cons] at hr ⊢
            simp [replayImplicit, hk, hs, hi', hd, hr]
          · simp [hd] at h

/-- An implicit proof succeeds exactly when some explicit annotation succeeds. -/
theorem checkImplicit_iff_check (M : Matcher P) (hyps : List P.J) (proof : List (ImplicitNode P)) (root : Kid)
    (goal : P.J) :
    checkImplicit M hyps proof root goal = true ↔
      ∃ full : List (Node P), erase full = proof ∧ check hyps full root goal = true := by
  constructor
  · intro h
    unfold checkImplicit at h
    cases hr : replayImplicit M hyps [] proof with
    | none => simp [hr] at h
    | some done =>
        simp only [hr, decide_eq_true_eq] at h
        obtain ⟨full, he, hrun⟩ := replayImplicit_sound M hyps [] proof done hr
        exact ⟨full, he, by simp [check, hrun, h]⟩
  · rintro ⟨full, rfl, h⟩
    unfold check at h
    cases hr : run hyps [] full with
    | none => simp [hr] at h
    | some done =>
        simp only [hr, decide_eq_true_eq] at h
        simp [checkImplicit, replayImplicit_complete M hyps [] full done hr, h]

/-- Implicit proofs exist exactly for derivable judgments. -/
theorem checkImplicit_iff_derivable (M : Matcher P) (hyps : List P.J) (goal : P.J) :
    (∃ proof root, checkImplicit M hyps proof root goal = true) ↔ Derivable P hyps goal := by
  rw [← check_iff_derivable]
  constructor
  · rintro ⟨proof, root, h⟩
    obtain ⟨full, _, hc⟩ := (checkImplicit_iff_check M hyps proof root goal).mp h
    exact ⟨full, root, hc⟩
  · rintro ⟨full, root, h⟩
    exact ⟨erase full, root, (checkImplicit_iff_check M hyps (erase full) root goal).mpr ⟨full, rfl, h⟩⟩

/-- The compact format can be eliminated before checking. This preserves
both answers, on arbitrary inputs and at the original root. -/
theorem checkImplicit_eq_annotated (M : Matcher P) (hyps : List P.J) (proof : List (ImplicitNode P))
    (root : Kid) (goal : P.J) :
    checkImplicit M hyps proof root goal =
      ((annotate M hyps [] proof).any fun full => check hyps full.val root goal) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    unfold checkImplicit at h
    cases hr : replayImplicit M hyps [] proof with
    | none => simp [hr] at h
    | some out =>
      obtain ⟨full, ha, ok⟩ := annotate_run M hyps [] proof out hr
      simpa [ha, check, ok, hr] using h
  · intro h
    cases ha : annotate M hyps [] proof with
    | none => simp [ha] at h
    | some full =>
      exact (checkImplicit_iff_check M hyps proof root goal).mpr
        ⟨full.val, full.property, by simpa [ha] using h⟩

theorem checkImplicit_sound (M : Matcher P) {hyps : List P.J} {proof : List (ImplicitNode P)} {root : Kid}
    {goal : P.J} (h : checkImplicit M hyps proof root goal = true) : Derivable P hyps goal :=
  (checkImplicit_iff_derivable M hyps goal).mp ⟨proof, root, h⟩

/-! ## Controls

A presentation with two judgments `w n` (a well-formed term `n`) and `t n` (a theorem `t n`) over
natural numbers. The three rules introduce zero, form a successor and prove
a theorem at a formed number. See `Certification.Detachment` for a rule with
two different conclusions at identical premises. -/

namespace Controls

inductive J where
  | w (n : ℕ)
  | t (n : ℕ)
  deriving DecidableEq, Repr

inductive R where
  | w0 | wsucc | t0
  deriving DecidableEq, Repr

def inst : R → ℕ → Option (List J × J)
  | .w0, 0 => some ([], .w 0)
  | .w0, _ => none
  | .wsucc, n => some ([.w n], .w (n + 1))
  | .t0, n => some ([.w n], .t n)

abbrev pres : Presentation := { J := J, R := R, A := ℕ, inst := inst, side := fun _ => false }

def solve : R → List J → Option ℕ
  | .w0, [] => some 0
  | .wsucc, [.w n] => some n
  | .t0, [.w n] => some n
  | _, _ => none

theorem jp_eq (ps : List J) : judgmentPremises pres ps = ps := by
  simp [judgmentPremises, pres]

def matcher : Matcher pres where
  solve := solve
  sound := by
    intro r js a h
    cases r with
    | w0 =>
        cases js with
        | nil =>
            simp only [solve, Option.some.injEq] at h
            subst h
            exact ⟨[], .w 0, rfl, jp_eq []⟩
        | cons j js => cases j <;> simp [solve] at h
    | wsucc =>
        cases js with
        | nil => simp [solve] at h
        | cons j js =>
            cases j with
            | w n =>
                cases js with
                | nil =>
                    simp only [solve, Option.some.injEq] at h
                    subst h
                    exact ⟨[.w n], .w (n + 1), rfl, jp_eq _⟩
                | cons _ _ => simp [solve] at h
            | t n => simp [solve] at h
    | t0 =>
        cases js with
        | nil => simp [solve] at h
        | cons j js =>
            cases j with
            | w n =>
                cases js with
                | nil =>
                    simp only [solve, Option.some.injEq] at h
                    subst h
                    exact ⟨[.w n], .t n, rfl, jp_eq _⟩
                | cons _ _ => simp [solve] at h
            | t n => simp [solve] at h
  complete := by
    intro r a ps c h
    rw [jp_eq]
    cases r with
    | w0 =>
        cases a with
        | zero =>
            simp only [pres, inst, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
        | succ n => simp [pres, inst] at h
    | wsucc =>
        simp only [pres, inst, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    | t0 =>
        simp only [pres, inst, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  determined := by
    intro r a a' ps c ps' c' h h' hjp
    rw [jp_eq, jp_eq] at hjp
    subst hjp
    cases r with
    | w0 =>
        cases a <;> cases a' <;> simp_all [pres, inst]
    | wsucc =>
        simp only [pres, inst, Option.some.injEq, Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, rfl⟩ := h'
        simp only [List.cons.injEq, J.w.injEq, and_true] at h1
        subst h1
        exact ⟨rfl, rfl⟩
    | t0 =>
        simp only [pres, inst, Option.some.injEq, Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, rfl⟩ := h'
        simp only [List.cons.injEq, J.w.injEq, and_true] at h1
        subst h1
        exact ⟨rfl, rfl⟩

/-- Positive control: `t 2` from the children alone (no arguments written). -/
theorem control_accepts :
    checkImplicit matcher [] [(.w0, []), (.wsucc, [.node 0]), (.wsucc, [.node 1]), (.t0, [.node 2])]
      (.node 3) (J.t 2) = true := by decide

/-- Negative control: the same children cannot prove another theorem. -/
theorem control_wrong_goal :
    checkImplicit matcher [] [(.w0, []), (.wsucc, [.node 0]), (.t0, [.node 1])]
      (.node 2) (J.t 2) = false := by decide

/-- Negative control: a child whose judgment does not fit the rule's premise. -/
theorem control_wrong_child :
    checkImplicit matcher [] [(.w0, []), (.t0, [.node 0]), (.t0, [.node 1])]
      (.node 2) (J.t 0) = false := by decide

/-- The inferred argument for each occurrence is carried in the output.
The root stays at the same index, with the original hypothesis reference. -/
theorem control_annotate :
    (annotate matcher [.w 3] [] [(.wsucc,[.hyp 0]),(.t0,[.node 0])]).map Subtype.val =
      some [(.wsucc,3,[.hyp 0]),(.t0,4,[.node 0])] := by rfl

theorem control_forward :
    (annotate matcher [] [] [(.t0,[.node 1]),(.w0,[])]).isNone = true := by rfl

/-- An annotation edited after reconstruction still faces the explicit check. -/
theorem control_edited_argument :
    check (P := pres) [.w 3] [(.wsucc,3,[.hyp 0]),(.t0,5,[.node 0])] (.node 1) (.t 5)
      = false := by decide

end Controls

end Mettapedia.Logic.TierZero.ProofReconstruction
