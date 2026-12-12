module

public import Mettapedia.GSLT.Control.PairedComparison
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure

/-!
# A comparison in a growing store

`PairedComparison` compares two terms by a machine with a stack. A program on a growing store does it without one: a
question, the states of an evaluation and an answer are atoms, and a rule that reads some atoms makes others. Nothing is
taken away, so an evaluation or a question that occurs twice is done once, and the rules may fire in any order.

`Rule` lists the rules of such a program for a comparison language; they are the rules a derived comparison emits.
**The store answers what the comparison decides** (`closure_iff`): from the question alone, the least closed store holds
the answer `r` exactly when the comparison of the two terms gives `r`. So every fair order of firings finds it, and no
order finds another (`answer_unique`).

Examples are in `PairedComparisonStoreControls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Comparison

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax (SetStoreClosure.Instance
  SetStoreClosure.closure SetStoreClosure.action SetStoreClosure.seed_subset_closure SetStoreClosure.closure_closed)
open Mettapedia.GSLT.OpenEnded

universe u v

variable {T : Type u} {K : Type v}

/-- A term under frames: a state of an evaluation. -/
abbrev State (T K : Type*) := T × List (Frame T K)

/-- The atoms of the store. `a` and `b` are the two terms of the question an atom belongs to. -/
inductive Atom (T : Type u) (K : Type v) where
  /-- Are two terms convertible? -/
  | question (a b : T)
  /-- The evaluation that began at `start` is at a state. -/
  | at (start state : State T K)
  /-- It has ended. -/
  | ended (start : State T K) (v : End T K)
  /-- Both ends are awaited. -/
  | wait (a b : T) (x y : State T K)
  /-- The end of the left side is awaited. -/
  | waitLeft (a b : T) (x : State T K) (w : End T K)
  /-- The end of the right side is awaited. -/
  | waitRight (a b : T) (v : End T K) (y : State T K)
  /-- The two ends. -/
  | meet (a b : T) (v w : End T K)
  /-- Two values are compared part by part. -/
  | pairs (a b : T) (ps qs : List T)
  /-- One head under the frames `k` and `l`, of which `fs` and `gs` are left to question. -/
  | spine (a b h : T) (k l fs gs : List (Frame T K))
  /-- The same, with the parts `ps` and `qs` of one frame left. -/
  | along (a b h : T) (k l : List (Frame T K)) (ps qs : List T) (fs gs : List (Frame T K))
  /-- The frames differ. -/
  | differ (a b h : T) (k l : List (Frame T K))
  /-- The answer. -/
  | answer (a b : T) (r : Bool)

open Comparison.Atom

variable (L : Language T K)

/-- **The rules of the store**: the atoms a rule reads, and those it makes. -/
inductive Rule : List (Atom T K) → List (Atom T K) → Prop
  /-- A term and itself. -/
  | same (a : T) : Rule [question a a] [answer a a true]
  /-- The two evaluations begin. -/
  | ask {a b : T} : a ≠ b → Rule [question a b] [.at (a, []) (a, []), .at (b, []) (b, []), wait a b (a, []) (b, [])]
  /-- An evaluation goes on. -/
  | move {x c c' : State T K} : L.move c.1 c.2 = .inl c' → Rule [.at x c] [.at x c']
  /-- An evaluation ends. -/
  | halt {x c : State T K} {v : End T K} : L.move c.1 c.2 = .inr v → Rule [.at x c] [ended x v]
  /-- The awaited ends meet. -/
  | meet {a b : T} {x y : State T K} {v w : End T K} : Rule [wait a b x y, ended x v, ended y w] [meet a b v w]
  /-- The awaited left end has come. -/
  | meetLeft {a b : T} {x : State T K} {v w : End T K} : Rule [waitLeft a b x w, ended x v] [meet a b v w]
  /-- The awaited right end has come. -/
  | meetRight {a b : T} {y : State T K} {v w : End T K} : Rule [waitRight a b v y, ended y w] [meet a b v w]
  /-- Two values of one constructor. -/
  | value {a b : T} {k : K} {ps qs : List T} : Rule [meet a b (.value k ps) (.value k qs)] [pairs a b ps qs]
  /-- Two values of two constructors. -/
  | clash {a b : T} {k l : K} {ps qs : List T} : k ≠ l → Rule [meet a b (.value k ps) (.value l qs)] [answer a b false]
  /-- The right side is read as a value. -/
  | viewRight {a b h : T} {k : K} {ps qs : List T} {fs : List (Frame T K)} : L.view k (L.plug h fs) = some qs →
      Rule [meet a b (.value k ps) (.stuck h fs)] [pairs a b ps qs]
  /-- The left side is read as a value. -/
  | viewLeft {a b h : T} {k : K} {ps qs : List T} {fs : List (Frame T K)} : L.view k (L.plug h fs) = some qs →
      Rule [meet a b (.stuck h fs) (.value k ps)] [pairs a b qs ps]
  /-- The contraction that waits at the right side fires. -/
  | fireRight {a b h u : T} {i : ℕ} {k : K} {ps : List T} {fs : List (Frame T K)} : L.view k (L.plug h fs) = none →
      L.waiting h = some (i, u) →
      Rule [meet a b (.value k ps) (.stuck h fs)] [.at (u, fs) (u, fs), waitRight a b (.value k ps) (u, fs)]
  /-- The contraction that waits at the left side fires. -/
  | fireLeft {a b h u : T} {i : ℕ} {k : K} {ps : List T} {fs : List (Frame T K)} : L.view k (L.plug h fs) = none →
      L.waiting h = some (i, u) →
      Rule [meet a b (.stuck h fs) (.value k ps)] [.at (u, fs) (u, fs), waitLeft a b (u, fs) (.value k ps)]
  /-- A value and a head where nothing waits. -/
  | foldedRight {a b h : T} {k : K} {ps : List T} {fs : List (Frame T K)} : L.view k (L.plug h fs) = none →
      L.waiting h = none → Rule [meet a b (.value k ps) (.stuck h fs)] [answer a b false]
  /-- The same on the other side. -/
  | foldedLeft {a b h : T} {k : K} {ps : List T} {fs : List (Frame T K)} : L.view k (L.plug h fs) = none →
      L.waiting h = none → Rule [meet a b (.stuck h fs) (.value k ps)] [answer a b false]
  /-- Two stuck ends with one head. -/
  | head {a b h : T} {k l : List (Frame T K)} : Rule [meet a b (.stuck h k) (.stuck h l)] [spine a b h k l k l]
  /-- Two heads where nothing waits. -/
  | apart {a b h g : T} {fs gs : List (Frame T K)} : h ≠ g → L.waiting h = none → L.waiting g = none →
      Rule [meet a b (.stuck h fs) (.stuck g gs)] [answer a b false]
  /-- Two heads, and the contraction that waits at the left one gives way to none. -/
  | leftHead {a b h g t : T} {i : ℕ} {fs gs : List (Frame T K)} : h ≠ g → L.waiting h = some (i, t) →
      (∀ j u, L.waiting g = some (j, u) → L.yields i j = false) →
      Rule [meet a b (.stuck h fs) (.stuck g gs)] [.at (t, fs) (t, fs), waitLeft a b (t, fs) (.stuck g gs)]
  /-- Two heads, and what waits at the left one, if anything, gives way to the contraction that waits at the right one. -/
  | rightHead {a b h g t : T} {i : ℕ} {fs gs : List (Frame T K)} : h ≠ g → L.waiting g = some (i, t) →
      (∀ j u, L.waiting h = some (j, u) → L.yields j i = true) →
      Rule [meet a b (.stuck h fs) (.stuck g gs)] [.at (t, gs) (t, gs), waitRight a b (.stuck h fs) (t, gs)]
  /-- All parts agree. -/
  | pairsEnd {a b : T} : Rule [pairs a b [] []] [answer a b true]
  /-- The next two parts are compared. -/
  | pairsAsk {a b x y : T} {ps qs : List T} : Rule [pairs a b (x :: ps) (y :: qs)] [question x y]
  /-- They agree. -/
  | pairsYes {a b x y : T} {ps qs : List T} : Rule [pairs a b (x :: ps) (y :: qs), answer x y true] [pairs a b ps qs]
  /-- They do not. -/
  | pairsNo {a b x y : T} {ps qs : List T} : Rule [pairs a b (x :: ps) (y :: qs), answer x y false] [answer a b false]
  /-- One side has fewer parts. -/
  | pairsShort {a b : T} {ps qs : List T} : (ps = [] ↔ qs ≠ []) → Rule [pairs a b ps qs] [answer a b false]
  /-- All frames agree. -/
  | spineEnd {a b h : T} {k l : List (Frame T K)} : Rule [spine a b h k l [] []] [answer a b true]
  /-- The next two frames have one constructor. -/
  | spineNext {a b h : T} {k l fs gs : List (Frame T K)} {c : K} {ps qs : List T} :
      Rule [spine a b h k l ((c, ps) :: fs) ((c, qs) :: gs)] [along a b h k l ps qs fs gs]
  /-- They have two. -/
  | spineClash {a b h : T} {k l fs gs : List (Frame T K)} {c d : K} {ps qs : List T} : c ≠ d →
      Rule [spine a b h k l ((c, ps) :: fs) ((d, qs) :: gs)] [differ a b h k l]
  /-- One side has fewer frames. -/
  | spineShort {a b h : T} {k l fs gs : List (Frame T K)} : (fs = [] ↔ gs ≠ []) →
      Rule [spine a b h k l fs gs] [differ a b h k l]
  /-- All parts of the frame agree. -/
  | alongEnd {a b h : T} {k l fs gs : List (Frame T K)} : Rule [along a b h k l [] [] fs gs] [spine a b h k l fs gs]
  /-- The next two parts are compared. -/
  | alongAsk {a b h x y : T} {k l fs gs : List (Frame T K)} {ps qs : List T} :
      Rule [along a b h k l (x :: ps) (y :: qs) fs gs] [question x y]
  /-- They agree. -/
  | alongYes {a b h x y : T} {k l fs gs : List (Frame T K)} {ps qs : List T} :
      Rule [along a b h k l (x :: ps) (y :: qs) fs gs, answer x y true] [along a b h k l ps qs fs gs]
  /-- They do not. -/
  | alongNo {a b h x y : T} {k l fs gs : List (Frame T K)} {ps qs : List T} :
      Rule [along a b h k l (x :: ps) (y :: qs) fs gs, answer x y false] [differ a b h k l]
  /-- One side has fewer parts. -/
  | alongShort {a b h : T} {k l fs gs : List (Frame T K)} {ps qs : List T} : (ps = [] ↔ qs ≠ []) →
      Rule [along a b h k l ps qs fs gs] [differ a b h k l]
  /-- The frames differ, and nothing waits at the head. -/
  | differNo {a b h : T} {k l : List (Frame T K)} : L.waiting h = none → Rule [differ a b h k l] [answer a b false]
  /-- The frames differ, and the contraction that waits at the head fires on both sides. -/
  | again {a b h u : T} {i : ℕ} {k l : List (Frame T K)} : L.waiting h = some (i, u) →
      Rule [differ a b h k l] [.at (u, k) (u, k), .at (u, l) (u, l), wait a b (u, k) (u, l)]

/-- A firing of a rule. -/
abbrev Firing := {f : List (Atom T K) × List (Atom T K) // Rule L f.1 f.2}

open Classical in
/-- What a firing reads and makes, as sets of atoms. -/
noncomputable def effect (f : Firing L) : SetStoreClosure.Instance (Atom T K) :=
  ⟨f.1.1.toFinset, f.1.2.toFinset⟩

/-- **The store of a question**: the least set of atoms that holds the question and everything the rules make of it. -/
noncomputable def store (a b : T) : Set (Atom T K) := SetStoreClosure.closure (effect L) {question a b}

variable {L}

/-- **Closed under the rules**: a rule whose atoms have the property makes only atoms that have it. -/
def Closed (L : Language T K) (P : Atom T K → Prop) : Prop :=
  ∀ reads makes, Rule L reads makes → (∀ f ∈ reads, P f) → ∀ f ∈ makes, P f

theorem store_closed (a b : T) : Closed L (· ∈ store L a b) := by
  intro reads makes rule ready f made
  exact SetStoreClosure.closure_closed (effect L) {question a b} ⟨(reads, makes), rule⟩
    ⟨fun g member => ready g (by simpa [effect] using member), by simpa [effect] using made⟩

theorem store_asked (a b : T) : question a b ∈ store L a b :=
  SetStoreClosure.seed_subset_closure (effect L) {question a b} (by simp)

theorem store_least {a b : T} {P : Atom T K → Prop} (closed : Closed L P) (asked : P (question a b)) :
    ∀ f ∈ store L a b, P f := by
  have least := (ChaoticIteration.isLeast_target (fun f => SetStoreClosure.action (effect L f))
    (({question a b} : Finset (Atom T K)) : Set (Atom T K))).2
  have inside := @least {f | P f} ⟨by simpa using asked, fun f _ ⟨ready, made⟩ =>
    closed f.1.1 f.1.2 f.2 (fun g member => ready (by simpa [effect] using member)) _ (by simpa [effect] using made)⟩
  exact fun f member => inside member

variable [DecidableEq T] [DecidableEq K]

/-! ## The store says nothing else -/

/-- What an atom says of the comparison. -/
def Says (L : Language T K) : Atom T K → Prop
  | question _ _ => True
  | .at x c => ∀ v, L.Ends c.1 c.2 v → L.Ends x.1 x.2 v
  | ended x v => L.Ends x.1 x.2 v
  | wait a b x y => ∀ v w, L.Ends x.1 x.2 v → L.Ends y.1 y.2 w → ∀ r, L.Answers (.ends v w) r → L.Answers (.terms a b) r
  | waitLeft a b x w => ∀ v, L.Ends x.1 x.2 v → ∀ r, L.Answers (.ends v w) r → L.Answers (.terms a b) r
  | waitRight a b v y => ∀ w, L.Ends y.1 y.2 w → ∀ r, L.Answers (.ends v w) r → L.Answers (.terms a b) r
  | .meet a b v w => ∀ r, L.Answers (.ends v w) r → L.Answers (.terms a b) r
  | pairs a b ps qs => ∀ r, L.Answers (.parts ps qs) r → L.Answers (.terms a b) r
  | spine a b h k l fs gs => (∀ r, L.Answers (.frames fs gs) r → L.Answers (.frames k l) r) ∧
      ∀ r, L.Answers (.ends (.stuck h k) (.stuck h l)) r → L.Answers (.terms a b) r
  | along a b h k l ps qs fs gs => (L.Answers (.parts ps qs) false → L.Answers (.frames k l) false) ∧
      (L.Answers (.parts ps qs) true → ∀ r, L.Answers (.frames fs gs) r → L.Answers (.frames k l) r) ∧
      ∀ r, L.Answers (.ends (.stuck h k) (.stuck h l)) r → L.Answers (.terms a b) r
  | differ a b h k l => L.Answers (.frames k l) false ∧
      ∀ r, L.Answers (.ends (.stuck h k) (.stuck h l)) r → L.Answers (.terms a b) r
  | answer a b r => L.Answers (.terms a b) r

theorem answers_parts_short {ps qs : List T} (short : ps = [] ↔ qs ≠ []) : L.Answers (.parts ps qs) false := by
  cases ps <;> cases qs <;> first | exact (Language.answers_answer rfl).mpr rfl | simp at short

theorem answers_frames_short {fs gs : List (Frame T K)} (short : fs = [] ↔ gs ≠ []) :
    L.Answers (.frames fs gs) false := by
  cases fs <;> cases gs <;> first | exact (Language.answers_answer rfl).mpr rfl | simp at short

theorem answers_parts_cons {x y : T} {ps qs : List T} (first : L.Answers (.terms x y) true) {r : Bool}
    (rest : L.Answers (.parts ps qs) r) : L.Answers (.parts (x :: ps) (y :: qs)) r :=
  (Language.answers_call (k := .parts ps qs) rfl first).mpr rest

theorem answers_parts_no {x y : T} {ps qs : List T} (first : L.Answers (.terms x y) false) :
    L.Answers (.parts (x :: ps) (y :: qs)) false :=
  (Language.answers_call (k := .parts ps qs) rfl first).mpr ⟨0, .answer false⟩

theorem answers_frames_cons' {c : K} {ps qs : List T} {fs gs : List (Frame T K)} (first : L.Answers (.parts ps qs) true)
    {r : Bool} (rest : L.Answers (.frames fs gs) r) : L.Answers (.frames ((c, ps) :: fs) ((c, qs) :: gs)) r :=
  (Language.answers_call (q' := .parts ps qs) (k := .frames fs gs) (by simp [Language.next]) first).mpr rest

theorem answers_frames_no' {c : K} {ps qs : List T} {fs gs : List (Frame T K)}
    (first : L.Answers (.parts ps qs) false) : L.Answers (.frames ((c, ps) :: fs) ((c, qs) :: gs)) false :=
  (Language.answers_call (q' := .parts ps qs) (k := .frames fs gs) (by simp [Language.next]) first).mpr ⟨0, .answer false⟩

/-- **The rules lead from what is true to what is true.** -/
theorem says_closed : Closed L (Says L) := by
  intro reads makes rule ready f made
  cases rule with
  | same a =>
      obtain rfl := List.mem_singleton.mp made
      exact (Language.answers_same a).mpr rfl
  | ask ne =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at made
      rcases made with rfl | rfl | rfl
      · exact fun _ ends => ends
      · exact fun _ ends => ends
      · exact fun v w endA endB r gives => (Language.answers_terms ne endA endB).mpr gives
  | move moved =>
      obtain rfl := List.mem_singleton.mp made
      exact fun v ends => ready _ (List.mem_singleton.mpr rfl) v (.there moved ends)
  | halt moved =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) _ (.here moved)
  | @meet a b x y v w =>
      obtain rfl := List.mem_singleton.mp made
      exact ready (wait a b x y) (by simp) v w (ready (ended x v) (by simp)) (ready (ended y w) (by simp))
  | @meetLeft a b x v w =>
      obtain rfl := List.mem_singleton.mp made
      exact ready (waitLeft a b x w) (by simp) v (ready (ended x v) (by simp))
  | @meetRight a b y v w =>
      obtain rfl := List.mem_singleton.mp made
      exact ready (waitRight a b v y) (by simp) w (ready (ended y w) (by simp))
  | value =>
      obtain rfl := List.mem_singleton.mp made
      exact fun r gives => ready _ (List.mem_singleton.mpr rfl) r
        ((Language.answers_goto (by simp [Language.next])).mpr gives)
  | clash ne =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) false ((Language.answers_answer (by simp [Language.next, ne])).mpr rfl)
  | viewRight viewed =>
      obtain rfl := List.mem_singleton.mp made
      exact fun r gives => ready _ (List.mem_singleton.mpr rfl) r
        ((Language.answers_goto (by simp [Language.next, viewed])).mpr gives)
  | viewLeft viewed =>
      obtain rfl := List.mem_singleton.mp made
      exact fun r gives => ready _ (List.mem_singleton.mpr rfl) r
        ((Language.answers_goto (by simp [Language.next, viewed])).mpr gives)
  | @fireRight a b h u i k ps fs viewed waits =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at made
      rcases made with rfl | rfl
      · exact fun _ ends => ends
      · exact fun w ends r gives => ready _ (List.mem_singleton.mpr rfl) r
          ((Language.answers_goto (q' := .right (.value k ps) u fs) (by simp [Language.next, viewed, waits])).mpr
            (ends.right.mpr gives))
  | @fireLeft a b h u i k ps fs viewed waits =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at made
      rcases made with rfl | rfl
      · exact fun _ ends => ends
      · exact fun v ends r gives => ready _ (List.mem_singleton.mpr rfl) r
          ((Language.answers_goto (q' := .back u fs (.value k ps)) (by simp [Language.next, viewed, waits])).mpr
            (ends.back.mpr gives))
  | foldedRight viewed folded =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) false
        ((Language.answers_answer (by simp [Language.next, viewed, folded])).mpr rfl)
  | foldedLeft viewed folded =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) false
        ((Language.answers_answer (by simp [Language.next, viewed, folded])).mpr rfl)
  | head =>
      obtain rfl := List.mem_singleton.mp made
      exact ⟨fun _ gives => gives, ready _ (List.mem_singleton.mpr rfl)⟩
  | apart ne foldedH foldedG =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) false
        ((Language.answers_answer (by simp [Language.next, ne, Language.apart, foldedH, foldedG])).mpr rfl)
  | @leftHead a b h g t i fs gs ne waits order =>
      have fires : L.next (.ends (.stuck h fs) (.stuck g gs)) = .goto (.back t fs (.stuck g gs)) := by
        cases other : L.waiting g with
        | none => simp [Language.next, ne, Language.apart, waits, other]
        | some c => simp [Language.next, ne, Language.apart, waits, other, order c.1 c.2 other]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at made
      rcases made with rfl | rfl
      · exact fun _ ends => ends
      · exact fun v ends r gives => ready _ (List.mem_singleton.mpr rfl) r
          ((Language.answers_goto fires).mpr (ends.back.mpr gives))
  | @rightHead a b h g t i fs gs ne waits order =>
      have fires : L.next (.ends (.stuck h fs) (.stuck g gs)) = .goto (.right (.stuck h fs) t gs) := by
        cases other : L.waiting h with
        | none => simp [Language.next, ne, Language.apart, waits, other]
        | some c => simp [Language.next, ne, Language.apart, waits, other, order c.1 c.2 other]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at made
      rcases made with rfl | rfl
      · exact fun _ ends => ends
      · exact fun w ends r gives => ready _ (List.mem_singleton.mpr rfl) r
          ((Language.answers_goto fires).mpr (ends.right.mpr gives))
  | pairsEnd =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) true ((Language.answers_answer rfl).mpr rfl)
  | pairsAsk =>
      obtain rfl := List.mem_singleton.mp made
      trivial
  | @pairsYes a b x y ps qs =>
      obtain rfl := List.mem_singleton.mp made
      exact fun r gives => ready (pairs a b (x :: ps) (y :: qs)) (by simp) r
        (answers_parts_cons (ready (answer x y true) (by simp)) gives)
  | @pairsNo a b x y ps qs =>
      obtain rfl := List.mem_singleton.mp made
      exact ready (pairs a b (x :: ps) (y :: qs)) (by simp) false (answers_parts_no (ready (answer x y false) (by simp)))
  | pairsShort short =>
      obtain rfl := List.mem_singleton.mp made
      exact ready _ (List.mem_singleton.mpr rfl) false (answers_parts_short short)
  | @spineEnd a b h k l =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨frames, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      have agree : L.Answers (.frames k l) true := frames true ((Language.answers_answer rfl).mpr rfl)
      exact whole true ((Language.answers_call (q' := .frames k l) (k := .heads h k l) (by simp [Language.next]) agree).mpr
        ⟨0, .answer true⟩)
  | spineNext =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨frames, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      exact ⟨fun no => frames false (answers_frames_no' no), fun yes r rest => frames r (answers_frames_cons' yes rest), whole⟩
  | spineClash ne =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨frames, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      exact ⟨frames false ((Language.answers_answer (by simp [Language.next, ne])).mpr rfl), whole⟩
  | spineShort short =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨frames, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      exact ⟨frames false (answers_frames_short short), whole⟩
  | alongEnd =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨-, frames, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      exact ⟨frames ((Language.answers_answer rfl).mpr rfl), whole⟩
  | alongAsk =>
      obtain rfl := List.mem_singleton.mp made
      trivial
  | @alongYes a b h x y k l fs gs ps qs =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨no, yes, whole⟩ := ready (along a b h k l (x :: ps) (y :: qs) fs gs) (by simp)
      have first : L.Answers (.terms x y) true := ready (answer x y true) (by simp)
      exact ⟨fun rest => no (answers_parts_cons first rest), fun rest => yes (answers_parts_cons first rest), whole⟩
  | @alongNo a b h x y k l fs gs ps qs =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨no, -, whole⟩ := ready (along a b h k l (x :: ps) (y :: qs) fs gs) (by simp)
      exact ⟨no (answers_parts_no (ready (answer x y false) (by simp))), whole⟩
  | alongShort short =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨no, -, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      exact ⟨no (answers_parts_short short), whole⟩
  | @differNo a b h k l folded =>
      obtain rfl := List.mem_singleton.mp made
      obtain ⟨no, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
      refine whole false ((Language.answers_call (q' := .frames k l) (k := .heads h k l) (by simp [Language.next]) no).mpr
        ⟨0, ?_⟩)
      rw [show L.resume (.heads h k l) false = .answer false by simp [Language.resume, folded]]
      exact .answer false
  | @again a b h u i k l waits =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at made
      rcases made with rfl | rfl | rfl
      · exact fun _ ends => ends
      · exact fun _ ends => ends
      · intro v w endA endB r gives
        obtain ⟨no, whole⟩ := ready _ (List.mem_singleton.mpr rfl)
        refine whole r ((Language.answers_call (q' := .frames k l) (k := .heads h k l) (by simp [Language.next]) no).mpr ?_)
        rw [show L.resume (.heads h k l) false = .goto (.left u k u l) by simp [Language.resume, waits]]
        exact endA.left.mpr (endB.right.mpr gives)

/-- **Every answer of the store is the comparison's.** -/
theorem store_sound {a b a' b' : T} {r : Bool} (found : answer a' b' r ∈ store L a b) : L.Decides a' b' r :=
  store_least says_closed (P := Says L) trivial _ found

/-! ## The store says everything -/

section Complete

omit [DecidableEq T] [DecidableEq K] in
/-- The store runs every evaluation to its end. -/
theorem ended_of_at {P : Atom T K → Prop} (closed : Closed L P) {x : State T K} {t : T} {fs : List (Frame T K)}
    {v : End T K} (ends : L.Ends t fs v) (here : P (.at x (t, fs))) : P (ended x v) := by
  induction ends with
  | @here t fs v moved =>
      exact closed _ _ (.halt (x := x) (c := (t, fs)) moved) (by simpa using here) _ (List.mem_singleton.mpr rfl)
  | @there t u fs gs v moved _ ih =>
      exact ih (closed _ _ (.move (x := x) (c := (t, fs)) moved) (by simpa using here) _ (List.mem_singleton.mpr rfl))

/-- A question under evaluation is answered by the question of its end, which comes later. -/
theorem left_gives {n : ℕ} : ∀ {t u : T} {fs gs : List (Frame T K)} {r : Bool},
    L.comparison.Gives n (.goto (.left t fs u gs)) r →
      ∃ v m, L.Ends t fs v ∧ m < n ∧ L.comparison.Gives m (.goto (.right v u gs)) r := by
  induction n with
  | zero => intro _ _ _ _ _ gives; cases gives
  | succ n ih =>
      intro t u fs gs r gives
      cases gives with
      | goto gives =>
          cases moved : L.move t fs with
          | inl c =>
              rw [show L.comparison.next (.left t fs u gs) = .goto (.left c.1 c.2 u gs) by
                simp [Language.comparison, Language.next, moved]] at gives
              obtain ⟨v, m, ends, lt, gives⟩ := ih gives
              exact ⟨v, m, .there moved ends, by omega, gives⟩
          | inr v =>
              rw [show L.comparison.next (.left t fs u gs) = .goto (.right v u gs) by
                simp [Language.comparison, Language.next, moved]] at gives
              exact ⟨v, n, .here moved, by omega, gives⟩

theorem right_gives {n : ℕ} : ∀ {v : End T K} {u : T} {gs : List (Frame T K)} {r : Bool},
    L.comparison.Gives n (.goto (.right v u gs)) r →
      ∃ w m, L.Ends u gs w ∧ m < n ∧ L.comparison.Gives m (.goto (.ends v w)) r := by
  induction n with
  | zero => intro _ _ _ _ gives; cases gives
  | succ n ih =>
      intro v u gs r gives
      cases gives with
      | goto gives =>
          cases moved : L.move u gs with
          | inl c =>
              rw [show L.comparison.next (.right v u gs) = .goto (.right v c.1 c.2) by
                simp [Language.comparison, Language.next, moved]] at gives
              obtain ⟨w, m, ends, lt, gives⟩ := ih gives
              exact ⟨w, m, .there moved ends, by omega, gives⟩
          | inr w =>
              rw [show L.comparison.next (.right v u gs) = .goto (.ends v w) by
                simp [Language.comparison, Language.next, moved]] at gives
              exact ⟨w, n, .here moved, by omega, gives⟩

theorem back_gives {n : ℕ} : ∀ {t : T} {fs : List (Frame T K)} {w : End T K} {r : Bool},
    L.comparison.Gives n (.goto (.back t fs w)) r →
      ∃ v m, L.Ends t fs v ∧ m < n ∧ L.comparison.Gives m (.goto (.ends v w)) r := by
  induction n with
  | zero => intro _ _ _ _ gives; cases gives
  | succ n ih =>
      intro t fs w r gives
      cases gives with
      | goto gives =>
          cases moved : L.move t fs with
          | inl c =>
              rw [show L.comparison.next (.back t fs w) = .goto (.back c.1 c.2 w) by
                simp [Language.comparison, Language.next, moved]] at gives
              obtain ⟨v, m, ends, lt, gives⟩ := ih gives
              exact ⟨v, m, .there moved ends, by omega, gives⟩
          | inr v =>
              rw [show L.comparison.next (.back t fs w) = .goto (.ends v w) by
                simp [Language.comparison, Language.next, moved]] at gives
              exact ⟨v, n, .here moved, by omega, gives⟩

/-- **The store answers every question it holds**, when the comparison does within `n` questions. -/
structure Completes (L : Language T K) (P : Atom T K → Prop) (n : ℕ) : Prop where
  /-- Two terms. -/
  terms {a b : T} {r : Bool} : P (question a b) → L.comparison.Gives n (.goto (.terms a b)) r → P (answer a b r)
  /-- Two ends. -/
  ends {a b : T} {v w : End T K} {r : Bool} : P (meet a b v w) → L.comparison.Gives n (.goto (.ends v w)) r →
    P (answer a b r)
  /-- The parts of two values. -/
  parts {a b : T} {ps qs : List T} {r : Bool} : P (pairs a b ps qs) → L.comparison.Gives n (.goto (.parts ps qs)) r →
    P (answer a b r)
  /-- The frames of one head. -/
  frames {a b h : T} {k l fs gs : List (Frame T K)} {r : Bool} : P (spine a b h k l fs gs) →
    L.comparison.Gives n (.goto (.frames fs gs)) r → P (if r then answer a b true else differ a b h k l)
  /-- The parts of one frame. -/
  along {a b h : T} {k l fs gs : List (Frame T K)} {ps qs : List T} {r : Bool} : P (along a b h k l ps qs fs gs) →
    L.comparison.Gives n (.goto (.parts ps qs)) r → P (if r then spine a b h k l fs gs else differ a b h k l)

variable {P : Atom T K → Prop} (closed : Closed L P)
include closed

omit [DecidableEq T] [DecidableEq K] in
/-- A rule that reads one atom. -/
theorem fires {f : Atom T K} {makes : List (Atom T K)} (rule : Rule L [f] makes) (held : P f) : ∀ g ∈ makes, P g :=
  closed _ _ rule (by simpa using held)

theorem completes (n : ℕ) : Completes L P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      -- two ends met by an evaluation of both sides, of the right one, of the left one
      have both {a b t u : T} {fs gs : List (Frame T K)} {m : ℕ} {r : Bool} (lt : m < n)
          (left : P (.at (t, fs) (t, fs))) (right : P (.at (u, gs) (u, gs))) (awaited : P (wait a b (t, fs) (u, gs)))
          (gives : L.comparison.Gives m (.goto (.left t fs u gs)) r) : P (answer a b r) := by
        obtain ⟨v, _, endL, lt₁, gives⟩ := left_gives gives
        obtain ⟨w, _, endR, lt₂, gives⟩ := right_gives gives
        refine (ih _ (by omega)).ends (v := v) (w := w) ?_ gives
        exact closed _ _ .meet (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨awaited, ended_of_at closed endL left, ended_of_at closed endR right⟩) _ (by simp)
      have onRight {a b u : T} {v : End T K} {gs : List (Frame T K)} {m : ℕ} {r : Bool} (lt : m < n)
          (right : P (.at (u, gs) (u, gs))) (awaited : P (waitRight a b v (u, gs)))
          (gives : L.comparison.Gives m (.goto (.right v u gs)) r) : P (answer a b r) := by
        obtain ⟨w, _, endR, lt₂, gives⟩ := right_gives gives
        refine (ih _ (by omega)).ends (v := v) (w := w) ?_ gives
        exact closed _ _ .meetRight (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨awaited, ended_of_at closed endR right⟩) _ (by simp)
      have onLeft {a b t : T} {w : End T K} {fs : List (Frame T K)} {m : ℕ} {r : Bool} (lt : m < n)
          (left : P (.at (t, fs) (t, fs))) (awaited : P (waitLeft a b (t, fs) w))
          (gives : L.comparison.Gives m (.goto (.back t fs w)) r) : P (answer a b r) := by
        obtain ⟨v, _, endL, lt₁, gives⟩ := back_gives gives
        refine (ih _ (by omega)).ends (v := v) (w := w) ?_ gives
        exact closed _ _ .meetLeft (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨awaited, ended_of_at closed endL left⟩) _ (by simp)
      constructor
      · -- terms
        intro a b r asked gives
        cases gives with
        | @goto n _ _ gives =>
            by_cases same : a = b
            · subst same
              rw [show L.comparison.next (.terms a a) = .answer true by simp [Language.comparison, Language.next]] at gives
              cases gives
              exact fires closed (.same a) asked _ (by simp)
            · rw [show L.comparison.next (.terms a b) = .goto (.left a [] b []) by
                simp [Language.comparison, Language.next, same]] at gives
              have begun := fires closed (.ask same) asked
              exact both (Nat.lt_succ_self n) (begun _ (by simp)) (begun _ (by simp)) (begun _ (by simp)) gives
      · -- ends
        intro a b v w r met gives
        cases gives with
        | @goto n _ _ gives =>
            change L.comparison.Gives n (L.next (.ends v w)) r at gives
            cases v with
            | value k ps =>
                cases w with
                | value l qs =>
                    by_cases same : k = l
                    · subst same
                      rw [show L.next (.ends (.value k ps) (.value k qs)) = .goto (.parts ps qs) by
                        simp [Language.next]] at gives
                      exact (ih _ (Nat.lt_succ_self n)).parts (fires closed .value met _ (by simp)) gives
                    · rw [show L.next (.ends (.value k ps) (.value l qs)) = .answer false by
                        simp [Language.next, same]] at gives
                      cases gives
                      exact fires closed (.clash same) met _ (by simp)
                | stuck h fs =>
                    cases viewed : L.view k (L.plug h fs) with
                    | some qs =>
                        rw [show L.next (.ends (.value k ps) (.stuck h fs)) = .goto (.parts ps qs) by
                          simp [Language.next, viewed]] at gives
                        exact (ih _ (Nat.lt_succ_self n)).parts (fires closed (.viewRight viewed) met _ (by simp)) gives
                    | none =>
                        cases waits : L.waiting h with
                        | none =>
                            rw [show L.next (.ends (.value k ps) (.stuck h fs)) = .answer false by
                              simp [Language.next, viewed, waits]] at gives
                            cases gives
                            exact fires closed (.foldedRight viewed waits) met _ (by simp)
                        | some c =>
                            rw [show L.next (.ends (.value k ps) (.stuck h fs)) = .goto (.right (.value k ps) c.2 fs) by
                              simp [Language.next, viewed, waits]] at gives
                            have begun := fires closed (.fireRight (i := c.1) (u := c.2) viewed waits) met
                            exact onRight (Nat.lt_succ_self n) (begun _ (by simp)) (begun _ (by simp)) gives
            | stuck h fs =>
                cases w with
                | value k ps =>
                    cases viewed : L.view k (L.plug h fs) with
                    | some qs =>
                        rw [show L.next (.ends (.stuck h fs) (.value k ps)) = .goto (.parts qs ps) by
                          simp [Language.next, viewed]] at gives
                        exact (ih _ (Nat.lt_succ_self n)).parts (fires closed (.viewLeft viewed) met _ (by simp)) gives
                    | none =>
                        cases waits : L.waiting h with
                        | none =>
                            rw [show L.next (.ends (.stuck h fs) (.value k ps)) = .answer false by
                              simp [Language.next, viewed, waits]] at gives
                            cases gives
                            exact fires closed (.foldedLeft viewed waits) met _ (by simp)
                        | some c =>
                            rw [show L.next (.ends (.stuck h fs) (.value k ps)) = .goto (.back c.2 fs (.value k ps)) by
                              simp [Language.next, viewed, waits]] at gives
                            have begun := fires closed (.fireLeft (i := c.1) (u := c.2) viewed waits) met
                            exact onLeft (Nat.lt_succ_self n) (begun _ (by simp)) (begun _ (by simp)) gives
                | stuck g gs =>
                    by_cases same : h = g
                    · subst same
                      rw [show L.next (.ends (.stuck h fs) (.stuck h gs)) = .call (.frames fs gs) (.heads h fs gs) by
                        simp [Language.next]] at gives
                      cases gives with
                      | @call m n' _ _ b' _ asked resumed =>
                          have compared := (ih (m + 1) (by omega)).frames (fires closed .head met _ (List.mem_singleton.mpr rfl)) (.goto asked)
                          change L.comparison.Gives n' (L.resume (.heads h fs gs) b') r at resumed
                          cases b' with
                          | true => cases resumed; exact compared
                          | false =>
                              cases waits : L.waiting h with
                              | none =>
                                  simp only [Language.resume, waits] at resumed
                                  cases resumed
                                  exact fires closed (.differNo waits) compared _ (by simp)
                              | some c =>
                                  simp only [Language.resume, waits] at resumed
                                  have begun := fires closed (.again (i := c.1) (u := c.2) waits) compared
                                  exact both (by omega) (begun _ (by simp)) (begun _ (by simp)) (begun _ (by simp)) resumed
                    · have isApart : L.next (.ends (.stuck h fs) (.stuck g gs)) = L.apart h fs g gs := by
                        simp [Language.next, same]
                      rw [isApart] at gives
                      have toLeft {c : ℕ × T} (waits : L.waiting h = some c)
                          (order : ∀ j u, L.waiting g = some (j, u) → L.yields c.1 j = false)
                          (fire : L.apart h fs g gs = .goto (.back c.2 fs (.stuck g gs))) : P (answer a b r) := by
                        rw [fire] at gives
                        have begun := fires closed (.leftHead (i := c.1) (t := c.2) same waits order) met
                        exact onLeft (Nat.lt_succ_self n) (begun _ (by simp)) (begun _ (by simp)) gives
                      have toRight {c : ℕ × T} (waits : L.waiting g = some c)
                          (order : ∀ j u, L.waiting h = some (j, u) → L.yields j c.1 = true)
                          (fire : L.apart h fs g gs = .goto (.right (.stuck h fs) c.2 gs)) : P (answer a b r) := by
                        rw [fire] at gives
                        have begun := fires closed (.rightHead (i := c.1) (t := c.2) same waits order) met
                        exact onRight (Nat.lt_succ_self n) (begun _ (by simp)) (begun _ (by simp)) gives
                      cases waitsH : L.waiting h with
                      | none =>
                          cases waitsG : L.waiting g with
                          | none =>
                              rw [show L.apart h fs g gs = .answer false by simp [Language.apart, waitsH, waitsG]] at gives
                              cases gives
                              exact fires closed (.apart same waitsH waitsG) met _ (by simp)
                          | some c => exact toRight waitsG (by simp [waitsH]) (by simp [Language.apart, waitsH, waitsG])
                      | some c =>
                          cases waitsG : L.waiting g with
                          | none => exact toLeft waitsH (by simp [waitsG]) (by simp [Language.apart, waitsH, waitsG])
                          | some d =>
                              cases order : L.yields c.1 d.1 with
                              | true =>
                                  exact toRight waitsG (by rw [waitsH]; rintro j u ⟨⟩; exact order)
                                    (by simp [Language.apart, waitsH, waitsG, order])
                              | false =>
                                  exact toLeft waitsH (by rw [waitsG]; rintro j u ⟨⟩; exact order)
                                    (by simp [Language.apart, waitsH, waitsG, order])
      · -- parts
        intro a b ps qs r held gives
        cases gives with
        | @goto n _ _ gives =>
            cases ps with
            | nil =>
                cases qs with
                | nil => cases gives; exact fires closed .pairsEnd held _ (by simp)
                | cons y qs => cases gives; exact fires closed (.pairsShort (by simp)) held _ (by simp)
            | cons x ps =>
                cases qs with
                | nil => cases gives; exact fires closed (.pairsShort (by simp)) held _ (by simp)
                | cons y qs =>
                    change L.comparison.Gives n (.call (.terms x y) (.parts ps qs)) r at gives
                    cases gives with
                    | @call m n' _ _ b' _ asked resumed =>
                        have found := (ih (m + 1) (by omega)).terms (fires closed .pairsAsk held _ (by simp)) (.goto asked)
                        cases b' with
                        | true =>
                            have rest := closed _ _ .pairsYes (by simpa using ⟨held, found⟩) _ (List.mem_singleton.mpr rfl)
                            exact (ih n' (by omega)).parts rest resumed
                        | false =>
                            cases resumed
                            exact closed _ _ .pairsNo (by simpa using ⟨held, found⟩) _ (by simp)
      · -- frames
        intro a b h k l fs gs r held gives
        cases gives with
        | @goto n _ _ gives =>
            cases fs with
            | nil =>
                cases gs with
                | nil => cases gives; exact fires closed .spineEnd held _ (by simp)
                | cons g gs => cases gives; exact fires closed (.spineShort (by simp)) held _ (by simp)
            | cons f fs =>
                cases gs with
                | nil => cases gives; exact fires closed (.spineShort (by simp)) held _ (by simp)
                | cons g gs =>
                    obtain ⟨c, ps⟩ := f
                    obtain ⟨d, qs⟩ := g
                    change L.comparison.Gives n (L.next (.frames ((c, ps) :: fs) ((d, qs) :: gs))) r at gives
                    by_cases same : c = d
                    · subst same
                      rw [show L.next (.frames ((c, ps) :: fs) ((c, qs) :: gs)) = .call (.parts ps qs) (.frames fs gs) by
                        simp [Language.next]] at gives
                      cases gives with
                      | @call m n' _ _ b' _ asked resumed =>
                          have found := (ih (m + 1) (by omega)).along (fires closed .spineNext held _ (List.mem_singleton.mpr rfl)) (.goto asked)
                          cases b' with
                          | true => exact (ih n' (by omega)).frames found resumed
                          | false => cases resumed; exact found
                    · rw [show L.next (.frames ((c, ps) :: fs) ((d, qs) :: gs)) = .answer false by
                        simp [Language.next, same]] at gives
                      cases gives
                      exact fires closed (.spineClash same) held _ (by simp)
      · -- the parts of one frame
        intro a b h k l fs gs ps qs r held gives
        cases gives with
        | @goto n _ _ gives =>
            cases ps with
            | nil =>
                cases qs with
                | nil => cases gives; exact fires closed .alongEnd held _ (by simp)
                | cons y qs => cases gives; exact fires closed (.alongShort (by simp)) held _ (by simp)
            | cons x ps =>
                cases qs with
                | nil => cases gives; exact fires closed (.alongShort (by simp)) held _ (by simp)
                | cons y qs =>
                    change L.comparison.Gives n (.call (.terms x y) (.parts ps qs)) r at gives
                    cases gives with
                    | @call m n' _ _ b' _ asked resumed =>
                        have found := (ih (m + 1) (by omega)).terms (fires closed .alongAsk held _ (by simp)) (.goto asked)
                        cases b' with
                        | true =>
                            have rest := closed _ _ .alongYes (by simpa using ⟨held, found⟩) _ (List.mem_singleton.mpr rfl)
                            exact (ih n' (by omega)).along rest resumed
                        | false =>
                            cases resumed
                            exact closed _ _ .alongNo (by simpa using ⟨held, found⟩) _ (by simp)

end Complete

/-- **The store of a question answers exactly what the comparison decides.** -/
theorem closure_iff {a b : T} {r : Bool} : answer a b r ∈ store L a b ↔ L.Decides a b r :=
  ⟨store_sound, fun ⟨n, gives⟩ => (completes (store_closed a b) n).terms (store_asked a b) gives⟩

/-- **No order of the firings finds another answer.** -/
theorem answer_unique {a b : T} {r r' : Bool} (first : answer a b r ∈ store L a b) (second : answer a b r' ∈ store L a b) :
    r = r' :=
  (store_sound first).unique (store_sound second)

#print axioms closure_iff

end Mettapedia.GSLT.Control.Comparison
