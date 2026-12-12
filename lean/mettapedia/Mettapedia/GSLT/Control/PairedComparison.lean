module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Forall2

/-!
# Comparing two terms by the evaluation their language derives

An evaluation strategy derives a machine that takes one term to where its evaluation ends. Two terms are compared by
running it on both and comparing the two ends. This module is the general construction, for any language whose
evaluation is given as moves of a term under frames, and its soundness with a count of the rule instances used.

* **A language** (`Language`) gives the moves of the evaluation, the equations that read a term under a constructor
  (`view`, as eta reads a function as an abstraction), and the contractions that wait (`waiting`, as the unfolding of a
  definition waits until the two ends differ), each with its place in the declaration order.
* **The comparison** (`Language.next`, `Language.resume`) asks questions. Two values agree when their constructors and
  their parts do. Two stuck heads agree when they are one head and their frames agree; when the frames differ, the
  contraction waiting at the head fires on both sides. Of two different heads where one waits, the language says which
  fires first (`yields`).
* **Questions with answers** (`Procedure`): a question is answered, replaced by another, or asks one whose answer it
  waits for. `Gives` is the recursive meaning and `Procedure.step` the machine with an explicit stack; they agree
  (`machine_iff`), and the answer is unique (`Gives.unique`).
* **Soundness** (`Respected.accepts`): for any family of relations closed under the moves, the views, the waiting
  contractions and the constructors, a comparison that answers yes after `n` questions connects its two terms by at most
  `2 * n` rule instances. The order in which waiting contractions fire plays no part in it.
* **One language written in another** (`Written.decides`): two languages whose moves, views and waiting contractions
  correspond have the same comparison.

Positive and negative examples are in `PairedComparisonControls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Comparison

universe u v

/-! ## Questions with answers -/

/-- What a question does: it is answered, it becomes another question, or it asks one and waits. -/
inductive Move (Q N : Type*) where
  /-- The answer. -/
  | answer (r : Bool)
  /-- Another question in its place. -/
  | goto (q : Q)
  /-- A question whose answer `k` waits for. -/
  | call (q : Q) (k : N)
  deriving DecidableEq

/-- **A procedure**: what each question does, and what each waiting question does with an answer. -/
structure Procedure (Q N : Type*) where
  /-- What a question does. -/
  next : Q → Move Q N
  /-- What a waiting question does with the answer it waited for. -/
  resume : N → Bool → Move Q N

namespace Procedure

variable {Q : Type u} {N : Type v} (P : Procedure Q N)

/-- A move gives the answer `r`, asking `n` questions. -/
inductive Gives : ℕ → Move Q N → Bool → Prop
  /-- An answer asks nothing. -/
  | answer (r : Bool) : Gives 0 (.answer r) r
  /-- A question is asked. -/
  | goto {n : ℕ} {q : Q} {r : Bool} : Gives n (P.next q) r → Gives (n + 1) (.goto q) r
  /-- A question is asked, and its answer resumes the one that waits. -/
  | call {m n : ℕ} {q : Q} {k : N} {b r : Bool} :
      Gives m (P.next q) b → Gives n (P.resume k b) r → Gives (m + n + 1) (.call q k) r

variable {P}

/-- **One answer**, and one number of questions. -/
theorem Gives.unique {n n' : ℕ} {m : Move Q N} {r r' : Bool} (first : P.Gives n m r) (second : P.Gives n' m r') :
    n = n' ∧ r = r' := by
  induction first generalizing n' r' with
  | answer r => cases second; exact ⟨rfl, rfl⟩
  | goto _ ih =>
      cases second with
      | goto h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | call _ _ ihq ihk =>
      cases second with
      | call hq hk =>
          obtain ⟨rfl, rfl⟩ := ihq hq
          obtain ⟨rfl, rfl⟩ := ihk hk
          exact ⟨rfl, rfl⟩

variable (P)

/-- **The machine**: the current move and the stack of waiting questions. An answer with an empty stack is the end. -/
def step : Move Q N × List N → Option (Move Q N × List N)
  | (.answer _, []) => none
  | (.answer r, k :: ks) => some (P.resume k r, ks)
  | (.goto q, ks) => some (P.next q, ks)
  | (.call q k, ks) => some (P.next q, k :: ks)

/-- A run of the machine with a number of steps. -/
inductive Runs : ℕ → Move Q N × List N → Move Q N × List N → Prop
  /-- No step. -/
  | refl (s : Move Q N × List N) : Runs 0 s s
  /-- One step, then more. -/
  | head {n : ℕ} {s t e : Move Q N × List N} : P.step s = some t → Runs n t e → Runs (n + 1) s e

variable {P}

theorem Runs.append {m n : ℕ} {s t e : Move Q N × List N} (first : P.Runs m s t) (second : P.Runs n t e) :
    P.Runs (m + n) s e := by
  induction first with
  | refl => simpa using second
  | @head m _ _ _ stepped _ ih =>
      have := Runs.head stepped (ih second)
      rwa [show m + n + 1 = m + 1 + n by omega] at this

/-- What a move gives, the machine reaches under any stack. -/
theorem Gives.runs {n : ℕ} {m : Move Q N} {r : Bool} (gives : P.Gives n m r) (ks : List N) :
    ∃ l, P.Runs l (m, ks) (.answer r, ks) := by
  induction gives generalizing ks with
  | answer r => exact ⟨0, .refl _⟩
  | goto _ ih =>
      obtain ⟨l, run⟩ := ih ks
      exact ⟨l + 1, .head rfl run⟩
  | @call _ _ q k b r _ _ ihq ihk =>
      obtain ⟨l, run⟩ := ihq (k :: ks)
      obtain ⟨l', run'⟩ := ihk ks
      exact ⟨l + (l' + 1) + 1, .head rfl (run.append (.head rfl run'))⟩

/-- A run that empties the stack gives the current move an answer, and goes on from it. -/
theorem Runs.gives {l : ℕ} : ∀ {m : Move Q N} {ks : List N} {r : Bool}, P.Runs l (m, ks) (.answer r, []) →
    ∃ n b l', P.Gives n m b ∧ l' ≤ l ∧ P.Runs l' (.answer b, ks) (.answer r, []) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
      intro m ks r run
      cases m with
      | answer b => exact ⟨0, b, l, .answer b, le_refl _, run⟩
      | goto q =>
          cases run with
          | head stepped rest =>
              simp only [step, Option.some.injEq] at stepped
              subst stepped
              obtain ⟨n, b, l', gives, le, more⟩ := ih _ (Nat.lt_succ_self _) rest
              exact ⟨n + 1, b, l', .goto gives, by omega, more⟩
      | call q k =>
          cases run with
          | head stepped rest =>
              simp only [step, Option.some.injEq] at stepped
              subst stepped
              obtain ⟨n, b, l', gives, le, more⟩ := ih _ (Nat.lt_succ_self _) rest
              cases more with
              | head stepped' rest' =>
                  simp only [step, Option.some.injEq] at stepped'
                  subst stepped'
                  obtain ⟨n', b', l'', gives', le', more'⟩ := ih _ (by omega) rest'
                  exact ⟨n + n' + 1, b', l'', .call gives gives', by omega, more'⟩

/-- **The machine answers exactly what the questions give.** -/
theorem machine_iff {m : Move Q N} {r : Bool} :
    (∃ l, P.Runs l (m, []) (.answer r, [])) ↔ ∃ n, P.Gives n m r := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨n, b, _, gives, _, more⟩ := run.gives
    cases more with
    | refl => exact ⟨n, gives⟩
    | head stepped _ => simp [step] at stepped
  · rintro ⟨_, gives⟩
    exact gives.runs []

/-- The answer the machine finds within a number of steps. -/
def run : ℕ → Move Q N × List N → Option Bool
  | 0, _ => none
  | n + 1, s =>
      match s with
      | (.answer r, []) => some r
      | s => (P.step s).bind (run n)

theorem run_sound {n : ℕ} {s : Move Q N × List N} {r : Bool} (found : P.run n s = some r) :
    ∃ l, P.Runs l s (.answer r, []) := by
  induction n generalizing s with
  | zero => cases found
  | succ n ih =>
      simp only [run] at found
      split at found
      · cases found
        exact ⟨0, .refl _⟩
      · obtain ⟨t, stepped, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨l, rest⟩ := ih found
        exact ⟨l + 1, .head stepped rest⟩

/-- The questions a move asks satisfy `ok`, and those that wait satisfy `okN`. -/
def _root_.Mettapedia.GSLT.Control.Comparison.Move.Within (ok : Q → Prop) (okN : N → Prop) : Move Q N → Prop
  | .answer _ => True
  | .goto q => ok q
  | .call q k => ok q ∧ okN k

/-- Two moves do the same, up to relations of their questions. -/
inductive _root_.Mettapedia.GSLT.Control.Comparison.Move.Same {Q' N' : Type*} (R : Q → Q' → Prop) (S : N → N' → Prop) :
    Move Q N → Move Q' N' → Prop
  /-- One answer. -/
  | answer (r : Bool) : Same R S (.answer r) (.answer r)
  /-- Related questions. -/
  | goto {q : Q} {q' : Q'} : R q q' → Same R S (.goto q) (.goto q')
  /-- Related questions, and related questions that wait. -/
  | call {q : Q} {q' : Q'} {k : N} {k' : N'} : R q q' → S k k' → Same R S (.call q k) (.call q' k')

/-- **Transport**: two procedures that do the same, up to relations of their questions, give the same answers after the
same number of questions. -/
theorem Gives.transport {Q' N' : Type*} {P' : Procedure Q' N'} {R : Q → Q' → Prop} {S : N → N' → Prop}
    (next : ∀ q q', R q q' → Move.Same R S (P.next q) (P'.next q'))
    (resume : ∀ k k' b, S k k' → Move.Same R S (P.resume k b) (P'.resume k' b)) {n : ℕ} :
    ∀ {m : Move Q N} {m' : Move Q' N'} {r : Bool}, Move.Same R S m m' → (P.Gives n m r ↔ P'.Gives n m' r) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro m m' r same
      cases same with
      | answer b => exact ⟨fun h => by cases h; exact .answer _, fun h => by cases h; exact .answer _⟩
      | goto related =>
          constructor
          · rintro (_ | h | _)
            exact .goto ((ih _ (Nat.lt_succ_self _) (next _ _ related)).mp h)
          · rintro (_ | h | _)
            exact .goto ((ih _ (Nat.lt_succ_self _) (next _ _ related)).mpr h)
      | call related waits =>
          constructor
          · intro h
            cases h with
            | call hq hk =>
                exact .call ((ih _ (by omega) (next _ _ related)).mp hq) ((ih _ (by omega) (resume _ _ _ waits)).mp hk)
          · intro h
            cases h with
            | call hq hk =>
                exact .call ((ih _ (by omega) (next _ _ related)).mpr hq) ((ih _ (by omega) (resume _ _ _ waits)).mpr hk)

end Procedure

/-! ## The comparison a language derives -/

/-- A frame: the constructor around a hole, with the parts beside the hole that can still compute. -/
abbrev Frame (T K : Type*) := K × List T

/-- **Where an evaluation ends**: at a value, read as its constructor and the parts that can still compute, or at a head
that nothing fires at, under the frames that wait for it. What cannot compute belongs to the constructor. -/
inductive End (T K : Type*) where
  /-- A value. -/
  | value (key : K) (parts : List T)
  /-- A stuck head under its frames, the innermost first. -/
  | stuck (head : T) (frames : List (Frame T K))
  deriving DecidableEq

/-- **A language to compare in.** -/
structure Language (T K : Type*) where
  /-- One move of the evaluation of a term under frames, or where it ends. -/
  move : T → List (Frame T K) → (T × List (Frame T K)) ⊕ End T K
  /-- The term with its frames filled in. -/
  plug : T → List (Frame T K) → T
  /-- The parts of a term read as a value of the constructor, by an equation. -/
  view : K → T → Option (List T)
  /-- The contraction that waits at a head, with its place in the order of declaration. -/
  waiting : T → Option (ℕ × T)
  /-- Of two contractions that wait at different heads, whether the first gives way to the second, by their places. -/
  yields : ℕ → ℕ → Bool

/-- The questions of a comparison. -/
inductive Question (T K : Type*) where
  /-- Are two terms convertible? -/
  | terms (a b : T)
  /-- The same for two terms under frames, the left one being evaluated. -/
  | left (t : T) (fs : List (Frame T K)) (u : T) (gs : List (Frame T K))
  /-- The left evaluation has ended, and the right one goes on. -/
  | right (v : End T K) (u : T) (gs : List (Frame T K))
  /-- The right evaluation has ended, and the left one goes on. -/
  | back (t : T) (fs : List (Frame T K)) (w : End T K)
  /-- Do two ends agree? -/
  | ends (v w : End T K)
  /-- Do two lists of terms agree? -/
  | parts (as bs : List T)
  /-- Do two lists of frames agree? -/
  | frames (fs gs : List (Frame T K))
  deriving DecidableEq

/-- The questions that wait for an answer. -/
inductive Waits (T K : Type*) where
  /-- The terms after the one being compared. -/
  | parts (as bs : List T)
  /-- The frames after the one being compared. -/
  | frames (fs gs : List (Frame T K))
  /-- One head on both sides, whose frames are being compared. -/
  | heads (h : T) (fs gs : List (Frame T K))
  deriving DecidableEq

namespace Language

variable {T : Type u} {K : Type v} (L : Language T K)

section Comparison

variable [DecidableEq T] [DecidableEq K]

/-- Two stuck ends with different heads: the contraction that does not give way fires. -/
def apart (h : T) (fs : List (Frame T K)) (g : T) (gs : List (Frame T K)) : Move (Question T K) (Waits T K) :=
  match L.waiting h, L.waiting g with
  | none, none => .answer false
  | some (_, u), none => .goto (.back u fs (.stuck g gs))
  | none, some (_, w) => .goto (.right (.stuck h fs) w gs)
  | some (m, u), some (n, w) =>
      if L.yields m n then .goto (.right (.stuck h fs) w gs) else .goto (.back u fs (.stuck g gs))

/-- What a question does. -/
def next : Question T K → Move (Question T K) (Waits T K)
  | .terms a b => if a = b then .answer true else .goto (.left a [] b [])
  | .left t fs u gs =>
      match L.move t fs with
      | .inl (t', fs') => .goto (.left t' fs' u gs)
      | .inr v => .goto (.right v u gs)
  | .right v u gs =>
      match L.move u gs with
      | .inl (u', gs') => .goto (.right v u' gs')
      | .inr w => .goto (.ends v w)
  | .back t fs w =>
      match L.move t fs with
      | .inl (t', fs') => .goto (.back t' fs' w)
      | .inr v => .goto (.ends v w)
  | .ends (.value k ps) (.value l qs) => if k = l then .goto (.parts ps qs) else .answer false
  | .ends (.value k ps) (.stuck h fs) =>
      match L.view k (L.plug h fs) with
      | some qs => .goto (.parts ps qs)
      | none =>
          match L.waiting h with
          | none => .answer false
          | some (_, u) => .goto (.right (.value k ps) u fs)
  | .ends (.stuck h fs) (.value k ps) =>
      match L.view k (L.plug h fs) with
      | some qs => .goto (.parts qs ps)
      | none =>
          match L.waiting h with
          | none => .answer false
          | some (_, u) => .goto (.back u fs (.value k ps))
  | .ends (.stuck h fs) (.stuck g gs) => if h = g then .call (.frames fs gs) (.heads h fs gs) else L.apart h fs g gs
  | .parts [] [] => .answer true
  | .parts (a :: as) (b :: bs) => .call (.terms a b) (.parts as bs)
  | .parts _ _ => .answer false
  | .frames [] [] => .answer true
  | .frames ((k, as) :: fs) ((l, bs) :: gs) => if k = l then .call (.parts as bs) (.frames fs gs) else .answer false
  | .frames _ _ => .answer false

/-- What a waiting question does with an answer. -/
def resume : Waits T K → Bool → Move (Question T K) (Waits T K)
  | .parts as bs, true => .goto (.parts as bs)
  | .frames fs gs, true => .goto (.frames fs gs)
  | .heads _ _ _, true => .answer true
  | .heads h fs gs, false =>
      match L.waiting h with
      | none => .answer false
      | some (_, u) => .goto (.left u fs u gs)
  | _, false => .answer false

/-- **The comparison of a language.** -/
def comparison : Procedure (Question T K) (Waits T K) where
  next := L.next
  resume := L.resume

/-- The comparison of two terms answers `r`. -/
def Decides (a b : T) (r : Bool) : Prop := ∃ n, L.comparison.Gives n (.goto (.terms a b)) r

/-- **The machine answers exactly what the comparison decides.** -/
theorem machine_iff {a b : T} {r : Bool} :
    (∃ l, L.comparison.Runs l (.goto (.terms a b), []) (.answer r, [])) ↔ L.Decides a b r :=
  Procedure.machine_iff

/-- The answer the comparison of two terms finds within a number of steps. -/
def answer (n : ℕ) (a b : T) : Option Bool := L.comparison.run n (.goto (.terms a b), [])

/-- **An answer that is found is what the comparison decides.** -/
theorem decides_of_answer {L : Language T K} {n : ℕ} {a b : T} {r : Bool} (found : L.answer n a b = some r) :
    L.Decides a b r :=
  L.machine_iff.mp (Procedure.run_sound found)

theorem Decides.unique {L : Language T K} {a b : T} {r r' : Bool} (first : L.Decides a b r) (second : L.Decides a b r') :
    r = r' := by
  obtain ⟨_, first⟩ := first
  obtain ⟨_, second⟩ := second
  exact (first.unique second).2

end Comparison

/-! ## Soundness, with the number of rule instances -/

/-- Lists related part by part, within the sum of the costs. -/
inductive Related (E : ℕ → T → T → Prop) : ℕ → List T → List T → Prop
  /-- No parts. -/
  | nil (n : ℕ) : Related E n [] []
  /-- One more part. -/
  | cons {m n : ℕ} {a b : T} {as bs : List T} : E m a b → Related E n as bs → Related E (m + n) (a :: as) (b :: bs)

/-- Frames related part by part under the same constructors, within the sum of the costs. -/
inductive FramesRelated (E : ℕ → T → T → Prop) : ℕ → List (Frame T K) → List (Frame T K) → Prop
  /-- No frames. -/
  | nil (n : ℕ) : FramesRelated E n [] []
  /-- One more frame. -/
  | cons {m n : ℕ} {k : K} {as bs : List T} {fs gs : List (Frame T K)} :
      Related E m as bs → FramesRelated E n fs gs → FramesRelated E (m + n) ((k, as) :: fs) ((k, bs) :: gs)

/-- The term an end stands for. -/
def endTerm (form : K → List T → T) : End T K → T
  | .value k ps => form k ps
  | .stuck h fs => L.plug h fs

/-- Every part of every frame is good. -/
def GoodFrames (good : T → Prop) (fs : List (Frame T K)) : Prop := ∀ f ∈ fs, ∀ a ∈ f.2, good a

/-- **A property of terms that the language keeps.** `form` gives the term of a value. -/
structure Keeps (good : T → Prop) (form : K → List T → T) : Prop where
  /-- No frames change nothing. -/
  plug_nil (t : T) : L.plug t [] = t
  /-- A move keeps it. -/
  kept_move {t u : T} {fs gs : List (Frame T K)} : good (L.plug t fs) → L.move t fs = .inl (u, gs) → good (L.plug u gs)
  /-- It holds where an evaluation ends. -/
  kept_ended {t : T} {fs : List (Frame T K)} {v : End T K} : good (L.plug t fs) → L.move t fs = .inr v →
    good (L.endTerm form v)
  /-- It holds of the parts of a value. -/
  kept_parts {k : K} {ps : List T} : good (form k ps) → ∀ p ∈ ps, good p
  /-- It holds of the parts of frames. -/
  kept_frames {h : T} {fs : List (Frame T K)} : good (L.plug h fs) → GoodFrames good fs
  /-- It holds of the parts a term is read with. -/
  kept_view {k : K} {t : T} {qs : List T} : good t → L.view k t = some qs → ∀ q ∈ qs, good q
  /-- A waiting contraction keeps it. -/
  kept_waiting {h u : T} {i : ℕ} {fs : List (Frame T K)} : good (L.plug h fs) → L.waiting h = some (i, u) →
    good (L.plug u fs)

/-- **A family of relations that contains what the language does**, on the terms of a property it keeps: `E n a b` says
that at most `n` rule instances connect `a` and `b`. -/
structure Respected (good : T → Prop) (E : ℕ → T → T → Prop) (form : K → List T → T) : Prop extends L.Keeps good form where
  /-- Nothing connects a term to itself. -/
  refl (a : T) : E 0 a a
  /-- Instances are used in either direction. -/
  symm {n : ℕ} {a b : T} : E n a b → E n b a
  /-- Connections compose. -/
  trans {m n : ℕ} {a b c : T} : E m a b → E n b c → E (m + n) a c
  /-- More instances may be allowed for. -/
  mono {m n : ℕ} {a b : T} : m ≤ n → E m a b → E n a b
  /-- A move of the evaluation is at most one instance. -/
  move {t u : T} {fs gs : List (Frame T K)} : good (L.plug t fs) → L.move t fs = .inl (u, gs) →
    E 1 (L.plug t fs) (L.plug u gs)
  /-- Where an evaluation ends is the term it was reached from. -/
  ended {t : T} {fs : List (Frame T K)} {v : End T K} : good (L.plug t fs) → L.move t fs = .inr v →
    E 1 (L.plug t fs) (L.endTerm form v)
  /-- A value with its parts connected. -/
  parts {n : ℕ} {k : K} {ps qs : List T} : Related E n ps qs → E n (form k ps) (form k qs)
  /-- A head with its frames connected. -/
  frames {n : ℕ} {h : T} {fs gs : List (Frame T K)} : FramesRelated E n fs gs → E n (L.plug h fs) (L.plug h gs)
  /-- A view is an instance of an equation. -/
  view {k : K} {t : T} {qs : List T} : good t → L.view k t = some qs → E 1 t (form k qs)
  /-- A waiting contraction is an instance of its rule, under any frames. -/
  waiting {h u : T} {i : ℕ} {fs : List (Frame T K)} : good (L.plug h fs) → L.waiting h = some (i, u) →
    E 1 (L.plug h fs) (L.plug u fs)

/-- The terms of a question are good. -/
def Good (good : T → Prop) (form : K → List T → T) : Question T K → Prop
  | .terms a b => good a ∧ good b
  | .left t fs u gs => good (L.plug t fs) ∧ good (L.plug u gs)
  | .right v u gs => good (L.endTerm form v) ∧ good (L.plug u gs)
  | .back t fs w => good (L.plug t fs) ∧ good (L.endTerm form w)
  | .ends v w => good (L.endTerm form v) ∧ good (L.endTerm form w)
  | .parts as bs => (∀ a ∈ as, good a) ∧ ∀ b ∈ bs, good b
  | .frames fs gs => GoodFrames good fs ∧ GoodFrames good gs

/-- The terms of a waiting question are good. -/
def GoodWaits (good : T → Prop) : Waits T K → Prop
  | .parts as bs => (∀ a ∈ as, good a) ∧ ∀ b ∈ bs, good b
  | .frames fs gs => GoodFrames good fs ∧ GoodFrames good gs
  | .heads h fs gs => good (L.plug h fs) ∧ good (L.plug h gs)

/-- What a question claims when it is answered yes. -/
def Claims (E : ℕ → T → T → Prop) (form : K → List T → T) (n : ℕ) : Question T K → Prop
  | .terms a b => E n a b
  | .left t fs u gs => E n (L.plug t fs) (L.plug u gs)
  | .right v u gs => E n (L.endTerm form v) (L.plug u gs)
  | .back t fs w => E n (L.plug t fs) (L.endTerm form w)
  | .ends v w => E n (L.endTerm form v) (L.endTerm form w)
  | .parts as bs => Related E n as bs
  | .frames fs gs => FramesRelated E n fs gs

theorem Related.mono {E : ℕ → T → T → Prop} {m n : ℕ} {as bs : List T} (related : Related E m as bs) (le : m ≤ n) :
    Related E n as bs := by
  induction related generalizing n with
  | nil => exact .nil n
  | @cons m₁ m₂ _ _ _ _ first _ ih =>
      have := Related.cons first (ih (show m₂ ≤ n - m₁ by omega))
      rwa [show m₁ + (n - m₁) = n by omega] at this

theorem FramesRelated.mono {E : ℕ → T → T → Prop} {m n : ℕ} {fs gs : List (Frame T K)}
    (related : FramesRelated E m fs gs) (le : m ≤ n) : FramesRelated E n fs gs := by
  induction related generalizing n with
  | nil => exact .nil n
  | @cons m₁ m₂ k _ _ _ _ first _ ih =>
      have := FramesRelated.cons (k := k) first (ih (show m₂ ≤ n - m₁ by omega))
      rwa [show m₁ + (n - m₁) = n by omega] at this

variable {L} {good : T → Prop} {E : ℕ → T → T → Prop} {form : K → List T → T}

/-- **The questions a comparison asks are about terms of the property.** -/
theorem Keeps.next [DecidableEq T] [DecidableEq K] (laws : L.Keeps good form) {q : Question T K} (fine : L.Good good form q) :
    (L.next q).Within (L.Good good form) (L.GoodWaits good) := by
  cases q with
  | terms a b =>
      simp only [Language.next]
      split
      · trivial
      · simpa only [Move.Within, Good, laws.plug_nil] using fine
  | left t fs u gs =>
      simp only [Language.next]
      split
      · next moved => exact ⟨laws.kept_move fine.1 moved, fine.2⟩
      · next moved => exact ⟨laws.kept_ended fine.1 moved, fine.2⟩
  | right v u gs =>
      simp only [Language.next]
      split
      · next moved => exact ⟨fine.1, laws.kept_move fine.2 moved⟩
      · next moved => exact ⟨fine.1, laws.kept_ended fine.2 moved⟩
  | back t fs w =>
      simp only [Language.next]
      split
      · next moved => exact ⟨laws.kept_move fine.1 moved, fine.2⟩
      · next moved => exact ⟨laws.kept_ended fine.1 moved, fine.2⟩
  | ends v w =>
      cases v with
      | value k ps =>
          cases w with
          | value l qs =>
              simp only [Language.next]
              split
              · exact ⟨laws.kept_parts fine.1, laws.kept_parts fine.2⟩
              · trivial
          | stuck h fs =>
              simp only [Language.next]
              split
              · next viewed => exact ⟨laws.kept_parts fine.1, laws.kept_view fine.2 viewed⟩
              · split
                · trivial
                · next waits => exact ⟨fine.1, laws.kept_waiting fine.2 waits⟩
      | stuck h fs =>
          cases w with
          | value k ps =>
              simp only [Language.next]
              split
              · next viewed => exact ⟨laws.kept_view fine.1 viewed, laws.kept_parts fine.2⟩
              · split
                · trivial
                · next waits => exact ⟨laws.kept_waiting fine.1 waits, fine.2⟩
          | stuck g gs =>
              simp only [Language.next]
              split
              · next same =>
                  subst same
                  exact ⟨⟨laws.kept_frames fine.1, laws.kept_frames fine.2⟩, fine⟩
              · simp only [apart]
                split
                · trivial
                · next waits _ => exact ⟨laws.kept_waiting fine.1 waits, fine.2⟩
                · next _ waits => exact ⟨fine.1, laws.kept_waiting fine.2 waits⟩
                · next waitsH waitsG =>
                    split
                    · exact ⟨fine.1, laws.kept_waiting fine.2 waitsG⟩
                    · exact ⟨laws.kept_waiting fine.1 waitsH, fine.2⟩
  | parts as bs =>
      cases as with
      | nil => cases bs <;> trivial
      | cons a as =>
          cases bs with
          | nil => trivial
          | cons b bs =>
              exact ⟨⟨fine.1 a (by simp), fine.2 b (by simp)⟩, fun x mem => fine.1 x (by simp [mem]),
                fun x mem => fine.2 x (by simp [mem])⟩
  | frames fs gs =>
      cases fs with
      | nil => cases gs <;> trivial
      | cons f fs =>
          cases gs with
          | nil => trivial
          | cons g gs =>
              simp only [Language.next]
              split
              · exact ⟨⟨fine.1 f (by simp), fine.2 g (by simp)⟩, fun x mem => fine.1 x (by simp [mem]),
                  fun x mem => fine.2 x (by simp [mem])⟩
              · trivial

/-- What goes on with an answer is about terms of the property too. -/
theorem Keeps.resume (laws : L.Keeps good form) {k : Waits T K} (fine : L.GoodWaits good k) (b : Bool) :
    (L.resume k b).Within (L.Good good form) (L.GoodWaits good) := by
  cases k with
  | heads h fs gs =>
      cases b with
      | true => trivial
      | false =>
          simp only [Language.resume]
          split
          · trivial
          · next waits => exact ⟨laws.kept_waiting fine.1 waits, laws.kept_waiting fine.2 waits⟩
  | _ => cases b <;> trivial

/-- **Soundness**: a question answered yes after `n` questions claims what `2 * n` rule instances connect. -/
theorem Respected.accepts [DecidableEq T] [DecidableEq K] (laws : L.Respected good E form) {n : ℕ} :
    ∀ {q : Question T K}, L.Good good form q → L.comparison.Gives n (.goto q) true → L.Claims E form (2 * n) q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro q fine gives
      cases gives with
      | @goto n _ _ gives =>
          change L.comparison.Gives n (L.next q) true at gives
          have kept := laws.toKeeps.next fine
          have later : ∀ {q' : Question T K}, L.next q = .goto q' → L.Claims E form (2 * n) q' := fun {q'} eq =>
            ih n (Nat.lt_succ_self n) (by rw [eq] at kept; exact kept) (eq ▸ gives)
          cases q with
          | terms a b =>
              by_cases same : a = b
              · subst same
                exact laws.mono (Nat.zero_le _) (laws.refl a)
              · have := later (q' := .left a [] b []) (by simp [Language.next, same])
                simp only [Claims, laws.plug_nil] at this
                exact laws.mono (by omega) this
          | left t fs u gs =>
              cases moved : L.move t fs with
              | inl c =>
                  have := later (q' := .left c.1 c.2 u gs) (by simp [Language.next, moved])
                  exact laws.mono (by omega) (laws.trans (laws.move fine.1 (u := c.1) (gs := c.2) moved) this)
              | inr v =>
                  have := later (q' := .right v u gs) (by simp [Language.next, moved])
                  exact laws.mono (by omega) (laws.trans (laws.ended fine.1 moved) this)
          | right v u gs =>
              cases moved : L.move u gs with
              | inl c =>
                  have := later (q' := .right v c.1 c.2) (by simp [Language.next, moved])
                  exact laws.mono (by omega)
                    (laws.trans this (laws.symm (laws.move fine.2 (u := c.1) (gs := c.2) moved)))
              | inr w =>
                  have := later (q' := .ends v w) (by simp [Language.next, moved])
                  exact laws.mono (by omega) (laws.trans this (laws.symm (laws.ended fine.2 moved)))
          | back t fs w =>
              cases moved : L.move t fs with
              | inl c =>
                  have := later (q' := .back c.1 c.2 w) (by simp [Language.next, moved])
                  exact laws.mono (by omega) (laws.trans (laws.move fine.1 (u := c.1) (gs := c.2) moved) this)
              | inr v =>
                  have := later (q' := .ends v w) (by simp [Language.next, moved])
                  exact laws.mono (by omega) (laws.trans (laws.ended fine.1 moved) this)
          | ends v w =>
              cases v with
              | value k ps =>
                  cases w with
                  | value l qs =>
                      by_cases same : k = l
                      · subst same
                        have := later (q' := .parts ps qs) (by simp [Language.next])
                        exact laws.mono (by omega) (laws.parts this)
                      · rw [show L.next (.ends (.value k ps) (.value l qs)) = .answer false by
                          simp [Language.next, same]] at gives
                        cases gives
                  | stuck h fs =>
                      cases viewed : L.view k (L.plug h fs) with
                      | some qs =>
                          have := later (q' := .parts ps qs) (by simp [Language.next, viewed])
                          exact laws.mono (by omega)
                            (laws.trans (laws.parts this) (laws.symm (laws.view fine.2 viewed)))
                      | none =>
                          cases waits : L.waiting h with
                          | none =>
                              rw [show L.next (.ends (.value k ps) (.stuck h fs)) = .answer false by
                                simp [Language.next, viewed, waits]] at gives
                              cases gives
                          | some c =>
                              have := later (q' := .right (.value k ps) c.2 fs) (by simp [Language.next, viewed, waits])
                              exact laws.mono (by omega)
                                (laws.trans this (laws.symm (laws.waiting fine.2 (i := c.1) (u := c.2) waits)))
              | stuck h fs =>
                  cases w with
                  | value k ps =>
                      cases viewed : L.view k (L.plug h fs) with
                      | some qs =>
                          have := later (q' := .parts qs ps) (by simp [Language.next, viewed])
                          exact laws.mono (by omega) (laws.trans (laws.view fine.1 viewed) (laws.parts this))
                      | none =>
                          cases waits : L.waiting h with
                          | none =>
                              rw [show L.next (.ends (.stuck h fs) (.value k ps)) = .answer false by
                                simp [Language.next, viewed, waits]] at gives
                              cases gives
                          | some c =>
                              have := later (q' := .back c.2 fs (.value k ps)) (by simp [Language.next, viewed, waits])
                              exact laws.mono (by omega)
                                (laws.trans (laws.waiting fine.1 (i := c.1) (u := c.2) waits) this)
                  | stuck g gs =>
                      by_cases same : h = g
                      · subst same
                        have eq : L.next (.ends (.stuck h fs) (.stuck h gs)) = .call (.frames fs gs) (.heads h fs gs) := by
                          simp [Language.next]
                        rw [eq] at gives kept
                        cases gives with
                        | @call m n' _ _ b _ asked resumed =>
                            cases b with
                            | true =>
                                have agree : L.Claims E form (2 * (m + 1)) (.frames fs gs) :=
                                  ih (m + 1) (by omega) kept.1 (.goto asked)
                                exact laws.mono (by omega) (laws.frames agree)
                            | false =>
                                change L.comparison.Gives n' (L.resume (.heads h fs gs) false) true at resumed
                                have keptR := laws.toKeeps.resume kept.2 false
                                cases waits : L.waiting h with
                                | none => simp only [Language.resume, waits] at resumed; cases resumed
                                | some c =>
                                    simp only [Language.resume, waits] at resumed keptR
                                    have both : L.Claims E form (2 * n') (.left c.2 fs c.2 gs) :=
                                      ih n' (by omega) keptR resumed
                                    exact laws.mono (by omega)
                                      (laws.trans (laws.waiting fine.1 (i := c.1) (u := c.2) waits)
                                        (laws.trans both (laws.symm (laws.waiting fine.2 (i := c.1) (u := c.2) waits))))
                      · have isApart : L.next (.ends (.stuck h fs) (.stuck g gs)) = L.apart h fs g gs := by
                          simp [Language.next, same]
                        have onLeft : ∀ {c : ℕ × T}, L.waiting h = some c →
                            L.apart h fs g gs = .goto (.back c.2 fs (.stuck g gs)) →
                            E (2 * (n + 1)) (L.plug h fs) (L.plug g gs) := fun {c} waits eq =>
                          laws.mono (by omega)
                            (laws.trans (laws.waiting fine.1 (i := c.1) (u := c.2) waits) (later (isApart.trans eq)))
                        have onRight : ∀ {c : ℕ × T}, L.waiting g = some c →
                            L.apart h fs g gs = .goto (.right (.stuck h fs) c.2 gs) →
                            E (2 * (n + 1)) (L.plug h fs) (L.plug g gs) := fun {c} waits eq =>
                          laws.mono (by omega) (laws.trans (later (isApart.trans eq))
                            (laws.symm (laws.waiting fine.2 (i := c.1) (u := c.2) waits)))
                        change E (2 * (n + 1)) (L.plug h fs) (L.plug g gs)
                        cases waitsH : L.waiting h with
                        | none =>
                            cases waitsG : L.waiting g with
                            | none =>
                                rw [isApart, show L.apart h fs g gs = .answer false by simp [apart, waitsH, waitsG]] at gives
                                cases gives
                            | some c => exact onRight waitsG (by simp [apart, waitsH, waitsG])
                        | some c =>
                            cases waitsG : L.waiting g with
                            | none => exact onLeft waitsH (by simp [apart, waitsH, waitsG])
                            | some d =>
                                by_cases order : L.yields c.1 d.1 = true
                                · exact onRight waitsG (by simp [apart, waitsH, waitsG, order])
                                · exact onLeft waitsH (by simp [apart, waitsH, waitsG, order])
          | parts as bs =>
              cases as with
              | nil =>
                  cases bs with
                  | nil => exact .nil _
                  | cons b bs => rw [show L.next (.parts [] (b :: bs)) = .answer false from rfl] at gives; cases gives
              | cons a as =>
                  cases bs with
                  | nil => rw [show L.next (.parts (a :: as) []) = .answer false from rfl] at gives; cases gives
                  | cons b bs =>
                      have eq : L.next (.parts (a :: as) (b :: bs)) = .call (.terms a b) (.parts as bs) := rfl
                      rw [eq] at gives kept
                      cases gives with
                      | @call m n' _ _ r _ asked resumed =>
                          cases r with
                          | false => cases resumed
                          | true =>
                              have first : L.Claims E form (2 * (m + 1)) (.terms a b) :=
                                ih (m + 1) (by omega) kept.1 (.goto asked)
                              have rest : L.Claims E form (2 * n') (.parts as bs) := ih n' (by omega) kept.2 resumed
                              exact (Related.cons first rest).mono (by omega)
          | frames fs gs =>
              cases fs with
              | nil =>
                  cases gs with
                  | nil => exact .nil _
                  | cons g gs => rw [show L.next (.frames [] (g :: gs)) = .answer false from rfl] at gives; cases gives
              | cons f fs =>
                  cases gs with
                  | nil => rw [show L.next (.frames (f :: fs) []) = .answer false from rfl] at gives; cases gives
                  | cons g gs =>
                      obtain ⟨k, as⟩ := f
                      obtain ⟨l, bs⟩ := g
                      by_cases same : k = l
                      · subst same
                        have eq : L.next (.frames ((k, as) :: fs) ((k, bs) :: gs)) = .call (.parts as bs) (.frames fs gs) := by
                          simp [Language.next]
                        rw [eq] at gives kept
                        cases gives with
                        | @call m n' _ _ r _ asked resumed =>
                            cases r with
                            | false => cases resumed
                            | true =>
                                have first : L.Claims E form (2 * (m + 1)) (.parts as bs) :=
                                  ih (m + 1) (by omega) kept.1 (.goto asked)
                                have rest : L.Claims E form (2 * n') (.frames fs gs) := ih n' (by omega) kept.2 resumed
                                exact (FramesRelated.cons first rest).mono (by omega)
                      · rw [show L.next (.frames ((k, as) :: fs) ((l, bs) :: gs)) = .answer false by
                          simp [Language.next, same]] at gives
                        cases gives

/-- **Soundness for a relation**: what a comparison accepts is in every equivalence closed under what the language
does. -/
theorem Decides.sound [DecidableEq T] [DecidableEq K] {R : T → T → Prop} (laws : L.Respected good (fun _ => R) form)
    {a b : T} (goodA : good a) (goodB : good b) (accepted : L.Decides a b true) : R a b := by
  obtain ⟨_, gives⟩ := accepted
  exact laws.accepts (q := .terms a b) ⟨goodA, goodB⟩ gives

/-! ## Where an evaluation ends, and the answers it leaves -/

variable (L)

/-- The evaluation of a term under frames ends at `v`. -/
inductive Ends : T → List (Frame T K) → End T K → Prop
  /-- It ends here. -/
  | here {t : T} {fs : List (Frame T K)} {v : End T K} : L.move t fs = .inr v → Ends t fs v
  /-- It moves on. -/
  | there {t u : T} {fs gs : List (Frame T K)} {v : End T K} : L.move t fs = .inl (u, gs) → Ends u gs v → Ends t fs v

/-- Find an evaluation end with at most the given number of calls to `move`. -/
def runToEnd : ℕ → (t : T) → (fs : List (Frame T K)) → Option {e // L.Ends t fs e}
  | 0, _, _ => none
  | n + 1, t, fs =>
      match observed : L.move t fs with
      | .inr e => some ⟨e, .here observed⟩
      | .inl (u, gs) => (runToEnd n u gs).map fun ⟨e, ended⟩ => ⟨e, .there observed ended⟩

variable [DecidableEq T] [DecidableEq K]

/-- A question is answered `r`. -/
def Answers (q : Question T K) (r : Bool) : Prop := ∃ n, L.comparison.Gives n (.goto q) r

variable {L}

theorem answers_goto {q q' : Question T K} (eq : L.next q = .goto q') {r : Bool} : L.Answers q r ↔ L.Answers q' r := by
  constructor
  · rintro ⟨_, gives⟩
    cases gives with
    | @goto n _ _ h => exact ⟨n, (show L.comparison.next q = .goto q' from eq) ▸ h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, .goto ((show L.comparison.next q = .goto q' from eq) ▸ h)⟩

theorem answers_answer {q : Question T K} {b : Bool} (eq : L.next q = .answer b) {r : Bool} : L.Answers q r ↔ r = b := by
  constructor
  · rintro ⟨_, gives⟩
    cases gives with
    | goto h =>
        rw [show L.comparison.next q = .answer b from eq] at h
        cases h
        rfl
  · rintro rfl
    exact ⟨1, .goto ((show L.comparison.next q = .answer r from eq) ▸ .answer r)⟩

/-- A question that asks another is answered by what resumes with its answer. -/
theorem answers_call {q q' : Question T K} {k : Waits T K} (eq : L.next q = .call q' k) {b r : Bool}
    (asked : L.Answers q' b) : L.Answers q r ↔ ∃ n, L.comparison.Gives n (L.resume k b) r := by
  obtain ⟨n', asked⟩ := asked
  cases asked with
  | @goto m _ _ asked =>
      constructor
      · rintro ⟨_, gives⟩
        cases gives with
        | goto h =>
            rw [show L.comparison.next q = .call q' k from eq] at h
            cases h with
            | call asked' resumed =>
                obtain ⟨-, rfl⟩ := asked.unique asked'
                exact ⟨_, resumed⟩
      · rintro ⟨n, resumed⟩
        refine ⟨m + n + 1 + 1, .goto ?_⟩
        rw [show L.comparison.next q = .call q' k from eq]
        exact .call asked resumed

theorem Ends.left {t u : T} {fs gs : List (Frame T K)} {v : End T K} (ends : L.Ends t fs v) {r : Bool} :
    L.Answers (.left t fs u gs) r ↔ L.Answers (.right v u gs) r := by
  induction ends with
  | here moved => exact answers_goto (by simp [next, moved])
  | there moved _ ih => exact (answers_goto (by simp [next, moved])).trans ih

theorem Ends.right {u : T} {gs : List (Frame T K)} {v w : End T K} (ends : L.Ends u gs w) {r : Bool} :
    L.Answers (.right v u gs) r ↔ L.Answers (.ends v w) r := by
  induction ends with
  | here moved => exact answers_goto (by simp [next, moved])
  | there moved _ ih => exact (answers_goto (by simp [next, moved])).trans ih

theorem Ends.back {t : T} {fs : List (Frame T K)} {v w : End T K} (ends : L.Ends t fs v) {r : Bool} :
    L.Answers (.back t fs w) r ↔ L.Answers (.ends v w) r := by
  induction ends with
  | here moved => exact answers_goto (by simp [next, moved])
  | there moved _ ih => exact (answers_goto (by simp [next, moved])).trans ih

/-- Two terms are compared by the ends of their evaluations. -/
theorem answers_terms {a b : T} (ne : a ≠ b) {v w : End T K} (endA : L.Ends a [] v) (endB : L.Ends b [] w) {r : Bool} :
    L.Answers (.terms a b) r ↔ L.Answers (.ends v w) r :=
  (answers_goto (by simp [next, ne])).trans (endA.left.trans endB.right)

theorem answers_same (a : T) {r : Bool} : L.Answers (.terms a a) r ↔ r = true := answers_answer (by simp [next])

end Language

/-! ## One language written in another

Terms may have two representations, and one term may be written differently at different places, as a variable's index
depends on the binders around it. When the moves, views and waiting contractions of two languages correspond at every
place, so do all the answers of their comparisons. -/

section Written

variable {T : Type u} {K : Type v} {T' K' W : Type*}

/-- Ends that correspond at a place. -/
inductive End.Same (term : T → T' → Prop) (value frame : Frame T K → Frame T' K' → Prop) : End T K → End T' K' → Prop
  /-- Values. -/
  | value {k : K} {ps : List T} {k' : K'} {ps' : List T'} : value (k, ps) (k', ps') →
      Same term value frame (.value k ps) (.value k' ps')
  /-- Stuck heads under their frames. -/
  | stuck {h : T} {h' : T'} {fs : List (Frame T K)} {fs' : List (Frame T' K')} : term h h' →
      List.Forall₂ frame fs fs' → Same term value frame (.stuck h fs) (.stuck h' fs')

/-- Moves of an evaluation that correspond at a place. -/
inductive MoveSame (term : T → T' → Prop) (value frame : Frame T K → Frame T' K' → Prop) :
    (T × List (Frame T K)) ⊕ End T K → (T' × List (Frame T' K')) ⊕ End T' K' → Prop
  /-- Both go on. -/
  | moved {u : T} {u' : T'} {gs : List (Frame T K)} {gs' : List (Frame T' K')} : term u u' →
      List.Forall₂ frame gs gs' → MoveSame term value frame (.inl (u, gs)) (.inl (u', gs'))
  /-- Both end. -/
  | ended {v : End T K} {v' : End T' K'} : End.Same term value frame v v' →
      MoveSame term value frame (.inr v) (.inr v')

/-- Constructors with their parts that correspond at a place `w`. The parts stand at the place `inner w k`. -/
structure Items (term : W → T → T' → Prop) (item : W → Frame T K → Frame T' K' → Prop) (inner : W → K → W) : Prop where
  /-- The constructors are equal when their writings are. -/
  key {w : W} {k l : K} {ps qs : List T} {k' l' : K'} {ps' qs' : List T'} : item w (k, ps) (k', ps') →
    item w (l, qs) (l', qs') → (k = l ↔ k' = l')
  /-- The parts correspond. -/
  parts {w : W} {k : K} {ps : List T} {k' : K'} {ps' : List T'} : item w (k, ps) (k', ps') →
    List.Forall₂ (term (inner w k)) ps ps'

/-- **A language written in another**: at a place `w`, `term w` relates the terms, `value w` the values and `frame w` the
frames. -/
structure Written (L : Language T K) (L' : Language T' K') (term : W → T → T' → Prop)
    (value frame : W → Frame T K → Frame T' K' → Prop) (inner : W → K → W) : Prop where
  /-- Terms are equal when their writings are. -/
  same {w : W} {a b : T} {a' b' : T'} : term w a a' → term w b b' → (a = b ↔ a' = b')
  /-- The values. -/
  values : Items term value inner
  /-- The frames. -/
  frames : Items term frame inner
  /-- The evaluations correspond. -/
  move {w : W} {t : T} {t' : T'} {fs : List (Frame T K)} {fs' : List (Frame T' K')} : term w t t' →
    List.Forall₂ (frame w) fs fs' → MoveSame (term w) (value w) (frame w) (L.move t fs) (L'.move t' fs')
  /-- A term is read as a value in both or in neither. -/
  view {w : W} {k : K} {ps : List T} {k' : K'} {ps' : List T'} {h : T} {h' : T'} {fs : List (Frame T K)}
    {fs' : List (Frame T' K')} : value w (k, ps) (k', ps') → term w h h' → List.Forall₂ (frame w) fs fs' →
    Option.Rel (List.Forall₂ (term (inner w k))) (L.view k (L.plug h fs)) (L'.view k' (L'.plug h' fs'))
  /-- The same contraction waits. -/
  waiting {w : W} {h : T} {h' : T'} : term w h h' →
    Option.Rel (fun c c' => c.1 = c'.1 ∧ term w c.2 c'.2) (L.waiting h) (L'.waiting h')
  /-- The same one fires first. -/
  yields (m n : ℕ) : L.yields m n = L'.yields m n

variable {L : Language T K} {L' : Language T' K'} {term : W → T → T' → Prop}
  {value frame : W → Frame T K → Frame T' K' → Prop} {inner : W → K → W}

/-- Questions that correspond at a place. -/
inductive Question.Same (term : T → T' → Prop) (value frame : Frame T K → Frame T' K' → Prop) :
    Question T K → Question T' K' → Prop
  /-- Two terms. -/
  | terms {a b : T} {a' b' : T'} : term a a' → term b b' → Same term value frame (.terms a b) (.terms a' b')
  /-- Two terms under frames. -/
  | left {t u : T} {t' u' : T'} {fs gs : List (Frame T K)} {fs' gs' : List (Frame T' K')} : term t t' →
      List.Forall₂ frame fs fs' → term u u' → List.Forall₂ frame gs gs' →
      Same term value frame (.left t fs u gs) (.left t' fs' u' gs')
  /-- An end and a term. -/
  | right {v : End T K} {v' : End T' K'} {u : T} {u' : T'} {gs : List (Frame T K)} {gs' : List (Frame T' K')} :
      End.Same term value frame v v' → term u u' → List.Forall₂ frame gs gs' →
      Same term value frame (.right v u gs) (.right v' u' gs')
  /-- A term and an end. -/
  | back {t : T} {t' : T'} {fs : List (Frame T K)} {fs' : List (Frame T' K')} {v : End T K} {v' : End T' K'} :
      term t t' → List.Forall₂ frame fs fs' → End.Same term value frame v v' →
      Same term value frame (.back t fs v) (.back t' fs' v')
  /-- Two ends. -/
  | ends {v x : End T K} {v' x' : End T' K'} : End.Same term value frame v v' → End.Same term value frame x x' →
      Same term value frame (.ends v x) (.ends v' x')
  /-- Two lists of terms. -/
  | parts {as bs : List T} {as' bs' : List T'} : List.Forall₂ term as as' → List.Forall₂ term bs bs' →
      Same term value frame (.parts as bs) (.parts as' bs')
  /-- Two lists of frames. -/
  | frames {fs gs : List (Frame T K)} {fs' gs' : List (Frame T' K')} : List.Forall₂ frame fs fs' →
      List.Forall₂ frame gs gs' → Same term value frame (.frames fs gs) (.frames fs' gs')

/-- Waiting questions that correspond at a place. -/
inductive Waits.Same (term : T → T' → Prop) (frame : Frame T K → Frame T' K' → Prop) : Waits T K → Waits T' K' → Prop
  /-- Two lists of terms. -/
  | parts {as bs : List T} {as' bs' : List T'} : List.Forall₂ term as as' → List.Forall₂ term bs bs' →
      Same term frame (.parts as bs) (.parts as' bs')
  /-- Two lists of frames. -/
  | frames {fs gs : List (Frame T K)} {fs' gs' : List (Frame T' K')} : List.Forall₂ frame fs fs' →
      List.Forall₂ frame gs gs' → Same term frame (.frames fs gs) (.frames fs' gs')
  /-- One head under two lists of frames. -/
  | heads {h : T} {h' : T'} {fs gs : List (Frame T K)} {fs' gs' : List (Frame T' K')} : term h h' →
      List.Forall₂ frame fs fs' → List.Forall₂ frame gs gs' → Same term frame (.heads h fs gs) (.heads h' fs' gs')

namespace Written

/-- Questions at any place. -/
abbrev Asks (term : W → T → T' → Prop) (value frame : W → Frame T K → Frame T' K' → Prop) (q : Question T K)
    (q' : Question T' K') : Prop := ∃ w, q.Same (term w) (value w) (frame w) q'

/-- Waiting questions at any place. -/
abbrev Waiting (term : W → T → T' → Prop) (frame : W → Frame T K → Frame T' K' → Prop) (k : Waits T K)
    (k' : Waits T' K') : Prop := ∃ w, k.Same (term w) (frame w) k'

/-- The two stuck ends whose heads differ. -/
theorem apart (written : Written L L' term value frame inner) {w : W} {h g : T} {h' g' : T'}
    {fs gs : List (Frame T K)} {fs' gs' : List (Frame T' K')} (head : term w h h')
    (frames : List.Forall₂ (frame w) fs fs') (other : term w g g') (others : List.Forall₂ (frame w) gs gs') :
    Move.Same (Asks term value frame) (Waiting term frame) (L.apart h fs g gs) (L'.apart h' fs' g' gs') := by
  have waitsH := written.waiting head
  have waitsG := written.waiting other
  unfold Language.apart
  generalize L.waiting h = x, L'.waiting h' = x' at waitsH
  generalize L.waiting g = y, L'.waiting g' = y' at waitsG
  cases waitsH with
  | none =>
      cases waitsG with
      | none => exact .answer false
      | some found => exact .goto ⟨w, .right (.stuck head frames) found.2 others⟩
  | @some c c' foundH =>
      cases waitsG with
      | none => exact .goto ⟨w, .back foundH.2 frames (.stuck other others)⟩
      | @some d d' foundG =>
          obtain ⟨m, t⟩ := c
          obtain ⟨m', t'⟩ := c'
          obtain ⟨n, u⟩ := d
          obtain ⟨n', u'⟩ := d'
          obtain ⟨rfl, termH⟩ := foundH
          obtain ⟨rfl, termG⟩ := foundG
          simp only [written.yields]
          split
          · exact .goto ⟨w, .right (.stuck head frames) termG others⟩
          · exact .goto ⟨w, .back termH frames (.stuck other others)⟩

/-- Corresponding waiting questions go on alike. -/
theorem resume (written : Written L L' term value frame inner) {k : Waits T K} {k' : Waits T' K'} (b : Bool)
    (asked : Waiting term frame k k') :
    Move.Same (Asks term value frame) (Waiting term frame) (L.resume k b) (L'.resume k' b) := by
  obtain ⟨w, same⟩ := asked
  cases same with
  | parts first second => cases b with
      | true => exact .goto ⟨w, .parts first second⟩
      | false => exact .answer false
  | frames first second => cases b with
      | true => exact .goto ⟨w, .frames first second⟩
      | false => exact .answer false
  | @heads h h' fs gs fs' gs' head first second => cases b with
      | true => exact .answer true
      | false =>
          have waits := written.waiting head
          simp only [Language.resume]
          generalize L.waiting h = y, L'.waiting h' = y' at waits
          cases waits with
          | none => exact .answer false
          | some found => exact .goto ⟨w, .left found.2 first found.2 second⟩

variable [DecidableEq T] [DecidableEq K] [DecidableEq T'] [DecidableEq K']

/-- Corresponding questions do the same. -/
theorem next (written : Written L L' term value frame inner) {q : Question T K} {q' : Question T' K'}
    (asked : Asks term value frame q q') :
    Move.Same (Asks term value frame) (Waiting term frame) (L.next q) (L'.next q') := by
  obtain ⟨w, same⟩ := asked
  cases same with
  | @terms a b a' b' first second =>
      have eq := written.same first second
      by_cases h : a = b
      · simp only [Language.next, h, eq.mp h, ite_true]
        exact .answer true
      · have h' : ¬a' = b' := fun same => h (eq.mpr same)
        simp only [Language.next, h, h', ite_false]
        exact .goto ⟨w, .left first .nil second .nil⟩
  | @left t u t' u' fs gs fs' gs' term₁ frames₁ term₂ frames₂ =>
      have moved := written.move term₁ frames₁
      simp only [Language.next]
      generalize L.move t fs = x, L'.move t' fs' = x' at moved
      cases moved with
      | moved one more => exact .goto ⟨w, .left one more term₂ frames₂⟩
      | ended v => exact .goto ⟨w, .right v term₂ frames₂⟩
  | @right v v' u u' gs gs' ended term₂ frames₂ =>
      have moved := written.move term₂ frames₂
      simp only [Language.next]
      generalize L.move u gs = x, L'.move u' gs' = x' at moved
      cases moved with
      | moved one more => exact .goto ⟨w, .right ended one more⟩
      | ended v => exact .goto ⟨w, .ends ended v⟩
  | @back t t' fs fs' v v' term₁ frames₁ ended =>
      have moved := written.move term₁ frames₁
      simp only [Language.next]
      generalize L.move t fs = x, L'.move t' fs' = x' at moved
      cases moved with
      | moved one more => exact .goto ⟨w, .back one more ended⟩
      | ended v => exact .goto ⟨w, .ends v ended⟩
  | ends first second =>
      cases first with
      | @value k ps k' ps' itemK =>
          cases second with
          | @value l qs l' qs' itemL =>
              have eq := written.values.key itemK itemL
              by_cases h : k = l
              · subst h
                simp only [Language.next, eq.mp rfl, ite_true]
                exact .goto ⟨inner w k, .parts (written.values.parts itemK) (written.values.parts itemL)⟩
              · have h' : ¬k' = l' := fun same => h (eq.mpr same)
                simp only [Language.next, h, h', ite_false]
                exact .answer false
          | @stuck h h' fs fs' head frames =>
              have viewed := written.view itemK head frames
              have waits := written.waiting head
              simp only [Language.next]
              generalize L.view k (L.plug h fs) = x, L'.view k' (L'.plug h' fs') = x' at viewed
              cases viewed with
              | some found => exact .goto ⟨inner w k, .parts (written.values.parts itemK) found⟩
              | none =>
                  generalize L.waiting h = y, L'.waiting h' = y' at waits
                  cases waits with
                  | none => exact .answer false
                  | some found => exact .goto ⟨w, .right (.value itemK) found.2 frames⟩
      | @stuck h h' fs fs' head frames =>
          cases second with
          | @value k ps k' ps' itemK =>
              have viewed := written.view itemK head frames
              have waits := written.waiting head
              simp only [Language.next]
              generalize L.view k (L.plug h fs) = x, L'.view k' (L'.plug h' fs') = x' at viewed
              cases viewed with
              | some found => exact .goto ⟨inner w k, .parts found (written.values.parts itemK)⟩
              | none =>
                  generalize L.waiting h = y, L'.waiting h' = y' at waits
                  cases waits with
                  | none => exact .answer false
                  | some found => exact .goto ⟨w, .back found.2 frames (.value itemK)⟩
          | @stuck g g' gs gs' other others =>
              have eq := written.same head other
              by_cases one : h = g
              · subst one
                obtain rfl := eq.mp rfl
                simp only [Language.next, ite_true]
                exact .call ⟨w, .frames frames others⟩ ⟨w, .heads head frames others⟩
              · have two : ¬h' = g' := fun same => one (eq.mpr same)
                simp only [Language.next, one, two, ite_false]
                exact written.apart head frames other others
  | parts first second =>
      cases first with
      | nil => cases second with
          | nil => exact .answer true
          | cons _ _ => exact .answer false
      | cons a as => cases second with
          | nil => exact .answer false
          | cons b bs => exact .call ⟨w, .terms a b⟩ ⟨w, .parts as bs⟩
  | frames first second =>
      cases first with
      | nil => cases second with
          | nil => exact .answer true
          | cons _ _ => exact .answer false
      | @cons f f' fs fs' one more =>
          cases second with
          | nil => exact .answer false
          | @cons g g' gs gs' other others =>
              obtain ⟨k, as⟩ := f
              obtain ⟨k', as'⟩ := f'
              obtain ⟨l, bs⟩ := g
              obtain ⟨l', bs'⟩ := g'
              have eq := written.frames.key one other
              by_cases h : k = l
              · subst h
                simp only [Language.next, eq.mp rfl, ite_true]
                exact .call ⟨inner w k, .parts (written.frames.parts one) (written.frames.parts other)⟩
                  ⟨w, .frames more others⟩
              · have h' : ¬k' = l' := fun same => h (eq.mpr same)
                simp only [Language.next, h, h', ite_false]
                exact .answer false

/-- **A language written in another has the same comparison**: the same answer after the same number of questions. -/
theorem gives (written : Written L L' term value frame inner) {w : W} {a b : T} {a' b' : T'} (first : term w a a')
    (second : term w b b') {n : ℕ} {r : Bool} :
    L.comparison.Gives n (.goto (.terms a b)) r ↔ L'.comparison.Gives n (.goto (.terms a' b')) r :=
  Procedure.Gives.transport (R := Asks term value frame) (S := Waiting term frame) (fun _ _ asked => written.next asked)
    (fun _ _ b asked => written.resume b asked) (.goto ⟨w, .terms first second⟩)

theorem decides (written : Written L L' term value frame inner) {w : W} {a b : T} {a' b' : T'} (first : term w a a')
    (second : term w b b') {r : Bool} : L.Decides a b r ↔ L'.Decides a' b' r :=
  exists_congr fun _ => written.gives first second

end Written

end Written

end Mettapedia.GSLT.Control.Comparison
