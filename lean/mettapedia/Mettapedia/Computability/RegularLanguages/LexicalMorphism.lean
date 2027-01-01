module

public import Mettapedia.Computability.RegularLanguages.LexicalParallel
public import Mettapedia.Computability.RegularLanguages.LexicalMemo

/-!
# Automaton quotients, rollback marks and memo transport

State and alphabet partitions may both change. Successful transitions
must commute and missing transitions must stay missing. Preserving the
entire ordered acceptance output is stronger than preserving only its
first entry. No inverse state map is needed for path preservation.
Surjectivity is used only to transport a test over *all* rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Outputs

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

structure Morphism (R S : Recognizer α) where
  state : R.machine.State → S.machine.State
  start : state R.machine.start = S.machine.start
  step : ∀ q a,
    (R.machine.step q (R.machine.classOf a)).map state =
      S.machine.step (state q) (S.machine.classOf a)
  output : ∀ q, R.indices (some q) = S.indices (some (state q))

namespace Morphism

variable {R S T : Recognizer α} (f : Morphism R S)

/-- It suffices to check a table once per source row and source class. -/
def ofClasses (state : R.machine.State → S.machine.State)
    (column : R.machine.Class → S.machine.Class)
    (start : state R.machine.start = S.machine.start)
    (classOf : ∀ a, column (R.machine.classOf a) = S.machine.classOf a)
    (step : ∀ q c, (R.machine.step q c).map state = S.machine.step (state q) (column c))
    (output : ∀ q, R.indices (some q) = S.indices (some (state q))) :
    Morphism R S where
  state := state
  start := start
  step q a := by rw [step,classOf]
  output := output

def lift (s : R.State) : S.State := s.map f.state

@[simp] theorem initial : f.lift R.initial = S.initial :=
  congrArg some f.start

theorem advance (s : R.State) (a : α) :
    f.lift (R.advance s a) = S.advance (f.lift s) a := by
  cases s with
  | none => rfl
  | some q => exact f.step q a

theorem indices (s : R.State) : S.indices (f.lift s) = R.indices s := by
  cases s with
  | none => simp [lift]
  | some q => exact (f.output q).symm

theorem run (s : R.State) (xs : List α) :
    f.lift (R.run s xs) = S.run (f.lift s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [run_cons,run_cons,ih,f.advance]

theorem absent (s : R.State) (xs : List α) :
    S.run (f.lift s) xs = none ↔ R.run s xs = none := by
  rw [← f.run]
  simp [lift]

def thenMap (g : Morphism S T) : Morphism R T where
  state := g.state ∘ f.state
  start := by simp [f.start,g.start]
  step q a := by rw [← Option.map_map,f.step,g.step]; rfl
  output q := (f.output q).trans (g.output _)

include f in
theorem correct (rules : List (LexerRule α)) :
    S.Recognizes rules ↔ R.Recognizes rules := by
  have same (xs : List α) : S.indices (S.run S.initial xs) = R.indices (R.run R.initial xs) :=
    by rw [← f.initial,← f.run,f.indices]
  simp only [Recognizes,same]

theorem batch (s : R.State) (n : ℕ) :
    S.batch (f.lift s) n = R.batch s n := by
  simp only [Recognizer.batch,f.indices]

theorem history (s : R.State) (n : ℕ) (xs : List α) :
    S.history (f.lift s) n xs = R.history s n xs := by
  induction xs generalizing s n with
  | nil => rfl
  | cons a xs ih =>
    rw [Recognizer.history,Recognizer.history,← f.advance,ih,f.batch]

universe w
variable {β : Type w}

theorem fused [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β)
    (s : R.State) (n : ℕ) (prior : Report β) (xs : List α) :
    S.fused key decode (f.lift s) n prior xs = R.fused key decode s n prior xs := by
  rw [fusion,fusion,f.history]

include f in
theorem report [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β) (xs : List α) :
    S.report key decode xs = R.report key decode xs := by
  rw [report_eq,report_eq,← f.initial,f.history]

include f in
theorem alternatives [DecidableEq κ] (decode : Offer.Alternatives κ β) (xs : List α) :
    S.alternatives decode xs = R.alternatives decode xs :=
  f.report _ _ _

include f in
theorem paths [DecidableEq κ] (kind : ℕ → κ) (fuel p : ℕ) (xs : List α) :
    S.paths kind fuel p xs = R.paths kind fuel p xs := by
  induction fuel generalizing p xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [Recognizer.paths,Recognizer.paths]
      simp only [choices,f.report,ih]
      rfl

theorem live (s : R.State) : S.Live (f.lift s) ↔ R.Live s := by
  simp only [Live,finalState,← f.advance,← f.run,f.indices]

include f in
theorem useful (a b : α) : S.Useful a b ↔ R.Useful a b := by
  rw [useful_iff,useful_iff]
  simp only [← f.initial,← f.run,finalState,f.indices]

theorem forbids (onto : Function.Surjective f.state) (a b : α) :
    S.Forbids a b ↔ R.Forbids a b := by
  have same (q : R.State) :
      S.advance (S.advance (f.lift q) a) b = none ↔ R.advance (R.advance q a) b = none :=
    f.absent q [a,b]
  constructor
  · intro no q
    exact (same q).mp (no _)
  · intro no q
    cases q with
    | none => rfl
    | some s =>
      obtain ⟨t,rfl⟩ := onto s
      exact (same (some t)).mpr (no _)

end Morphism

end Recognizer

end Outputs

/-!
## Rollback marks and ordered token outputs

A decorated transition carries an edge mark and the ordered accepting
tags at the destination. Interpret an edge mark by an arbitrary register
update before decoding its tags. This covers rollback positions, capture
registers and delayed emission. Preservation of the exact event sequence
implies equality for every such interpretation.
-/

section Decorations

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

universe w z t
variable {Tag : Type v} {Mark : Type w} {Memory : Type z} {β : Type t}

structure Decoration (R : Recognizer α) (Tag : Type v) (Mark : Type w) where
  tags : R.machine.State → List Tag
  mark : R.machine.State → R.machine.Class → Mark

structure Event (Tag : Type v) (Mark : Type w) where
  position : ℕ
  mark : Mark
  tags : List Tag
  deriving DecidableEq, Repr

namespace Decoration
variable {R : Recognizer α} (D : Decoration R Tag Mark)

def events (s : R.machine.State) (n : ℕ) : List α → List (Event Tag Mark)
  | [] => []
  | a :: xs =>
    let c := R.machine.classOf a
    match R.machine.step s c with
    | none => []
    | some t => ⟨n+1,D.mark s c,D.tags t⟩ :: events t (n+1) xs

def replay [DecidableEq κ] (key : β → κ) (update : Memory → ℕ → Mark → Memory)
    (decode : Memory → ℕ → Tag → List β) (s : R.machine.State) (n : ℕ)
    (memory : Memory) (xs : List α) :=
  (D.events s n xs).foldl (fun (old : Memory × Report β) e =>
    let next := update old.1 e.position e.mark
    let fresh := e.tags.flatMap (decode next e.position)
    let primary := if e.tags.isEmpty then none else some e.position
    (next, Report.combine key ⟨primary,select key fresh⟩ old.2)) (memory,Report.empty)

end Decoration

namespace Morphism
variable {R S : Recognizer α} {D : Decoration R Tag Mark} {E : Decoration S Tag Mark}
    (f : Morphism R S)

structure Respects (D : Decoration R Tag Mark) (E : Decoration S Tag Mark) : Prop where
  tags : ∀ q, E.tags (f.state q) = D.tags q
  mark : ∀ q c t, R.machine.step q (R.machine.classOf c) = some t →
    E.mark (f.state q) (S.machine.classOf c) = D.mark q (R.machine.classOf c)

variable {f}

theorem Respects.events (h : f.Respects D E) (q : R.machine.State) (n : ℕ) (xs : List α) :
    E.events (f.state q) n xs = D.events q n xs := by
  induction xs generalizing q n with
  | nil => rfl
  | cons a xs ih =>
    rw [Decoration.events,Decoration.events]
    simp only [← f.step]
    cases step : R.machine.step q (R.machine.classOf a) with
    | none => rfl
    | some t => simp only [Option.map_some,h.tags,h.mark q a t step,ih]

theorem Respects.replay (h : f.Respects D E) [DecidableEq κ] (key : β → κ)
    (update : Memory → ℕ → Mark → Memory) (decode : Memory → ℕ → Tag → List β)
    (memory : Memory) (xs : List α) :
    E.replay key update decode S.machine.start 0 memory xs =
      D.replay key update decode R.machine.start 0 memory xs := by
  rw [Decoration.replay,Decoration.replay,← f.start,h.events]

end Morphism

variable (R : Recognizer α)

/-- The ordinary all-marks recognizer supplies canonical tags, while
the per-edge marks can still be interpreted by a separate client. -/
def decorate (edge : R.machine.State → R.machine.Class → Mark) : Decoration R ℕ Mark :=
  ⟨fun s => R.indices (some s),edge⟩

theorem decorated_history (edge : R.machine.State → R.machine.Class → Mark)
    (s : R.machine.State) (n : ℕ) (xs : List α) :
    ((R.decorate edge).events s n xs).reverse.flatMap
      (fun e => e.tags.map (fun i => (⟨i,e.position⟩ : LexerMatch))) =
    R.history (some s) n xs := by
  induction xs generalizing s n with
  | nil => rfl
  | cons a xs ih =>
    rw [Decoration.events,history]
    have eq : R.advance (some s) a = R.machine.step s (R.machine.classOf a) := rfl
    simp only [eq]
    cases step : R.machine.step s (R.machine.classOf a) with
    | none => simp [history_none,batch]
    | some t =>
      simp [batch,decorate]
      exact ih t (n+1)

theorem Morphism.decorate {R S : Recognizer α} (f : Morphism R S)
    (edge : R.machine.State → R.machine.Class → Mark)
    (edge' : S.machine.State → S.machine.Class → Mark)
    (same : ∀ q a t, R.machine.step q (R.machine.classOf a) = some t →
      edge' (f.state q) (S.machine.classOf a) = edge q (R.machine.classOf a)) :
    f.Respects (R.decorate edge) (S.decorate edge') :=
  ⟨fun q => (f.output q).symm,same⟩

end Recognizer

end Decorations

/-!
## Memoization across an automaton quotient

Identifying states preserves hopelessness for each remaining suffix.
The image of a valid memo is valid. Even if the identification permits
an earlier shortcut, the resulting memo is precisely the image of the
original result, the report agrees and no extra keys are expanded.
-/

section ProjectedKeys

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

namespace Morphism

variable {R S : Recognizer α} (f : Morphism R S)

def entry (e : R.Entry) : S.Entry := (f.lift e.1,e.2)

theorem hopeless (s : R.State) (xs : List α) :
    S.Hopeless (f.lift s) xs ↔ R.Hopeless s xs := by
  simp only [Hopeless,← f.run,f.indices]

theorem visits (s : R.State) (p : ℕ) (xs : List α) (e : S.Entry) :
    S.Visits (f.lift s) p xs e ↔ ∃ q, R.Visits s p xs q ∧ f.entry q = e := by
  constructor
  · rintro ⟨front,sub,ne,rfl⟩
    exact ⟨_,⟨front,sub,ne,rfl⟩,by simp [entry,f.run]⟩
  · rintro ⟨_,⟨front,sub,ne,rfl⟩,rfl⟩
    exact ⟨front,sub,ne,by simp [entry,f.run]⟩

variable [DecidableEq S.State] {M : R.Memo} {tape xs : List α} {p : ℕ}

def image (M : R.Memo) : S.Memo := M.image f.entry

theorem mem_image {e : S.Entry} : e ∈ f.image M ↔ ∃ q ∈ M, f.entry q = e :=
  Finset.mem_image

theorem valid (safe : R.Valid tape M) : S.Valid tape (f.image M) := by
  intro e stored
  obtain ⟨q,mem,rfl⟩ := f.mem_image.mp stored
  obtain ⟨pos,le,dead,closed⟩ := safe q mem
  refine ⟨pos,le,(f.hopeless _ _).mpr dead,?_⟩
  intro x next
  obtain ⟨y,later,eq⟩ := (f.visits _ _ _ _).mp next
  exact f.mem_image.mpr ⟨y,closed _ later,eq⟩

universe w
variable {β : Type w} [DecidableEq R.State] [DecidableEq κ]
    (key : β → κ) (decode : LexerMatch → List β)

theorem answer (safe : R.Valid tape M) (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    (S.memoScan key decode (f.image M) (f.lift s) p n xs).answer =
      (R.memoScan key decode M s p n xs).answer := by
  rw [memoScan_report key decode (f.valid safe) input,
      memoScan_report key decode safe input,f.history]

theorem memo_image (safe : R.Valid tape M) (input : tape.drop p = xs) (s : R.State) (n : ℕ) :
    (S.memoScan key decode (f.image M) (f.lift s) p n xs).memo =
      f.image (R.memoScan key decode M s p n xs).memo := by
  ext e
  rw [memoScan_mem key decode (f.valid safe) input,f.visits,f.mem_image,f.mem_image]
  constructor
  · rintro (⟨q,old,rfl⟩|⟨⟨q,visited,rfl⟩,dead⟩)
    · exact ⟨q,memoScan_grows key decode safe input s n old,rfl⟩
    · exact ⟨q,(memoScan_mem key decode safe input s n q).mpr
        (.inr ⟨visited,(f.hopeless _ _).mp dead⟩),rfl⟩
  · rintro ⟨q,stored,rfl⟩
    rcases (memoScan_mem key decode safe input s n q).mp stored with old | ⟨visit,dead⟩
    · exact .inl ⟨q,old,rfl⟩
    · exact .inr ⟨⟨q,visit,rfl⟩,(f.hopeless _ _).mpr dead⟩

/-- This cost comparison is purely structural. The validity invariant
is needed for semantic equality, but not for fewer expansions. -/
theorem expansions (M : R.Memo) (s : R.State) (p n : ℕ) (xs : List α) :
    (S.memoScan key decode (f.image M) (f.lift s) p n xs).expanded ≤
      (R.memoScan key decode M s p n xs).expanded := by
  induction xs generalizing s p n with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [memoScan,memoScan]
    simp only [← f.advance]
    split
    · exact Nat.zero_le _
    · rename_i miss
      split
      · rename_i hit
        exact (miss (f.mem_image.mpr ⟨_,hit,rfl⟩)).elim
      · exact Nat.succ_le_succ (ih _ _ _)

end Morphism

end Recognizer

end ProjectedKeys

end Mettapedia.Computability.RegularLanguages.Lexical
