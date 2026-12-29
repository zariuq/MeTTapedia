module

public import Mettapedia.Logic.Relation.MultisetInterleaving

/-!
# Controls for splitting work by occurrence

Equal inputs admit independent choices. Forgetting ownership preserves
multiplicity. A join that reads two inputs crosses this boundary. A
projection with infinite fibres can create a cycle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.MultisetInterleaving.Controls

open _root_.Relation
open StrategyNeed (results)
open IndependentNormalization (Cyclic)

abbrev Bag := Multiset (Option Bool)

/-- Each request offers the two possible decisions. -/
def choose (x : Option Bool) (out : Bag) : Prop := x = none ∧ ∃ b, out = {some b}

theorem one (b : Bool) : ({some b} : Bag) ∈ results (Step choose) {none} := by
  constructor
  · exact .single ⟨none, 0, {some b}, rfl, ⟨rfl, b, rfl⟩, (zero_add _).symm⟩
  · rintro _ ⟨x, rest, _, input, ⟨rfl, _⟩, _⟩
    have member : none ∈ ({some b} : Bag) := input.symm ▸ Multiset.mem_cons_self ..
    simp at member

/-- Two occurrences can agree or disagree, even with identical inputs. -/
theorem independent_choices (a b : Bool) :
    ({some a} + {some b} : Bag) ∈ results (Step choose) ({none} + {none}) := by
  rw [outcomes]
  exact ⟨(_, _), ⟨one a, one b⟩, rfl⟩

theorem no_lost_copy (b : Bool) :
    ({some b} : Bag) ∉ results (Step choose) ({none} + {none}) := by
  rintro ⟨steps, _⟩
  have preserve : ∀ {s t : Bag}, ReflTransGen (Step choose) s t → t.card = s.card := by
    intro s t path
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨_, rest, _, rfl, ⟨_, _, rfl⟩, rfl⟩ := step
      simpa using ih
  simpa using preserve steps

/-- A two-input rule can fire after recombination even though both
parts are individually terminal. -/
def join (s t : Bag) : Prop :=
  ∃ rest, s = none ::ₘ none ::ₘ rest ∧ t = some true ::ₘ rest

theorem join_crosses :
    IsNormal join {none} ∧ ¬ IsNormal join ({none} + {none}) := by
  constructor
  · rintro t ⟨rest, input, _⟩
    have size := congrArg Multiset.card input
    simp at size
  · exact fun idle => idle _ ⟨0, rfl, rfl⟩

def advance (x y : ℕ) := y = x + 1
def toggle (x y : Bool) := y = !x

def light : ℕ → Bool
  | 0 => false
  | n+1 => !light n

theorem flip_map : FunctionalBisimulation advance toggle light where
  map := by rintro x _ rfl; rfl
  lift := by
    intro x b edge
    exact ⟨x+1, rfl, Eq.symm edge⟩

theorem creates_cycle : Cyclic toggle (light 0) ∧ ¬ Cyclic advance 0 := by
  constructor
  · exact ⟨_, .refl, .tail (.single (b := true) rfl) rfl⟩
  · rintro ⟨x, _, cycle⟩
    have grows : ∀ {i j}, TransGen advance i j → i < j := by
      intro i j path
      induction path with
      | single h => change _ = _ + 1 at h; omega
      | tail _ h ih => change _ = _ + 1 at h; omega
    exact (Nat.lt_irrefl x) (grows cycle)

namespace Deliveries

open IndependentNormalization (joint residual)

inductive Atom
  | request (value : Bool)
  | reply (value : Bool)
  | gate
  | permission
  | answer (value : Bool)
  deriving DecidableEq

open Atom

def send (a : Atom) (made : Multiset Atom) : Prop :=
  ∃ x, a = request x ∧ made = {reply x}

def race : Reactions Atom Bool where
  rule x take make := take = {gate, reply x} ∧ make = {answer x}
  guard _ _ _ frame := permission ∈ frame

theorem determined : ∀ ⦃x l r⦄, send x l → send x r → l = r := by
  rintro _ _ _ ⟨x, rfl, rfl⟩ ⟨y, eq, rfl⟩
  cases eq
  rfl

theorem compatible : Reactions.Compatible send race where
  consumes := by
    rintro e _ _ ⟨rfl, rfl⟩
    simp [Reactions.Inert, send]
  produces := by
    rintro e _ _ ⟨rfl, rfl⟩
    simp [Reactions.Inert, send]
  persistent := by
    rintro e _ _ _ _ rest _ ⟨a, rfl, rfl⟩ read
    simp [race] at read ⊢
    exact read

/-- Absence of a reply as a guard is observable before delivery. -/
theorem absence_breaks :
    ¬ Reactions.Compatible send {race with guard := fun _ _ _ frame => reply true ∉ frame} := by
  intro valid
  have before : reply true ∉ request true ::ₘ (0 : Multiset Atom) := by simp
  have after : reply true ∉ (0 : Multiset Atom) + {reply true} :=
    valid.persistent (e := false) (take := {gate, reply false}) (make := {answer false})
      ⟨rfl, rfl⟩ ⟨true, rfl, rfl⟩ before
  exact after (by simp)

theorem sent (x : Bool) : ({reply x} : Multiset Atom) ∈ results (Step send) {request x} := by
  refine ⟨.single ⟨request x, 0, {reply x}, rfl, ⟨x, rfl, rfl⟩, (zero_add _).symm⟩, ?_⟩
  rw [Reactions.normal_iff]
  simp [Reactions.Inert, send]

def start : Multiset Atom := {request false, request true, gate, permission}
def waiting : Multiset Atom := {reply false, reply true, gate, permission}

/-- Both deliveries can finish before resolving the competition for the gate. -/
theorem deliveries_first :
    results (joint (Step send) race.fires) start = results (residual race.fires) waiting := by
  let office : Multiset Atom := {gate, permission}
  have quiet : office ∈ results (Step send) office := by
    refine ⟨.refl, (Reactions.normal_iff _).mpr ?_⟩
    simp [Reactions.Inert, office, send]
  have jobs : List.Forall₂ (fun u v => v ∈ results (Step send) u)
      [{request false}, {request true}, office] [{reply false}, {reply true}, office] :=
    .cons (sent false) (.cons (sent true) (.cons quiet .nil))
  have left : ([{request false}, {request true}, office] : List (Multiset Atom)).sum = start := by decide
  have right : ([{reply false}, {reply true}, office] : List (Multiset Atom)).sum = waiting := by decide
  rw [← left, ← right]
  exact (race.resume send determined compatible jobs).1

theorem either_wins (b : Bool) :
    ({answer b, reply (!b), permission} : Multiset Atom) ∈
      results (joint (Step send) race.fires) start := by
  rw [deliveries_first]
  refine ⟨.single ⟨b, {reply (!b), permission}, {gate, reply b}, {answer b},
      ⟨rfl, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · simp [race]
  · cases b <;> decide
  · cases b <;> decide
  · rintro _ ⟨e, frame, _, _, ⟨rfl, rfl⟩, _, eq, _⟩
    have present : gate ∈ ({answer b, reply (!b), permission} : Multiset Atom) := by
      rw [eq]
      simp
    simp at present

end Deliveries

end Mettapedia.Logic.Relation.MultisetInterleaving.Controls
