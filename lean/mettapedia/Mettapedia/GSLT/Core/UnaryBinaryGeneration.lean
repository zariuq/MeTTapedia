module

public import Mettapedia.GSLT.Core.GivenClauseCoverage
public import Mettapedia.GSLT.Core.SelectionClock
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Selection with unary and binary inference generation

The logical generator sees clauses, not a heuristic ranking. Each
conclusion keeps its derivation height and its position in the batch
produced at one activation. A single given clause participates in both
roles of a binary inference, including inference with a copy of itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Generation

open Mettapedia.GSLT.Core WeightedOccurrenceControl Timed

universe u v
variable {C : Type u} {A : Type v}

structure Entry (C : Type u) where
  clause : C
  height : ℕ
  batch : ℕ
  slot : ℕ
  deriving DecidableEq, Repr

structure Rules (C : Type u) where
  unary : C → List C
  binary : C → C → List C

def stamp (b : ℕ) : ℕ → List (C × ℕ) → List (Entry C)
  | _,[] => []
  | i,(p,h)::xs => ⟨p,h,b,i⟩ :: stamp b (i+1) xs

theorem stamp_clauses (b i : ℕ) (xs : List (C × ℕ)) :
    (stamp b i xs).map Entry.clause = xs.map Prod.fst := by
  induction xs generalizing i <;> simp_all [stamp]

theorem stamp_entry {g : Entry C} {b i : ℕ} {xs : List (C × ℕ)}
    (mem : g ∈ stamp b i xs) :
    g.batch = b ∧ i ≤ g.slot ∧ (g.clause,g.height) ∈ xs := by
  induction xs generalizing i with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨c,h⟩ := p
    rw [stamp,List.mem_cons] at mem
    rcases mem with rfl|m
    · exact ⟨rfl,le_rfl,List.mem_cons_self⟩
    obtain ⟨eq,bound,rest⟩ := ih m
    exact ⟨eq,by omega,List.mem_cons_of_mem _ rest⟩

theorem distinct_slots (b i : ℕ) (xs : List (C × ℕ)) :
    ((stamp b i xs).map Entry.slot).Nodup := by
  induction xs generalizing i with
  | nil => exact List.nodup_nil
  | cons p tail ih =>
    rw [stamp,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro mem
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp mem
    have := (stamp_entry hg).2.1
    change g.slot = i at eq
    omega

def inputs (roots : List C) := stamp 0 0 (roots.map fun c => (c,0))

@[simp] theorem input_clauses (roots : List C) : (inputs roots).map Entry.clause = roots := by
  simp [inputs,stamp_clauses,Function.comp_def]

def expand (R : Rules C) (g : C) (history : List C) :=
  R.unary g ++ (g :: history).flatMap (fun d => R.binary d g) ++
    history.flatMap (R.binary g)

def withHeight (R : Rules C) (g : Entry C) (past : List (Entry C)) :=
  let binary (a b : Entry C) :=
    (R.binary a.clause b.clause).map (fun c => (c,max a.height b.height + 1))
  (R.unary g.clause).map (fun c => (c,g.height+1)) ++
    (g :: past).flatMap (fun d => binary d g) ++ past.flatMap (binary g)

def system (R : Rules C) (read : C → List C → Option A) : System (Entry C) A where
  observe g old := read g.clause (old.map Entry.clause)
  generate g old := stamp (max g.batch old.length + 1) 0 (withHeight R g old)

variable (R : Rules C) (read : C → List C → Option A)

/-- Equality as lists, before any projection to logical membership. -/
theorem erase_generation (g : Entry C) (old : List (Entry C)) :
    ((system R read).generate g old).map Entry.clause =
      expand R g.clause (old.map Entry.clause) := by
  simp [system,stamp_clauses,withHeight,expand,List.map_flatMap,List.flatMap_map,
    Function.comp_def]

theorem grows : Grows (system R read) Entry.height := by
  intro g old c h
  have e := (stamp_entry h).2.2
  simp only [withHeight,List.mem_append,List.mem_map,List.mem_flatMap,Prod.mk.injEq] at e
  rcases e with (⟨_,_,_,e⟩|⟨a,_,_,_,_,e⟩)|⟨b,_,_,_,_,e⟩ <;> omega

theorem generated_iff (g : Entry C) (old : List (Entry C)) (c : C) :
    (∃ h ∈ (system R read).generate g old, h.clause = c) ↔
      c ∈ expand R g.clause (old.map Entry.clause) := by
  rw [← erase_generation R read,List.mem_map]

theorem expand_iff (g c : C) (old : List C) :
    c ∈ expand R g old ↔ c ∈ R.unary g ∨
      (∃ d ∈ g :: old, c ∈ R.binary d g) ∨ ∃ e ∈ old, c ∈ R.binary g e := by
  simp only [expand,List.mem_append,List.mem_flatMap,or_assoc]

theorem newer : Grows (system R read) Entry.batch := by
  intro g old c h
  have eq := (stamp_entry h).1
  change c.batch = max g.batch old.length + 1 at eq
  omega

variable {k : ℕ} [NeZero k] [DecidableEq C] (roots : List C)
  (lanes : Fin k → QueueDiscipline (Entry C)) (clock : ℕ → Fin k)

/-- All inputs are in batch zero, so the first turn can use any root. -/
def search :=
  run (system R read) lanes clock (Snapshot.initial lanes (inputs roots) 0)

def clauses (n : ℕ) := seen Entry.clause (search R read roots lanes clock n)

theorem initial : clauses R read roots lanes clock 0 = {c | c ∈ roots} := by
  ext c
  have e : (∃ h ∈ inputs roots, h.clause = c) ↔ c ∈ roots := by
    rw [← List.mem_map,input_clauses]
  simp [clauses,search,seen,active,pending,run,Snapshot.initial,PortfolioFrontier.initial,e]

theorem batch_bound (n : ℕ) :
    let s := search R read roots lanes clock n
    ∀ x ∈ s.passive.live, x.batch ≤ s.processed.length := by
  dsimp only
  induction n with
  | zero =>
    intro x h
    change x ∈ inputs roots at h
    exact (stamp_entry h).1.le
  | succ n ih =>
    let t := search R read roots lanes clock
    have path : Follows (system R read) clock t := follows_run
    intro x h
    change x ∈ (t (n+1)).passive.live at h
    change x.batch ≤ (t (n+1)).processed.length
    cases e : pick clock t n with
    | none => rw [(idle path e).2.2] at h; contradiction
    | some g =>
      have step := activates path e
      rw [step.2,List.mem_append] at h
      rw [step.1,List.length_append,List.length_singleton]
      rcases h with old|new
      · exact le_trans (ih x (List.erase_subset old)) (Nat.le_succ _)
      have bound : g.batch ≤ (t n).processed.length := ih _ (chosen e)
      have eq := (stamp_entry new).1
      rw [max_eq_right bound] at eq
      exact eq.le

/-- A set closed under the *given* rules. This excludes neither
further rules nor the possibility of syntactically repeated clauses. -/
def Closed (P : Set C) :=
  (∀ a ∈ P, ∀ b ∈ R.unary a, b ∈ P) ∧
  (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ R.binary a b, c ∈ P)

def allClauses : Set C := {p | ∃ n, p ∈ clauses R read roots lanes clock n}

theorem seen_succ (n : ℕ) {c : C}
    (mem : c ∈ clauses R read roots lanes clock (n+1)) :
    let S := clauses R read roots lanes clock n
    c ∈ S ∨ (∃ p ∈ S, c ∈ R.unary p) ∨ ∃ p ∈ S, ∃ q ∈ S, c ∈ R.binary p q := by
  let t := search R read roots lanes clock
  have path : Follows (system R read) clock t := follows_run
  change c ∈ seen Entry.clause (t (n+1)) at mem
  cases h : pick clock t n with
  | none => rw [seen_idle Entry.clause path h] at mem; exact Or.inl mem
  | some g =>
    rw [seen_step Entry.clause path h] at mem
    rcases mem with old|new
    · exact Or.inl old
    have hg : g.clause ∈ seen Entry.clause (t n) := Or.inr ⟨g,chosen h,rfl⟩
    have previous (d : C) (m : d ∈ (t n).processed.map Entry.clause) :
        d ∈ seen Entry.clause (t n) := Or.inl (List.mem_map.mp m)
    have generated := (generated_iff R read g _ _).mp new
    rw [expand_iff] at generated
    rcases generated with u|⟨d,mem,e⟩|⟨d,mem,e⟩
    · exact Or.inr (Or.inl ⟨_,hg,u⟩)
    · exact Or.inr (Or.inr ⟨d,(List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ hg)
        (previous d),_,hg,e⟩)
    exact Or.inr (Or.inr ⟨_,hg,d,previous d mem,e⟩)

theorem least {P : Set C} (start : ∀ c ∈ roots, c ∈ P) (closed : Closed R P) :
    allClauses R read roots lanes clock ⊆ P := by
  rintro c ⟨n,h⟩
  induction n generalizing c with
  | zero => rw [initial] at h; exact start _ h
  | succ n ih =>
    rcases seen_succ R read roots lanes clock n h with old|⟨_,a,e⟩|⟨_,a,_,b,e⟩
    · exact ih old
    · exact closed.1 _ (ih a) _ e
    exact closed.2 _ (ih a) _ (ih b) _ e

def Protected :=
  (Recurs clock fun i => Least Entry.height (lanes i)) ∨
  (Recurs clock fun i => Least Entry.batch (lanes i))

theorem fair (p : Protected lanes clock) :
    Serves clock (search R read roots lanes clock) := by
  rcases p with height|arrived
  · exact service _ _ _ _ _ (grows R read) height
  exact service _ _ _ _ _ (newer R read) arrived

theorem included : ∀ c ∈ roots, c ∈ allClauses R read roots lanes clock :=
  fun _ h => ⟨0,by rw [initial]; exact h⟩

theorem saturated (p : Protected lanes clock) :
    Closed R (allClauses R read roots lanes clock) := by
  let t := search R read roots lanes clock
  have path : Follows (system R read) clock t := follows_run
  have acts := fair R read roots lanes clock p
  have start : (t 0).processed = [] := rfl
  constructor
  · intro a ha b step
    refine covers_rule Entry.clause path acts start (ps := [a]) (by simp)
      (by intro q mem; rw [List.mem_singleton.mp mem]; exact ha) (Q := fun S => b ∈ S) ?_ (fun sub => @sub b)
    intro g history selected _
    rw [Set.mem_ofPred_eq,generated_iff,expand_iff,List.mem_singleton.mp selected]
    exact Or.inl step
  intro a ha b hb c step
  refine covers_rule Entry.clause path acts start (ps := [a,b]) (by simp)
    ?_ (Q := fun S => c ∈ S) ?_ (fun sub => @sub c)
  · intro y mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact ha
    rw [List.mem_singleton.mp e]
    exact hb
  intro g history selected ready
  rw [Set.mem_ofPred_eq,generated_iff,expand_iff]
  have first := ready a (by simp)
  have last := ready b (by simp)
  by_cases e : b = g.clause
  · exact Or.inr (Or.inl ⟨a,List.mem_cons.mpr (first.imp_right List.mem_map.mpr),e ▸ step⟩)
  have h : g.clause = a := (List.mem_cons.mp selected).resolve_right (fun k =>
    e (List.mem_singleton.mp k).symm)
  exact Or.inr (Or.inr ⟨b,List.mem_map.mpr (last.resolve_left e),h.symm ▸ step⟩)

/-- No clock, occurrence labels or output policy occur on the right. -/
theorem closure (p : Protected lanes clock) (c : C) :
    c ∈ allClauses R read roots lanes clock ↔
      ∀ P : Set C, (∀ a ∈ roots, a ∈ P) → Closed R P → c ∈ P := by
  refine ⟨fun h _ start good => least R read roots lanes clock start good h,?_⟩
  exact fun h => h _ (included R read roots lanes clock) (saturated R read roots lanes clock p)

theorem agree (p : Protected lanes clock)
    {B : Type*} (output : C → List C → Option B)
    {m : ℕ} [NeZero m] (other : Fin m → QueueDiscipline (Entry C)) (turn : ℕ → Fin m)
    (q : Protected other turn) :
    allClauses R read roots lanes clock = allClauses R output roots other turn := by
  ext c
  rw [closure R read roots lanes clock p,closure R output roots other turn q]

omit [DecidableEq C] [NeZero k]

/-- Ranking by generation height is distinct from ranking by arrival.
Tie keys, including weights, need not have finite initial segments. -/
def age {B : Type*} [LinearOrder B] (tie : Entry C → B) :=
  sorted (fun e => toLex (e.height,tie e))

def fifo (C : Type u) := sorted (fun e : Entry C => toLex (e.batch,e.slot))

theorem age_least {B : Type*} [LinearOrder B] (tie : Entry C → B) :
    Least Entry.height (age tie) :=
  sorted_least _ _ (fun _ _ h => (Prod.Lex.le_iff'.mp h).1)

theorem fifo_least : Least Entry.batch (fifo C) :=
  sorted_least _ _ (fun _ _ h => (Prod.Lex.le_iff'.mp h).1)

def pair {B : Type*} [LinearOrder B] (tie : Entry C → B)
    (weight : QueueDiscipline (Entry C)) (i : Fin 2) :=
  if i = 0 then age tie else weight

theorem protected_balance {B : Type*} [LinearOrder B] (tie : Entry C → B)
    (weight : QueueDiscipline (Entry C)) {a : ℕ} (w : ℕ) (pos : 0 < a) :
    Protected (pair tie weight) (Clock.Balance.clock a w) := by
  left
  intro n
  obtain ⟨j,le,_,turn⟩ := Clock.Balance.age_window w n pos
  exact ⟨j,le,by rw [turn]; exact age_least _⟩

theorem protected_block (p : Clock.Blocks.Plan k) (pos : 0 < Clock.Blocks.period p)
    {i : Fin k} {w : ℕ} (enabled : 0 < w) (member : (i,w) ∈ p)
    (birth : lanes i = fifo C) : Protected lanes (Clock.Blocks.clock p pos) := by
  right
  intro n
  obtain ⟨j,le,turn⟩ := (Clock.Blocks.recurs_iff p pos i).mpr ⟨w,enabled,member⟩ n
  exact ⟨j,le,by simpa only [turn,birth] using fifo_least (C := C)⟩

end Mettapedia.GSLT.Core.GivenClauseLoop.Generation
