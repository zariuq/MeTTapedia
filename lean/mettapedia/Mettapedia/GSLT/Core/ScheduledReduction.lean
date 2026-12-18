module

public import Mettapedia.GSLT.Core.PersistentActivation

/-!
# Scheduling activation and contraction

A turn consults a queue and may contract its selected occurrence before
activation. An optional backward pass can instead retire an active clause.
Both kinds of replacement return to the passive set. The same run can
be analysed by generation age or by arrival batch, which need not agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance.Scheduled

open Mettapedia.GSLT.Core WeightedOccurrenceControl Timed Generation

universe u
variable {C : Type u}

abbrev Simplifier (C : Type u) := C → List C → Option (List C)

def Checks (red : Reduction C) (simplify : Simplifier C) :=
  ∀ c ctx out, simplify c ctx = some out →
    ∃ ps, (∀ p ∈ ps, p ∈ ctx) ∧ red c ps out

def context (s : Board C) := (s.active ++ s.passive).map Entry.clause

theorem mem_context {c : C} {s : Board C} : c ∈ context s ↔ c ∈ s.total := by
  simp [context,Board.total]

/-- Generation increases the height. A contraction inherits the age
of its subject. Every output gets a new batch, even in the latter case. -/
def children (n : ℕ) (g : Entry C) (xs : List (C × ℕ)) :=
  stamp (max n g.batch + 1) 0 xs

def replace (n : ℕ) (g : Entry C) (rest : Board C) (xs : List C) : Board C :=
  ⟨rest.active,rest.passive ++ children n g (xs.map fun c => (c,g.height))⟩

def launch (R : Rules C) (n : ℕ) (g : Entry C) (rest : Board C) : Board C :=
  ⟨rest.active ++ [g],rest.passive ++ children n g (withHeight R g rest.active)⟩

structure Policy (C : Type u) where
  queue : ℕ → Board C → QueueDiscipline (Entry C)
  backward : ℕ → Board C → Option (QueueDiscipline (Entry C))
  simplify : Simplifier C

abbrev Decision (C : Type u) := Option (Entry C) × Board C

variable (R : Rules C) (π : Policy C) (n : ℕ) (s : Board C)

/-- Re-sorting the live entries is a reference implementation. The
discipline may use the current board and turn number. -/
def forward : Decision C :=
  match (π.queue n s).integrate [] s.passive with
  | [] => (none,s)
  | g :: xs =>
    let rest : Board C := ⟨s.active,xs⟩
    (some g, match π.simplify g.clause (context rest) with
      | none => launch R n g rest
      | some out => replace n g rest out)

def backward : Option (Decision C) := do
  let q ← π.backward n s
  let g :: xs := q.integrate [] s.active | none
  let rest : Board C := ⟨xs,s.passive⟩
  let out ← π.simplify g.clause (context rest)
  return (some g, replace n g rest out)

def step : Decision C :=
  match backward π n s with
  | some d => d
  | none => forward R π n s

def run (roots : List C) : ℕ → Board C
  | 0 => ⟨[],inputs roots⟩
  | j+1 => (step R π j (run roots j)).2

/-- Project one ordering key into the age field of the descent argument;
the executable board still carries both. -/
inductive OrderKey
  | height
  | batch

def key (k : OrderKey) (g : Entry C) := match k with
  | .height => g.height
  | .batch => g.batch

def mark (k : OrderKey) (g : Entry C) := {g with height := key k g}

def view (k : OrderKey) (t : Board C) : Board C :=
  ⟨t.active.map (mark k), t.passive.map (mark k)⟩

theorem same_total (k : OrderKey) (t : Board C) : (view k t).total = t.total := by
  simp [Board.total,view,Function.comp_def,mark]

variable (k : OrderKey) {g x : Entry C} {waiting : Bool} {rest : Board C} {red : Reduction C}

theorem viewed (h : Remove g waiting s rest) :
    Remove (mark k g) waiting (view k s) (view k rest) := by
  cases h with
  | passive p => exact Remove.passive (p.map (mark k))
  | active p => exact Remove.active (p.map (mark k))

theorem later {xs} (m : x ∈ children n g xs) : g.batch < x.batch := by
  rw [(stamp_entry m).1]
  omega

theorem contracts (ok : Checks red π.simplify) (take : Remove g waiting s rest)
    {out} (yes : π.simplify g.clause (context rest) = some out) :
    Move R red (view k s) (some (mark k g)) (view k (replace n g rest out)) := by
  obtain ⟨ps,mem,law⟩ := ok _ _ _ yes
  let os := children n g (out.map fun c => (c,g.height))
  unfold replace view
  rw [List.map_append]
  apply Move.rewrite (viewed s k take) ps (os.map (mark k))
  · intro p m
    rw [same_total]
    exact mem_context.mp (mem p m)
  · change red g.clause ps ((os.map (mark k)).map Entry.clause)
    have eq : (os.map (mark k)).map Entry.clause = os.map Entry.clause := by
      simp [Function.comp_def,mark]
    rw [eq]
    simpa [os,children,stamp_clauses,Function.comp_def] using law
  intro y m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  change key k g ≤ key k e
  cases k with
  | height =>
    obtain ⟨_,_,eq⟩ := List.mem_map.mp (stamp_entry he).2.2
    exact le_of_eq (congrArg Prod.snd eq)
  | batch => exact (later n he).le

theorem activates (take : Remove g true s rest) :
    Move R red (view k s) (some (mark k g)) (view k (launch R n g rest)) := by
  unfold launch view
  rw [← take.same_active,List.map_append,List.map_append,List.map_singleton]
  apply Move.activate (viewed s k take)
  · simp [view,children,stamp_clauses,withHeight,expand,List.map_flatMap,List.flatMap_map,
      Function.comp_def,mark]
  intro y m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  change key k g < key k e
  cases k with
  | height =>
    have h := (stamp_entry he).2.2
    simp only [withHeight,List.mem_append,List.mem_map,List.mem_flatMap,Prod.mk.injEq] at h
    change g.height < e.height
    rcases h with (⟨_,_,_,_⟩|⟨_,_,_,_,_,_⟩)|⟨_,_,_,_,_,_⟩ <;> omega
  | batch => exact later n he

def Legal (R : Rules C) (red : Reduction C) (k : OrderKey) (s : Board C) (d : Decision C) :=
  Move R red (view k s) (d.1.map (mark k)) (view k d.2)

theorem forward_legal (ok : Checks red π.simplify) : Legal R red k s (forward R π n s) := by
  have p := (π.queue n s).integrate_complete [] s.passive
  simp only [List.nil_append] at p
  unfold forward
  split
  next eq =>
    rw [eq] at p
    exact Move.idle (by simp [view,← List.Perm.nil_eq p])
  next g xs eq =>
    rw [eq] at p
    have take : Remove g true s ⟨s.active,xs⟩ := .passive p.symm
    dsimp only
    split
    · exact activates R n s k take
    next yes => exact contracts R π n s k ok take yes

theorem legal (ok : Checks red π.simplify) : Legal R red k s (step R π n s) := by
  unfold step
  split
  next d eq =>
    unfold backward at eq
    cases b : π.backward n s with
    | none => simp [b] at eq
    | some q =>
      have p := q.integrate_complete [] s.active
      simp only [List.nil_append] at p
      cases a : q.integrate [] s.active with
      | nil => simp [b,a] at eq
      | cons g xs =>
        rw [a] at p
        have take : Remove g false s ⟨xs,s.passive⟩ := .active p.symm
        cases u : π.simplify g.clause (context ⟨xs,s.passive⟩) with
        | none => simp [b,a,u] at eq
        | some ys =>
          simp [b,a,u] at eq
          rw [← eq]
          exact contracts R π n s k ok take u
  exact forward_legal R π n s k ok

def states (roots : List C) (i : ℕ) := view k (run R π roots i)
def choices (roots : List C) (i : ℕ) :=
  (step R π i (run R π roots i)).1.map (mark k)

variable (roots : List C)

theorem path (ok : Checks red π.simplify) (i : ℕ) :
    Move R red (states R π k roots i) (choices R π k roots i)
      (states R π k roots (i+1)) :=
  legal R π i _ k ok

theorem initial : (states R π k roots 0).total = {d | d ∈ roots} := by
  rw [states,same_total,run]
  simp [Board.total]

theorem chosen_first (least : Least (key k) (π.queue n s)) (off : π.backward n s = none) :
    ∀ x ∈ (view k s).passive, ∃ g, (step R π n s).1.map (mark k) = some g ∧
      g.height ≤ x.height := by
  intro x m
  have none : backward π n s = none := by simp [backward,off]
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
  have inside := ((π.queue n s).integrate_complete [] s.passive).mem_iff.mpr
    (List.mem_append_right _ mem)
  simp only [step,none,forward]
  split
  next eq => rw [eq] at inside; contradiction
  next g xs eq =>
    exact ⟨mark k g,rfl,least [] s.passive g (by rw [eq];rfl) y inside⟩

/-- Only some turns have a service duty. Other turns may consult
the whole current state, including in their choice to simplify backwards. -/
def Protects (π : Policy C) (k : OrderKey) :=
  ∀ i, ∃ n ≥ i, ∀ s, Least (key k) (π.queue n s) ∧ π.backward n s = none

theorem visits (honest : Protects π k) :
    VisitsOld (states R π k roots) (choices R π k roots) := by
  intro i
  obtain ⟨j,large,svc⟩ := honest i
  obtain ⟨least,off⟩ := svc (run R π roots j)
  exact ⟨j,large,chosen_first R π j _ k least off⟩

/-- Override only the service turns. The other turns keep the entire
heuristic, including possible backward reduction. -/
def reserve (due : ℕ → Bool) (priority : QueueDiscipline (Entry C)) : Policy C where
  queue i t := if due i then priority else π.queue i t
  backward i t := if due i then none else π.backward i t
  simplify := π.simplify

theorem reserved (due : ℕ → Bool) (priority : QueueDiscipline (Entry C))
    (least : Least (key k) priority)
    (often : ∀ i, ∃ n ≥ i, due n = true) :
    Protects (reserve π due priority) k := by
  intro i
  obtain ⟨j,large,h⟩ := often i
  exact ⟨j,large,fun s => by simp [reserve,h,least]⟩

def balance {B : Type*} [LinearOrder B] (tie : Entry C → B) (a w : ℕ) :=
  reserve π (fun i => decide (Clock.Balance.clock a w i = 0)) (age tie)

theorem balanced {B : Type*} [LinearOrder B] (tie : Entry C → B)
    {a : ℕ} (w : ℕ) (pos : 0 < a) :
    Protects (balance π tie a w) .height := by
  apply reserved _ _ _ _ (age_least tie)
  simpa only [decide_eq_true_eq,Recurs] using (Clock.Balance.recurs_iff a w).mpr pos

def blocks {m : ℕ} (p : Clock.Blocks.Plan m) (pos : 0 < Clock.Blocks.period p)
    (i : Fin m) :=
  reserve π (fun n => decide (Clock.Blocks.clock p pos n = i)) (fifo C)

theorem rotated {m : ℕ} (p : Clock.Blocks.Plan m) (pos : 0 < Clock.Blocks.period p)
    {i : Fin m} {w : ℕ} (use : 0 < w) (member : (i,w) ∈ p) :
    Protects (blocks π p pos i) .batch := by
  apply reserved _ _ _ _ fifo_least
  simpa only [decide_eq_true_eq,Recurs] using
    (Clock.Blocks.recurs_iff p pos i).mpr ⟨w,use,member⟩

/-- A programmable selector may consult the whole current board,
including earlier consequences. Its two possible protection keys
need not rank a pair of clauses in the same order. -/
def adaptive {I : Type*} (clocks : I → ℕ → Fin 2)
    (choose : ℕ → Board C → I) (priority : I → QueueDiscipline (Entry C)) : Policy C where
  queue i t :=
    let j := choose i t
    if clocks j i = 0 then priority j else π.queue i t
  backward i t := if clocks (choose i t) i = 0 then none else π.backward i t
  simplify := π.simplify

theorem two_keys {p q : ℕ → Prop} (duty : ∀ i, ∃ n ≥ i, p n ∨ q n) :
    (∀ i, ∃ n ≥ i, p n) ∨ ∀ i, ∃ n ≥ i, q n := by
  by_cases first : ∀ i, ∃ n ≥ i, p n
  · exact Or.inl first
  push Not at first
  obtain ⟨cut,none⟩ := first
  right
  intro i
  obtain ⟨j,large,hit⟩ := duty (max i cut)
  exact ⟨j,(le_max_left ..).trans large,hit.resolve_left (none j ((le_max_right ..).trans large))⟩

theorem adaptive_visits {I : Type*} (clocks : I → ℕ → Fin 2)
    (choose : ℕ → Board C → I) (priority : I → QueueDiscipline (Entry C))
    (common : Clock.Switching.Common clocks)
    (least : ∀ j, Least Entry.height (priority j) ∨ Least Entry.batch (priority j)) :
    ∃ k, VisitsOld (states R (adaptive π clocks choose priority) k roots)
      (choices R (adaptive π clocks choose priority) k roots) := by
  let policy := adaptive π clocks choose priority
  let serves (k : OrderKey) (i : ℕ) :=
    let t := run R policy roots i
    Least (key k) (policy.queue i t) ∧ policy.backward i t = none
  have duty : ∀ i, ∃ n ≥ i, serves .height n ∨ serves .batch n := by
    intro i
    obtain ⟨j,large,age⟩ := common i
    refine ⟨j,large,?_⟩
    simp only [serves,policy,adaptive,age,↓reduceIte,and_true]
    exact least (choose j (run R policy roots j))
  obtain ⟨k,service⟩ : ∃ k, ∀ i, ∃ n ≥ i, serves k n := by
    rcases two_keys duty with h|h
    · exact ⟨.height,h⟩
    exact ⟨.batch,h⟩
  refine ⟨k,fun i => ?_⟩
  obtain ⟨j,large,yes,off⟩ := service i
  exact ⟨j,large,chosen_first R policy j _ k yes off⟩

end Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance.Scheduled
