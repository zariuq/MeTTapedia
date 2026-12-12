module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SourceSemantics

/-!
# The step of the guarded rewriting calculus: the two-line law

A configuration is a bag of values (`Multiset T`). A **rule** gathers values (some it takes, some
it only reads), checks the state, and produces values. Values are compared by the declared theory
`E` of a term layer (`Sources.TermLayer`): a pattern `p` matches a value `t` under `σ` when
`pσ =_E t` (`TermLayer.Solves`). **The step** is

```
S ⊎ σT ⊎ σR  →  S ⊎ σR ⊎ σP
  if σ matches the take patterns T to distinct values σT, and the read patterns R to values of
  σR, and every check σC holds in the state before the step
```

(`Step`). What is taken is distinct copies, apart from what is read. What is read, σR, counts
each read value once: several read patterns may read one value (`Reads`). Reading consumes
nothing, so a value read twice is a value read once. The interaction semantics agrees (its
`Enabled` keeps a set of read occurrences, kept apart only from what is taken), and Datalog needs
it: `path(x, z) :- edge(x, y), edge(y, z)` over the loop `edge(a, a)` derives `path(a, a)` by
reading one edge twice (`Examples.shared_read_steps`). A take and a read never share a value
(`Examples.take_read_no_share`).

A **check** has a pattern and a condition on the bag of the values its pattern matches under `σ`
(`Check`): absence (`Check.absent`), a count (`Check.count`), or a fold of all the matches,
itself matched by a pattern (`Check.collect`).

Example: the rule `take (ping $x), check absent (busy), produce (pong $x)` steps
`{ping 1, idle} → {pong 1, idle}` and does nothing at `{ping 1, busy}` (`Examples`).

## One substitution, or one per source

A transform's sources bind their variables one after another (`TermLayer.Step`). The two-line law
uses one substitution. `stepChain_iff` says they agree: a chain of per-pattern steps from the empty
substitution ends exactly at the substitutions that solve every pattern and bind nothing else.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

universe uO uV uT uP

variable {V : Type uV} {T : Type uT} {P : Type uP}

/-! ## Rules and the step -/

/-- **A check**: a pattern, and a condition on the bag of the values it matches in the state
before the step. -/
structure Check (V : Type uV) (T : Type uT) (P : Type uP) where
  pattern : P
  holds : Subst V T → Multiset T → Prop

/-- **A rule**: what it takes, what it reads, what it checks, what it produces. -/
structure Rule (V : Type uV) (T : Type uT) (P : Type uP) where
  take : List P
  read : List P
  checks : List (Check V T P)
  produce : List P

namespace Check

/-- Nothing matches. -/
def absent (p : P) : Check V T P := ⟨p, fun _ bag => bag = 0⟩

/-- Exactly `n` values match. -/
def count (p : P) (n : ℕ) : Check V T P := ⟨p, fun _ bag => Multiset.card bag = n⟩

/-- All the matches, folded into one value, match `coll`. -/
def collect (L : TermLayer V T P) (p coll : P) (fold : Multiset T → T) : Check V T P :=
  ⟨p, fun σ bag => L.Solves σ coll (fold bag)⟩

end Check

/-- The values of a bag that the pattern matches under `σ` (its matches). -/
noncomputable def matchesIn (L : TermLayer V T P) (σ : Subst V T) (p : P) (M : Multiset T) :
    Multiset T :=
  M.filter fun t => semRegion L σ p t = true

theorem mem_matchesIn {L : TermLayer V T P} {σ : Subst V T} {p : P} {M : Multiset T} {t : T} :
    t ∈ matchesIn L σ p M ↔ t ∈ M ∧ L.Covers σ p t := by
  simp [matchesIn, semRegion_eq_true]

/-- `σ` matches the patterns, position by position, to values forming the bag. -/
def Matches (L : TermLayer V T P) (σ : Subst V T) (ps : List P) (bag : Multiset T) : Prop :=
  ∃ ts : List T, List.Forall₂ (L.Solves σ) ps ts ∧ (ts : Multiset T) = bag

/-- **`σ` reads the patterns from the bag `kept`**: each read pattern matches a value of `kept`,
several patterns may read one value, and every value of `kept` is read. `kept` counts each read
value once: it is at most the list of values read, and holds each of them. -/
def Reads (L : TermLayer V T P) (σ : Subst V T) (ps : List P) (kept : Multiset T) : Prop :=
  ∃ ts : List T, List.Forall₂ (L.Solves σ) ps ts ∧ kept ≤ (ts : Multiset T) ∧ ∀ t ∈ ts, t ∈ kept

/-- `σ` binds nothing but the variables of the gather patterns. -/
def BindsOnlyGathers (L : TermLayer V T P) (r : Rule V T P) (σ : Subst V T) : Prop :=
  ∀ v, (∀ p ∈ r.take ++ r.read, v ∉ L.vars p) → σ v = none

/-- **The step (two-line law).** -/
def Step (L : TermLayer V T P) (r : Rule V T P) (M M' : Multiset T) : Prop :=
  ∃ (σ : Subst V T) (S taken kept : Multiset T) (made : List T),
    BindsOnlyGathers L r σ ∧ Matches L σ r.take taken ∧ Reads L σ r.read kept ∧
      M = S + taken + kept ∧ (∀ c ∈ r.checks, c.holds σ (matchesIn L σ c.pattern M)) ∧
      instTemplate L σ r.produce = some made ∧ M' = S + kept + made

/-- **Data stays data**: what a step adds is the instances of the rule's templates, nothing else. -/
theorem Step.made_are_instances {L : TermLayer V T P} {r : Rule V T P} {M M' : Multiset T}
    (step : Step L r M M') :
    ∃ (σ : Subst V T) (S kept : Multiset T) (made : List T),
      instTemplate L σ r.produce = some made ∧ M' = S + kept + made ∧ S + kept ≤ M := by
  obtain ⟨σ, S, taken, kept, made, -, -, -, hM, -, hmade, hM'⟩ := step
  refine ⟨σ, S, kept, made, hmade, hM', ?_⟩
  rw [hM, add_right_comm]
  exact Multiset.le_add_right _ _

/-- What a step reads stays: the read values are in the state after the step. -/
theorem Step.kept_stays {L : TermLayer V T P} {r : Rule V T P} {M M' : Multiset T}
    (step : Step L r M M') : ∃ (σ : Subst V T) (kept : Multiset T), Reads L σ r.read kept ∧
      kept ≤ M ∧ kept ≤ M' := by
  obtain ⟨σ, S, taken, kept, made, -, -, hk, hM, -, -, hM'⟩ := step
  refine ⟨σ, kept, hk, ?_, ?_⟩
  · rw [hM]; exact Multiset.le_add_left _ _
  · rw [hM', add_assoc]; exact (Multiset.le_add_right _ _).trans (by
      rw [add_comm S]; exact le_of_eq (by rw [add_assoc]))

/-! ## Parked rules: `whenever` -/

/-- **`whenever r`**: the rule is a value `rt` in the configuration; each step of it reads `rt`,
so the rule stays parked. -/
def Rule.whenever (ruleValue : P) (r : Rule V T P) : Rule V T P :=
  { r with read := ruleValue :: r.read }

/-- **`once r`**: the rule is consumed by its step. -/
def Rule.once (ruleValue : P) (r : Rule V T P) : Rule V T P :=
  { r with take := ruleValue :: r.take }

/-- **A `whenever` rule stays parked**: its value is read by the step, so it is still there after. -/
theorem whenever_stays {L : TermLayer V T P} {r : Rule V T P} {rt : P} {M M' : Multiset T}
    (step : Step L (r.whenever rt) M M') :
    ∃ (σ : Subst V T) (t : T), L.Solves σ rt t ∧ t ∈ M ∧ t ∈ M' := by
  obtain ⟨σ, S, taken, kept, made, -, -, ⟨ts, hts, -, support⟩, hM, -, -, hM'⟩ := step
  match ts, hts, support with
  | t :: _, .cons head _, support =>
      have inKept : t ∈ kept := support t (by simp)
      refine ⟨σ, t, head, ?_, ?_⟩
      · rw [hM]; exact Multiset.mem_add.mpr (Or.inr inKept)
      · rw [hM']; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr inKept)))

/-! ## One substitution or a chain of per-pattern steps -/

/-- A chain of per-pattern steps (`TermLayer.Step`), as a transform's sources bind. -/
inductive StepChain (L : TermLayer V T P) : Subst V T → List P → List T → Subst V T → Prop
  | nil (σ : Subst V T) : StepChain L σ [] [] σ
  | cons {σ τ υ : Subst V T} {p : P} {t : T} {ps : List P} {ts : List T} :
      L.Step σ p t τ → StepChain L τ ps ts υ → StepChain L σ (p :: ps) (t :: ts) υ

theorem solves_of_extends {L : TermLayer V T P} {σ τ : Subst V T} {p : P} {t : T}
    (solves : L.Solves σ p t) (grow : Extends σ τ) : L.Solves τ p t := by
  obtain ⟨u, hu, e⟩ := solves
  refine ⟨u, ?_, e⟩
  rw [← hu]
  refine L.inst_local τ σ p fun v mem => ?_
  have bound : (σ v).isSome := L.inst_bound σ p (by rw [hu]; rfl) v mem
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp bound
  rw [ha, grow v a ha]

/-- **A chain is one substitution.** From `σ`, a chain over the patterns ends at `υ` exactly when
`υ` extends `σ`, changes nothing outside the patterns' variables, and solves every pattern by its
value. -/
theorem stepChain_iff [DecidableEq V] (L : TermLayer V T P) :
    ∀ (ps : List P) (ts : List T) (σ υ : Subst V T),
      StepChain L σ ps ts υ ↔
        Extends σ υ ∧ (∀ v, (∀ p ∈ ps, v ∉ L.vars p) → υ v = σ v) ∧ List.Forall₂ (L.Solves υ) ps ts
  | [], ts, σ, υ => by
      constructor
      · rintro ⟨⟩; exact ⟨Extends.refl σ, fun _ _ => rfl, .nil⟩
      · rintro ⟨_, same, rel⟩
        cases rel
        have : υ = σ := funext fun v => same v (by simp)
        subst this
        exact .nil _
  | p :: ps, ts, σ, υ => by
      constructor
      · intro chain
        cases chain with
        | cons step rest =>
            rename_i τ t ts'
            obtain ⟨grow, same, rel⟩ := (stepChain_iff L ps ts' τ υ).mp rest
            refine ⟨step.extends_.trans grow, fun v notIn => ?_, .cons ?_ rel⟩
            · rw [same v (fun q mem => notIn q (by simp [mem])),
                step.only v (notIn p (by simp))]
            · exact solves_of_extends step.solves grow
      · rintro ⟨grow, same, rel⟩
        cases rel with
        | cons head tail =>
            rename_i t ts'
            let τ : Subst V T := L.onVars p σ υ
            have stepP : L.Step σ p t τ := by
              refine ⟨fun v a h => ?_, fun v notIn => ?_, ?_⟩
              · simp only [τ, TermLayer.onVars]
                split_ifs
                · exact grow v a h
                · exact h
              · simp [τ, TermLayer.onVars, notIn]
              · obtain ⟨u, hu, e⟩ := head
                refine ⟨u, ?_, e⟩
                rw [← hu]
                exact L.inst_local τ υ p fun v mem => by simp [τ, TermLayer.onVars, mem]
            refine .cons stepP ((stepChain_iff L ps ts' τ υ).mpr ⟨?_, ?_, tail⟩)
            · intro v a h
              simp only [τ, TermLayer.onVars] at h
              split_ifs at h
              · exact h
              · exact grow v a h
            · intro v notIn
              simp only [τ, TermLayer.onVars]
              split_ifs with mem
              · rfl
              · exact same v (fun q qmem => by
                  simp only [List.mem_cons] at qmem
                  rcases qmem with rfl | qmem
                  · exact mem
                  · exact notIn q qmem)

/-- From the empty substitution: a chain ends exactly at a substitution that binds only the
patterns' variables and solves each pattern. -/
theorem stepChain_empty_iff [DecidableEq V] (L : TermLayer V T P) (ps : List P) (ts : List T)
    (υ : Subst V T) :
    StepChain L (fun _ => none) ps ts υ ↔
      (∀ v, (∀ p ∈ ps, v ∉ L.vars p) → υ v = none) ∧ List.Forall₂ (L.Solves υ) ps ts := by
  rw [stepChain_iff]
  constructor
  · rintro ⟨_, same, rel⟩; exact ⟨same, rel⟩
  · rintro ⟨same, rel⟩; exact ⟨fun _ _ h => (by simp at h), same, rel⟩

theorem stepChain_append {L : TermLayer V T P} :
    ∀ {σ τ υ : Subst V T} {a b : List P} {ta tb : List T},
      StepChain L σ a ta τ → StepChain L τ b tb υ → StepChain L σ (a ++ b) (ta ++ tb) υ
  | _, _, _, _, _, _, _, .nil _, second => second
  | _, _, _, _, _, _, _, .cons step rest, second => .cons step (stepChain_append rest second)

theorem stepChain_split {L : TermLayer V T P} :
    ∀ {σ υ : Subst V T} {a b : List P} {ta tb : List T}, ta.length = a.length →
      StepChain L σ (a ++ b) (ta ++ tb) υ → ∃ τ, StepChain L σ a ta τ ∧ StepChain L τ b tb υ
  | σ, _, [], _, [], _, _, chain => ⟨σ, .nil σ, chain⟩
  | _, _, [], _, _ :: _, _, len, _ => by simp at len
  | _, _, _ :: _, _, [], _, len, _ => by simp at len
  | _, _, _ :: _, _, _ :: _, _, len, .cons step rest => by
      obtain ⟨τ, first, second⟩ := stepChain_split (by simpa using len) rest
      exact ⟨τ, .cons step first, second⟩

/-! ## The step is the compiled transform's step

A rule whose checks are absences compiles to a transform of the source layer: its takes, its
reads, its absences, then its templates (`Rule.transform`). **Its steps are exactly the transform's
steps**, seen as bags of values:

* `step_of_fires`: every firing of the transform (a `Commit`) steps the bag of the store to the bag
  after firing;
* `fires_of_step`: every step of the bag is the bag after such a firing, up to the declared theory
  on what it makes.

Two reads may pick one occurrence on both sides: the firing keeps the set of occurrences read, and
the step counts each read value once (`Reads`). -/

section Compiled

variable {O : Type uO} [DecidableEq O]

/-- Put sources in front of a source list. -/
def prepend (srcs : List (Source V T P)) (rest : SourceList V T P) : SourceList V T P :=
  srcs.foldr SourceList.cons rest

@[simp] theorem prepend_nil (rest : SourceList V T P) : prepend [] rest = rest := rfl

@[simp] theorem prepend_cons (s : Source V T P) (srcs : List (Source V T P))
    (rest : SourceList V T P) : prepend (s :: srcs) rest = .cons s (prepend srcs rest) := rfl

/-- The sources of a rule whose checks are the absences `absent`. -/
def Rule.sources (r : Rule V T P) (absent : List P) : List (Source V T P) :=
  r.take.map Source.take ++ r.read.map Source.read ++ absent.map Source.absent

/-- **The transform of a rule** whose checks are the absences `absent`. -/
def Rule.transform (r : Rule V T P) (absent : List P) : Transform V T P :=
  ⟨prepend (r.sources absent) .done, r.produce⟩

/-- A chain of declarative steps of sources (`DStep`). -/
inductive SourceChain (L : TermLayer V T P) (label : O → T) (S : Finset O) :
    List (Source V T P) → Subst V T → Subst V T → List (Pick O T) → Prop
  | nil (σ : Subst V T) : SourceChain L label S [] σ σ []
  | cons {s : Source V T P} {srcs : List (Source V T P)} {σ τ υ : Subst V T} {pick : Pick O T}
      {picks : List (Pick O T)} :
      DStep L label S s σ (τ, pick) → SourceChain L label S srcs τ υ picks →
      SourceChain L label S (s :: srcs) σ υ (pick :: picks)

variable {L : TermLayer V T P} {label : O → T} {S : Finset O}

omit [DecidableEq O] in
theorem sourceChain_cons_iff {s : Source V T P} {srcs : List (Source V T P)} {σ υ : Subst V T}
    {picks : List (Pick O T)} :
    SourceChain L label S (s :: srcs) σ υ picks ↔
      ∃ τ pick rest, DStep L label S s σ (τ, pick) ∧ SourceChain L label S srcs τ υ rest ∧
        picks = pick :: rest := by
  constructor
  · intro h
    cases h with
    | cons step chain => exact ⟨_, _, _, step, chain, rfl⟩
  · rintro ⟨τ, pick, rest, step, chain, rfl⟩
    exact .cons step chain

omit [DecidableEq O] in
theorem dRow_prepend (template : List P) :
    ∀ (srcs : List (Source V T P)) (rest : SourceList V T P) (σ : Subst V T)
      (x : Subst V T × List (Pick O T)),
      DRow L label S template (prepend srcs rest) σ x ↔
        ∃ υ picks z, SourceChain L label S srcs σ υ picks ∧ DRow L label S template rest υ z ∧
          x = (z.1, picks ++ z.2)
  | [], rest, σ, x => by
      constructor
      · intro row; exact ⟨σ, [], x, .nil σ, row, by simp⟩
      · rintro ⟨υ, picks, z, chain, row, rfl⟩
        cases chain
        simpa using row
  | s :: srcs, rest, σ, x => by
      rw [prepend_cons]
      constructor
      · rintro ⟨y, z, step, row, rfl⟩
        obtain ⟨υ, picks, w, chain, rowRest, rfl⟩ := (dRow_prepend template srcs rest y.1 z).mp row
        exact ⟨υ, y.2 :: picks, w, .cons step chain, rowRest, rfl⟩
      · rintro ⟨υ, picks, z, chain, row, rfl⟩
        obtain ⟨τ, pick, picks', step, chain', rfl⟩ := sourceChain_cons_iff.mp chain
        exact ⟨(τ, pick), (z.1, picks' ++ z.2), step,
          (dRow_prepend template srcs rest τ _).mpr ⟨υ, picks', z, chain', row, rfl⟩, rfl⟩

omit [DecidableEq O] in
theorem sourceChain_append :
    ∀ (a b : List (Source V T P)) (σ υ : Subst V T) (picks : List (Pick O T)),
      SourceChain L label S (a ++ b) σ υ picks ↔
        ∃ τ p₁ p₂, SourceChain L label S a σ τ p₁ ∧ SourceChain L label S b τ υ p₂ ∧
          picks = p₁ ++ p₂
  | [], b, σ, υ, picks => by
      constructor
      · intro chain; exact ⟨σ, [], picks, .nil σ, chain, rfl⟩
      · rintro ⟨τ, p₁, p₂, first, second, rfl⟩
        cases first
        exact second
  | s :: a, b, σ, υ, picks => by
      rw [List.cons_append, sourceChain_cons_iff]
      constructor
      · rintro ⟨τ, pick, rest, step, chain, rfl⟩
        obtain ⟨τ', p₁, p₂, first, second, rfl⟩ := (sourceChain_append a b τ υ rest).mp chain
        exact ⟨τ', pick :: p₁, p₂, .cons step first, second, rfl⟩
      · rintro ⟨τ', p₁, p₂, first, second, rfl⟩
        obtain ⟨τ, pick, rest, step, chain, rfl⟩ := sourceChain_cons_iff.mp first
        exact ⟨τ, pick, rest ++ p₂, step,
          (sourceChain_append a b τ υ _).mpr ⟨τ', rest, p₂, chain, second, rfl⟩, rfl⟩

omit [DecidableEq O] in
theorem dStep_take_iff {p : P} {σ τ : Subst V T} {pick : Pick O T} :
    DStep L label S (.take p) σ (τ, pick) ↔ ∃ o ∈ S, L.Step σ p (label o) τ ∧ pick = .take o := by
  constructor
  · intro h
    cases h with
    | take inS step => exact ⟨_, inS, step, rfl⟩
  · rintro ⟨o, inS, step, rfl⟩
    exact .take inS step

omit [DecidableEq O] in
theorem dStep_read_iff {p : P} {σ τ : Subst V T} {pick : Pick O T} :
    DStep L label S (.read p) σ (τ, pick) ↔ ∃ o ∈ S, L.Step σ p (label o) τ ∧ pick = .keep o := by
  constructor
  · intro h
    cases h with
    | read inS step => exact ⟨_, inS, step, rfl⟩
  · rintro ⟨o, inS, step, rfl⟩
    exact .read inS step

omit [DecidableEq O] in
theorem dStep_absent_iff {q : P} {σ τ : Subst V T} {pick : Pick O T} :
    DStep L label S (.absent q) σ (τ, pick) ↔
      regionOf label S (semRegion L σ q) = ∅ ∧ τ = σ ∧
        pick = .query ⟨semRegion L σ q, ∅⟩ false := by
  constructor
  · intro h
    cases h with
    | absent empty => exact ⟨empty, rfl, rfl⟩
  · rintro ⟨empty, rfl, rfl⟩
    exact .absent empty

omit [DecidableEq O] in
theorem sourceChain_take_iff :
    ∀ (ps : List P) (σ υ : Subst V T) (picks : List (Pick O T)),
      SourceChain L label S (ps.map Source.take) σ υ picks ↔
        ∃ os : List O, (∀ o ∈ os, o ∈ S) ∧ StepChain L σ ps (os.map label) υ ∧
          picks = os.map Pick.take
  | [], σ, υ, picks => by
      constructor
      · intro chain; cases chain; exact ⟨[], by simp, .nil σ, rfl⟩
      · rintro ⟨os, _, chain, rfl⟩
        cases os with
        | nil => cases chain; exact .nil σ
        | cons o os => cases chain
  | p :: ps, σ, υ, picks => by
      rw [List.map_cons, sourceChain_cons_iff]
      constructor
      · rintro ⟨τ, pick, rest, step, chain, rfl⟩
        obtain ⟨o, inS, stepP, rfl⟩ := dStep_take_iff.mp step
        obtain ⟨os, inS', chain', rfl⟩ := (sourceChain_take_iff ps τ υ rest).mp chain
        exact ⟨o :: os, fun o' m => by rcases List.mem_cons.mp m with rfl | m; exacts [inS, inS' o' m],
          .cons stepP chain', rfl⟩
      · rintro ⟨os, inS, chain, rfl⟩
        cases os with
        | nil => cases chain
        | cons o os =>
            cases chain with
            | cons stepP chain' =>
                exact ⟨_, _, _, dStep_take_iff.mpr ⟨o, inS o (by simp), stepP, rfl⟩,
                  (sourceChain_take_iff ps _ υ _).mpr ⟨os, fun o' m => inS o' (by simp [m]),
                    chain', rfl⟩, rfl⟩

omit [DecidableEq O] in
theorem sourceChain_read_iff :
    ∀ (ps : List P) (σ υ : Subst V T) (picks : List (Pick O T)),
      SourceChain L label S (ps.map Source.read) σ υ picks ↔
        ∃ os : List O, (∀ o ∈ os, o ∈ S) ∧ StepChain L σ ps (os.map label) υ ∧
          picks = os.map Pick.keep
  | [], σ, υ, picks => by
      constructor
      · intro chain; cases chain; exact ⟨[], by simp, .nil σ, rfl⟩
      · rintro ⟨os, _, chain, rfl⟩
        cases os with
        | nil => cases chain; exact .nil σ
        | cons o os => cases chain
  | p :: ps, σ, υ, picks => by
      rw [List.map_cons, sourceChain_cons_iff]
      constructor
      · rintro ⟨τ, pick, rest, step, chain, rfl⟩
        obtain ⟨o, inS, stepP, rfl⟩ := dStep_read_iff.mp step
        obtain ⟨os, inS', chain', rfl⟩ := (sourceChain_read_iff ps τ υ rest).mp chain
        exact ⟨o :: os, fun o' m => by rcases List.mem_cons.mp m with rfl | m; exacts [inS, inS' o' m],
          .cons stepP chain', rfl⟩
      · rintro ⟨os, inS, chain, rfl⟩
        cases os with
        | nil => cases chain
        | cons o os =>
            cases chain with
            | cons stepP chain' =>
                exact ⟨_, _, _, dStep_read_iff.mpr ⟨o, inS o (by simp), stepP, rfl⟩,
                  (sourceChain_read_iff ps _ υ _).mpr ⟨os, fun o' m => inS o' (by simp [m]),
                    chain', rfl⟩, rfl⟩

omit [DecidableEq O] in
theorem sourceChain_absent_iff :
    ∀ (qs : List P) (σ υ : Subst V T) (picks : List (Pick O T)),
      SourceChain L label S (qs.map Source.absent) σ υ picks ↔
        υ = σ ∧ (∀ q ∈ qs, regionOf label S (semRegion L σ q) = ∅) ∧
          picks = qs.map fun q => .query ⟨semRegion L σ q, ∅⟩ false
  | [], σ, υ, picks => by
      constructor
      · intro chain; cases chain; exact ⟨rfl, by simp, rfl⟩
      · rintro ⟨rfl, _, rfl⟩; exact .nil υ
  | q :: qs, σ, υ, picks => by
      rw [List.map_cons, sourceChain_cons_iff]
      constructor
      · rintro ⟨τ, pick, rest, step, chain, rfl⟩
        obtain ⟨empty, rfl, rfl⟩ := dStep_absent_iff.mp step
        obtain ⟨rfl, empties, rfl⟩ := (sourceChain_absent_iff qs τ υ rest).mp chain
        exact ⟨rfl, fun q' m => by rcases List.mem_cons.mp m with rfl | m; exacts [empty, empties q' m],
          rfl⟩
      · rintro ⟨rfl, empties, rfl⟩
        exact ⟨υ, _, _, dStep_absent_iff.mpr ⟨empties q (by simp), rfl, rfl⟩,
          (sourceChain_absent_iff qs υ υ _).mpr ⟨rfl, fun q' m => empties q' (by simp [m]), rfl⟩,
          rfl⟩

omit [DecidableEq O] in
/-- **The declarative rows of a rule's transform**: one substitution binding only the gather
variables, distinct-or-not picks in the store solving the take and read patterns, empty absence
checks, and the instantiated templates. -/
theorem dRow_transform_iff [DecidableEq V] (r : Rule V T P) (absent : List P)
    (y : Subst V T × List (Pick O T)) :
    DRow L label S r.produce (prepend (r.sources absent) .done) (fun _ => none) y ↔
      ∃ (σ : Subst V T) (os₁ os₂ : List O) (made : List T),
        (∀ o ∈ os₁ ++ os₂, o ∈ S) ∧ BindsOnlyGathers L r σ ∧
          List.Forall₂ (L.Solves σ) r.take (os₁.map label) ∧
          List.Forall₂ (L.Solves σ) r.read (os₂.map label) ∧
          (∀ q ∈ absent, regionOf label S (semRegion L σ q) = ∅) ∧
          instTemplate L σ r.produce = some made ∧
          y = (σ, os₁.map Pick.take ++ os₂.map Pick.keep ++
            absent.map (fun q => Pick.query ⟨semRegion L σ q, ∅⟩ false) ++ [.make (made : Multiset T)]) := by
  rw [dRow_prepend]
  constructor
  · rintro ⟨υ, picks, z, chain, ⟨made, inst, rfl⟩, rfl⟩
    obtain ⟨τ₂, p₁₂, p₃, chain₁₂, chain₃, rfl⟩ := (sourceChain_append _ _ _ _ _).mp chain
    obtain ⟨τ₁, p₁, p₂, chain₁, chain₂, rfl⟩ := (sourceChain_append _ _ _ _ _).mp chain₁₂
    obtain ⟨os₁, in₁, steps₁, rfl⟩ := (sourceChain_take_iff _ _ _ _).mp chain₁
    obtain ⟨os₂, in₂, steps₂, rfl⟩ := (sourceChain_read_iff _ _ _ _).mp chain₂
    obtain ⟨rfl, empties, rfl⟩ := (sourceChain_absent_iff _ _ _ _).mp chain₃
    obtain ⟨-, -, solves₁⟩ := (stepChain_iff L _ _ _ _).mp steps₁
    obtain ⟨grow₂, -, solves₂⟩ := (stepChain_iff L _ _ _ _).mp steps₂
    obtain ⟨only, -⟩ := (stepChain_empty_iff L _ _ _).mp (stepChain_append steps₁ steps₂)
    refine ⟨_, os₁, os₂, made, ?_, only, solves₁.imp fun _ _ h => solves_of_extends h grow₂,
      solves₂, empties, inst, rfl⟩
    intro o mem
    rcases List.mem_append.mp mem with m | m
    exacts [in₁ o m, in₂ o m]
  · rintro ⟨σ, os₁, os₂, made, inS, only, solves₁, solves₂, empties, inst, rfl⟩
    have chain := (stepChain_empty_iff L _ _ σ).mpr ⟨only, List.rel_append solves₁ solves₂⟩
    obtain ⟨τ, steps₁, steps₂⟩ := stepChain_split (by simpa using solves₁.length_eq.symm) chain
    refine ⟨σ, _, (σ, [.make (made : Multiset T)]), ?_, ⟨made, inst, rfl⟩, rfl⟩
    refine (sourceChain_append _ _ _ _ _).mpr ⟨σ, _, _, ?_,
      (sourceChain_absent_iff _ _ _ _).mpr ⟨rfl, empties, rfl⟩, rfl⟩
    refine (sourceChain_append _ _ _ _ _).mpr ⟨τ, _, _, ?_, ?_, rfl⟩
    · exact (sourceChain_take_iff _ _ _ _).mpr ⟨os₁, fun o m => inS o (by simp [m]), steps₁, rfl⟩
    · exact (sourceChain_read_iff _ _ _ _).mpr ⟨os₂, fun o m => inS o (by simp [m]), steps₂, rfl⟩

/-! ### Footprints and bags -/

omit [DecidableEq O] in
theorem footprintOf_append (a b : List (Pick O T)) :
    footprintOf (a ++ b) = footprintOf a + footprintOf b := by
  simp [footprintOf, List.map_append, List.sum_append]

omit [DecidableEq O] in
theorem footprintOf_takes : ∀ os : List O,
    footprintOf (os.map Pick.take : List (Pick O T)) = ⟨(os : Multiset O), 0, 0, 0⟩
  | [] => rfl
  | o :: os => by
      rw [List.map_cons, footprintOf_cons, footprintOf_takes os]
      apply Footprint.ext <;> simp

omit [DecidableEq O] in
theorem footprintOf_keeps : ∀ os : List O,
    footprintOf (os.map Pick.keep : List (Pick O T)) = ⟨0, (os : Multiset O), 0, 0⟩
  | [] => rfl
  | o :: os => by
      rw [List.map_cons, footprintOf_cons, footprintOf_keeps os]
      apply Footprint.ext <;> simp

omit [DecidableEq O] in
theorem footprintOf_queries {X : Type*} (f : X → PredicateQuery O T) : ∀ xs : List X,
    footprintOf (xs.map fun x => Pick.query (f x) false) = ⟨0, 0, ((xs.map f : List _) : Multiset _), 0⟩
  | [] => rfl
  | x :: xs => by
      rw [List.map_cons, footprintOf_cons, footprintOf_queries f xs]
      apply Footprint.ext <;> simp

omit [DecidableEq O] in
/-- The footprint of a row of a rule's transform. -/
theorem footprint_row (os₁ os₂ : List O) {X : Type*} (f : X → PredicateQuery O T) (xs : List X)
    (made : List T) :
    footprintOf (os₁.map Pick.take ++ os₂.map Pick.keep ++ xs.map (fun x => Pick.query (f x) false) ++
        [.make (made : Multiset T)]) =
      ⟨(os₁ : Multiset O), (os₂ : Multiset O), ((xs.map f : List _) : Multiset _), (made : Multiset T)⟩ := by
  rw [footprintOf_append, footprintOf_append, footprintOf_append, footprintOf_takes, footprintOf_keeps,
    footprintOf_queries]
  apply Footprint.ext <;> simp [footprintOf]

theorem labels_toFinset (label : O → T) {os : List O} (nodup : os.Nodup) :
    labels label os.toFinset = ((os.map label : List T) : Multiset T) := by
  simp [labels, List.toFinset_val, nodup.dedup]

omit [DecidableEq O] in
/-- The matches in the bag of a store are the labels of the matching occurrences. -/
theorem matchesIn_labels (σ : Subst V T) (q : P) :
    matchesIn L σ q (labels label S) = labels label (regionOf label S (semRegion L σ q)) := by
  simp only [matchesIn, labels, regionOf, Finset.filter_val, Multiset.filter_map]
  rfl

/-- Distinct occurrences carrying the values of a sub-bag. -/
theorem exists_occurrences (label : O → T) :
    ∀ (ts : List T) (X : Finset O), (ts : Multiset T) ≤ labels label X →
      ∃ os : List O, os.Nodup ∧ (∀ o ∈ os, o ∈ X) ∧ os.map label = ts
  | [], _, _ => ⟨[], List.nodup_nil, by simp, rfl⟩
  | t :: ts, X, le => by
      have mem : t ∈ labels label X := Multiset.mem_of_le le (Multiset.mem_cons_self t ts)
      obtain ⟨o, oX, rfl⟩ := Multiset.mem_map.mp mem
      have split : labels label X = label o ::ₘ labels label (X.erase o) := by
        simp only [labels, Finset.erase_val]
        rw [← Multiset.map_cons, Multiset.cons_erase (Finset.mem_val.mpr oX)]
      rw [split, ← Multiset.cons_coe, Multiset.cons_le_cons_iff] at le
      obtain ⟨os, nodup, inX, rfl⟩ := exists_occurrences label ts (X.erase o) le
      refine ⟨o :: os, List.nodup_cons.mpr ⟨fun m => ?_, nodup⟩, ?_, rfl⟩
      · exact (Finset.mem_erase.mp (inX o m)).1 rfl
      · intro o' m
        rcases List.mem_cons.mp m with rfl | m
        · exact oX
        · exact (Finset.mem_erase.mp (inX o' m)).2

theorem lets_transform (r : Rule V T P) (absent : List P) :
    (r.transform absent).sources.lets = [] := by
  have : ∀ srcs : List (Source V T P), (∀ s ∈ srcs, ∀ p e, s ≠ .letBind p e) →
      (prepend srcs .done).lets = [] := by
    intro srcs none_let
    induction srcs with
    | nil => rfl
    | cons s srcs ih =>
        rw [prepend_cons]
        cases s with
        | letBind p e => exact absurd rfl (none_let _ (by simp) p e)
        | _ => simpa [SourceList.lets] using ih (fun s' m => none_let s' (by simp [m]))
  exact this _ (by intro s hs p e he; subst he; simp [Rule.sources] at hs)

/-- The labels of the occurrences a list names, each once, are at most the list's labels, and hold
each of them: the occurrences a row reads, read as `Reads` does. -/
theorem labels_toFinset_reads (label : O → T) (os : List O) :
    labels label os.toFinset ≤ ((os.map label : List T) : Multiset T) ∧
      ∀ t ∈ os.map label, t ∈ labels label os.toFinset := by
  constructor
  · simp only [labels, List.toFinset_val, Multiset.map_coe]
    exact Multiset.coe_le.mpr ((List.dedup_sublist os).map label).subperm
  · intro t m
    obtain ⟨o, om, rfl⟩ := List.mem_map.mp m
    exact Multiset.mem_map_of_mem label (by simpa using om)

omit [DecidableEq O] in
/-- Occurrences carrying the values of a list, chosen from a set that holds each value. Several
values may be carried by one occurrence. -/
theorem exists_list_of_mem (label : O → T) (X : Finset O) :
    ∀ ts : List T, (∀ t ∈ ts, ∃ o ∈ X, label o = t) →
      ∃ os : List O, (∀ o ∈ os, o ∈ X) ∧ os.map label = ts
  | [], _ => ⟨[], by simp, rfl⟩
  | t :: ts, h => by
      obtain ⟨o, oX, rfl⟩ := h t (by simp)
      obtain ⟨os, inX, rfl⟩ := exists_list_of_mem label X ts (fun t' m => h t' (by simp [m]))
      refine ⟨o :: os, fun o' m => ?_, rfl⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact oX
      · exact inX o' m

/-! ### The theorem -/

/-- **Every firing of a rule's transform is a step of the bags.** Reads that pick one occurrence
twice are read once. -/
theorem step_of_fires [DecidableEq V] [DecidableEq T] {m : Matcher V T P}
    (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    {r : Rule V T P} {absent : List P} (checks : r.checks = absent.map Check.absent)
    {c : Commit O T} (fires : Fires L m label S (r.transform absent) c) :
    Step L r (labels label S) (labels label (fire S c)) := by
  have enabled := fires.enabled
  obtain ⟨y, row, linear, commit⟩ := declarative_of_fires sound complete minimal
    (fun eval mem => by rw [lets_transform] at mem; cases mem) fires
  obtain ⟨σ, os₁, os₂, made, inS, only, solves₁, solves₂, empties, inst, rfl⟩ :=
    (dRow_transform_iff r absent y).mp row
  rw [footprint_row] at linear commit
  obtain ⟨nodup₁, apart⟩ := linear
  have nodup₁' : os₁.Nodup := by simpa using nodup₁
  have takenEq : c.taken = os₁.toFinset := by rw [commit.taken]; simp
  have disj : Disjoint os₁.toFinset os₂.toFinset :=
    Finset.disjoint_left.mpr fun o m₁ m₂ => apart o (by simpa using m₁) (by simpa using m₂)
  have sub : os₁.toFinset ∪ os₂.toFinset ⊆ S := by
    intro o m
    rcases Finset.mem_union.mp m with m | m <;> exact inS o (by simp_all)
  have whole : labels label S = labels label (S \ (os₁.toFinset ∪ os₂.toFinset)) +
      ((os₁.map label : List T) : Multiset T) + labels label os₂.toFinset := by
    rw [add_assoc, ← labels_toFinset label nodup₁', ← labels_union_of_disjoint label disj,
      ← labels_union_of_disjoint label Finset.sdiff_disjoint, Finset.sdiff_union_of_subset sub]
  obtain ⟨keptLe, support⟩ := labels_toFinset_reads label os₂
  refine ⟨σ, labels label (S \ (os₁.toFinset ∪ os₂.toFinset)), (os₁.map label : List T),
    labels label os₂.toFinset, made, only, ⟨_, solves₁, rfl⟩, ⟨_, solves₂, keptLe, support⟩, whole,
    ?_, inst, ?_⟩
  · intro ch mem
    rw [checks] at mem
    obtain ⟨q, qmem, rfl⟩ := List.mem_map.mp mem
    show matchesIn L σ q (labels label S) = 0
    rw [matchesIn_labels, empties q qmem]
    rfl
  · rw [labels_fire enabled, takenEq, commit.made, labels_toFinset label nodup₁', whole]
    rw [add_right_comm, add_tsub_cancel_right]

/-- **Every step of the bags is the bag after a firing of the rule's transform**, up to the declared
theory on what it makes, given fresh occurrences of every value. -/
theorem fires_of_step [DecidableEq V] [DecidableEq T] {m : Matcher V T P}
    (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (supply : ∀ (X : Finset O) (t : T), ∃ o, o ∉ X ∧ label o = t)
    {r : Rule V T P} {absent : List P} (checks : r.checks = absent.map Check.absent)
    {M' : Multiset T} (step : Step L r (labels label S) M') :
    ∃ c, Fires L m label S (r.transform absent) c ∧
      Multiset.Rel L.E (labels label (fire S c)) M' := by
  obtain ⟨σ, rest, _, kept, made, only, ⟨ts₁, solves₁, rfl⟩, ⟨ts₂, solves₂, -, support⟩, hM, holds,
    inst, rfl⟩ := step
  have le₁ : ((ts₁ : List T) : Multiset T) ≤ labels label S := by
    rw [hM]; exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)
  obtain ⟨os₁, nodup₁, inS₁, rfl⟩ := exists_occurrences label ts₁ S le₁
  have sub₁ : os₁.toFinset ⊆ S := fun o m => inS₁ o (by simpa using m)
  have restEq : labels label (S \ os₁.toFinset) = rest + kept := by
    have split : labels label S = labels label (S \ os₁.toFinset) + labels label os₁.toFinset := by
      rw [← labels_union_of_disjoint label Finset.sdiff_disjoint, Finset.sdiff_union_of_subset sub₁]
    rw [labels_toFinset label nodup₁, hM, add_right_comm] at split
    exact (add_right_cancel split).symm
  obtain ⟨os₂, inX₂, rfl⟩ := exists_list_of_mem label (S \ os₁.toFinset) ts₂ (fun t m => by
    have tin : t ∈ labels label (S \ os₁.toFinset) := by
      rw [restEq]; exact Multiset.mem_add.mpr (Or.inr (support t m))
    obtain ⟨o, om, rfl⟩ := Multiset.mem_map.mp tin
    exact ⟨o, Finset.mem_val.mp om, rfl⟩)
  have empties : ∀ q ∈ absent, regionOf label S (semRegion L σ q) = ∅ := by
    intro q qmem
    have h := holds (Check.absent q) (by rw [checks]; exact List.mem_map_of_mem qmem)
    change matchesIn L σ q (labels label S) = 0 at h
    rw [matchesIn_labels] at h
    simpa [labels] using h
  have inS : ∀ o ∈ os₁ ++ os₂, o ∈ S := by
    intro o m
    rcases List.mem_append.mp m with m | m
    · exact inS₁ o m
    · exact (Finset.mem_sdiff.mp (inX₂ o m)).1
  have row := (dRow_transform_iff (L := L) (label := label) (S := S) r absent _).mpr
    ⟨σ, os₁, os₂, made, inS, only, solves₁, solves₂, empties, inst, rfl⟩
  have linear : (footprintOf (σ, os₁.map Pick.take ++ os₂.map Pick.keep ++
      absent.map (fun q => Pick.query ⟨semRegion L σ q, ∅⟩ false) ++
        [.make (made : Multiset T)]).2).Linear := by
    rw [footprint_row]
    refine ⟨by simpa using nodup₁, fun o m₁ m₂ => ?_⟩
    have o₂ : o ∈ os₂ := by simpa using m₂
    have o₁ : o ∈ os₁ := by simpa using m₁
    exact (Finset.mem_sdiff.mp (inX₂ o o₂)).2 (by simpa using o₁)
  obtain ⟨c, fires, takenEq, -, -, madeRel⟩ := fires_of_declarative sound complete minimal supply
    (fun eval mem => by rw [lets_transform] at mem; cases mem) row linear
  rw [footprint_row] at takenEq madeRel
  have taken' : c.taken = os₁.toFinset := by rw [takenEq]; simp
  refine ⟨c, fires, ?_⟩
  rw [labels_fire fires.enabled, taken', labels_toFinset label nodup₁, hM, add_right_comm,
    add_tsub_cancel_right]
  exact Multiset.Rel.add (Multiset.rel_refl_of_refl_on fun x _ => L.equivalence.refl x) madeRel

end Compiled

/-! ## Generic store-backed refinement for guarded multiset rewriting

Any canonical, monotonic hash-consed DAG store (whether shift-indexed DAGs,
co-de-Bruijn thinned DAGs after McBride, "Everybody's Got To Be Somewhere",
2018, or contextual-pattern stores; cf. Filliâtre & Conchon, "Type-Safe Modular
Hash-Consing", ML 2006, and Meseguer, "Conditional Rewriting Logic as a Unified
Model of Concurrency", TCS 1992) refines the two-line guarded multiset rewriting
law `Step` by the same soundness and completeness proof once its single-step
matching, check-region, and template-instantiation operations agree with the
unfolded term layer `L`.
-/

namespace SharedStoreRefinement

universe uS uR

/-- Split a multiset whose image under `f` equals `a + b` into two sub-multisets
mapping to `a` and `b`. -/
theorem map_eq_add {α β : Type*} (f : α → β) :
    ∀ (a : Multiset β) (s : Multiset α) (b : Multiset β), s.map f = a + b →
      ∃ s₁ s₂, s = s₁ + s₂ ∧ s₁.map f = a ∧ s₂.map f = b := by
  classical
  intro a
  induction a using Multiset.induction_on with
  | empty => intro s b h; exact ⟨0, s, by simp, by simp, by simpa using h⟩
  | cons x a ih =>
      intro s b h
      have mem : x ∈ s.map f := by rw [h]; simp
      obtain ⟨y, ys, rfl⟩ := Multiset.mem_map.mp mem
      have split : s = y ::ₘ s.erase y := (Multiset.cons_erase ys).symm
      rw [split, Multiset.map_cons, Multiset.cons_add] at h
      obtain ⟨s₁, s₂, e, h₁, h₂⟩ := ih (s.erase y) b (Multiset.cons_inj_right _ |>.mp h)
      refine ⟨y ::ₘ s₁, s₂, ?_, by simp [h₁], h₂⟩
      rw [split, e, Multiset.cons_add]

/-- Lift a list ordering of `m.map f` back to a list of elements of `m`. -/
theorem exists_list_of_map {α β : Type*} (f : α → β) :
    ∀ (ts : List β) (m : Multiset α), m.map f = (ts : Multiset β) →
      ∃ l : List α, (l : Multiset α) = m ∧ l.map f = ts := by
  classical
  intro ts
  induction ts with
  | nil => intro m h; simp at h; exact ⟨[], by simp [h], rfl⟩
  | cons t ts ih =>
      intro m h
      have mem : t ∈ m.map f := by rw [h]; simp
      obtain ⟨y, ym, rfl⟩ := Multiset.mem_map.mp mem
      have split : m = y ::ₘ m.erase y := (Multiset.cons_erase ym).symm
      rw [split, Multiset.map_cons, ← Multiset.cons_coe] at h
      obtain ⟨l, hl, hmap⟩ := ih (m.erase y) (Multiset.cons_inj_right _ |>.mp h)
      refine ⟨y :: l, ?_, by simp [hmap]⟩
      rw [← Multiset.cons_coe, hl, ← split]

/-- Split `List.Forall₂ R (a ++ b) (c ++ d)` along equal prefix lengths. -/
theorem forall₂_split {α β : Type*} {R : α → β → Prop} :
    ∀ {a b : List α} {c d : List β}, List.Forall₂ R (a ++ b) (c ++ d) → a.length = c.length →
      List.Forall₂ R a c ∧ List.Forall₂ R b d
  | [], _, [], _, h, _ => ⟨.nil, h⟩
  | [], _, _ :: _, _, _, len => by simp at len
  | _ :: _, _, [], _, _, len => by simp at len
  | _ :: _, _, _ :: _, _, .cons head tail, len => by
      obtain ⟨first, second⟩ := forall₂_split tail (by simpa using len)
      exact ⟨.cons head first, second⟩

/-- Read a substitution of store references as a substitution of unfolded terms. -/
def unfoldSubst {V : Type uV} {T : Type uT} {St : Type uS} {Ref : Type uR}
    (unfold : St → Ref → T) (st : St) (σ : Subst V Ref) : Subst V T :=
  fun v => (σ v).map (unfold st)

/-- Match a list of patterns against a list of terms, one after another. -/
def matchListTWith {V : Type uV} {T : Type uT} {P : Type uP}
    (matchOne : P → Subst V T → T → Option (Subst V T)) :
    List P → Subst V T → List T → Option (Subst V T)
  | [], σ, [] => some σ
  | p :: ps, σ, t :: ts => (matchOne p σ t).bind fun σ' => matchListTWith matchOne ps σ' ts
  | [], _, _ :: _ => none
  | _ :: _, _, [] => none

/-- Matching a list with `matchOne` agrees with `StepChain L` whenever `matchOne`
agrees with single-step `L.Step`. -/
theorem matchListTWith_iff_chain {V : Type uV} {T : Type uT} {P : Type uP}
    (L : TermLayer V T P) (matchOne : P → Subst V T → T → Option (Subst V T))
    (hOne : ∀ p σ τ t, matchOne p σ t = some τ ↔ L.Step σ p t τ) :
    ∀ (ps : List P) (σ υ : Subst V T) (ts : List T),
      matchListTWith matchOne ps σ ts = some υ ↔ StepChain L σ ps ts υ
  | [], σ, υ, [] => by
      simp only [matchListTWith, Option.some.injEq]
      exact ⟨by rintro rfl; exact .nil σ, fun chain => by cases chain; rfl⟩
  | [], _, _, _ :: _ => by simp only [matchListTWith, reduceCtorEq, false_iff]; intro c; cases c
  | _ :: _, _, _, [] => by simp only [matchListTWith, reduceCtorEq, false_iff]; intro c; cases c
  | p :: ps, σ, υ, t :: ts => by
      simp only [matchListTWith]
      constructor
      · intro h
        cases hm : matchOne p σ t with
        | none => rw [hm] at h; cases h
        | some τ =>
            rw [hm, Option.bind_some] at h
            exact .cons ((hOne p σ τ t).mp hm)
              ((matchListTWith_iff_chain L matchOne hOne ps τ υ ts).mp h)
      · intro chain
        cases chain with
        | cons step rest =>
            rw [(hOne p σ _ t).mpr step, Option.bind_some]
            exact (matchListTWith_iff_chain L matchOne hOne ps _ υ ts).mpr rest

/-- Generic check-region transport from a reference matcher whose result option
maps via `unfoldSubst` to a sound & complete single-pattern matcher. -/
theorem matchesIn_of_refMatch {V : Type uV} {T : Type uT} {P : Type uP}
    {St : Type uS} {Ref : Type uR}
    (L : TermLayer V T P) (m : Matcher V T P) (hmSound : m.Sound L) (hmComp : m.Complete L)
    (unfold : St → Ref → T) (matchOneT : P → Subst V T → T → Option (Subst V T))
    (hmEq : ∀ q σ t, m q σ t = (matchOneT q σ t).toList)
    (st : St) (σ : Subst V Ref) (q : P) (bag : Multiset Ref)
    (refMatch : Ref → Option (Subst V Ref))
    (hSpec : ∀ x ∈ bag, ∃ f : Subst V Ref → Subst V T,
      (refMatch x).map f = matchOneT q (unfoldSubst unfold st σ) (unfold st x)) :
    (bag.filter fun x => (refMatch x).isSome).map (unfold st) =
      matchesIn L (unfoldSubst unfold st σ) q (bag.map (unfold st)) := by
  rw [matchesIn, Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro x mem
  obtain ⟨f, eq⟩ := hSpec x mem
  simp only [Function.comp, semRegion_eq_true]
  rw [← Matcher.region_eq_true_iff hmSound hmComp, Matcher.region_eq_true_iff_exists, hmEq]
  simp only [Option.mem_toList]
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    rw [hτ, Option.map_some] at eq
    exact ⟨_, eq.symm⟩
  · rintro ⟨τ, hτ⟩
    cases e : refMatch x with
    | none => rw [e, Option.map_none, hτ] at eq; cases eq
    | some _ => rfl

/-- Build a list of templates in a monotonic store by iterating a single-template
builder `instOne`. -/
def instListWith {V : Type uV} {P : Type uP} {St : Type uS} {Ref : Type uR}
    (instOne : P → St → Subst V Ref → St × Option Ref) :
    List P → St → Subst V Ref → St × Option (List Ref)
  | [], st, _ => (st, some [])
  | p :: ps, st, σ =>
      match instOne p st σ with
      | (st₁, some r) =>
          match instListWith instOne ps st₁ σ with
          | (st₂, some rs) => (st₂, some (r :: rs))
          | (st₂, none) => (st₂, none)
      | (st₁, none) => (st₁, none)

/-- Generic specification for `instListWith`: if `instOne` grows the store
monotonically, preserves canonicality, produces valid references, and agrees
with `L.inst`, then `instListWith instOne` agrees with `instTemplate L`. -/
theorem instListWith_spec {V : Type uV} {T : Type uT} {P : Type uP}
    {St : Type uS} {Ref : Type uR}
    (L : TermLayer V T P)
    (Grow : St → St → Prop) (grow_refl : ∀ st, Grow st st)
    (grow_trans : ∀ {a b c}, Grow a b → Grow b c → Grow a c)
    (Canon : St → Prop) (ValidRef : St → Ref → Prop) (ValidSubst : St → Subst V Ref → Prop)
    (unfold : St → Ref → T)
    (validRef_grow : ∀ {a b r}, Canon a → Grow a b → ValidRef a r → ValidRef b r)
    (validSubst_grow : ∀ {a b σ}, Canon a → Grow a b → ValidSubst a σ → ValidSubst b σ)
    (unfold_grow : ∀ {a b r}, Canon a → Grow a b → ValidRef a r → unfold b r = unfold a r)
    (unfoldSubst_grow : ∀ {a b σ}, Canon a → Grow a b → ValidSubst a σ →
      unfoldSubst unfold b σ = unfoldSubst unfold a σ)
    (instOne : P → St → Subst V Ref → St × Option Ref)
    (instOne_spec : ∀ p st σ, Canon st → ValidSubst st σ →
      Grow st (instOne p st σ).1 ∧ Canon (instOne p st σ).1 ∧
      (∀ r, (instOne p st σ).2 = some r → ValidRef (instOne p st σ).1 r) ∧
      (instOne p st σ).2.map (unfold (instOne p st σ).1) = L.inst (unfoldSubst unfold st σ) p) :
    ∀ (ps : List P) (st : St) (σ : Subst V Ref),
      Canon st → ValidSubst st σ →
      Grow st (instListWith instOne ps st σ).1 ∧ Canon (instListWith instOne ps st σ).1 ∧
      (∀ rs, (instListWith instOne ps st σ).2 = some rs →
        ∀ r ∈ rs, ValidRef (instListWith instOne ps st σ).1 r) ∧
      (instListWith instOne ps st σ).2.map (List.map (unfold (instListWith instOne ps st σ).1)) =
        instTemplate L (unfoldSubst unfold st σ) ps
  | [], st, _, canon, _ =>
      ⟨grow_refl st, canon, fun rs h => by simp only [instListWith, Option.some.injEq] at h; subst h; simp,
        by simp [instListWith, instTemplate]⟩
  | p :: ps, st, σ, canon, hσ => by
      obtain ⟨grow₁, canon₁, cr₁, eq₁⟩ := instOne_spec p st σ canon hσ
      have instCons : instTemplate L (unfoldSubst unfold st σ) (p :: ps) =
          (L.inst (unfoldSubst unfold st σ) p).bind fun t =>
            (instTemplate L (unfoldSubst unfold st σ) ps).map (t :: ·) := by
        simp only [instTemplate, List.mapM_cons]
        cases h₁ : L.inst (unfoldSubst unfold st σ) p <;>
          cases h₂ : List.mapM (fun q => L.inst (unfoldSubst unfold st σ) q) ps <;> simp
      have unfoldL : instListWith instOne (p :: ps) st σ =
          (match instOne p st σ with
            | (st₁, some r) => match instListWith instOne ps st₁ σ with
                | (st₂, some rs) => (st₂, some (r :: rs))
                | (st₂, none) => (st₂, none)
            | (st₁, none) => (st₁, none)) := by
        simp only [instListWith]
      rw [unfoldL, instCons]
      generalize instOne p st σ = res₁ at grow₁ canon₁ cr₁ eq₁ ⊢
      obtain ⟨st₁, res₁⟩ := res₁
      dsimp only at grow₁ canon₁ cr₁ eq₁ ⊢
      cases res₁ with
      | none =>
          dsimp only; simp only [Option.map_none] at eq₁; rw [← eq₁]
          exact ⟨grow₁, canon₁, fun rs h => (by cases h), rfl⟩
      | some r =>
          dsimp only; simp only [Option.map_some] at eq₁; rw [← eq₁, Option.bind_some]
          have hσ₁ := validSubst_grow canon grow₁ hσ
          obtain ⟨grow₂, canon₂, kids₂, eq₂⟩ :=
            instListWith_spec L Grow grow_refl grow_trans Canon ValidRef ValidSubst unfold
              validRef_grow validSubst_grow unfold_grow unfoldSubst_grow instOne instOne_spec
              ps st₁ σ canon₁ hσ₁
          rw [unfoldSubst_grow canon grow₁ hσ] at eq₂
          generalize instListWith instOne ps st₁ σ = res₂ at grow₂ canon₂ kids₂ eq₂ ⊢
          obtain ⟨st₂, res₂⟩ := res₂
          dsimp only at grow₂ canon₂ kids₂ eq₂ ⊢
          cases res₂ with
          | none =>
              dsimp only; simp only [Option.map_none] at eq₂; rw [← eq₂]
              exact ⟨grow_trans grow₁ grow₂, canon₂, fun rs h => (by cases h), rfl⟩
          | some rs =>
              dsimp only; simp only [Option.map_some] at eq₂
              refine ⟨grow_trans grow₁ grow₂, canon₂, fun rs' h => ?_, ?_⟩
              · simp only [Option.some.injEq] at h; subst h
                intro x m
                rcases List.mem_cons.mp m with hx | m
                · rw [hx]; exact validRef_grow canon₁ grow₂ (cr₁ r rfl)
                · exact kids₂ rs rfl x m
              · rw [← eq₂]; simp [unfold_grow canon₁ grow₂ (cr₁ r rfl)]

/-- Abstract contract for a monotonic canonical reference store whose matching,
check-filtering, and template-instantiation operations refine `Step L`. -/
structure RefStoreSpec {V : Type uV} {T : Type uT} {P : Type uP} [DecidableEq V]
    (L : TermLayer V T P) (St : Type uS) (Ref : Type uR) where
  Grow : St → St → Prop
  grow_trans : ∀ {a b c}, Grow a b → Grow b c → Grow a c
  Canon : St → Prop
  ValidRef : St → Ref → Prop
  ValidSubst : St → Subst V Ref → Prop
  unfold : St → Ref → T
  defaultRef : Ref
  validRef_grow : ∀ {a b r}, Canon a → Grow a b → ValidRef a r → ValidRef b r
  unfold_grow : ∀ {a b r}, Canon a → Grow a b → ValidRef a r → unfold b r = unfold a r
  matchListR : List P → St → Subst V Ref → List Ref → St × Option (Subst V Ref)
  checkMatch : P → St → Subst V Ref → Ref → Bool
  instListR : List P → St → Subst V Ref → St × Option (List Ref)
  RuleOK : Rule V T P → Prop
  matchListR_spec : ∀ (r : Rule V T P), RuleOK r → ∀ (st : St) (rs : List Ref),
    Canon st → (∀ x ∈ rs, ValidRef st x) →
    let res := matchListR (r.take ++ r.read) st (fun _ => none) rs
    Grow st res.1 ∧ Canon res.1 ∧
    (∀ σ, res.2 = some σ → ValidSubst res.1 σ) ∧
    (∀ σ, res.2 = some σ →
      StepChain L (fun _ => none) (r.take ++ r.read) (rs.map (unfold st))
        (unfoldSubst unfold res.1 σ)) ∧
    (∀ σT, StepChain L (fun _ => none) (r.take ++ r.read) (rs.map (unfold st)) σT →
      ∃ σ, res.2 = some σ ∧ unfoldSubst unfold res.1 σ = σT)
  checkMatch_spec : ∀ (r : Rule V T P), RuleOK r → ∀ c ∈ r.checks,
    ∀ (st : St) (σ : Subst V Ref) (bag : Multiset Ref),
      Canon st → ValidSubst st σ → (∀ x ∈ bag, ValidRef st x) →
      (bag.filter fun x => checkMatch c.pattern st σ x).map (unfold st) =
        matchesIn L (unfoldSubst unfold st σ) c.pattern (bag.map (unfold st))
  instListR_spec : ∀ (ps : List P) (st : St) (σ : Subst V Ref),
    Canon st → ValidSubst st σ →
    let res := instListR ps st σ
    Grow st res.1 ∧ Canon res.1 ∧
    (∀ madeR, res.2 = some madeR → ∀ x ∈ madeR, ValidRef res.1 x) ∧
    res.2.map (List.map (unfold res.1)) = instTemplate L (unfoldSubst unfold st σ) ps

namespace RefStoreSpec

variable {V : Type uV} {T : Type uT} {P : Type uP} [DecidableEq V]
variable {L : TermLayer V T P} {St : Type uS} {Ref : Type uR}

/-- Unfold a bag of store references to its multiset of terms. -/
def trees (S : RefStoreSpec L St Ref) (st : St) (bag : Multiset Ref) : Multiset T :=
  bag.map (S.unfold st)

theorem trees_grow (S : RefStoreSpec L St Ref) {a b : St} (ca : S.Canon a) (g : S.Grow a b)
    {bag : Multiset Ref} (hb : ∀ x ∈ bag, S.ValidRef a x) :
    S.trees b bag = S.trees a bag :=
  Multiset.map_congr rfl fun x m => S.unfold_grow ca g (hb x m)

/-- Store-backed step induced by `S`. -/
def SharedStep (S : RefStoreSpec L St Ref) (r : Rule V T P)
    (st : St) (bag : Multiset Ref) (st' : St) (bag' : Multiset Ref) : Prop :=
  ∃ (st₁ : St) (σ : Subst V Ref) (rest keptR : Multiset Ref) (takenR readR madeR : List Ref),
    takenR.length = r.take.length ∧ bag = rest + takenR + keptR ∧
    keptR ≤ (readR : Multiset Ref) ∧ (∀ x ∈ readR, x ∈ keptR) ∧
    S.matchListR (r.take ++ r.read) st (fun _ => none) (takenR ++ readR) = (st₁, some σ) ∧
    (∀ c ∈ r.checks, c.holds (unfoldSubst S.unfold st₁ σ)
      ((bag.filter fun x => S.checkMatch c.pattern st₁ σ x).map (S.unfold st₁))) ∧
    S.instListR r.produce st₁ σ = (st', some madeR) ∧
    bag' = rest + keptR + madeR

/-- **Soundness of store-backed guarded multiset rewriting**: every shared step
grows the store monotonically, preserves canonicality and reference validity,
and unfolds to a `Step L` on terms. -/
theorem sharedStep_sound (S : RefStoreSpec L St Ref) {r : Rule V T P} (hRule : S.RuleOK r)
    {st st' : St} {bag bag' : Multiset Ref}
    (canon : S.Canon st) (hbag : ∀ x ∈ bag, S.ValidRef st x)
    (step : S.SharedStep r st bag st' bag') :
    S.Grow st st' ∧ S.Canon st' ∧ (∀ x ∈ bag', S.ValidRef st' x) ∧
      Step L r (S.trees st bag) (S.trees st' bag') := by
  obtain ⟨st₁, σ, rest, keptR, takenR, readR, madeR, lenT, hbagEq, keptLe, readIn,
    hmatch, hchecks, hinst, rfl⟩ := step
  have inRest : ∀ x ∈ rest, S.ValidRef st x := fun x m => hbag x (by rw [hbagEq]; simp [m])
  have inKept : ∀ x ∈ keptR, S.ValidRef st x := fun x m => hbag x (by rw [hbagEq]; simp [m])
  have inBag : ∀ x ∈ takenR ++ readR, S.ValidRef st x := fun x m => by
    rcases List.mem_append.mp m with m | m
    · exact hbag x (by rw [hbagEq]; simp [m])
    · exact inKept x (readIn x m)
  obtain ⟨grow₁, canon₁, hres₁, hchain₁, -⟩ :=
    S.matchListR_spec r hRule st (takenR ++ readR) canon inBag
  rw [hmatch] at grow₁ canon₁ hres₁ hchain₁
  dsimp only at grow₁ canon₁ hres₁ hchain₁
  have hσ : S.ValidSubst st₁ σ := hres₁ σ rfl
  obtain ⟨grow₂, canon₂, kids₂, eq₂⟩ := S.instListR_spec r.produce st₁ σ canon₁ hσ
  rw [hinst] at grow₂ canon₂ kids₂ eq₂
  dsimp only at grow₂ canon₂ kids₂ eq₂
  simp only [Option.map_some] at eq₂
  obtain ⟨only, solves⟩ := (stepChain_empty_iff L _ _ _).mp (hchain₁ σ rfl)
  rw [List.map_append] at solves
  obtain ⟨solves₁, solves₂⟩ := forall₂_split solves (by simp [lenT])
  have grow := S.grow_trans grow₁ grow₂
  refine ⟨grow, canon₂, ?_, ?_⟩
  · intro x m
    simp only [Multiset.mem_add, Multiset.mem_coe] at m
    rcases m with (m | m) | m
    · exact S.validRef_grow canon grow (inRest x m)
    · exact S.validRef_grow canon grow (inKept x m)
    · exact kids₂ madeR rfl x m
  · refine ⟨unfoldSubst S.unfold st₁ σ, S.trees st rest,
      ((takenR.map (S.unfold st) : List _) : Multiset _),
      keptR.map (S.unfold st), madeR.map (S.unfold st'), only, ⟨_, solves₁, rfl⟩,
      ⟨_, solves₂, ?_, ?_⟩, ?_, ?_, eq₂.symm, ?_⟩
    · rw [← Multiset.map_coe]; exact Multiset.map_le_map keptLe
    · intro t m; obtain ⟨x, xm, rfl⟩ := List.mem_map.mp m
      exact Multiset.mem_map_of_mem _ (readIn x xm)
    · simp [trees, hbagEq, Multiset.map_add]
    · intro c mem
      have h := hchecks c mem
      have hbag₁ : ∀ x ∈ bag, S.ValidRef st₁ x := fun x m => S.validRef_grow canon grow₁ (hbag x m)
      have e : bag.map (S.unfold st₁) = S.trees st bag := S.trees_grow canon grow₁ hbag
      rw [S.checkMatch_spec r hRule c mem st₁ σ bag canon₁ hσ hbag₁, e] at h
      exact h
    · simp only [trees, Multiset.map_add, Multiset.map_coe]
      congr 2
      · exact Multiset.map_congr rfl fun x m => S.unfold_grow canon grow (inRest x m)
      · exact Multiset.map_congr rfl fun x m => S.unfold_grow canon grow (inKept x m)

/-- **Completeness of store-backed guarded multiset rewriting**: every `Step L`
on unfolded terms is realized by a store-backed shared step. -/
theorem sharedStep_complete (S : RefStoreSpec L St Ref) {r : Rule V T P} (hRule : S.RuleOK r)
    {st : St} {bag : Multiset Ref}
    (canon : S.Canon st) (hbag : ∀ x ∈ bag, S.ValidRef st x)
    {M' : Multiset T} (step : Step L r (S.trees st bag) M') :
    ∃ st' bag', S.SharedStep r st bag st' bag' ∧ S.trees st' bag' = M' := by
  classical
  obtain ⟨σT, frameT, _, kept, made, only, ⟨ts₁, solves₁, rfl⟩, ⟨ts₂, solves₂, keptLe, support⟩,
    hM, holds, inst, rfl⟩ := step
  obtain ⟨s₁, keptS, e₁, h₁, h₂⟩ := map_eq_add (S.unfold st) _ bag _ hM
  obtain ⟨rest, s₃, e₂, h₃, h₄⟩ := map_eq_add (S.unfold st) _ s₁ _ h₁
  obtain ⟨takenR, ht, hmapT⟩ := exists_list_of_map (S.unfold st) ts₁ s₃ h₄
  obtain ⟨extra, hts⟩ := Multiset.le_iff_exists_add.mp keptLe
  have extraKept : ∀ t ∈ extra, t ∈ kept := fun t m =>
    support t (by rw [← Multiset.mem_coe, hts]; exact Multiset.mem_add.mpr (Or.inr m))
  let pick : T → Ref := fun t =>
    if h : ∃ x ∈ keptS, S.unfold st x = t then h.choose else S.defaultRef
  have pick_spec : ∀ t ∈ kept, pick t ∈ keptS ∧ S.unfold st (pick t) = t := by
    intro t m
    have h : ∃ x ∈ keptS, S.unfold st x = t := by rw [← h₂] at m; exact Multiset.mem_map.mp m
    simp only [pick, dite_eq_left h]; exact h.choose_spec
  have mapX : (keptS + extra.map pick).map (S.unfold st) = (ts₂ : Multiset T) := by
    rw [Multiset.map_add, h₂, Multiset.map_map, hts]
    congr 1
    conv_rhs => rw [← Multiset.map_id extra]
    exact Multiset.map_congr rfl fun t m => (pick_spec t (extraKept t m)).2
  obtain ⟨readR, hr, hmapR⟩ := exists_list_of_map (S.unfold st) ts₂ _ mapX
  have keptLeR : keptS ≤ (readR : Multiset Ref) := by rw [hr]; exact Multiset.le_add_right _ _
  have readIn : ∀ x ∈ readR, x ∈ keptS := by
    intro x m
    rw [← Multiset.mem_coe, hr] at m
    rcases Multiset.mem_add.mp m with m | m
    · exact m
    · obtain ⟨t, tm, rfl⟩ := Multiset.mem_map.mp m
      exact (pick_spec t (extraKept t tm)).1
  have hbagEq : bag = rest + takenR + keptS := by rw [e₁, e₂, ht]
  have inRest : ∀ x ∈ rest, S.ValidRef st x := fun x m => hbag x (by rw [hbagEq]; simp [m])
  have inKept : ∀ x ∈ keptS, S.ValidRef st x := fun x m => hbag x (by rw [hbagEq]; simp [m])
  have inBag : ∀ x ∈ takenR ++ readR, S.ValidRef st x := fun x m => by
    rcases List.mem_append.mp m with m | m
    · exact hbag x (by rw [hbagEq]; simp [m])
    · exact inKept x (readIn x m)
  obtain ⟨grow₁, canon₁, hres₁, -, hcomp₁⟩ :=
    S.matchListR_spec r hRule st (takenR ++ readR) canon inBag
  have hchain : StepChain L (fun _ => none) (r.take ++ r.read)
      ((takenR ++ readR).map (S.unfold st)) σT := by
    rw [List.map_append, hmapT, hmapR]
    exact (stepChain_empty_iff L _ _ _).mpr ⟨only, List.rel_append solves₁ solves₂⟩
  obtain ⟨σ, hσeq, hσT⟩ := hcomp₁ σT hchain
  generalize hres : S.matchListR (r.take ++ r.read) st (fun _ => none) (takenR ++ readR) = res at grow₁ canon₁ hres₁ hσeq hσT
  obtain ⟨st₁, res⟩ := res
  dsimp only at grow₁ canon₁ hres₁ hσeq hσT
  subst hσeq
  have hσ : S.ValidSubst st₁ σ := hres₁ σ rfl
  obtain ⟨grow₂, canon₂, kids₂, eq₂⟩ := S.instListR_spec r.produce st₁ σ canon₁ hσ
  rw [hσT, inst] at eq₂
  generalize hinst : S.instListR r.produce st₁ σ = res₂ at grow₂ canon₂ kids₂ eq₂
  obtain ⟨st', res₂⟩ := res₂
  dsimp only at grow₂ canon₂ kids₂ eq₂
  cases res₂ with
  | none => simp at eq₂
  | some madeR =>
      simp only [Option.map_some, Option.some.injEq] at eq₂
      have grow := S.grow_trans grow₁ grow₂
      refine ⟨st', rest + keptS + madeR, ⟨st₁, σ, rest, keptS, takenR, readR, madeR, ?_, hbagEq,
        keptLeR, readIn, hres, ?_, hinst, rfl⟩, ?_⟩
      · rw [← List.length_map (S.unfold st), hmapT]; exact solves₁.length_eq.symm
      · intro c mem
        have hbag₁ : ∀ x ∈ bag, S.ValidRef st₁ x := fun x m => S.validRef_grow canon grow₁ (hbag x m)
        have e : bag.map (S.unfold st₁) = S.trees st bag := S.trees_grow canon grow₁ hbag
        rw [S.checkMatch_spec r hRule c mem st₁ σ bag canon₁ hσ hbag₁, hσT, e]
        exact holds c mem
      · simp only [trees, Multiset.map_add, Multiset.map_coe, eq₂]
        rw [← h₃, ← h₂]
        congr 2
        · exact Multiset.map_congr rfl fun x m => S.unfold_grow canon grow (inRest x m)
        · exact Multiset.map_congr rfl fun x m => S.unfold_grow canon grow (inKept x m)

end RefStoreSpec

end SharedStoreRefinement

end Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
