module

public import Mettapedia.GSLT.Contracts.ReadWindowCuts
public import Mettapedia.Machines.ValidatedCommit
public import Mettapedia.Languages.MeTTa.Relay.SelectiveReproof

/-!
# One observation across several changing Spaces

A search first selects a witness. Admission may inspect further facts
about the destination and the selected witness. A miss does not consult
the destination. On success the question is stronger than existence of
a consistent earlier view: the reads must hold at publication.

A version can cover a whole Space, a single posting or a program. This
also gives a sufficient test for the selective proof construction.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.JointReview

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ValidatedCommit (Writes commit commit_of_agrees write)
open Mettapedia.GSLT.Contracts.ReadWindowCuts

variable {K V A E R : Type} {steps : Nat}

abbrev Evidence (K V E : Type) := Except E (Writes K V)

def question (select : Program K V (Option A)) (admit : A → Program K V (Evidence K V E)) :
    Program K V (Option (Evidence K V E)) :=
  bind select fun
    | none => .pure none
    | some a => map some (admit a)

abbrev Transcript (steps : Nat) (K : Type) := List (K × Window (Cut steps))

/-- The selected witness determines which further questions are asked.
A refusal keeps its own reads and never becomes a miss. -/
inductive Trial (view : Cut steps → K → V) (select : Program K V (Option A))
    (admit : A → Program K V (Evidence K V E)) :
    Transcript steps K → Option (Evidence K V E) → Prop where
  | miss {xs} (first : Captured view select xs none) : Trial view select admit xs none
  | found {xs ys a answer}
      (first : Captured view select xs (some a))
      (last : Captured view (admit a) ys answer) :
      Trial view select admit (xs ++ ys) (some answer)

variable {view : Cut steps → K → V} {select : Program K V (Option A)}
    {admit : A → Program K V (Evidence K V E)}
    {xs : Transcript steps K} {answer : Option (Evidence K V E)}

theorem exact_at (trial : Trial view select admit xs answer) (s : K → V) :
    run s (question select admit) = ⟨answer, recordedReads view xs⟩ ↔
      Agrees s (recordedReads view xs) := by
  constructor
  · intro same
    have read := run_agrees s (question select admit)
    rw [same] at read
    exact read
  · intro holds
    cases trial with
    | miss first =>
      simp [question, run_bind, first.replay_of_agrees s holds, run]
    | @found before after a reply first last =>
      have split : recordedReads view (before ++ after) =
          recordedReads view before ++ recordedReads view after := List.map_append
      rw [split, agrees_append] at holds
      rw [split, question, run_bind]
      simp only [first.replay_of_agrees s holds.1, run_map, last.replay_of_agrees s holds.2]

variable {footprint : K → Set R} {stamp : Cut steps → R → Nat}

def stable (footprint : K → Set R) (stamp : Cut steps → R → Nat) (xs : Transcript steps K) :=
  ∀ r ∈ xs, Set.EqOn (stamp r.2.start) (stamp r.2.finish) (footprint r.1)

/-- Negative publication requires a common cut of the reads actually
made. No condition on the destination is needed. -/
theorem miss (rule : Discipline view footprint stamp)
    (first : Captured view select xs none) (checks : stable footprint stamp xs)
    (cross : Window.CrossOrdered (xs.map Prod.snd)) :
    ∃ cut, (∀ r ∈ xs, r.2.Contains cut) ∧
      ∀ issue : A → Program K V (Evidence K V E),
        run (view cut) (question select issue) = ⟨none, recordedReads view xs⟩ := by
  refine ⟨Window.jointStart (xs.map Prod.snd), ?_, fun issue => ?_⟩
  · intro r mem
    exact Window.contains_jointStart cross _ (List.mem_map.mpr ⟨r, mem, rfl⟩)
  · exact (exact_at (.miss first) _).mpr (agrees_at_jointStart rule xs checks cross)

/-- Even when search and admission do not share their sampling time,
the caller can validate the result at one specified cut. -/
theorem at_cut (rule : Discipline view footprint stamp)
    (trial : Trial view select admit xs answer) (checks : stable footprint stamp xs)
    {cut : Cut steps} (held : ∀ r ∈ xs, r.2.Contains cut) :
    run (view cut) (question select admit) = ⟨answer, recordedReads view xs⟩ := by
  apply (exact_at trial _).mpr
  intro r mem
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  exact rule.stable_in_window entry.1 entry.2 (checks entry inside) (held entry inside)

/-- At the write boundary, with the same program, validating the data
includes all inspections of the selected destination. -/
theorem publish [DecidableEq K] [DecidableEq V]
    (rule : Discipline view footprint stamp) {writes : Writes K V}
    (trial : Trial view select admit xs (some (.ok writes))) (checks : stable footprint stamp xs)
    {cut : Cut steps} (held : ∀ r ∈ xs, r.2.Contains cut) :
    (run (view cut) (question select admit)).answer = some (.ok writes) ∧
    commit (view cut) ⟨recordedReads view xs, writes⟩ = some (write (view cut) writes) := by
  have fresh := at_cut rule trial checks held
  exact ⟨congrArg Observation.answer fresh,
    commit_of_agrees _ _ ((exact_at trial _).mp fresh)⟩

section Proofs

open Reproof
variable {N D : Type} [DecidableEq N] [DecidableEq D]
    {theory : Cut steps → Table N D} {keys : N → Set R}
    {old next : Check N D} {names roots : List N} {base : Table N D} {m : Nat}

/-- A conservative alarm suffices for proof revision. Each retained
declaration can consult a different set of external postings. -/
theorem rebuild (rule : Discipline theory keys stamp) {earlier later : Cut steps}
    (le : earlier ≤ later) (before : Positive old names) (after : Positive next names)
    (p : Built old names base m (theory earlier)) (done : Complete names (theory earlier))
    (ord : Earlier (asks old (theory earlier)) names [] names)
    (code : ∀ n ∈ names, n ∉ roots → next n = old n)
    (clean : ∀ n ∈ names, n ∉ roots → ∀ r ∈ (run (theory earlier) (old n)).reads,
      r.1 ∉ names → Set.EqOn (stamp earlier) (stamp later) (keys r.1)) :
    let saved := keep old names (theory earlier) roots
    let seed := overlay saved (theory earlier) (erase (theory later) names)
    let final := resume next names seed names.length
    Reached next names (theory later) seed ∧ final = rounds next names (theory later) names.length ∧
      ∀ n ∈ saved, run final (next n) = run (theory earlier) (old n) := by
  apply selective before after p done ord _ code
  intro n bad
  by_contra outside
  obtain ⟨here, r, mem, ext, mismatch⟩ := (changed_iff n).mp bad
  exact mismatch ((rule.same_of_stamps r.1 le (clean n here outside r mem ext)).symm.trans
    (run_agrees _ _ r mem))

end Proofs

/-- A changed function can leave every data read valid. Guard the
interpretation from which the two phases were taken as well. -/
structure Plan (K V A E : Type) where
  search : Program K V (Option A)
  issue : A → Program K V (Evidence K V E)

theorem publish_current [DecidableEq K] [DecidableEq V]
    {program : Cut steps → Plan K V A E} {watch : Set R}
    (rule : Discipline view footprint stamp)
    (meaning : Discipline (fun t (_ : Unit) => program t) (fun _ => watch) stamp)
    {start cut : Cut steps} (le : start ≤ cut) (same : Set.EqOn (stamp start) (stamp cut) watch)
    {writes : Writes K V}
    (trial : Trial view (program start).search (program start).issue xs (some (.ok writes)))
    (checks : stable footprint stamp xs) (held : ∀ r ∈ xs, r.2.Contains cut) :
    (run (view cut) (question (program cut).search (program cut).issue)).answer =
        some (.ok writes) ∧
    commit (view cut) ⟨recordedReads view xs, writes⟩ = some (write (view cut) writes) := by
  have eq : program start = program cut := meaning.same_of_stamps () le same
  rw [← eq]
  exact publish rule trial checks held

namespace Controls

/-- A single token moves atomically from the right Space to the left. -/
def token (cut : Cut 1) (right : Bool) : Bool :=
  if right then decide (cut = 0) else decide (cut = 1)

def locate : Program Bool Bool (Option Bool) :=
  .read false fun left =>
    if left then .pure (some false)
    else .read true fun right => .pure (if right then some true else none)

def instant (t : Cut 1) : Window (Cut 1) := ⟨t,t,t,le_rfl,le_rfl⟩

def torn : Transcript 1 Bool := [(false, instant 0), (true, instant 1)]

/-- Each observation separately is exact. Putting the two empty
observations together loses the only token. -/
theorem false_miss :
    Captured token locate torn none ∧
    (∀ t, (run (token t) locate).answer ≠ none) ∧
    ¬Window.CrossOrdered (torn.map Prod.snd) := by
  refine ⟨.read _ _ _ (.read _ _ _ (.pure none)), ?_, ?_⟩
  · intro t
    have e := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) t
    rcases e with rfl | rfl <;> decide
  · intro common
    have h := common (instant 1) (by simp [torn]) (instant 0) (by simp [torn])
    exact (by decide : ¬ (1 : Cut 1) ≤ 0) h

/-- A present source chooses a transfer. The receiving Space refuses
to overwrite an existing entry. -/
def selectOne : Program Bool Bool (Option Unit) :=
  .read false fun present => .pure (if present then some () else none)

def receive (_ : Unit) : Program Bool Bool (Evidence Bool Bool Unit) :=
  .read true fun busy =>
    .pure (if busy then .error () else .ok [(false,false),(true,true)])

def before (key : Bool) := !key
def occupied (_ : Bool) := true

theorem destination_matters :
    run before selectOne = run occupied selectOne ∧
    (run before (question selectOne receive)).answer = some (.ok [(false,false),(true,true)]) ∧
    (run occupied (question selectOne receive)).answer = some (.error ()) ∧
    commit occupied ⟨(run before (question selectOne receive)).reads, [(false,false),(true,true)]⟩ =
      none := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold commit
  simp [checkReads, question, run_bind, selectOne, receive, run_map, run, before, occupied]

theorem method_matters :
    let refuse := fun (_ : Unit) => Program.pure (Except.error () : Evidence Bool Bool Unit)
    Agrees before (run before (question selectOne receive)).reads ∧
      (run before (question selectOne receive)).answer ≠
        (run before (question selectOne refuse)).answer := by
  exact ⟨run_agrees _ _, by intro h; cases h⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.JointReview
