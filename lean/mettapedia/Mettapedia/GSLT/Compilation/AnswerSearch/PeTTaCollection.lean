module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaFirst
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingCollectionCopies

/-!
# Collection in the PeTTa streaming machine

The producer runs with the collector's key already reserved. Every packet
it would return at its root instead updates that particular collection
marker, even while other delimiters occur in the pending alternatives.
Closing the marker copies the packets in order using the reached supply.
Only the final handoff makes one answer visible outside the collection.

There are two observations. The raw one retains the world and substitution
and all the copy identities. A second one observes the bag of resolved
answers modulo independent variable renamings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaCollection

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)

variable {p : Program} {s t : State} {env : Subst} {key : Nat} {e : Atom} {w : World}

/-- An isolated evaluation, starting in a supplied lexical environment. -/
def entry (w : World) (env : Subst) (e : Atom) (key : Nat) : State :=
  ⟨w, [.execute ⟨.evaluate env (.expression [.symbol "collapse", e]), []⟩], [], key⟩

/-- Move a producer's answers, in order, from its root into the collector. -/
def collecting (env : Subst) (key : Nat) (s : State) : State :=
  plug [.collection key] [.collect key env [] s.answers] [] s

def packet (env : Subst) (s : State) : Answer :=
  ⟨.expression (Unifying.copies s.world.uses s.answers), env⟩

def close (env : Subst) (s : State) : State :=
  ⟨{s.world with uses := s.world.uses + s.answers.length}, [], [packet env s], s.nextBoundary⟩

/-- The key is reserved before the producer starts. No transition of
the producer can create a conflicting marker. -/
structure Inside (key : Nat) (s : State) : Prop where
  valid : Regions.WellFormed s
  allocated : key < s.nextBoundary
  absent : ∀ b ∈ Regions.markers s.agenda, b.key ≠ key

theorem initial (w : World) (env : Subst) (e : Atom) (key : Nat) :
    Inside key (producer w env e key) :=
  ⟨PeTTaFirst.producer_good .., Nat.lt_succ_self _,
    by simp [producer, firstBody, Regions.markers, List.filterMap_cons, Regions.boundary]⟩

theorem Inside.advance (h : Inside key s) (p : Program) (n : Nat) :
    Inside key (Streaming.advance p n s) := by
  have reached := advance_reachable p n s
  exact ⟨Regions.path_wellFormed reached h.valid, h.allocated.trans_le (path_boundary_mono reached),
    Regions.path_no_reissue reached h.allocated h.absent⟩

private theorem bank_change (env : Subst) (pending : List Job) (a : Answer) (xs : List Answer)
    (apart : ∀ b ∈ Regions.markers pending, b.key ≠ key) :
    List.FirstSelection.Change (collectionChange key a)
      (pending.map (job [.collection key]) ++ [.collect key env [] xs])
      (pending.map (job [.collection key]) ++ [.collect key env [] (xs ++ [a])]) := by
  induction pending with
  | nil => exact .here (by simp [collectionChange])
  | cons j rest ih =>
    have miss : collectionChange key a (job [.collection key] j) = none := by
      cases j with
      | execute | first | handler => rfl
      | collect other bindings caller bank =>
        have different : other ≠ key :=
          apart (.collection other caller) (Regions.marker_mem_of_job List.mem_cons_self rfl)
        simp [job, collectionChange, different]
    apply List.FirstSelection.Change.skip miss
    apply ih
    intro b hb
    obtain ⟨item, inside, marker⟩ := List.mem_filterMap.mp hb
    exact apart b (Regions.marker_mem_of_job (List.mem_cons_of_mem _ inside) marker)

private theorem deliver {a : Answer} {more : List Answer} {older : List Job}
    (env : Subst) (h : Inside key s)
    (head : s.agenda = .execute ⟨.returned (a :: more), []⟩ :: older) :
    Transition p (collecting env key s)
      (collecting env key {s with agenda := laterAnswers more [] older, answers := s.answers ++ [a]}) := by
  have apart : ∀ b ∈ Regions.markers (laterAnswers more [] older), b.key ≠ key := by
    rw [Regions.markers_later_answers]
    simpa [head, Regions.markers, List.filterMap_cons, Regions.boundary] using h.absent
  have change := bank_change env _ a s.answers apart
  rw [later_answers] at change
  have placed : (collecting env key s).agenda =
      .execute ⟨.returned (a :: more), [.collection key]⟩ ::
        (older.map (job [.collection key]) ++ [.collect key env [] s.answers]) := by
    simp [collecting, plug, head, job, task]
  exact .answer placed (.collection change)

/-- Placing a caller on silent jobs leaves the bank intact. The only other
possibility is a root packet, which is deposited once at the saved marker. -/
theorem transition (env : Subst) (h : Inside key s) (move : Transition p s t) :
    Transition p (collecting env key s) (collecting env key t) := by
  cases root : rootPacket s with
  | none =>
    have quiet := PeTTaFirst.quiet_answers move root
    unfold collecting
    rw [quiet]
    exact transition_plug move root _ _ _
  | some a =>
    unfold rootPacket at root
    split at root
    · rename_i value more older head
      have taken := move.computed
      simp only [step, head, returnAnswer, Option.some.injEq] at taken
      rw [← taken]
      exact deliver env h head
    · cases root


/-! ## Exact comparison at a finite transition budget -/

private theorem pending_step (p : Program) (env : Subst) (h : Inside key s)
    (pending : s.agenda ≠ []) :
    advance p 1 (collecting env key s) = collecting env key (advance p 1 s) := by
  cases taken : step p s with
  | none =>
    have stuck : step p (collecting env key s) = none :=
      PeTTaFirst.stuck_under_delimiter [.collection key] [.collect key env [] s.answers] []
        rfl h.valid pending taken
    simp [advance, BoundedDeterministicRun.run, taken, stuck]
  | some t =>
    have moved := transition env h ((step_iff_transition ..).mp taken)
    simp [advance, BoundedDeterministicRun.run, taken, moved.computed]

private theorem finished (p : Program) (n : Nat) (done : s.agenda = []) :
    advance p n s = s := by
  cases s with
  | mk w agenda answers next =>
    change agenda = [] at done
    subst agenda
    exact advance_finished ..

private theorem closure (p : Program) (env : Subst) (key : Nat) (done : s.agenda = []) :
    advance p 2 (collecting env key s) = close env s := by
  cases s with
  | mk w agenda answers next =>
    change agenda = [] at done
    subst agenda
    rfl

/-- Two steps downstream of every producer prefix, the collector is
at the same position as if those packets had been deposited directly.
The offset handles the case of early exhaustion. -/
theorem align (p : Program) (env : Subst) (h : Inside key s) (n : Nat) :
    advance p (n+2) (collecting env key s) =
      advance p 2 (collecting env key (advance p n s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases done : s.agenda = []
    · rw [show n+1+2 = 2+(n+1) by omega, advance_add, closure p env key done,
        finished p (n+1) (s := close env s) rfl, finished p (n+1) done, closure p env key done]
    · rw [show n+1+2 = 1+(n+2) by omega, advance_add, pending_step p env h done,
        Nat.add_comm n 1, advance_add p 1 n, ih (h.advance p 1)]

theorem opening (p : Program) (w : World) (env : Subst) (e : Atom) (key : Nat) :
    advance p 1 (entry w env e key) = collecting env key (producer w env e key) := by
  rfl

theorem after_prefix (p : Program) (w : World) (env : Subst) (e : Atom) (key n : Nat) :
    advance p (n+3) (entry w env e key) =
      advance p 2 (collecting env key (advance p n (producer w env e key))) := by
  rw [show n+3 = 1+(n+2) by omega, advance_add, opening, align p env (initial ..)]

private theorem hidden (env : Subst) (key : Nat) (s : State) :
    report (collecting env key s) = .more [] := by
  simp [report, collecting, plug]

private theorem before_delivery (p : Program) (env : Subst) (h : Inside key s) :
    report (advance p 1 (collecting env key s)) = .more [] := by
  by_cases done : s.agenda = []
  · cases s with
    | mk w agenda answers next =>
      change agenda = [] at done
      subst agenda
      rfl
  · rw [pending_step p env h done, hidden]

private theorem hidden_two (p : Program) (env : Subst) (h : Inside key s)
    (pending : s.agenda ≠ []) :
    report (advance p 2 (collecting env key s)) = .more [] := by
  rw [advance_add p 1 1, pending_step p env h pending, before_delivery p env (h.advance p 1)]

/-- Exactly three transitions in addition to the producer budget.
An interrupted or unfinished producer cannot publish the partial bank. -/
theorem pointwise (p : Program) (w : World) (env : Subst) (e : Atom) (key n : Nat) :
    report (advance p (n+3) (entry w env e key)) =
      let s := advance p n (producer w env e key)
      if s.agenda.isEmpty then .done [packet env s] else .more [] := by
  rw [after_prefix]
  have h := (initial w env e key).advance p n
  generalize advance p n (producer w env e key) = s at h ⊢
  by_cases done : s.agenda = []
  · rw [closure p env key done]
    simp [done, report, close]
  · rw [hidden_two p env h done]
    simp [done]

/-- The state after completing the collection is determined by the actual
producer run. Both directions use that same budget and exact packet order. -/
theorem finish_iff (n : Nat) (z : State) :
    Streaming.run p (n+3) (entry w env e key) = .complete z ↔
      ∃ s, Streaming.run p n (producer w env e key) = .complete s ∧ z = close env s := by
  simp only [Streaming.run, after_prefix, PeTTaFirst.observe_complete]
  have h := (initial w env e key).advance p n
  generalize advance p n (producer w env e key) = s at h ⊢
  by_cases done : s.agenda = []
  · rw [closure p env key done]
    simp [done, close, eq_comm (b := z)]
  · have pending : (advance p 2 (collecting env key s)).agenda ≠ [] := by
      intro empty
      have stuck := hidden_two p env h done
      simp [report, empty] at stuck
    simp [pending, done]


/-! ## Exact reports -/

theorem more_iff (xs : List Answer) :
    packets p (entry w env e key) (.more xs) ↔ xs = [] := by
  constructor
  · rintro ⟨i, seen⟩
    match i with
    | 0 | 1 => exact (Report.more.inj seen).symm
    | 2 =>
      rw [advance_add p 1 1, opening, before_delivery p env (initial ..)] at seen
      exact (Report.more.inj seen).symm
    | i+3 =>
      rw [pointwise] at seen
      dsimp only at seen
      split at seen <;> cases seen
      rfl
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem early (i : Nat) (lt : i < 3) (z : State) :
    Streaming.run p i (entry w env e key) ≠ .complete z := by
  intro done
  have seen : report (advance p i (entry w env e key)) = .done z.answers :=
    (PeTTaFirst.done_iff ..).mpr ⟨((PeTTaFirst.observe_complete ..).mp done).1,
      congrArg State.answers ((PeTTaFirst.observe_complete ..).mp done).2⟩
  match i with
  | 0 | 1 => cases seen
  | 2 =>
    rw [advance_add p 1 1, opening, before_delivery p env (initial ..)] at seen
    cases seen
  | _+3 => omega

theorem done_iff (xs : List Answer) :
    packets p (entry w env e key) (.done xs) ↔
      ∃ i s, Streaming.run p i (producer w env e key) = .complete s ∧ xs = [packet env s] := by
  rw [PeTTaFirst.complete_iff]
  constructor
  · rintro ⟨i, z, done, rfl⟩
    by_cases small : i < 3
    · exact (early _ small _ done).elim
    rw [show i = (i-3)+3 by omega, finish_iff] at done
    obtain ⟨s, last, rfl⟩ := done
    exact ⟨_, s, last, rfl⟩
  · rintro ⟨i, s, last, rfl⟩
    exact ⟨i+3, close env s, (finish_iff ..).mpr ⟨s, last, rfl⟩, rfl⟩

/-- Divergence, an interrupted operation and an uncaught fault all prevent
completion, including when a prefix already contains answers. -/
theorem no_completion (no : ∀ ys, ¬ packets p (producer w env e key) (.done ys))
    (xs : List Answer) : ¬ packets p (entry w env e key) (.done xs) := by
  intro observed
  obtain ⟨i, s, done, _⟩ := (done_iff ..).mp observed
  exact no s.answers ((PeTTaFirst.complete_iff ..).mpr ⟨i, s, done, rfl⟩)

/-! ## Readout and bag semantics -/

open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.ScopedString (Before)

def readAnswer (a : Answer) : Atom :=
  VariantReadout.normalize (Unifying.resolve a.bindings a.value)

/-- The observer inspects the resolved result, including the saved caller
substitution. `none` distinguishes malformed data from an empty collection. -/
def readCollection (a : Answer) : Option (Multiset Atom) :=
  match Unifying.resolve a.bindings a.value with
  | .expression xs => some (VariantReadout.each xs : Multiset Atom)
  | _ => none

/-- The caller cannot identify two independently copied occurrences. The
only allocation premise concerns the starting world. -/
theorem read_packet (initialScope : Unifying.SupportedBindings (Before w.uses) env) {i : Nat}
    (finished : Streaming.run p i (producer w env e key) = .complete s) :
    readCollection (packet env s) = some (s.answers.map readAnswer : Multiset Atom) := by
  have later := advance_uses_mono p i (producer w env e key)
  rw [((PeTTaFirst.observe_complete ..).mp finished).2] at later
  have safe : Unifying.SupportedBindings (Before s.world.uses) env :=
    initialScope.mono (fun _ earlier => Mettapedia.ScopedString.before_mono later earlier)
  unfold readCollection packet
  dsimp only
  rw [Unifying.CollectionCopies.caller_cannot_capture_collection _ _ _ safe]
  simp only [AnswerReadout.each_copies]
  rfl

def read {V : Type} (f : Answer → V) (p : Program) (s : State) : Search V
  | .more xs => ∃ ys, packets p s (.more ys) ∧ xs = ys.map f
  | .done xs => ∃ ys, packets p s (.done ys) ∧ xs = ys.map f

/-- At the bag observation the streaming collection is precisely the
completed-search gather operation. Multiplicity is preserved. Order and
the actual assigned fresh identities remain available in `finish_iff`. -/
theorem gather (p : Program) (e : Atom) (key : Nat)
    (initialScope : Unifying.SupportedBindings (Before w.uses) env) :
    read readCollection p (entry w env e key) =
      Search.gather (read readAnswer p (producer w env e key))
        (fun bag => Search.exactList [some bag]) := by
  funext r
  apply propext
  cases r with
  | more xs =>
    constructor
    · rintro ⟨ys, seen, rfl⟩
      obtain rfl := (more_iff ..).mp seen
      exact .inr ⟨⟨[], [], ⟨0, rfl⟩, rfl⟩, rfl⟩
    · rintro (⟨_, _, impossible⟩ | ⟨_, same⟩)
      · cases impossible
      · cases same
        exact ⟨[], ⟨0, rfl⟩, rfl⟩
  | done xs =>
    rw [Search.collect_done]
    constructor
    · rintro ⟨ys, seen, rfl⟩
      obtain ⟨i, s, done, rfl⟩ := (done_iff ..).mp seen
      refine ⟨(s.answers.map readAnswer : Multiset Atom), ⟨_, ⟨s.answers,
        (PeTTaFirst.complete_iff ..).mpr ⟨i, s, done, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      simp only [Search.exactList, List.map_singleton, read_packet initialScope done]
    · rintro ⟨_, ⟨_, ⟨ys, seen, rfl⟩, rfl⟩, out⟩
      obtain ⟨i, s, done, rfl⟩ := (PeTTaFirst.complete_iff ..).mp seen
      refine ⟨_, (done_iff ..).mpr ⟨i, s, done, rfl⟩, ?_⟩
      simp only [List.map_singleton, read_packet initialScope done]
      exact Report.done.inj out


/-- The public source entry allocates its lexical scope before reserving
the delimiter. Starting with an empty environment discharges freshness. -/
theorem gather_enter (p : Program) (w : World) (e : Atom) :
    read readCollection p (enter w (.expression [.symbol "collapse", e])) =
      Search.gather (read readAnswer p
        (producer {w with uses := w.uses + 1} [] (Unifying.rename w.uses e) 0))
        (fun bag => Search.exactList [some bag]) :=
  gather p _ _ (w := {w with uses := w.uses + 1}) (env := [])
    (by simp [Unifying.SupportedBindings])

/-! ## The two orders of nesting -/

private def mapReport {V : Type} (f : Answer → V) : Report Answer → Report V
  | .more xs => .more (xs.map f)
  | .done xs => .done (xs.map f)

private theorem read_iff {V : Type} (f : Answer → V) (p : Program) (s : State) (r : Report V) :
    read f p s r ↔ ∃ raw, packets p s raw ∧ r = mapReport f raw := by
  constructor
  · cases r with
    | more xs =>
      rintro ⟨ys, seen, rfl⟩
      exact ⟨.more ys, seen, rfl⟩
    | done xs =>
      rintro ⟨ys, seen, rfl⟩
      exact ⟨.done ys, seen, rfl⟩
  · rintro ⟨(_ | _), seen, rfl⟩ <;> exact ⟨_, seen, rfl⟩

private theorem map_first {V : Type} (f : Answer → V) (r : Report Answer) :
    mapReport f (Search.first r) = Search.first (mapReport f r) := by
  cases r with
  | more xs | done xs => cases xs <;> rfl

theorem read_once {V : Type} (f : Answer → V) (p : Program) (w : World)
    (env : Subst) (e : Atom) (key : Nat) :
    read f p (PeTTaFirst.entry w env e key) = Search.once (read f p (producer w env e key)) := by
  funext r
  apply propext
  rw [read_iff, PeTTaFirst.packets_once]
  constructor
  · rintro ⟨_, ⟨s, seen, rfl⟩, rfl⟩
    exact ⟨_, (read_iff ..).mpr ⟨s, seen, rfl⟩, map_first ..⟩
  · rintro ⟨r, shown, rfl⟩
    obtain ⟨s, seen, rfl⟩ := (read_iff ..).mp shown
    exact ⟨_, ⟨s, seen, rfl⟩, (map_first ..).symm⟩

/-- An inner `once` can cut the producer as soon as a single answer becomes
available. Its resulting empty or singleton bag is then collected. -/
theorem collapse_once (p : Program) (e : Atom) (key : Nat)
    (initialScope : Unifying.SupportedBindings (Before w.uses) env) :
    read readCollection p (entry w env (.expression [.symbol "once", e]) key) =
      Search.gather (Search.once (read readAnswer p (producer w env e (key+1))))
        (fun bag => Search.exactList [some bag]) := by
  rw [gather _ _ _ initialScope, ← read_once]
  rfl

private theorem first_fixed {r : Report Answer} (seen : packets p (entry w env e key) r) :
    Search.first r = r := by
  cases r with
  | more xs =>
    obtain rfl := (more_iff ..).mp seen
    rfl
  | done xs =>
    obtain ⟨_, _, _, rfl⟩ := (done_iff ..).mp seen
    rfl

/-- An outer `once` cannot accelerate an inner `collapse`. For every
producer, including a divergent one, the collection must still end.
The offset of one key accounts for the reserved outer delimiter. -/
theorem once_collapse (p : Program) (w : World) (env : Subst) (e : Atom) (key : Nat) :
    packets p (PeTTaFirst.entry w env (.expression [.symbol "collapse", e]) key) =
      packets p (entry w env e (key+1)) := by
  rw [PeTTaFirst.packets_once]
  change Search.once (packets p (entry w env e (key+1))) = _
  funext r
  apply propext
  constructor
  · rintro ⟨s, seen, rfl⟩
    rwa [first_fixed seen]
  · intro seen
    exact ⟨_, seen, (first_fixed seen).symm⟩

theorem once_collapse_pointwise (p : Program) (w : World) (env : Subst)
    (e : Atom) (key n : Nat) :
    report (advance p (n+2) (PeTTaFirst.entry w env (.expression [.symbol "collapse", e]) key)) =
      report (advance p n (entry w env e (key+1))) := by
  rw [PeTTaFirst.pointwise]
  exact first_fixed (p := p) (w := w) (env := env) (e := e) (key := key+1) ⟨n, rfl⟩


namespace Controls

open PeTTaFirst.Controls (noRules)

/-- An empty producer still produces one empty collection for the caller. -/
theorem empty (p : Program) (w : World) (env : Subst) (key : Nat) :
    Streaming.run p 5 (entry w env (.expression [.symbol "empty"]) key) =
      .complete ⟨w, [], [⟨.expression [], env⟩], key+1⟩ := by
  exact (finish_iff 2 _).mpr ⟨⟨w, [], [], key+1⟩, rfl, by simp [close, packet, Unifying.copies]⟩

def twice (a : Atom) : Atom := .expression [.symbol "superpose", .expression [a, a]]

/-- Two occurrences of the same symbol increase the counter twice and
are both present in the caller's single aggregate answer. -/
theorem duplicates (p : Program) (w : World) (env : Subst) (key : Nat) (x : String) :
    Streaming.run p 9 (entry w env (twice (.symbol x)) key) =
      .complete ⟨{w with uses := w.uses+2}, [], [⟨.expression [.symbol x, .symbol x], env⟩], key+1⟩ := by
  exact (finish_iff 6 _).mpr
    ⟨⟨w, [], [⟨.symbol x, env⟩, ⟨.symbol x, env⟩], key+1⟩, rfl, rfl⟩

/-- Equal open answers get independent variables. Occurrence equality
under independent renaming must not coalesce the actual copies. -/
theorem copies (p : Program) (w : World) (key : Nat) (x : String) :
    let a := Unifying.freshName w.uses x
    let b := Unifying.freshName (w.uses+1) x
    a ≠ b ∧ Streaming.run p 9 (entry w [] (twice (.var x)) key) =
      .complete ⟨{w with uses := w.uses+2}, [], [⟨.expression [.var a, .var b], []⟩], key+1⟩ := by
  refine ⟨fun h => ?_, (finish_iff 6 _).mpr
    ⟨⟨w, [], [⟨.var x, []⟩, ⟨.var x, []⟩], key+1⟩, rfl, rfl⟩⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self _) ((ScopedSource.freshName_equal_iff ..).mp h).1

/-- Without the initial allocation condition a caller can capture the
first fresh copy. The raw machine still completes but the resolved bag
changes from a variable to a symbol. -/
theorem unallocated_caller :
    let w : World := {state := Effects.empty}
    let env : Subst := [(Unifying.freshName 0 "x", .symbol "captured")]
    let s := advance noRules 2 (producer w env (.var "x") 0)
    ¬ Unifying.SupportedBindings (Before w.uses) env ∧
      Streaming.run noRules 5 (entry w env (.var "x") 0) = .complete (close env s) ∧
      readCollection (packet env s) ≠ some (s.answers.map readAnswer : Multiset Atom) := by
  refine ⟨?_, rfl, ?_⟩
  · intro supported
    have old := (supported _ List.mem_cons_self).1
    exact Mettapedia.ScopedString.new_identity_is_fresh old "x" rfl
  · let env : Subst := [(Unifying.freshName 0 "x", .symbol "captured")]
    have clear : Unifying.resolve env (.var "x") = .var "x" := by
      unfold env
      decide +kernel
    have captured : Unifying.resolve env (.expression [.var (Unifying.freshName 0 "x")]) =
        .expression [.symbol "captured"] := by
      simp [env, Unifying.resolve, applySubst, applySubst.applySubstList, Subst.lookup]
    let variableValue := Unifying.resolve env (Unifying.resolve env (.var "x"))
    change readCollection ⟨.expression [Unifying.rename 0 variableValue], env⟩ ≠
      some ([VariantReadout.normalize variableValue] : Multiset Atom)
    simp only [variableValue, clear, Unifying.rename, readCollection, captured]
    simp [VariantReadout.each, VariantReadout.normalize, AtomRenaming.rename]

def ordered (x y : String) : Answer := ⟨.expression [.symbol x, .symbol y], []⟩

theorem order_retained (p : Program) (w : World) (key : Nat) (x y : String) :
    let e := Atom.expression [.symbol "superpose", .expression [.symbol x, .symbol y]]
    report (advance p 9 (entry w [] e key)) = .done [ordered x y] := by
  dsimp only
  rw [after_prefix p _ _ _ _ 6, closure p _ _ (by rfl)]
  rfl

/-- The two collected results remain distinguishable for a consumer
inspecting list positions, even though their bags coincide. -/
theorem bag_forgets_order {x y : String} (different : x ≠ y) :
    ordered x y ≠ ordered y x ∧ readCollection (ordered x y) = readCollection (ordered y x) := by
  constructor
  · simp [ordered, different]
  · change some ([Atom.symbol x, Atom.symbol y] : Multiset Atom) =
      some ([Atom.symbol y, Atom.symbol x] : Multiset Atom)
    exact congrArg some (Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []))

open PeTTaFirst.Controls (loopWorld offered cyclicLet around)

private theorem still_pending (k n : Nat) :
    advance noRules (4+3*n) (producer (loopWorld 0) [] offered k) =
      {PeTTaFirst.Controls.tail n with nextBoundary := k+1} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4+3*(n+1) = (4+3*n)+3 by omega, advance_add, ih]
    rfl

/-- An answer is available at step four, and the same packet remains
available throughout the infinite recursive tail. -/
theorem looping_never_ends (k : Nat) (xs : List Answer) :
    ¬ packets noRules (producer (loopWorld 0) [] offered k) (.done xs) := by
  rintro ⟨i, seen⟩
  have stable := advance_stable ((PeTTaFirst.done_iff ..).mp seen).1 (4+3*i) (by omega)
  rw [← stable, still_pending] at seen
  cases seen

theorem collecting_first :
    Streaming.run noRules 9 (entry (loopWorld 0) [] (.expression [.symbol "once", offered]) 0) =
      .complete ⟨loopWorld 1, [], [⟨.expression [.symbol "winner"], []⟩], 2⟩ := by
  exact (finish_iff 6 _).mpr ⟨⟨loopWorld 0, [], [PeTTaFirst.Controls.packet], 2⟩, rfl, rfl⟩

theorem first_of_collection_never_ends (key : Nat) (xs : List Answer) :
    ¬ packets noRules (PeTTaFirst.entry (loopWorld 0) []
      (.expression [.symbol "collapse", offered]) key) (.done xs) := by
  rw [once_collapse]
  exact no_completion (looping_never_ends _) xs

/-- An interrupted unifier cannot close even an empty bank. -/
theorem interruption (p : Program) (w : World) (key : Nat) (xs : List Answer) :
    ¬ packets p (entry w Unifying.Controls.cyclic cyclicLet key) (.done xs) := by
  apply no_completion _ xs
  intro ys seen
  have no := PeTTaFirst.Controls.interruption_is_no_answer p w key
  simp only [PeTTaFirst.packets_once] at no
  cases ys with
  | nil => exact no [] ⟨_, seen, rfl⟩
  | cons a rest => exact no [a] ⟨_, seen, rfl⟩

/-- Collection commits the effects of both silent branches, including the
one after the only packet. A first-answer consumer would cut that suffix. -/
theorem later_effect :
    let final := advance noRules 67 (entry {state := Effects.empty} [] around 0)
    report final = .done [⟨.expression [.symbol "winner"], []⟩] ∧
      final.world.state.core = [.symbol "before", .symbol "after"] := by
  rw [after_prefix noRules _ _ _ _ 64, closure noRules _ _ (by rfl)]
  exact ⟨rfl, rfl⟩

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaCollection
