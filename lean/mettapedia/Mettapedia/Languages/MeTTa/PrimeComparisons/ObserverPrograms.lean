module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.FormationEmbedding
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.CanonicalCode
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.UniformObservers
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformJudgments
public import Mettapedia.GSLT.Dynamics.InteractiveReports
public import Mettapedia.GSLT.Dynamics.InterventionParity
public import Mettapedia.GSLT.Dynamics.FirstSignalService

/-!
# Open observers on the formation-sensitive Transform step

Use the root-free tower and a singleton occurrence with a spare slot.
A run moves to the actual published state: no reset between firings.
Only contextual beta is internal here. Reading the world is supplied by
the observer interface; it is not an implicit new root computation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverPrograms

open _root_.CategoryTheory
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC
open TypingStates Presentation IntrinsicSTT TowerDTT
open Observer Normalization
open TypedEqualityEmbedding (towerHeads)
open Mettapedia.Logic.Metaphysics.Ultrainfinite

variable {Γ : List Ty} {A : Ty}

abbrev frame := FormationEmbedding.context towerHeads
abbrev State := LState Tower.rules Bool
abbrev machine := (computeStep (rules := Tower.rules) (O := Bool)).toStep

/-- Only the resident occurrence is interpreted. The other label may
contain a previous version of the program. -/
inductive Carries (t : Term Γ A) : State → Prop
  | resident (i : Bool) (lab : Bool → Tower.Tm Γ.length)
      (here : lab i = eraseTerm t) : Carries t ⟨frame Γ, [], {i}, lab⟩

def initial (t : Term Γ A) : State := TransformJudgments.start (frame Γ) (eraseTerm t)

theorem carries_initial (t : Term Γ A) : Carries t (initial t) :=
  .resident false (fun _ => eraseTerm t) rfl

variable {s : State} {t u : Term Γ A}

theorem Carries.typed (h : Carries t s) : Typed s.frame s.present s.label := by
  cases h with
  | resident i lab eq =>
    intro j present
    have same : j = i := Finset.mem_singleton.mp present
    subst j
    exact ⟨⟨⟨eraseTypeAt _ A, _, .sort (levelOf A),
      FormationEmbedding.type_formed towerHeads A _⟩,
      ⟨eraseTerm t, FormationEmbedding.typed towerHeads t⟩⟩, eq.symm⟩

theorem Carries.reflect (h : Carries t s) (f : Compute s) (ok : machine.Admits f) :
    ∃ t', BetaStep t t' ∧ Carries t' (machine.result f ok) := by
  cases h with
  | resident i lab eq =>
    have took : f.taken = i :=
      Finset.mem_singleton.mp (ok.2.1.taken_subset (by simp [Compute.selection, Selection.commit]))
    have red : StepCore Tower.rules.computation Tower.rules.headEq (lab f.taken) f.target :=
      f.reduces
    rw [took, eq] at red
    obtain ⟨t', step, tgt⟩ := FormationEmbedding.lift_step t red
    refine ⟨t', step, ?_⟩
    change Carries t' f.after
    simp only [Compute.after, Compute.selection, Selection.commit,
      Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire, took]
    simpa using! Carries.resident (t := t') f.made
      (fun j => if j = f.made then f.target else lab j) (by
        exact (ite_eq_left rfl).trans tgt.symm)

theorem Carries.schedule (h : Carries t s) (step : BetaStep t u) :
    ∃ f : Compute s, ∃ ok : machine.Admits f, Carries u (machine.result f ok) := by
  cases h with
  | resident i lab eq =>
    let f : Compute (⟨frame Γ, [], {i}, lab⟩ : State) :=
      ⟨i, !i, eraseTerm u, by change Reduces _ (lab i) _; rw [eq]; exact step.erase, []⟩
    have ok : machine.Admits f := by
      refine ⟨by simp [f, Compute.selection], ?_, ⟨frame Γ, 𝟙 _, ?_⟩, ?_⟩
      · constructor <;> simp [f, Compute.selection, Selection.commit]
      · intro _ h; cases h
      · intro _ _ _ _ h; cases h
    refine ⟨f, ok, ?_⟩
    change Carries u f.after
    simpa [f, Compute.after, Compute.selection, Selection.commit,
      Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire] using!
      Carries.resident (t := u) (!i) (fun j => if j = (!i) then eraseTerm u else lab j)
        (by simp)

theorem Carries.reflect_run (h : Carries t s) (r : machine.Run s) :
    ∃ t', Relation.ReflTransGen BetaStep t t' ∧ Carries t' r.last := by
  induction r generalizing t with
  | nil => exact ⟨_, .refl, h⟩
  | cons f ok rest ih =>
    obtain ⟨v, step, first⟩ := h.reflect f ok
    obtain ⟨w, steps, last⟩ := ih first
    exact ⟨w, steps.head step, last⟩

theorem Carries.run (h : Carries t s) (path : Relation.ReflTransGen BetaStep t u) :
    ∃ r : machine.Run s, Carries u r.last := by
  induction path with
  | refl => exact ⟨.nil s, h⟩
  | tail _ step ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨f, ok, done⟩ := hr.schedule step
    refine ⟨r.append (.cons f ok (.nil _)), ?_⟩
    rw [Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Step.Run.last_append]
    exact done

def Finished (s : State) : Prop := ∀ f : Compute s, ¬ machine.Admits f

theorem Carries.finished (h : Carries t s) : Finished s ↔ ∀ u, ¬ BetaStep t u := by
  constructor
  · intro done u step
    obtain ⟨f, ok, _⟩ := h.schedule step
    exact done f ok
  · intro stuck f ok
    obtain ⟨u, step, _⟩ := h.reflect f ok
    exact stuck u step

/-- All schedules terminate on this image. This says nothing about a
package with additional root computations or a scheduler that idles. -/
theorem Carries.terminates (h : Carries t s) :
    Acc (fun next prev => ∃ f : Compute prev, ∃ ok : machine.Admits f,
      machine.result f ok = next) s := by
  induction strong_normalization t generalizing s with
  | intro t _ ih =>
    constructor
    rintro _ ⟨f, ok, rfl⟩
    obtain ⟨u, step, after⟩ := h.reflect f ok
    exact ih u step after

theorem Carries.completes (h : Carries t s) :
    ∃ r : machine.Run s, Finished r.last ∧ Carries (normalize t).normalForm r.last := by
  obtain ⟨r, last⟩ := h.run (normalize t).reduces
  exact ⟨r, last.finished.mpr (normalize t).irreducible, last⟩

theorem Carries.final (h : Carries t s) (r : machine.Run s) (done : Finished r.last) :
    Carries (normalize t).normalForm r.last := by
  obtain ⟨u, path, last⟩ := h.reflect_run r
  have eq := (ConversionDecision.normalize_eq_iff_betaConv t u).mpr (steps_convert path)
  rw [eq, normalize_of_irreducible u (last.finished.mp done)]
  exact last

theorem Carries.invariant (h : Carries t s) (r : machine.Run s) :
    Typed r.last.frame r.last.present r.last.label ∧
      ∃ u : Term Γ A, Carries u r.last ∧ BetaConv t u := by
  obtain ⟨u, steps, last⟩ := h.reflect_run r
  exact ⟨last.typed, u, last, steps_convert steps⟩

theorem Carries.read {o : Bool} (h : Carries t s) (here : o ∈ s.present) :
    HEq (s.label o) (eraseTerm t) := by
  cases h with
  | resident i lab eq =>
    have same : o = i := Finset.mem_singleton.mp here
    subst o
    exact heq_of_eq eq

theorem Carries.equal (ht : Carries t s) (hu : Carries u s) :
    eraseTerm t = eraseTerm u := by
  have nonempty : s.present.Nonempty := by
    cases ht
    exact Finset.singleton_nonempty _
  obtain ⟨_, here⟩ := nonempty
  exact eq_of_heq ((ht.read here).symm.trans (hu.read here))

theorem Carries.readback (h : Carries t s) (r : machine.Run s)
    (out : Carries u r.last) : BetaConv t u := by
  obtain ⟨_, v, resident, conv⟩ := h.invariant r
  have eq := resident.equal out
  exact .trans _ _ _ conv ((ConversionDecision.towerConv_iff_betaConv v u).mp
    (eq ▸ Relation.EqvGen.refl _))

/-- All intermediate readbacks give the same *tree*, not just its answer
in a chosen world. This includes the unchosen alternatives of a probe. -/
theorem residual_preserved {client out : Term Observer.Interface .atom}
    (r : machine.Run (initial client)) (h : Carries out r.last) :
    compile out = compile client :=
  (((carries_initial client).readback r h).denote dialogues).symm

theorem finished_readback {client out : Term Observer.Interface .atom}
    (r : machine.Run (initial client)) (h : Carries out r.last) (done : Finished r.last) :
    out = (normalize client).normalForm :=
  Normal.eq_of_erase_eq (Normal.iff_no_betaStep.mpr (h.finished.mp done))
    (ConversionDecision.normalize_normal client) (h.equal ((carries_initial client).final r done))

abbrev Client := Term Observer.Interface .atom

/-- Normalize by admitted single-occurrence firings, then interrogate the
world. The interface is an input to the second operation. -/
def Answers (p : Client) (x : ℕ → Bool) (a : ℕ) : Prop :=
  ∃ r : machine.Run (initial p), Finished r.last ∧
    ∃ out : Client, Carries out r.last ∧ (compile out).run x = a

def meaning (p : Client) (x : ℕ → Bool) : ℕ := p.denote (values x)

theorem answers_iff (p : Client) (x : ℕ → Bool) (a : ℕ) :
    Answers p x a ↔ meaning p x = a := by
  constructor
  · rintro ⟨r, _, out, h, ha⟩
    rw [residual_preserved r h, run_compile] at ha
    exact ha
  · intro h
    obtain ⟨r, done, out⟩ := (carries_initial p).completes
    exact ⟨r, done, _, out, by rw [residual_preserved r out, run_compile]; exact h⟩

/-- Installing an observer and then firing in the new context. The
substitution commutes with the tower translation and the client receives
the transformed reports, including under internal binders. -/
theorem installation (p : Client) (o : Uniform.Program) (x : ℕ → Bool) (a : ℕ) :
    let σ := FormationEmbedding.map towerHeads (Uniform.wire o)
    eraseTerm (p.substitute (Uniform.wire o)) = subst σ.substitution (eraseTerm p) ∧
    FormationSensitive.Typing Tower.rules (eraseContext Observer.Interface)
      (subst σ.substitution (eraseTerm p)) (eraseTypeAt Observer.Interface.length .atom) ∧
    (Answers (p.substitute (Uniform.wire o)) x a ↔ Answers p (Uniform.observe o x) a) := by
  obtain ⟨sq, typed⟩ := FormationEmbedding.square towerHeads (Uniform.wire o) p
  refine ⟨sq, typed, ?_⟩
  rw [answers_iff, answers_iff, meaning, meaning, Uniform.wired]

theorem synthesis (d : DecisionTree ℕ) (x : ℕ → Bool) (n : ℕ) :
    Answers (reify d) x n ↔ d.run x = n := by
  rw [answers_iff, meaning, ← run_compile, compile_reify]

section Interaction

open Mettapedia.GSLT.Dynamics.InteractiveReports

/-- Replace a read by a source observer, or invoke the observer on each
read after compilation. The port law is exact when the client retains
both final state and result, ranging over all deterministic instruments. -/
theorem live_installation_iff (p : Uniform.Program) :
    (∀ (t : Client) (S : Type) (M : Instrument S) s,
      interact M (compile (t.substitute (Uniform.wire p))) s =
      interact (fun i => interact M (Uniform.messages p i)) (compile t) s) ↔
      Uniform.PreservesDemand p := by
  rw [← Uniform.fusion_iff]
  apply forall_congr'
  intro t
  rw [← all_instruments_iff]
  simp only [interact_relay]

/-- Shortest complete challenge in the direction of the source-installed
program. It must be consumed exactly once, not zero or twice. -/
theorem one_question_separator :
    separate (compile (Uniform.nestedRead.substitute (Uniform.wire Uniform.alwaysFirst)))
      (DecisionTree.relay (Uniform.messages Uniform.alwaysFirst) (compile Uniform.nestedRead)) =
      some ([(0, false)], 0) := by
  rw [Uniform.one_read_or_two.1, Uniform.one_read_or_two.2]
  decide

/-- A toggling instrument exposes the difference even to a client that
cannot inspect final state. -/
theorem two_different_answers :
    let M : Instrument Bool := fun _ s => (!s, s)
    let p := Uniform.alwaysFirst
    let t := Uniform.nestedRead
    (interact M (compile (t.substitute (Uniform.wire p))) false).2 = 0 ∧
    (interact (fun i => interact M (Uniform.messages p i)) (compile t) false).2 = 1 :=
  ⟨rfl, rfl⟩

open Mettapedia.GSLT.Dynamics.InterventionParity (device identify identifies Seed)

/-- A higher-order experiment over a supplied instrument. Its first
answer selects the continuation. The two arms following B are
textually identical; the intervening action is the point. -/
def experiment : Term (.arr .atom .atom :: Observer.Interface) .atom :=
  let atom := Term (.arr .atom .atom :: Observer.Interface) .atom
  let lit (n : ℕ) : atom := (numeral n).rename weakening
  let branch (x l r : atom) : atom :=
    .app (.app (.app (.var (.succ (.succ (.succ (.succ .zero))))) x) l) r
  let a : atom := .app (.var .zero) (lit 0)
  let b : atom := .app (.var .zero) (lit 1)
  let changed := branch a (lit 1) (lit 0)
  branch a (branch b a a) (branch b changed changed)

def readPort : Uniform.Program := .var (.succ (.succ .zero))

def scientist : Client := .app (.lam experiment) readPort

theorem scientist_steps :
    ∃ f : Compute (initial scientist), ∃ ok : machine.Admits f,
      Carries (experiment.instantiateNewest readPort) (machine.result f ok) ∧
      eraseTerm scientist ≠ eraseTerm (experiment.instantiateNewest readPort) := by
  obtain ⟨f, ok, h⟩ := (carries_initial scientist).schedule (.beta experiment readPort)
  exact ⟨f, ok, h, by intro he; cases he⟩

theorem scientist_compiles :
    compile scientist = identify.bind (fun b => .answer b.toNat) := rfl

theorem scientist_static (x : ℕ → Bool) : meaning scientist x = 0 := by
  unfold meaning
  rw [← run_compile, scientist_compiles, DecisionTree.run_bind]
  cases a : x 0 <;> cases b : x 1 <;> simp [identify, DecisionTree.run, a, b]

theorem identifies_after_firings {out : Client} (r : machine.Run (initial scientist))
    (h : Carries out r.last) (b : Bool) (s : Seed) :
    (interact (device b) (compile out) s).2 = b.toNat := by
  rw [residual_preserved r h, scientist_compiles, interact_bind, (identifies b s).1]
  rfl

end Interaction

namespace Signal

open Mettapedia.GSLT.Dynamics.ObserverAccess.Archive (consume)
abbrev Subject := Mettapedia.GSLT.Dynamics.ObserverAccess.Archive.State
open Mettapedia.GSLT.Dynamics.ObserverPolicies (First listen)
open Mettapedia.GSLT.Dynamics.FirstSignalService (view drive spent)
open Mettapedia.GSLT.Dynamics.InteractiveReports (interact transcript)
open DecisionTree

/-- A callback receiving a specimen address. The second read checks the
first. Return zero on disagreement, otherwise the address plus the bit. -/
def confirm : Uniform.Program :=
  let index : Uniform.Body := .var .zero
  let read : Uniform.Body := .app (.var (.succ (.succ (.succ .zero)))) index
  let stop := Uniform.location (.inl 0)
  .lam (Uniform.branch read (Uniform.branch read index stop)
    (Uniform.branch read stop (Uniform.plus 1 index)))

abbrev Slot := Term (.arr .atom .atom :: Observer.Interface) .atom

def lit (i : ℕ) : Slot := (numeral i).rename weakening

/-- Search only the archive. Offer the first signalled address to the
supplied callback. No callback is invoked on a silent prefix. -/
def scanner : ℕ → ℕ → Slot
  | _, 0 => lit 0
  | i, n+1 =>
    let read : Slot := .app (.var (.succ (.succ (.succ .zero)))) (lit (2*i))
    .app (.app (.app (.var (.succ (.succ (.succ (.succ .zero))))) read)
      (scanner (i+1) n)) (.app (.var .zero) (lit (2*i+1)))

def client (k : ℕ) : Client := .app (.lam (scanner 0 k)) confirm

def check (a : ℕ) : DecisionTree ℕ :=
  query a (query a (answer a) (answer 0))
    (query a (answer 0) (answer (a+1)))

def planned : ℕ → ℕ → DecisionTree ℕ
  | _, 0 => answer 0
  | i, n+1 => query (2*i) (planned (i+1) n) (check (2*i+1))

def prepared (t : Slot) : DecisionTree ℕ :=
  t.denote (Environment.extend (A := .arr .atom .atom) (confirm.denote dialogues) dialogues)

theorem read_literal (i : ℕ) : prepared (lit i) = answer i := by
  rw [prepared, lit, Term.denote_rename]
  exact compile_numeral i

theorem confirm_at (i : ℕ) : Uniform.askIndex confirm (answer i) = check i := rfl

theorem scanner_at (i n : ℕ) : prepared (scanner i n) = planned i n := by
  induction n generalizing i with
  | zero => exact read_literal 0
  | succ n ih =>
    change ((prepared (lit (2*i))).bind Uniform.lookupBit).bind
      (fun z => if z = 0 then prepared (scanner (i+1) n)
        else Uniform.askIndex confirm (prepared (lit (2*i+1)))) = _
    rw [read_literal, read_literal, ih, confirm_at]
    rfl

theorem compile_client (k : ℕ) : compile (client k) = planned 0 k := scanner_at 0 k

theorem active (k : ℕ) :
    ∃ f : Compute (initial (client k)), ∃ ok : machine.Admits f,
      Carries ((scanner 0 k).instantiateNewest confirm) (machine.result f ok) :=
  (carries_initial (client k)).schedule (.beta _ _)

theorem run_check (a : ℕ) (x : ℕ → Bool) : (check a).run x = a + (x a).toNat := by
  cases h : x a <;> simp [check, run, h]

open Mettapedia.GSLT.Dynamics.FirstSignalService (mask relevant one_read drive_correct)

def logical (s : Subject) (d : DecisionTree ℕ) :=
  (d.run (view s), (d.trace (view s)).filter (fun e => relevant s e.1))

def physical (s : Subject) (d : DecisionTree ℕ) :=
  ((interact consume (drive d) s).2, spent (transcript consume (drive d) s))

theorem archive_step (s : Subject) (i n : ℕ) :
    logical s (planned i (n+1)) =
      if s.1 i then logical s (check (2*i+1)) else logical s (planned (i+1) n) := by
  have eq : view s (2*i) = s.1 i :=
    Reports.pool_left Prod.fst Prod.snd (s.1,mask s) i
  have free : relevant s (2*i) = false := by
    have e : 2*i = Equiv.natSumNatEquivNat (.inl i) := by
      rw [Equiv.natSumNatEquivNat_apply]
      rfl
    rw [e, relevant, Equiv.symm_apply_apply]
  rw [logical, planned, run, trace, eq, List.filter_cons, free]
  cases s.1 i <;> rfl

theorem logical_check (s : Subject) {i : ℕ} (first : First s.1 i) :
    let a := 2*i+1
    logical s (check a) =
      (a + (s.2 i).toNat, [(a,s.2 i),(a,s.2 i)]) := by
  intro a
  have hit := (Mettapedia.GSLT.Dynamics.ObserverPolicies.listen_iff (i+1) s.1 i).mpr ⟨first, Nat.lt_succ_self _⟩
  have eq : view s a = s.2 i := by
    have e : view s a = mask s i := Reports.pool_right Prod.fst Prod.snd (s.1,mask s) i
    rw [e, mask, ite_eq_left hit]
  have used : relevant s a = true := by
    have e : a = Equiv.natSumNatEquivNat (.inr i) := by
      rw [Equiv.natSumNatEquivNat_apply]
      rfl
    rw [e, relevant, Equiv.symm_apply_apply]
    exact decide_eq_true hit
  rw [logical, run_check, eq]
  cases b : s.2 i <;> simp only [check, trace, eq, b, Bool.cond_false, Bool.cond_true,
    List.filter_cons, used, ↓reduceIte, List.filter_nil]

theorem prefix_hit (s : Subject) {i : ℕ} (h : First s.1 i)
    (n j : ℕ) (lo : j ≤ i) (hi : i < j+n) :
    logical s (planned j n) = logical s (check (2*i+1)) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [archive_step]
    rcases lt_or_eq_of_le lo with lt | rfl
    · simp [h.2 _ lt, ih (j+1) lt (by omega)]
    · simp [h.1]

theorem prefix_miss (s : Subject) (n j : ℕ) (quiet : ∀ i < j+n, s.1 i = false) :
    logical s (planned j n) = (0, []) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [archive_step, quiet j (by omega)]
    exact ih _ (fun i lt => quiet i (by omega))

theorem after_firings {k : ℕ} {out : Client} (r : machine.Run (initial (client k)))
    (h : Carries out r.last) (s : Subject) :
    logical s (compile out) = logical s (planned 0 k) ∧
    physical s (compile out) =
      ((logical s (planned 0 k)).1, (logical s (planned 0 k)).2.take 1) := by
  rw [residual_preserved r h, compile_client]
  exact ⟨rfl, Prod.ext (congrArg Prod.snd (drive_correct _ _)) (one_read _ _)⟩

/-- A successful receipt carries the index and bit, not just existence
of some signal. Two logical reads; one physical use of the specimen. -/
theorem confirmed {k i : ℕ} {out : Client} (r : machine.Run (initial (client k)))
    (h : Carries out r.last) (s : Subject) (hit : First s.1 i) (inside : i < k) :
    let a := 2*i+1
    let bit := s.2 i
    logical s (compile out) = (a + bit.toNat, [(a,bit),(a,bit)]) ∧
    physical s (compile out) = (a + bit.toNat, [(a,bit)]) := by
  obtain ⟨hl, hp⟩ := after_firings r h s
  rw [hl, hp, prefix_hit s hit k 0 (Nat.zero_le _) (by omega), logical_check s hit]
  exact ⟨rfl,rfl⟩

theorem pending {k : ℕ} {out : Client} (r : machine.Run (initial (client k)))
    (h : Carries out r.last) (s : Subject) (quiet : ∀ i < k, s.1 i = false) :
    logical s (compile out) = (0, []) ∧ physical s (compile out) = (0, []) := by
  obtain ⟨hl, hp⟩ := after_firings r h s
  rw [hl, hp, prefix_miss s k 0 (by simpa using quiet)]
  exact ⟨rfl,rfl⟩

/-- Without the shared service, the first read clears a true bit
and the confirmation rejects a real signal. -/
theorem lost_without_sharing :
    let s : Subject := (fun _ => true, fun _ => true)
    (interact consume (compile (client 1)) s).2 = 0 ∧
    physical s (compile (client 1)) = (2, [(1,true)]) :=
  ⟨rfl, rfl⟩

end Signal

end Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverPrograms
