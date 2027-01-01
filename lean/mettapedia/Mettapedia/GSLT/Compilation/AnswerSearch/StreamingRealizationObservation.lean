module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationBodies

/-!
# Observations under saved PeTTa binders

The visible list consists of the value of every packet. The invariant
retains a predicate on the complete packets, including their lexical
bindings, and records the preservation of the non-allocation fields of
the world. Both are needed to continue the next branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

universe u

abbrev SearchAtoms := Search Atom
abbrev Context := Atom → SearchAtoms

variable {Q : Type u} {L : Layout Q} {p : Program} {base w : World} {P : Equations Q Atom}
  {q : Q} {K : List Frame} {key : Nat} {env : Subst} {post offered : Allowed} {n i : Nat}
  {s t : State} {a : Answer} {k : Context} {r : Report Atom} {ρ : Replies Q Atom}
  {c : Code Q Atom} {e : Atom} {S T : SearchAtoms}

def output (s : State) : Report Atom :=
  if s.agenda.isEmpty then .done (values s.answers) else .more (values s.answers)

@[simp] theorem output_visible (s : State) : (output s).visible = values s.answers := by
  unfold output
  split <;> rfl

theorem output_more (h : report s = .more []) : output s = .more [] := by
  unfold report at h
  split at h
  · cases h
  · rename_i bad
    simp [output, bad, Report.more.inj h, values]

theorem output_done (h : report s = .done []) : output s = .done [] := by
  obtain ⟨done, answers⟩ := (PeTTaFirst.done_iff ..).mp h
  simp [output, done, answers, values]

theorem output_done_iff {xs : List Atom} :
    output s = .done xs ↔ s.agenda = [] ∧ values s.answers = xs := by
  by_cases done : s.agenda = [] <;> simp [output, done]

theorem output_more_iff {xs : List Atom} :
    output s = .more xs ↔ s.agenda ≠ [] ∧ values s.answers = xs := by
  by_cases done : s.agenda = [] <;> simp [output, done]

theorem output_prior (as : List Answer) (s : State) :
    output (appendJobs [] as s) = (output s).prepend (values as) := by
  simp only [output, appendJobs, values, List.map_append, List.append_nil]
  split <;> rfl

theorem output_pending (pending : s.agenda ≠ []) (js : List Job) :
    output (appendJobs js [] s) = output s := by
  simp [output, appendJobs, pending]

structure Valid (base : World) (post : Allowed) (s : State) : Prop where
  world : Preserved base s.world
  answers : ∀ a ∈ s.answers, post a

def Checked (base : World) (post : Allowed) (S : SearchAtoms) (s : State) : Prop :=
  Valid base post s ∧ S (output s)

def Reaches (p : Program) (base : World) (post : Allowed) (s : State) (r : Report Atom) : Prop :=
  ∃ n, Valid base post (advance p n s) ∧ output (advance p n s) = r

theorem Valid.no_answers (h : Preserved base s.world) (none : s.answers = []) : Valid base post s :=
  ⟨h, by simp [none]⟩

theorem Valid.pending (ok : Valid base post s) (later : List Job) :
    Valid base post (appendJobs later [] s) := ⟨ok.world, ok.answers⟩

theorem Valid.append (left : Valid base post s) (right : Valid base post t) :
    Valid base post (appendJobs [] s.answers t) :=
  ⟨right.world, fun a mem => (List.mem_append.mp mem).elim (left.answers a) (right.answers a)⟩

theorem Checked.start (good : Preserved base w) (halt : S (.more []))
    (key : Nat) (ctrl : Unifying.Control) (K : List Frame) :
    Checked base post S (beginWith w key ctrl K) := ⟨.no_answers good rfl, halt⟩

theorem Checked.wait (good : Preserved base s.world) (waiting : S (.more []))
    (sample : report s = .more []) : Checked base post S s := by
  have none : s.answers = [] := by
    rw [← PeTTaFirst.visible_report, sample]
    rfl
  exact ⟨.no_answers good none, by rwa [output_more sample]⟩

theorem Reaches.start (p : Program) (good : Preserved base w) (key : Nat)
    (ctrl : Unifying.Control) (K : List Frame) :
    Reaches p base post (beginWith w key ctrl K) (.more []) :=
  ⟨0, .no_answers good rfl, rfl⟩

theorem Reaches.before (h : Reaches p base post t r) (move : step p s = some t) :
    Reaches p base post s r := by
  obtain ⟨n, yes, out⟩ := h
  exact ⟨n+1, by rwa [advanced_one move], by rwa [advanced_one move]⟩

theorem Reaches.earlier (h : Reaches p base post (advance p i s) r) :
    Reaches p base post s r := by
  obtain ⟨n, yes, out⟩ := h
  exact ⟨i+n, by rwa [advance_add], by rwa [advance_add]⟩

/-- An empty frame does not poll its packet at budget zero.
Give the machine at least one transition when invoking a saved caller. -/
structure Responds (p : Program) (base : World) (post offered : Allowed)
    (K : List Frame) (k : Context) (bound : Nat) : Prop where
  plain : Caller K
  live : ∀ x, Laws.Live (k x)
  valid : ∀ a, offered a → ∀ w, Preserved base w → ∀ key n, 0 < n → n ≤ bound →
    Checked base post (k a.value) (advance p n (giveBack w key a K))

structure Provides (p : Program) (base : World) (post offered : Allowed)
    (K : List Frame) (k : Context) : Prop where
  plain : Caller K
  live : ∀ x, Laws.Live (k x)
  deliver : ∀ a, offered a → ∀ w, Preserved base w → ∀ key r, k a.value r →
    Reaches p base post (giveBack w key a K) r

theorem Responds.restrict (h : Responds p base post offered K k n) (le : i ≤ n) :
    Responds p base post offered K k i :=
  ⟨h.plain, h.live, fun a ha w hw key m pos lim => h.valid a ha w hw key m pos (lim.trans le)⟩

theorem Responds.weaken {weaker : Allowed} (h : Responds p base post offered K k n)
    (sub : ∀ a, weaker a → offered a) : Responds p base post weaker K k n :=
  ⟨h.plain, h.live, fun a ha => h.valid a (sub a ha)⟩

theorem Provides.weaken {weaker : Allowed} (h : Provides p base post offered K k)
    (sub : ∀ a, weaker a → offered a) : Provides p base post weaker K k :=
  ⟨h.plain, h.live, fun a ha => h.deliver a (sub a ha)⟩

theorem root_valid (good : Preserved base w) (ok : post a) (key : Nat) :
    Valid base post ⟨w, [], [a], key⟩ :=
  ⟨good, by simpa using ok⟩

theorem Responds.root (p : Program) (base : World) (post : Allowed) (n : Nat) :
    Responds p base post post [] Laws.ret n := by
  refine ⟨.nil, fun x => ⟨.done [x],rfl⟩, ?_⟩
  rintro a ok w good key (_ | m) pos bound
  · omega
  · rw [root_finish]
    exact ⟨root_valid good ok _, rfl⟩

theorem Provides.root (p : Program) (base : World) (post : Allowed) :
    Provides p base post post [] Laws.ret := by
  refine ⟨.nil, fun x => ⟨.done [x],rfl⟩, ?_⟩
  rintro a ok w good key r seen
  have eq : r = .done [a.value] := seen
  rw [eq]
  exact ⟨1, by rw [root_finish p _ _ _ 0]; exact root_valid good ok _, rfl⟩

/-- Interpret the computation in the continuation given by the saved stack. -/
def under (ρ : Replies Q Atom) (c : Code Q Atom) (k : Context) : SearchAtoms :=
  Search.bind (c.eval .written ρ) k

theorem under_start (ρ : Replies Q Atom) (c : Code Q Atom) (k : Context) :
    under ρ c k (.more []) := ⟨_, Code.stoppable _ _ _, rfl⟩

theorem under_live (ρ : Replies Q Atom) (c : Code Q Atom) (k : Context) :
    Laws.Live (under ρ c k) := ⟨_, under_start ..⟩

theorem under_empty (ρ : Replies Q Atom) (k : Context) :
    under ρ .empty k (.done []) := ⟨.done [], .inr rfl, rfl⟩

theorem under_give (ρ : Replies Q Atom) {x : Atom} (out : k x r) :
    under ρ (.quote x) k r := ⟨.done [x], .inr rfl, by rwa [Laws.feed_ret]⟩

theorem under_pair {a b : Code Q Atom} (live : ∀ x, Laws.Live (k x)) :
    under ρ (.superpose a b) k = Search.append (under ρ a k) (under ρ b k) := by
  have choice : (Code.superpose a b).eval .written ρ =
      Search.append (a.eval .written ρ) (b.eval .written ρ) := by
    funext r
    simp [Code.eval, Search.choice]
  unfold under
  rw [choice, Laws.bind_append _ ⟨_, Code.stoppable ..⟩ k live]

theorem under_bind {a : Code Q Atom} {f : Atom → Code Q Atom}
    (live : ∀ x, Laws.Live (k x)) :
    under ρ (.letE a f) k = under ρ a (fun x => under ρ (f x) k) :=
  Laws.bind_assoc _ _ _ (fun _ => ⟨_, Code.stoppable ..⟩) live

theorem under_collect {a : Code Q Atom} {f : Multiset Atom → Code Q Atom} :
    under ρ (.collapse a f) k =
      Search.gather (a.eval .written ρ) (fun b => under ρ (f b) k) :=
  Laws.bind_gather _ _ _

@[simp] theorem under_root (ρ : Replies Q Atom) (c : Code Q Atom) :
    under ρ c Laws.ret = c.eval .written ρ := Laws.bind_id _

theorem under_call (P : Equations Q Atom) (q : Q) (k : Context) :
    under (P.runs .written) (.call q) k = under (P.runs .written) (P q) k := by
  have eq : (Code.call q).eval .written (P.runs .written) = (P q).eval .written (P.runs .written) := by
    rw [← P.unfold_at .written q, Code.eval]
    funext r
    apply propext
    exact ⟨by rintro (rfl | h); exact .stop _; exact h, Or.inr⟩
  unfold under
  rw [eq]


/-! ## Pair composition with preservation of the intermediate world -/

theorem checked_append {later : List Job} (wf : Regions.WellFormed s)
    (wfR : ∀ t, Regions.WellFormed (resume later t))
    (left : ∀ i ≤ n, Checked base post S (advance p i s))
    (right : ∀ t, Preserved base t.world → ∀ i ≤ n,
      Checked base post T (advance p i (resume later t))) :
    Checked base post (Search.append S T) (advance p n (appendJobs later [] s)) := by
  by_cases done : (advance p n s).agenda = []
  · obtain ⟨i, le, same, first⟩ := first_end done
    rw [← same] at done
    have split := append_finished wf later done first (wfR _) (n-i)
    rw [Nat.add_sub_of_le le] at split
    rw [split]
    obtain ⟨l, seen⟩ := left i le
    obtain ⟨r, received⟩ := right _ l.world (n-i) (by omega)
    rw [show output (advance p i s) = .done (values (advance p i s).answers) from
        output_done_iff.mpr ⟨done,rfl⟩] at seen
    exact ⟨l.append r, by rw [output_prior]; exact Laws.append_intro seen received⟩
  · rw [append_pending wf done]
    obtain ⟨l, seen⟩ := left n le_rfl
    have waiting : output (advance p n s) = .more (values (advance p n s).answers) :=
      output_more_iff.mpr ⟨done, rfl⟩
    rw [waiting] at seen
    exact ⟨l.pending _, by rw [output_pending done, waiting]; exact Or.inl seen⟩

theorem reaches_append {later : List Job} {r' : Report Atom} (wf : Regions.WellFormed s)
    (wfR : ∀ t, Regions.WellFormed (resume later t))
    (left : Reaches p base post s r)
    (right : ∀ t, Preserved base t.world → Reaches p base post (resume later t) r') :
    Reaches p base post (appendJobs later [] s) (Laws.join r r') := by
  obtain ⟨n, yes, out⟩ := left
  cases r with
  | more xs =>
    have pending := (output_more_iff.mp out).1
    refine ⟨n, ?_⟩
    rw [append_pending wf pending]
    exact ⟨yes.pending _, by rw [output_pending pending, out]; rfl⟩
  | done xs =>
    obtain ⟨done, rfl⟩ := output_done_iff.mp out
    obtain ⟨m, kept, last⟩ := right _ yes.world
    obtain ⟨j, endState⟩ := append_after wf later done (wfR _) m
    refine ⟨j, ?_⟩
    rw [endState]
    exact ⟨yes.append kept, by rw [output_prior, last]; rfl⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
