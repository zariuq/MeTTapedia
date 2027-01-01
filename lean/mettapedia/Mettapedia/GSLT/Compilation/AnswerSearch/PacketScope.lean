module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Determination
public import Mettapedia.GSLT.Compilation.AnswerSearch.OpenObservers
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaCollection
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingBindingPreservation

/-!
# Open PeTTa answers at a collection boundary

A packet consists of a value and its branch substitution. Each occurrence
of a collected packet gets a fresh copy of the *whole resolved term*.
Copies preserve aliasing within an answer and share no free name with
other answers or the caller. Here we prove both directions of the
associated model law: a single observation of a collection is exactly a
list of independent observations, one per producer occurrence, in every
admissible caller environment.

The main construction extends an arbitrary incoming valuation by a fresh
valuation per occurrence. It uses the actual PeTTa answer copier. A
consumer may fold, test, or map the resulting list without recovering the
private bindings. This only describes the transfer of bindings and values.
World effects and the termination requirements of the producer remain
those of its own operational semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.ScopedString (Before)
open EagerDFS OpenAnswers
open Unifying (Answer Idempotent resolve rename freshName copies Supported SupportedBindings)
open UnifyingConstraintPresentation (environment environment_models_presentation read_environment
  read_expression absorbs_of_solves presentation)

variable {a x : Atom} {b : Subst} {n : Nat} {p : Answer}
  {ps : List Answer} {xs : List Atom} {σ τ : Env}

/-- A reading of one packet, with one environment shared across every
position of its returned value. -/
def Reads (p : Answer) (x : Atom) : Prop :=
  ∃ σ, Satisfies σ p.bindings ∧ Destination.read σ p.value = x

/-- Reading a resolved value is exact even when it still contains names. -/
theorem reads_iff (valid : Idempotent p.bindings) :
    Reads p x ↔ ∃ σ, Destination.read σ (resolve p.bindings p.value) = x := by
  constructor
  · rintro ⟨σ, holds, rfl⟩
    exact ⟨σ, absorbs_of_solves σ p.bindings holds _⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨_, Satisfies.after (b := p.bindings) (environment_models_presentation _ valid) σ, ?_⟩
    rw [read_after, read_environment]

/-- Earlier names retain their interpretation when another answer is
copied. Free names within the new scope get their own interpretation. -/
def Preserves (n : Nat) (σ τ : Env) := ∀ name, Before n name → τ name = σ name

theorem Preserves.read (same : Preserves n σ τ) (a : Atom) (old : Supported (Before n) a) :
    Destination.read τ a = Destination.read σ a := by
  cases a with
  | symbol | grounded => simp [Destination.read, Destination.encode, Destination.decode]
  | var k =>
    have eq := same k ((Unifying.supported_var _ _).mp old)
    simp [Destination.read, Destination.encode, eq]
  | expression items =>
    rw [read_expression, read_expression]
    apply congrArg Atom.expression
    exact List.map_congr_left fun item h =>
      same.read item ((Unifying.supported_expression _ _).mp old item h)
termination_by sizeOf a
decreasing_by
  subst_vars
  simp_wf
  exact Nat.lt_trans (List.sizeOf_lt_of_mem h) (by omega)

theorem Preserves.satisfies (same : Preserves n σ τ) (old : SupportedBindings (Before n) b)
    (sat : Satisfies σ b) : Satisfies τ b := by
  intro eq member
  have original := sat eq member
  obtain ⟨binding, present, rfl⟩ := List.mem_map.mp member
  have left : Supported (Before n) (.var binding.1) :=
    (Unifying.supported_var _ _).mpr (old binding present).1
  have right := Unifying.supported_resolve old _ left
  exact (same.read _ left).trans (original.trans (same.read _ right).symm)

def restrict (n : Nat) (σ : Env) : Env := fun k => σ (freshName n k)

theorem read_rename (σ : Env) (n : Nat) :
    ∀ a : Atom, Destination.read σ (rename n a) =
      Destination.read (restrict n σ) a
  | .symbol _ | .grounded _ | .var _ => by
    simp [rename, Destination.read, Destination.encode, Destination.decode, restrict]
  | .expression items => by
    rw [rename, read_expression, read_expression, joined]
where
  joined : ∀ items : List Atom,
      (rename.renameList n items).map (Destination.read σ) =
        items.map (Destination.read (restrict n σ))
    | [] => rfl
    | first :: rest => by
      rw [rename.renameList, List.map_cons, read_rename σ n first, joined rest, List.map_cons]

/-- Every activation can interpret its own variables freely while
preserving all previously allocated names. -/
theorem extend (n : Nat) (outer localEnv : Env) :
    ∃ combined, Preserves n outer combined ∧ ∀ x, combined (freshName n x) = localEnv x := by
  classical
  let combined : Env := fun name =>
    if h : ∃ x, freshName n x = name then localEnv h.choose else outer name
  refine ⟨combined, ?_, ?_⟩
  · intro name old
    have absent : ¬∃ x, freshName n x = name := by
      rintro ⟨x, hit⟩
      exact Mettapedia.ScopedString.new_identity_is_fresh old x hit
    exact dite_eq_right absent
  · intro x
    have here : ∃ k, freshName n k = freshName n x := ⟨x, rfl⟩
    have exactName := ((ScopedSource.freshName_equal_iff _ _ _ _).mp here.choose_spec).2
    simp only [combined, dite_eq_left here, exactName]

/-- Pairwise readings preserve both the number and order of occurrences.
The same input spelling can receive different values in different copies. -/
theorem extend_copies (n : Nat) (outer : Env)
    (independent : List.Forall₂ Reads ps xs) :
    ∃ combined, Preserves n outer combined ∧
      (copies n ps).map (Destination.read combined) = xs := by
  induction independent generalizing n outer with
  | nil => exact ⟨outer, fun _ _ => rfl, rfl⟩
  | @cons p x ps xs head _ ih =>
    obtain ⟨localEnv, solves, rfl⟩ := head
    obtain ⟨first, earlier, fresh⟩ := extend n outer localEnv
    obtain ⟨combined, keeps, tail⟩ := ih (n + 1) first
    refine ⟨combined, fun name old => ?_, ?_⟩
    · exact (keeps name (Mettapedia.ScopedString.before_mono (Nat.le_succ n) old)).trans
        (earlier name old)
    · have assigned : (restrict n combined) = localEnv := by
        funext k
        exact (keeps _ (Mettapedia.ScopedString.new_identity_before_next n k)).trans (fresh k)
      rw [copies, List.map_cons, tail, read_rename, assigned,
        absorbs_of_solves _ _ solves]

theorem reads_copies (n : Nat) (σ : Env)
    (valid : ∀ p ∈ ps, Idempotent p.bindings)
    (observed : (copies n ps).map (Destination.read σ) = xs) :
    List.Forall₂ Reads ps xs := by
  subst xs
  induction ps generalizing n with
  | nil => exact .nil
  | cons p ps ih =>
    rw [copies, List.map_cons, read_rename]
    exact .cons ((reads_iff (valid p List.mem_cons_self)).mpr ⟨_, rfl⟩)
      (ih (n + 1) (fun q h => valid q (List.mem_cons_of_mem _ h)))

/-- The caller can be fixed in advance. Even an unknown shared with a
caller expression has a private copy in each member of the collection. -/
theorem copies_exact (n : Nat) (outer : Env) (valid : ∀ p ∈ ps, Idempotent p.bindings) :
    (∃ combined, Preserves n outer combined ∧
      (copies n ps).map (Destination.read combined) = xs) ↔ List.Forall₂ Reads ps xs := by
  constructor
  · rintro ⟨σ, _, observed⟩
    exact reads_copies n σ valid observed
  · exact extend_copies n outer

/-- Retaining the caller substitution cannot erase any independent
reading or import an equation learned only by the collector. -/
theorem collected_iff (old : SupportedBindings (Before n) b)
    (valid : ∀ p ∈ ps, Idempotent p.bindings) (outer : Env) (sat : Satisfies outer b) :
    (∃ σ, Preserves n outer σ ∧ Satisfies σ b ∧
      Destination.read σ (.expression (copies n ps)) = .expression xs) ↔
      List.Forall₂ Reads ps xs := by
  rw [← copies_exact n outer valid]
  simp only [read_expression, Atom.expression.injEq]
  constructor
  · rintro ⟨σ, same, _, observed⟩
    exact ⟨σ, same, observed⟩
  · rintro ⟨σ, same, observed⟩
    exact ⟨σ, same, same.satisfies old sat, observed⟩

/-! ## Exact readback at the PeTTa collection marker -/

open Mettapedia.Machines
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension Streaming.BindingInvariant
open PeTTaFirst (producer packets)

variable {program : Program} {world : Streaming.World} {body : Atom} {key : Nat}

theorem producer_refines (valid : Idempotent b) (w : Streaming.World) (body : Atom) (key : Nat) :
    stateRefines b (producer w b body key) := by
  refine ⟨(agenda_cons _ _ _).mpr ⟨⟨?_, by simp [framesRefine]⟩, by simp [agendaRefines]⟩,
    by simp [producer, firstBody]⟩
  simpa only [Unifying.ControlRefines, Unifying.BindingRefines] using
    And.intro valid (Unifying.Refines.refl valid)

/-- Every returned branch preserves all earlier assignments, not just
the bindings used in its displayed value. This holds even on prefixes. -/
theorem prefix_refines (valid : Idempotent b) {r : Report Answer}
    (seen : packets program (producer world b body key) r)
    (member : p ∈ r.visible) : Unifying.BindingRefines b p.bindings := by
  obtain ⟨fuel, rfl⟩ := seen
  rw [PeTTaFirst.visible_report] at member
  exact (advance_refines program fuel b _ (producer_refines valid world body key)).2 p member

/-- A completed collection both returns the incoming substitution
unchanged and allows all independent readings of its entries. The
binding and allocation premises are only on the entry state. -/
theorem collect_exact (valid : Idempotent b) (old : SupportedBindings (Before world.uses) b)
    (done : packets program (PeTTaCollection.entry world b body key) (.done ps)) :
    ∃ (packet : Answer) (inputs : List Answer),
      ps = [packet] ∧ packet.bindings = b ∧
      packets program (producer world b body key) (.done inputs) ∧
      (∀ p ∈ inputs, Unifying.BindingRefines b p.bindings) ∧
      (∀ (outer : Env), Satisfies outer b → ∀ values,
        (∃ σ, Preserves world.uses outer σ ∧ Satisfies σ packet.bindings ∧
          Destination.read σ packet.value = .expression values) ↔
          List.Forall₂ Reads inputs values) := by
  obtain ⟨i, last, finished, rfl⟩ := (PeTTaCollection.done_iff _).mp done
  have reached : packets program (producer world b body key) (.done last.answers) :=
    (PeTTaFirst.complete_iff ..).mpr ⟨i, last, finished, rfl⟩
  have refined : ∀ p ∈ last.answers, Unifying.BindingRefines b p.bindings :=
    fun p h => prefix_refines valid reached (p := p) h
  have later : world.uses ≤ last.world.uses := by
    have le := advance_uses_mono program i (producer world b body key)
    rw [((PeTTaFirst.observe_complete ..).mp finished).2] at le
    exact le
  refine ⟨_, last.answers, rfl, rfl, reached, refined, ?_⟩
  intro outer sat values
  have scope := old.mono (fun _ earlier => Mettapedia.ScopedString.before_mono later earlier)
  constructor
  · rintro ⟨σ, _, _, observed⟩
    change Destination.read σ (.expression (copies last.world.uses last.answers)) = _ at observed
    rw [read_expression, Atom.expression.injEq] at observed
    exact reads_copies _ _ (fun p h => (refined p h).1) observed
  · intro independent
    obtain ⟨σ, same, model, observed⟩ :=
      (collected_iff scope (fun p h => (refined p h).1) outer sat).mpr independent
    exact ⟨σ, fun k h => same k (Mettapedia.ScopedString.before_mono later h), model, observed⟩

/-- In contrast, `once` returns the first entire packet. It needs no
exhaustion proof, even for an infinite producer. -/
theorem once_exact (valid : Idempotent b) :
    packets program (PeTTaFirst.entry world b body key) (.done [p]) ↔
      Unifying.BindingRefines b p.bindings ∧
        ∃ r, packets program (producer world b body key) r ∧ r.visible.head? = some p := by
  rw [PeTTaFirst.packets_once, Search.once_singleton]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  obtain ⟨r, seen, first⟩ := h
  exact prefix_refines valid seen (List.mem_of_mem_head? first)

end Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope
