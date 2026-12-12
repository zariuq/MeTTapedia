module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Basic

/-!
# Admission: serving memoized macro-steps over a region

A **region** of a transition system is a set of states at which a call is in progress, with the call's key and
the state the system resumes in once the call has an answer (`Region`). A table holds, per key, the call's whole
set of answers. The **served** system jumps from a call whose key has an entry straight to the resumptions of the
entry's answers, and steps as before everywhere else (`Region.served`): a macro-step that skips the call's
internal steps.

The observation of a state is what is observed of the completed states it reaches (`results`).

## The theorem

A region is **admitted** with answers `F` (`Region.Admitted`) when

* **reach**: every answer in `F` of a call's key is a real outcome of the call: what is observed from its
  resumption is observed from the call (`Admitted.of_reachable`: the resumption is reachable);
* **factor**: every computation from a call to a completed state passes, up to the observation, through the
  resumption of some answer in `F` of the call's key, and the rest of it is strictly shorter.

`F` depends on the key alone: the key holds every input the call reads. **Serving a sound table over an admitted
region changes no observation of any state** (`Region.served_results_eq`). Termination is not needed to serve:
it is needed to *fill* a table, by the well-founded recursion of `Memo.Recursion`.

## Discharging admission: the frame laws

States are terms in one-hole contexts, with the term's own step (`Frame`). On an invariant set of states closed
under the step (`Frame.Laws`):

* **lift**: a step of the term is a step of the state;
* **split**: a step of a state whose term is unfinished is a step of the term, or a step of the context that
  neither reads nor changes the term and takes place whatever the term;
* **busy**: a state whose term is unfinished is not completed.

Then the region of calls keyed by `callKey` is admitted with the answers of each call's term, provided each
call's answers are a function of its key (`Frame.admitted`, `Frame.served_results_eq`). The key must therefore
hold every input the call reads: the arguments, and the version of every space it reads.

## Controls

* **A context step beside the call** (`Interleave`): the context steps whatever the call, and serving still changes
  no observation (`Interleave.served_results_eq`). With multiplicities this fails (`Bags.interleaving_breaks`).
* **A key that forgets an input admits no table** (`Frame.not_keyed_of_forgetful`).
* **A stale read** (`StaleRead`): a call that reads a graph, keyed by its argument alone (as a memo that follows
  the definitions keys it), is served the answer from before an edge was added. The program prints `{2}` and then
  `{2, 3}`; no completed served run prints that (`StaleRead.stale_served`), and no table admits the region under
  that key (`StaleRead.argument_key_not_admitted`). Keyed by the argument and the graph's revision, the same region
  is admitted (`StaleRead.revision_admitted`) and serving changes nothing printed (`StaleRead.revision_served`).
* **A table whose entries hold only answers of the call adds no observation** (`served_subset_of_entries_subset`);
  one holding part of the answers loses observations, and one holding an answer the call does not give adds one:
  the concrete cases are in `AdmissionReferenceStep`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo

open Relation

universe u uK uA uR uC uT

variable {S : Type u}

/-! ## Computations of a given length -/

/-- **`n` steps** of a relation. -/
inductive StepsIn (step : S → S → Prop) : ℕ → S → S → Prop where
  | refl (p : S) : StepsIn step 0 p p
  | head {n : ℕ} {p q r : S} : step p q → StepsIn step n q r → StepsIn step (n + 1) p r

namespace StepsIn

variable {step : S → S → Prop}

theorem reflTransGen {n : ℕ} {p q : S} (h : StepsIn step n p q) : ReflTransGen step p q := by
  induction h with
  | refl => exact .refl
  | head first _ ih => exact .head first ih

theorem exists_of_reflTransGen {p q : S} (h : ReflTransGen step p q) : ∃ n, StepsIn step n p q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head first _ ih =>
      obtain ⟨n, rest⟩ := ih
      exact ⟨n + 1, .head first rest⟩

theorem zero_eq {p q : S} (h : StepsIn step 0 p q) : p = q := by
  cases h; rfl

theorem succ_inv {n : ℕ} {p r : S} (h : StepsIn step (n + 1) p r) : ∃ q, step p q ∧ StepsIn step n q r := by
  cases h with
  | head first rest => exact ⟨_, first, rest⟩

end StepsIn

/-! ## Observations -/

/-- **The observation of a state**: what is observed of the completed states it reaches. -/
def results (step : S → S → Prop) (Done : S → Prop) {R : Type uR} (obs : S → R) (p : S) : Set R :=
  {o | ∃ r, ReflTransGen step p r ∧ Done r ∧ obs r = o}

/-! ## Regions and served systems -/

/-- **A region**: the states at which a call is in progress, the key of the call, and the state the system resumes
in with an answer of the call. -/
structure Region (S : Type u) (K : Type uK) (A : Type uA) where
  IsCall : S → Prop
  key : S → K
  resume : S → A → S

namespace Region

variable {K : Type uK} {A : Type uA} (ρ : Region S K A) (step : S → S → Prop) (Done : S → Prop)
  {R : Type uR} (obs : S → R)

/-- **The served system**: at a call whose key has an entry, jump to the resumption of an answer of the entry;
elsewhere, step. -/
def served (memo : K → Option (Set A)) (p q : S) : Prop :=
  (ρ.IsCall p ∧ ∃ v, memo (ρ.key p) = some v ∧ ∃ a ∈ v, q = ρ.resume p a) ∨
    ((¬ ρ.IsCall p ∨ memo (ρ.key p) = none) ∧ step p q)

/-- **An admitted region**: what is observed from the resumption of an answer in `F` of a call's key is observed
from the call, and every computation from a call to a completed state passes, up to the observation, through the
resumption of such an answer, with a strictly shorter rest. -/
structure Admitted (F : K → Set A) : Prop where
  reach : ∀ p, ρ.IsCall p → ∀ a ∈ F (ρ.key p), results step Done obs (ρ.resume p a) ⊆ results step Done obs p
  factor : ∀ n p r, ρ.IsCall p → StepsIn step n p r → Done r →
    ∃ a ∈ F (ρ.key p), ∃ m < n, ∃ r', StepsIn step m (ρ.resume p a) r' ∧ Done r' ∧ obs r' = obs r

/-- What is observed from a reachable state is observed from the start. -/
theorem results_mono {p q : S} (path : ReflTransGen step p q) : results step Done obs q ⊆ results step Done obs p :=
  fun _ ⟨r, rest, done, same⟩ => ⟨r, path.trans rest, done, same⟩

/-- **Admission with reachable resumptions.** -/
theorem Admitted.of_reachable {F : K → Set A}
    (reach : ∀ p, ρ.IsCall p → ∀ a ∈ F (ρ.key p), ReflTransGen step p (ρ.resume p a))
    (factor : ∀ n p r, ρ.IsCall p → StepsIn step n p r → Done r →
      ∃ a ∈ F (ρ.key p), ∃ m < n, ∃ r', StepsIn step m (ρ.resume p a) r' ∧ Done r' ∧ obs r' = obs r) :
    ρ.Admitted step Done obs F :=
  ⟨fun p call a member => results_mono step Done obs (reach p call a member), factor⟩

/-- **A sound table**: every entry is the whole set of answers of its key. -/
def SoundTable (memo : K → Option (Set A)) (F : K → Set A) : Prop :=
  ∀ k v, memo k = some v → v = F k

/-- **A table whose entries hold only answers of the call adds no observation.** -/
theorem served_subset_of_entries_subset {F : K → Set A}
    (reach : ∀ p, ρ.IsCall p → ∀ a ∈ F (ρ.key p), results step Done obs (ρ.resume p a) ⊆ results step Done obs p)
    {memo : K → Option (Set A)} (below : ∀ k v, memo k = some v → v ⊆ F k) (p : S) :
    results (ρ.served step memo) Done obs p ⊆ results step Done obs p := by
  rintro o ⟨r, path, done, rfl⟩
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨r, .refl, done, rfl⟩
  | head first _ ih =>
      rcases first with ⟨call, v, found, a, member, rfl⟩ | ⟨-, stepped⟩
      · exact reach _ call a (below _ v found member) ih
      · obtain ⟨r', path', done', same⟩ := ih
        exact ⟨r', .head stepped path', done', same⟩

/-- **Serving a sound table over an admitted region changes no observation of any state.** -/
theorem served_results_eq {F : K → Set A} (admitted : ρ.Admitted step Done obs F) {memo : K → Option (Set A)}
    (sound : SoundTable memo F) (p : S) :
    results (ρ.served step memo) Done obs p = results step Done obs p := by
  apply Set.Subset.antisymm
  · exact ρ.served_subset_of_entries_subset step Done obs admitted.reach
      (fun k v found => (sound k v found).le) p
  · rintro o ⟨r, path, done, rfl⟩
    obtain ⟨n, steps⟩ := StepsIn.exists_of_reflTransGen path
    suffices claim : ∀ n p r, StepsIn step n p r → Done r →
        ∃ r', ReflTransGen (ρ.served step memo) p r' ∧ Done r' ∧ obs r' = obs r by
      exact claim n p r steps done
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro p r steps done
        by_cases hit : ρ.IsCall p ∧ ∃ v, memo (ρ.key p) = some v
        · obtain ⟨call, v, found⟩ := hit
          obtain ⟨a, answer, m, shorter, r', rest, done', same⟩ := admitted.factor n p r call steps done
          obtain ⟨r'', path'', done'', same'⟩ := ih m shorter _ r' rest done'
          refine ⟨r'', .head (Or.inl ⟨call, v, found, a, by rw [sound _ v found]; exact answer, rfl⟩) path'',
            done'', same'.trans same⟩
        · have miss : ¬ ρ.IsCall p ∨ memo (ρ.key p) = none := by
            by_cases call : ρ.IsCall p
            · right
              cases found : memo (ρ.key p) with
              | none => rfl
              | some v => exact absurd ⟨call, v, found⟩ hit
            · left; exact call
          cases n with
          | zero => cases steps.zero_eq; exact ⟨p, .refl, done, rfl⟩
          | succ n =>
              obtain ⟨q, first, rest⟩ := steps.succ_inv
              obtain ⟨r', path', done', same⟩ := ih n (Nat.lt_succ_self n) q r rest done
              exact ⟨r', .head (Or.inr ⟨miss, first⟩) path', done', same⟩

end Region

/-! ## The frame laws -/

/-- **A frame**: states hold a term in a one-hole context; the term has its own step and its completed terms. -/
structure Frame (S : Type u) (C : Type uC) (T : Type uT) where
  plug : C → T → S
  inner : T → T → Prop
  answer : T → Prop

namespace Frame

variable {C : Type uC} {T : Type uT} (Φ : Frame S C T) (step : S → S → Prop) (Done : S → Prop)
  (Inv : S → Prop)

/-- **The frame laws** on an invariant set of states closed under the step. -/
structure Laws : Prop where
  closed : ∀ p q, Inv p → step p q → Inv q
  lift : ∀ c t t', Inv (Φ.plug c t) → Φ.inner t t' → step (Φ.plug c t) (Φ.plug c t')
  split : ∀ c t s, Inv (Φ.plug c t) → ¬ Φ.answer t → step (Φ.plug c t) s →
    (∃ t', Φ.inner t t' ∧ s = Φ.plug c t') ∨
      (∃ c', s = Φ.plug c' t ∧ ∀ t₀, Inv (Φ.plug c t₀) → step (Φ.plug c t₀) (Φ.plug c' t₀))
  busy : ∀ c t, Inv (Φ.plug c t) → ¬ Φ.answer t → ¬ Done (Φ.plug c t)

/-- **The answers of a term** under its own step. -/
def answers (t : T) : Set T := {a | ReflTransGen Φ.inner t a ∧ Φ.answer a}

variable {Φ step Done Inv}

/-- Steps of the term are steps of the state, and stay in the invariant. -/
theorem Laws.lift_star (laws : Φ.Laws step Done Inv) {c : C} {t a : T} (inside : Inv (Φ.plug c t))
    (h : ReflTransGen Φ.inner t a) : ReflTransGen step (Φ.plug c t) (Φ.plug c a) ∧ Inv (Φ.plug c a) := by
  induction h with
  | refl => exact ⟨.refl, inside⟩
  | tail _ last ih =>
      obtain ⟨path, inside'⟩ := ih
      have stepped := laws.lift c _ _ inside' last
      exact ⟨path.tail stepped, laws.closed _ _ inside' stepped⟩

/-- **The factorization**: a computation from a state with a term to a completed state passes through the state
with an answer of the term, and is strictly longer when the term is unfinished. -/
theorem Laws.factor (laws : Φ.Laws step Done Inv) :
    ∀ n c t r, Inv (Φ.plug c t) → StepsIn step n (Φ.plug c t) r → Done r →
      ∃ a ∈ Φ.answers t, ∃ m ≤ n, StepsIn step m (Φ.plug c a) r ∧ (¬ Φ.answer t → m < n) := by
  intro n
  induction n with
  | zero =>
      intro c t r inside steps done
      have same := steps.zero_eq
      subst same
      by_cases finished : Φ.answer t
      · exact ⟨t, ⟨.refl, finished⟩, 0, le_rfl, .refl _, fun h => absurd finished h⟩
      · exact absurd done (laws.busy c t inside finished)
  | succ n ih =>
      intro c t r inside steps done
      by_cases finished : Φ.answer t
      · exact ⟨t, ⟨.refl, finished⟩, n + 1, le_rfl, steps, fun h => absurd finished h⟩
      obtain ⟨s, first, rest⟩ := steps.succ_inv
      rcases laws.split c t s inside finished first with ⟨t', inner, rfl⟩ | ⟨c', rfl, everywhere⟩
      · obtain ⟨a, ⟨path, answer⟩, m, le, steps', -⟩ :=
          ih c t' r (laws.closed _ _ inside first) rest done
        exact ⟨a, ⟨.head inner path, answer⟩, m, by omega, steps', fun _ => by omega⟩
      · obtain ⟨a, ⟨path, answer⟩, m, le, steps', shorter⟩ :=
          ih c' t r (laws.closed _ _ inside first) rest done
        have reached := (laws.lift_star inside path).2
        exact ⟨a, ⟨path, answer⟩, m + 1, by omega, .head (everywhere a reached) steps',
          fun h => by have := shorter h; omega⟩

/-- **The region of a frame's calls**: a call is a state holding a call term in its context, keyed by the term. -/
def region {K : Type uK} (Φ : Frame S C T) (IsCall : S → Prop) (ctx : S → C) (term : S → T) (callKey : T → K) :
    Region S K T where
  IsCall := IsCall
  key p := callKey (term p)
  resume p a := Φ.plug (ctx p) a

/-- **The frame laws discharge admission of the region of calls**, with the answers of each call's term, when those answers are a
function of the key. -/
theorem admitted {K : Type uK} {R : Type uR} (obs : S → R) (laws : Φ.Laws step Done Inv) (IsCall : S → Prop)
    (ctx : S → C) (term : S → T) (callKey : T → K) (F : K → Set T)
    (decomposes : ∀ p, IsCall p → Inv p ∧ Φ.plug (ctx p) (term p) = p ∧ ¬ Φ.answer (term p))
    (keyed : ∀ p, IsCall p → F (callKey (term p)) = Φ.answers (term p)) :
    (Φ.region IsCall ctx term callKey).Admitted step Done obs F := by
  refine Region.Admitted.of_reachable _ step Done obs ?_ ?_
  · intro p call a member
    obtain ⟨inside, plugged, -⟩ := decomposes p call
    have member' : a ∈ Φ.answers (term p) := (keyed p call) ▸ member
    have reached := (laws.lift_star (c := ctx p) (plugged.symm ▸ inside) member'.1).1
    rw [plugged] at reached
    exact reached
  · intro n p r call steps done
    obtain ⟨inside, plugged, unfinished⟩ := decomposes p call
    rw [← plugged] at steps inside
    obtain ⟨a, answer, m, -, steps', shorter⟩ := laws.factor n (ctx p) (term p) r inside steps done
    exact ⟨a, (keyed p call).symm ▸ answer, m, shorter unfinished, r, steps', done, rfl⟩

/-- **Serving a sound table over the calls of a frame changes no observation.** -/
theorem served_results_eq {K : Type uK} {R : Type uR} (obs : S → R) (laws : Φ.Laws step Done Inv)
    (IsCall : S → Prop) (ctx : S → C) (term : S → T) (callKey : T → K) (F : K → Set T)
    (decomposes : ∀ p, IsCall p → Inv p ∧ Φ.plug (ctx p) (term p) = p ∧ ¬ Φ.answer (term p))
    (keyed : ∀ p, IsCall p → F (callKey (term p)) = Φ.answers (term p)) {memo : K → Option (Set T)}
    (sound : Region.SoundTable memo F) (p : S) :
    results ((Φ.region IsCall ctx term callKey).served step memo) Done obs p = results step Done obs p :=
  Region.served_results_eq _ step Done obs (admitted obs laws IsCall ctx term callKey F decomposes keyed) sound p

/-- **A key that forgets an input the call reads admits no table**: two calls with one key and different answers
have no common entry. -/
theorem not_keyed_of_forgetful {K : Type uK} (Φ : Frame S C T) (IsCall : S → Prop) (term : S → T)
    (callKey : T → K) {p q : S} (callP : IsCall p) (callQ : IsCall q) (same : callKey (term p) = callKey (term q))
    (differ : Φ.answers (term p) ≠ Φ.answers (term q)) :
    ¬ ∃ F : K → Set T, ∀ p, IsCall p → F (callKey (term p)) = Φ.answers (term p) := by
  rintro ⟨F, keyed⟩
  exact differ ((keyed p callP).symm.trans (same ▸ keyed q callQ))

end Frame

/-! ## A context that steps beside the call -/

namespace Interleave

/-- Whether the call is done, and whether the context's own step is done. -/
abbrev State := Bool × Bool

/-- The call steps once; the context steps once, independently. -/
inductive Step : State → State → Prop where
  | call {c : Bool} : Step (false, c) (true, c)
  | context {t : Bool} : Step (t, false) (t, true)

/-- Both done. -/
def Done (s : State) : Prop := s = (true, true)

/-- The call is the first component; the context is the second. -/
def frame : Frame State Bool Bool where
  plug c t := (t, c)
  inner t t' := t = false ∧ t' = true
  answer t := t = true

/-- **The frame laws, with a context step**: the context's step takes place whatever the call. -/
theorem laws : frame.Laws Step Done fun _ => True where
  closed _ _ _ _ := trivial
  lift c t t' _ inner := by
    obtain ⟨rfl, rfl⟩ := inner
    exact .call
  split c t s _ unfinished stepped := by
    change Step (t, c) s at stepped
    cases stepped with
    | call => exact Or.inl ⟨true, ⟨rfl, rfl⟩, rfl⟩
    | context => exact Or.inr ⟨true, rfl, fun _ _ => .context⟩
  busy c t _ unfinished done := by
    have := congrArg Prod.fst done
    exact unfinished this

theorem answers_false : frame.answers false = {true} := by
  ext a
  constructor
  · rintro ⟨-, done⟩
    exact done
  · intro same
    rw [Set.mem_singleton_iff] at same
    subst same
    exact ⟨.single ⟨rfl, rfl⟩, rfl⟩

/-- The calls: the states whose call is not done, keyed by nothing (the call reads nothing). -/
def region : Region State Unit Bool := frame.region (fun s => s.1 = false) Prod.snd Prod.fst fun _ => ()

/-- **Positive, with a context step**: serving the call's answers changes no observation. -/
theorem served_results_eq (p : State) :
    results (region.served Step fun _ => some {true}) Done id p = results Step Done id p :=
  Frame.served_results_eq id laws (fun s => s.1 = false) Prod.snd Prod.fst (fun _ => ()) (fun _ => {true})
    (fun s call => ⟨trivial, rfl, by simp [frame, call]⟩)
    (fun s call => by rw [call, answers_false])
    (fun _ v found => (Option.some.inj found).symm) p

end Interleave

/-! ## Control: a stale read -/

namespace StaleRead

/-- The successors of `a` in a graph. -/
def succs (graph : Finset (ℕ × ℕ)) (a : ℕ) : Finset ℕ := (graph.filter fun e => e.1 = a).image Prod.snd

/-- A run of the program `call 1; add-edge (1, 3); call 1`: the graph, its revision, the program counter, and
the answers printed so far. -/
structure State where
  graph : Finset (ℕ × ℕ)
  revision : ℕ
  pc : ℕ
  printed : List (Finset ℕ)

/-- The program's step: a call prints the successors of `1`; the edit adds the edge `(1, 3)` and advances the
revision. -/
inductive Step : State → State → Prop where
  | call {s : State} : s.pc = 0 ∨ s.pc = 2 →
      Step s ⟨s.graph, s.revision, s.pc + 1, s.printed ++ [succs s.graph 1]⟩
  | add {s : State} : s.pc = 1 → Step s ⟨insert (1, 3) s.graph, s.revision + 1, 2, s.printed⟩

/-- Completed: past the last instruction. -/
def Done (s : State) : Prop := s.pc = 3

/-- The start: the graph with the one edge `(1, 2)`, at revision zero. -/
def start : State := ⟨{(1, 2)}, 0, 0, []⟩

/-- The graph at each revision of this run. -/
def graphAt (revision : ℕ) : Finset (ℕ × ℕ) := if revision = 0 then {(1, 2)} else {(1, 3), (1, 2)}

/-- The calls: a call instruction, with the graph its revision says. -/
def IsCall (s : State) : Prop := (s.pc = 0 ∨ s.pc = 2) ∧ s.graph = graphAt s.revision

/-- Resume a call with an answer: print it and go on. -/
def resume (s : State) (v : Finset ℕ) : State := ⟨s.graph, s.revision, s.pc + 1, s.printed ++ [v]⟩

/-- **The region keyed by the call's argument alone**, as a memo that follows the definitions keys it. -/
def byArgument : Region State ℕ (Finset ℕ) := ⟨IsCall, fun _ => 1, resume⟩

/-- **The region keyed by the argument and the graph's revision.** -/
def byRevision : Region State (ℕ × ℕ) (Finset ℕ) := ⟨IsCall, fun s => (1, s.revision), resume⟩

theorem step_call_eq {s t : State} (call : s.pc = 0 ∨ s.pc = 2) (h : Step s t) :
    t = resume s (succs s.graph 1) := by
  cases h with
  | call _ => rfl
  | add one => omega

/-- What is printed only grows. -/
theorem printed_prefix {x y : State} (h : ReflTransGen Step x y) : x.printed <+: y.printed := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ last ih =>
      cases last with
      | call _ => exact ih.trans (List.prefix_append _ _)
      | add _ => exact ih

/-- **Keyed by revision, the region is admitted** with the successors in the revision's graph. -/
theorem revision_admitted :
    byRevision.Admitted Step Done State.printed fun k => {succs (graphAt k.2) 1} := by
  refine Region.Admitted.of_reachable _ Step Done State.printed ?_ ?_
  · intro p call a member
    obtain ⟨pc, graph⟩ := call
    have same : a = succs (graphAt p.revision) 1 := member
    subst same
    rw [← graph]
    exact .single (.call pc)
  · intro n p r call steps done
    obtain ⟨pc, graph⟩ := call
    cases n with
    | zero =>
        cases steps.zero_eq
        simp only [Done] at done
        omega
    | succ n =>
        obtain ⟨q, first, rest⟩ := steps.succ_inv
        rw [step_call_eq pc first] at rest
        refine ⟨succs p.graph 1, ?_, n, Nat.lt_succ_self n, r, rest, done, rfl⟩
        show succs p.graph 1 ∈ ({succs (graphAt p.revision) 1} : Set (Finset ℕ))
        rw [graph]
        rfl

/-- The table a run fills at its first call, keyed by revision. -/
def revisionTable : ℕ × ℕ → Option (Set (Finset ℕ)) := fun k => if k = (1, 0) then some {{2}} else none

theorem revisionTable_sound : Region.SoundTable revisionTable fun k => {succs (graphAt k.2) 1} := by
  intro k v found
  unfold revisionTable at found
  by_cases same : k = (1, 0)
  · simp only [same, ↓reduceIte, Option.some.injEq] at found
    subst found
    subst same
    show ({{2}} : Set (Finset ℕ)) = {succs (graphAt 0) 1}
    rw [show succs (graphAt 0) 1 = {2} from by decide]
  · simp [same] at found

/-- **Keyed by revision, serving the table changes nothing the run prints.** -/
theorem revision_served :
    results (byRevision.served Step revisionTable) Done State.printed start =
      results Step Done State.printed start :=
  byRevision.served_results_eq Step Done State.printed revision_admitted revisionTable_sound start

/-- The table a run fills at its first call, keyed by the argument alone. -/
def argumentTable : ℕ → Option (Set (Finset ℕ)) := fun k => if k = 1 then some {{2}} else none

/-- The program prints `{2}` and then `{2, 3}`. -/
theorem program_prints : [{2}, {2, 3}] ∈ results Step Done State.printed start :=
  ⟨_, .head (.call (Or.inl rfl)) (.head (.add rfl) (.single (.call (Or.inr rfl)))), rfl, by decide⟩

/-- At a call, the served run keyed by the argument alone resumes with `{2}`. -/
theorem served_by_argument_call {s t : State} (call : IsCall s) (h : byArgument.served Step argumentTable s t) :
    t = resume s {2} := by
  rcases h with ⟨-, v, found, a, member, rfl⟩ | ⟨miss, -⟩
  · have entry : v = {{2}} := by
      simpa [byArgument, argumentTable] using found.symm
    subst entry
    rw [Set.mem_singleton_iff] at member
    rw [member]
    rfl
  · rcases miss with notCall | none
    · exact absurd call notCall
    · simp [byArgument, argumentTable] at none

/-- **A stale read.** Keyed by the argument alone, the table filled at the first call answers the second call,
made after the edge `(1, 3)` was added, with the first call's answer. The program prints `{2}` and then
`{2, 3}`; no completed served run does. -/
theorem stale_served :
    [{2}, {2, 3}] ∉ results (byArgument.served Step argumentTable) Done State.printed start ∧
      [{2}, {2, 3}] ∈ results Step Done State.printed start := by
  refine ⟨?_, program_prints⟩
  rintro ⟨r, path, done, printed⟩
  have s1 : ∀ t, byArgument.served Step argumentTable start t → t = ⟨{(1, 2)}, 0, 1, [{2}]⟩ :=
    fun t h => served_by_argument_call ⟨Or.inl rfl, rfl⟩ h
  have s2 : ∀ t, byArgument.served Step argumentTable ⟨{(1, 2)}, 0, 1, [{2}]⟩ t →
      t = ⟨{(1, 3), (1, 2)}, 1, 2, [{2}]⟩ := by
    intro t h
    rcases h with ⟨⟨pc, -⟩, -⟩ | ⟨-, stepped⟩
    · simp at pc
    · cases stepped with
      | call pc => simp at pc
      | add _ => rfl
  have s3 : ∀ t, byArgument.served Step argumentTable ⟨{(1, 3), (1, 2)}, 1, 2, [{2}]⟩ t →
      t = ⟨{(1, 3), (1, 2)}, 1, 3, [{2}, {2}]⟩ :=
    fun t h => served_by_argument_call ⟨Or.inr rfl, rfl⟩ h
  have s4 : ∀ t, ¬ byArgument.served Step argumentTable ⟨{(1, 3), (1, 2)}, 1, 3, [{2}, {2}]⟩ t := by
    intro t h
    rcases h with ⟨⟨pc, -⟩, -⟩ | ⟨-, stepped⟩
    · simp at pc
    · cases stepped with
      | call pc => simp at pc
      | add one => simp at one
  rcases path.cases_head with rfl | ⟨t1, h1, path⟩
  · simp [Done, start] at done
  rw [s1 t1 h1] at path
  rcases path.cases_head with rfl | ⟨t2, h2, path⟩
  · simp [Done] at done
  rw [s2 t2 h2] at path
  rcases path.cases_head with rfl | ⟨t3, h3, path⟩
  · simp [Done] at done
  rw [s3 t3 h3] at path
  rcases path.cases_head with rfl | ⟨t4, h4, -⟩
  · exact absurd printed (by decide)
  · exact s4 t4 h4

/-- **Keyed by the argument alone, no table admits the region**: the calls before and after the edit share the key
and have different answers. -/
theorem argument_key_not_admitted :
    ¬ ∃ F : ℕ → Set (Finset ℕ), byArgument.Admitted Step Done State.printed F := by
  rintro ⟨F, admitted⟩
  -- the second call, after the edit, completes with `{2, 3}`; so `{2, 3}` is an answer under the key
  let q : State := ⟨{(1, 3), (1, 2)}, 1, 2, [{2}]⟩
  have callQ : IsCall q := ⟨Or.inr rfl, rfl⟩
  obtain ⟨a, member, m, shorter, r', rest, -, same⟩ :=
    admitted.factor 1 q _ callQ (.head (.call (Or.inr rfl)) (.refl _)) rfl
  have m0 : m = 0 := by omega
  subst m0
  have r'eq := rest.zero_eq
  subst r'eq
  have later : a = succs {(1, 3), (1, 2)} 1 := by
    have := congrArg List.getLast? same
    simpa [byArgument, resume, q] using this
  -- resumed with `a`, the first call prints `a` first; every completed run of the program prints `{2}` first
  have observed : [a, succs (insert (1, 3) {(1, 2)}) 1] ∈
      results Step Done State.printed (byArgument.resume start a) :=
    ⟨_, .head (.add rfl) (.single (.call (Or.inr rfl))), rfl, rfl⟩
  obtain ⟨r, path, -, printed⟩ := admitted.reach start ⟨Or.inl rfl, rfl⟩ a member observed
  rcases path.cases_head with same' | ⟨t, first, rest'⟩
  · subst same'
    simp [start] at printed
  · rw [step_call_eq (Or.inl rfl) first] at rest'
    have prefix' := printed_prefix rest'
    rw [printed] at prefix'
    have early : succs {(1, 2)} 1 = a := by
      simp only [resume, start, List.nil_append, List.cons_prefix_cons] at prefix'
      exact prefix'.1
    rw [later] at early
    exact absurd early (by decide)

end StaleRead

#print axioms Region.served_results_eq
#print axioms Region.served_subset_of_entries_subset
#print axioms Frame.Laws.factor
#print axioms Frame.admitted
#print axioms Frame.served_results_eq
#print axioms Frame.not_keyed_of_forgetful
#print axioms Interleave.laws
#print axioms Interleave.served_results_eq
#print axioms StaleRead.revision_admitted
#print axioms StaleRead.revision_served
#print axioms StaleRead.program_prints
#print axioms StaleRead.stale_served
#print axioms StaleRead.argument_key_not_admitted

end Mettapedia.GSLT.Memo
