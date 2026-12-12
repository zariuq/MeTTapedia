module

public import Mettapedia.GSLT.Control.Dispatch

/-!
# Judgment systems: dispatch groups whose premises ask one another

A judgment answers question terms with answer terms. A group of a judgment is a dispatch group whose arms' results are
answer terms and whose premises ask questions of the same or other judgments. A step relation that is closed under the
lowered rules of every group (`Group.Closed`) contains the answers of a specification `answer`:

* `Group.derives`: where first match over the group's arms dispatches to an answer, with the specification answering
  its premises, and every question the arms' premises ask is below the input and already answered by the step, the step
  answers the input.
* `complete`: by well-founded induction, a step relation answers every question the specification answers, when each
  answered question is answered by some group from questions below it.
* `agrees`: a deterministic such step relation answers nothing else on those questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

variable {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V}

/-- Every question the premises ask, along the specification's answers, satisfies `P`: the premises run in parallel,
so a premise is asked once the bindings it reads are known, whatever its earlier siblings answered. -/
def AskedWithin (answer : V.Term → Option V.Term) (P : V.Term → Prop) :
    List (Premise sig V.Term) → List (Option V.Term) → Prop
  | [], _ => True
  | p :: ps, known => (∀ q, p.question? known = some q → P q) ∧
      AskedWithin answer P ps (known ++ (stepPremise answer p known).2)

variable {d : Declaration V} {answer : V.Term → Option V.Term} {step : V.Term → V.Term → Prop}

theorem Fits.transfer {P : V.Term → Prop} (answered : ∀ q a, P q → answer q = some a → step q a) :
    ∀ {ps : List (Premise sig V.Term)} {σ σ'' : List V.Term}, Fits (graph answer) ps σ σ'' →
      AskedWithin answer P ps (σ.map some) → Fits step ps σ σ''
  | _, _, _, .done, _ => .done
  | p :: _, σ, _, .fit (σ' := σ') asked bound rest, within => by
      have asked' : answer (p.ask σ) = some _ := asked
      have step' : stepPremise answer p (σ.map some) = (some true, σ'.map some) := by
        simp [stepPremise, Premise.question?_map_some, asked', bound]
      have later := within.2
      rw [step', ← List.map_append] at later
      exact .fit (answered _ _ (within.1 _ (Premise.question?_map_some p σ)) asked) bound
          (Fits.transfer answered rest later)

theorem Rejects.transfer {P : V.Term → Prop} (answered : ∀ q a, P q → answer q = some a → step q a) :
    ∀ {ps : List (Premise sig V.Term)} {known' : List (Option V.Term)}, Rejects d (graph answer) ps known' →
      ∀ {known : List (Option V.Term)}, Informs known' known → AskedWithin answer P ps known → Rejects d step ps known'
  | _, _, .here asked given member fitted, known, informs, within =>
      .here asked (answered _ _ (within.1 _ (Premise.question?_informs informs asked)) given) member fitted
  | p :: _, _, .fit (σ' := σ') asked given bound rest, known, informs, within => by
      have asked' := Premise.question?_informs informs asked
      have given' : answer _ = some _ := given
      have step' : stepPremise answer p known = (some true, σ'.map some) := by
        simp [stepPremise, asked', given', bound]
      have later := within.2
      rw [step'] at later
      exact .fit asked (answered _ _ (within.1 _ asked') given) bound
        (Rejects.transfer answered rest (informs.append (.refl _)) later)
  | p :: _, _, .skip rest, known, informs, within => by
      have unknown := Informs.unknown (stepPremise answer p known).2
      rw [stepPremise_length] at unknown
      exact .skip (Rejects.transfer answered rest (informs.append unknown) within.2)

/-- Runs under the specification's answers are runs under a step relation that answers every asked question as the
specification does. -/
theorem Runs.transfer {P : V.Term → Prop} (answered : ∀ q a, P q → answer q = some a → step q a)
    {ps : List (Premise sig V.Term)} {σ : List V.Term} {outcome : Run V} (runs : Runs d (graph answer) ps σ outcome)
    (within : AskedWithin answer P ps (σ.map some)) : Runs d step ps σ outcome := by
  cases runs with
  | fires fits => exact .fires (fits.transfer answered within)
  | fails rejects => exact .fails (rejects.transfer answered (.refl _) within)

/-- **Questions within `P` whatever they read**: then every question the premises ask is within `P`, on any known
bindings. -/
theorem AskedWithin.of_forall {P : V.Term → Prop} :
    ∀ {ps : List (Premise sig V.Term)}, (∀ p ∈ ps, ∀ xs, P (p.askOn xs)) → ∀ known : List (Option V.Term),
      AskedWithin answer P ps known
  | [], _, _ => trivial
  | p :: ps, all, known => by
      refine ⟨fun q asked => ?_, AskedWithin.of_forall (fun r member => all r (List.mem_cons_of_mem _ member)) _⟩
      obtain ⟨xs, rfl⟩ := Premise.question?_askOn asked
      exact all p (List.mem_cons_self ..) xs

/-- Nothing is asked once a position every premise reads is unknown. -/
theorem asked_blocked {P : V.Term → Prop} {n : Nat} :
    ∀ {ps : List (Premise sig V.Term)} {known : List (Option V.Term)}, (∀ p ∈ ps, n ∈ p.reads) →
      known[n]? = some none → AskedWithin answer P ps known
  | [], _, _, _ => trivial
  | p :: ps, known, reads, unknown => by
      refine ⟨fun q asked => ?_, asked_blocked (fun q member => reads q (List.mem_cons_of_mem _ member)) ?_⟩
      · have blocked : p.reads.any (unknownAt known) = true :=
          List.any_eq_true.mpr ⟨n, reads p (List.mem_cons_self ..), by simp [unknownAt, unknown]⟩
        simp [Premise.question?, blocked] at asked
      · have below : n < known.length := by
          by_contra above
          rw [List.getElem?_eq_none (Nat.le_of_not_lt above)] at unknown
          cases unknown
        rw [List.getElem?_append_left below]
        exact unknown

variable {Label : Type}

/-- Lowered rules under the specification's answers are lowered rules under such a step relation. -/
theorem Lowered.transfer {P : V.Term → Prop} (answered : ∀ q a, P q → answer q = some a → step q a)
    {t : V.Term} :
    ∀ {arms : List (Arm sig Label V.Term V.Term)} {r : Resolution Label V.Term},
      (∀ arm ∈ arms, ∀ σ, arm.shape.binds t = some σ → AskedWithin answer P arm.premises (σ.map some)) →
      Lowered d (graph answer) arms t r → Lowered d step arms t r := by
  intro arms r within lowered
  induction lowered with
  | fire bound runs =>
      exact .fire bound (runs.transfer answered (within _ (List.mem_cons_self ..) _ bound))
  | reject bound runs _ ih =>
      exact .reject bound (runs.transfer answered (within _ (List.mem_cons_self ..) _ bound))
        (ih fun a member => within a (List.mem_cons_of_mem _ member))
  | miss member fitted _ ih => exact .miss member fitted (ih fun a member => within a (List.mem_cons_of_mem _ member))
  | exhausted => exact .exhausted

/-- **A group of a judgment**: its question constructor, the head, and arms whose results are answers. -/
structure Group (sig : SortedSignature V) (Label : Type) where
  head : V.Con
  arms : List (Arm sig Label V.Term V.Term)

/-- A step relation closed under the lowered rules of a group, its answers' complements in the value view of `d`. -/
def Group.Closed (d : Declaration V) (step : V.Term → V.Term → Prop) (g : Group sig Label) : Prop :=
  ∀ t ts l r, V.view t = some (g.head, ts) → ConformsArgs (sig.values d) ((sig.values d).arguments g.head) ts →
    Lowered d step g.arms t (.dispatched l r) → step t r

/-- **A closed step relation answers what the group dispatches**, once it answers the questions the arms ask. -/
theorem Group.derives {g : Group sig Label} (closed : g.Closed d step) {t : V.Term} {ts : List V.Term}
    (viewed : V.view t = some (g.head, ts))
    (conforming : ConformsArgs (sig.values d) ((sig.values d).arguments g.head) ts)
    (sound : ∀ arm ∈ g.arms, arm.Sound d answer g.head) {P : V.Term → Prop}
    (within : ∀ arm ∈ g.arms, ∀ σ, arm.shape.binds t = some σ → AskedWithin answer P arm.premises (σ.map some))
    (answered : ∀ q a, P q → answer q = some a → step q a) {l : Label} {r : V.Term}
    (fired : firstMatch answer g.arms t = .dispatched l r) : step t r :=
  closed t ts l r viewed conforming
    (((lowered_iff d answer viewed conforming sound).mpr ⟨fired, rfl⟩).transfer answered within)

/-- A dispatched outcome comes from an arm whose shape fits. -/
theorem firstMatch_fitting_of_dispatched : ∀ {arms : List (Arm sig Label V.Term V.Term)} {t : V.Term} {l : Label}
    {r : V.Term}, firstMatch answer arms t = .dispatched l r → ∃ arm ∈ arms, arm.shape.fits t = true
  | [], _, _, _, fired => by cases fired
  | arm :: rest, t, l, r, fired => by
      cases bound : arm.shape.binds t with
      | none =>
          rw [firstMatch_skip answer bound] at fired
          obtain ⟨other, member, fitted⟩ := firstMatch_fitting_of_dispatched fired
          exact ⟨other, List.mem_cons_of_mem _ member, fitted⟩
      | some σ => exact ⟨arm, List.mem_cons_self .., fits_of_binds bound⟩

/-- Exclusive lowered rules under the specification's answers are exclusive lowered rules under such a step relation. -/
theorem ExclusiveLowered.transfer {P : V.Term → Prop} (answered : ∀ q a, P q → answer q = some a → step q a)
    {arms : List (Arm sig Label V.Term V.Term)} {t : V.Term}
    (within : ∀ arm ∈ arms, ∀ σ, arm.shape.binds t = some σ → AskedWithin answer P arm.premises (σ.map some))
    {r : Resolution Label V.Term} (lowered : ExclusiveLowered d (graph answer) arms t r) :
    ExclusiveLowered d step arms t r := by
  cases lowered with
  | fire member bound runs => exact .fire member bound (runs.transfer answered (within _ member _ bound))
  | reject member bound runs => exact .reject member bound (runs.transfer answered (within _ member _ bound))

/-- A step relation closed under the exclusive lowered rules of a group: two rules per arm, no order. -/
def Group.ExclusiveClosed (d : Declaration V) (step : V.Term → V.Term → Prop) (g : Group sig Label) : Prop :=
  ∀ t ts l r, V.view t = some (g.head, ts) → ConformsArgs (sig.values d) ((sig.values d).arguments g.head) ts →
    ExclusiveLowered d step g.arms t (.dispatched l r) → step t r

/-- **A step relation closed under an exclusive group's rules answers what it dispatches**, once it answers the
questions the arms ask. -/
theorem Group.derives_exclusive {g : Group sig Label} (exclusive : Exclusive g.arms) (closed : g.ExclusiveClosed d step)
    {t : V.Term} {ts : List V.Term} (viewed : V.view t = some (g.head, ts))
    (conforming : ConformsArgs (sig.values d) ((sig.values d).arguments g.head) ts)
    (sound : ∀ arm ∈ g.arms, arm.Sound d answer g.head) {P : V.Term → Prop}
    (within : ∀ arm ∈ g.arms, ∀ σ, arm.shape.binds t = some σ → AskedWithin answer P arm.premises (σ.map some))
    (answered : ∀ q a, P q → answer q = some a → step q a) {l : Label} {r : V.Term}
    (fired : firstMatch answer g.arms t = .dispatched l r) : step t r := by
  obtain ⟨arm, member, fitted⟩ := firstMatch_fitting_of_dispatched fired
  exact closed t ts l r viewed conforming
    (((exclusiveLowered_iff d answer exclusive sound member fitted).mpr ⟨fired, rfl⟩).transfer answered within)

omit [DecidableEq V.Con] in
/-- **Completeness**: when every question the specification answers is answered by the step relation from the answers
of questions below it, the step relation answers every question as the specification does. -/
theorem complete {Below : V.Term → V.Term → Prop} (wellFounded : WellFounded Below)
    (local_ : ∀ t r, answer t = some r → (∀ q a, Below q t → answer q = some a → step q a) → step t r) :
    ∀ t r, answer t = some r → step t r := by
  intro t
  induction t using wellFounded.induction with
  | _ t ih => exact fun r answered => local_ t r answered fun q a below => ih q below a

omit [DecidableEq V.Con] in
/-- **Agreement**: a deterministic complete step relation answers nothing else where the specification answers. -/
theorem agrees (completeness : ∀ t r, answer t = some r → step t r)
    (deterministic : ∀ t r r', step t r → step t r' → r = r') {t r r' : V.Term} (answered : answer t = some r)
    (stepped : step t r') : r' = r :=
  deterministic t r' r stepped (completeness t r answered)

end Mettapedia.GSLT.Control
