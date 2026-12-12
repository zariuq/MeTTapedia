module

public import Mettapedia.Logic.Supervaluation
public import Mettapedia.GSLT.Control.DispatchControls

/-!
# First-match dispatch over a partial answer oracle

The missing information of a dispatch group is the answer oracle of its premises: `answer q = none` means the
question `q` has no answer yet. A completion is a total oracle keeping every answer given (`Completes`).

* `firstMatch_mono`: first match is monotone in the oracle, so a decided outcome is the outcome under every total
  completion (`firstMatch_settled`, an instance of `MonotoneEval.sound`).
* **Never falling through is forced** (`guard_pending_forced`): where an unanswered guard fires the arm under one
  completion and passes it under another, every sound policy waits; the policy that reads "no answer" as "no" is
  unsound (`fallThrough_unsound`).
* **Premises in parallel** (`Control.run`): the lowered rules reject at a premise on its own answer, so an arm's
  premises combine by the strong Kleene conjunction, each asked once the bindings it reads are known.
  * Premises in order are the other point: sound, not exact (`sequential_not_exact`). An arm whose first guard has no
    answer and whose second answers no falls through under every completion, yet the sequential verdict waits.
  * Premises in parallel decide it (`parallel_settles`).
  * **Closed premises in parallel are exact** (`verdict_exact_closed`): premises that bind nothing, asking distinct
    questions, each with an answer it fits and one it does not.
  * **Across a dependency, exactness is visibility** (`Logic.Supervaluation.exact_seq_iff`): a premise reading an
    unknown binding is not asked, which is exact only where the waiting premise is visible in the outcome. When the
    dependent premise answers no to every question it could ask, it is not (`dependent_invisible`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Supervaluation.FirstMatchDispatch

open Mettapedia.Logic.Supervaluation
open Mettapedia.GSLT.Control

section General

variable {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V} {Label Question Result : Type}

/-- A decided outcome of first match; a pending one is no outcome yet. -/
def decidedOutcome : Resolution Label Result → Option (Resolution Label Result)
  | .pending _ => none
  | r => some r

theorem decidedOutcome_eq_some {r r' : Resolution Label Result} :
    decidedOutcome r = some r' ↔ r = r' ∧ r'.decided = true := by
  cases r <;> cases r' <;> simp [decidedOutcome, Resolution.decided]

theorem stepPremise_extends {answer answer' : Question → Option V.Term} (extends_ : Extends answer answer')
    (p : Premise sig Question) {k' k : List (Option V.Term)} (informs : Informs k' k) :
    Below (stepPremise answer p k').1 (stepPremise answer' p k).1 ∧
      Informs (k' ++ (stepPremise answer p k').2) (k ++ (stepPremise answer' p k).2) := by
  have unknown : Informs (k' ++ List.replicate p.shape.holeCount none) (k ++ (stepPremise answer' p k).2) := by
    refine informs.append ?_
    have := Informs.unknown (stepPremise answer' p k).2
    rwa [stepPremise_length] at this
  cases asked : p.question? k' with
  | none =>
      have step : stepPremise answer p k' = (none, List.replicate p.shape.holeCount none) := by
        simp [stepPremise, asked]
      rw [step]
      exact ⟨.inl rfl, unknown⟩
  | some q =>
      have asked' := p.question?_informs informs asked
      cases answered : answer q with
      | none =>
          have step : stepPremise answer p k' = (none, List.replicate p.shape.holeCount none) := by
            simp [stepPremise, asked, answered]
          rw [step]
          exact ⟨.inl rfl, unknown⟩
      | some a =>
          have same : stepPremise answer p k' = stepPremise answer' p k := by
            simp only [stepPremise, asked, asked', answered, extends_ q a answered]
          rw [same]
          exact ⟨.inr rfl, informs.append (.refl _)⟩

/-- **The verdict of premises is monotone** in the oracle and in the known bindings. -/
theorem runKnown_extends {answer answer' : Question → Option V.Term} (extends_ : Extends answer answer') :
    ∀ (ps : List (Premise sig Question)) {k' k : List (Option V.Term)}, Informs k' k →
      Below (runKnown answer ps k').1 (runKnown answer' ps k).1
  | [], _, _, _ => .inr rfl
  | p :: ps, _, _, informs => by
      obtain ⟨first, rest⟩ := stepPremise_extends extends_ p informs
      exact kleeneAnd_below first (runKnown_extends extends_ ps rest)

theorem stepPremise_fit_extends {answer answer' : Question → Option V.Term} (extends_ : Extends answer answer')
    {p : Premise sig Question} {k : List (Option V.Term)} (fitted : (stepPremise answer p k).1 = some true) :
    stepPremise answer' p k = stepPremise answer p k := by
  cases asked : p.question? k with
  | none => simp [stepPremise, asked] at fitted
  | some q =>
      cases answered : answer q with
      | none => simp [stepPremise, asked, answered] at fitted
      | some a => simp only [stepPremise, asked, answered, extends_ q a answered]

/-- Where all premises fit, a larger oracle fits them the same way. -/
theorem runKnown_fires_extends {answer answer' : Question → Option V.Term} (extends_ : Extends answer answer') :
    ∀ (ps : List (Premise sig Question)) (k : List (Option V.Term)) {k'' : List (Option V.Term)},
      runKnown answer ps k = (some true, k'') → runKnown answer' ps k = (some true, k'')
  | [], _, _, fired => fired
  | p :: ps, k, k'', fired => by
      simp only [runKnown, Prod.mk.injEq] at fired ⊢
      obtain ⟨both, final⟩ := fired
      obtain ⟨first, rest⟩ := kleeneAnd_eq_some_true.mp both
      rw [stepPremise_fit_extends extends_ first]
      have later := runKnown_fires_extends extends_ ps (k ++ (stepPremise answer p k).2)
        (k'' := k'') (Prod.ext rest final)
      rw [later]
      exact ⟨by rw [first]; rfl, rfl⟩

/-- The outcome of premises is monotone in the oracle. -/
theorem run_mono {answer answer' : Question → Option V.Term} (extends_ : Extends answer answer')
    (ps : List (Premise sig Question)) (σ : List V.Term) (o : Run V) (ran : run answer ps σ = o)
    (decided : o.decided = true) : run answer' ps σ = o := by
  cases o with
  | fires σ'' =>
      unfold run at ran ⊢
      rcases h : runKnown answer ps (σ.map some) with ⟨v, k⟩
      rw [h] at ran
      rcases v with _ | (_ | _) <;> simp only [Run.fires.injEq, reduceCtorEq] at ran
      rw [runKnown_fires_extends extends_ ps _ h]
      exact congrArg Run.fires ran
  | fails =>
      rw [run_fails_iff] at ran ⊢
      rcases runKnown_extends extends_ ps (Informs.refl (σ.map some)) with unknown | same
      · rw [ran] at unknown; cases unknown
      · rw [← same, ran]
  | waits => cases decided

/-- **First match is monotone in the oracle**: a decided outcome survives every extension. -/
theorem firstMatch_mono {answer answer' : Question → Option V.Term} (extends_ : Extends answer answer') :
    ∀ (arms : List (Arm sig Label Question Result)) (t : V.Term) (r : Resolution Label Result),
      firstMatch answer arms t = r → r.decided = true → firstMatch answer' arms t = r
  | [], _, _, matched, _ => matched
  | arm :: rest, t, r, matched, decided => by
      cases bound : arm.shape.binds t with
      | none =>
          rw [firstMatch_skip answer bound] at matched
          rw [firstMatch_skip answer' bound]
          exact firstMatch_mono extends_ rest t r matched decided
      | some σ =>
          cases ran : run answer arm.premises σ with
          | fires σ' =>
              rw [firstMatch_fire answer bound ran] at matched
              rw [firstMatch_fire answer' bound (run_mono extends_ _ _ _ ran rfl), matched]
          | fails =>
              rw [firstMatch_pass answer bound ran] at matched
              rw [firstMatch_pass answer' bound (run_mono extends_ _ _ _ ran rfl)]
              exact firstMatch_mono extends_ rest t r matched decided
          | waits =>
              rw [firstMatch_wait answer bound ran] at matched
              subst matched
              cases decided

theorem verdict_true_closed {answer : Question → Option V.Term} {σ : List V.Term} :
    ∀ {ps : List (Premise sig Question)}, (∀ p ∈ ps, p.Closed) → (∀ p ∈ ps, p.verdictOn answer σ = some true) →
      verdict answer ps σ = some true
  | [], _, _ => rfl
  | p :: ps, closed, fitted => by
      rw [verdict_cons_closed answer (closed p (List.mem_cons_self ..)), fitted p (List.mem_cons_self ..),
        verdict_true_closed (fun q member => closed q (List.mem_cons_of_mem _ member))
          (fun q member => fitted q (List.mem_cons_of_mem _ member))]
      rfl

theorem verdict_false_closed {answer : Question → Option V.Term} {σ : List V.Term} :
    ∀ {ps : List (Premise sig Question)}, (∀ p ∈ ps, p.Closed) → ∀ p ∈ ps, p.verdictOn answer σ = some false →
      verdict answer ps σ = some false
  | [], _, _, member, _ => by cases member
  | q :: ps, closed, p, member, misfit => by
      rw [verdict_cons_closed answer (closed q (List.mem_cons_self ..))]
      rcases List.mem_cons.mp member with rfl | later
      · rw [misfit]; rfl
      · rw [verdict_false_closed (fun r member => closed r (List.mem_cons_of_mem _ member)) p later misfit]
        exact kleeneAnd_false_right _

theorem verdict_waits_closed {answer : Question → Option V.Term} {σ : List V.Term} :
    ∀ {ps : List (Premise sig Question)}, (∀ p ∈ ps, p.Closed) → verdict answer ps σ = none →
      (∀ p ∈ ps, p.verdictOn answer σ ≠ some false) ∧ ∃ p ∈ ps, p.verdictOn answer σ = none
  | [], _, waits => by cases waits
  | q :: ps, closed, waits => by
      have closedRest := fun r member => closed r (List.mem_cons_of_mem _ member)
      rw [verdict_cons_closed answer (closed q (List.mem_cons_self ..))] at waits
      rcases kleeneAnd_eq_none.mp waits with ⟨hq, hrest⟩ | ⟨hq, hrest⟩ | ⟨hq, hrest⟩
      · obtain ⟨noFalse, p, member, pending⟩ := verdict_waits_closed closedRest hrest
        refine ⟨fun r member' => ?_, q, List.mem_cons_self .., hq⟩
        rcases List.mem_cons.mp member' with rfl | later
        · rw [hq]; simp
        · exact noFalse r later
      · refine ⟨fun r member' => ?_, q, List.mem_cons_self .., hq⟩
        rcases List.mem_cons.mp member' with rfl | later
        · rw [hq]; simp
        · intro misfit
          rw [verdict_false_closed closedRest r later misfit] at hrest
          cases hrest
      · obtain ⟨noFalse, p, member, pending⟩ := verdict_waits_closed closedRest hrest
        refine ⟨fun r member' => ?_, p, List.mem_cons_of_mem _ member, pending⟩
        rcases List.mem_cons.mp member' with rfl | later
        · rw [hq]; simp
        · exact noFalse r later

/-- The verdict of premises is monotone in the oracle. -/
theorem verdict_monotoneEval (ps : List (Premise sig Question)) (σ : List V.Term) :
    MonotoneEval fun answer : Question → Option V.Term => verdict answer ps σ := by
  intro o o' extends_ r decided
  rcases runKnown_extends extends_ ps (Informs.refl (σ.map some)) with unknown | same
  · exact absurd (unknown.symm.trans decided) (by simp)
  · exact same.symm.trans decided

/-- **Closed premises in parallel are exact**: where premises that bind nothing ask distinct questions, and each has an
answer it fits and one it does not, their parallel verdict is yes or no exactly when every completion of the oracle
says so, and waits exactly when two completions disagree. -/
theorem verdict_exact_closed {ps : List (Premise sig Question)} {σ : List V.Term} (closed : ∀ p ∈ ps, p.Closed)
    (distinct : (ps.map fun p => p.ask σ).Nodup)
    (twoSided : ∀ p ∈ ps, (∃ a, p.shape.fits a = true) ∧ ∃ b, p.shape.fits b = false) :
    Exact Completes (fun total => verdict (fun q => some (total q)) ps σ) fun o => (verdict o ps σ).map some := by
  classical
  refine exact_iff.mpr ⟨(verdict_monotoneEval ps σ).sound, fun o _ waiting => ?_⟩
  have waits : verdict o ps σ = none := by simpa using waiting
  obtain ⟨noFalse, p₀, member₀, pending₀⟩ := verdict_waits_closed closed waits
  have unanswered₀ : o (p₀.ask σ) = none := by
    simp only [Premise.verdictOn, Option.map_eq_none_iff] at pending₀
    exact pending₀
  let fitting : Premise sig Question → V.Term := fun p =>
    if h : p ∈ ps then Classical.choose (twoSided p h).1 else Classical.choose (twoSided p₀ member₀).1
  let fill : Question → V.Term := fun q =>
    if h : ∃ p ∈ ps, p.ask σ = q then fitting (Classical.choose h) else fitting p₀
  let c₁ : Question → V.Term := fun q => (o q).getD (fill q)
  let miss : V.Term := Classical.choose (twoSided p₀ member₀).2
  let c₂ : Question → V.Term := fun q => if q = p₀.ask σ then miss else c₁ q
  have completes₁ : Completes o c₁ := fun q a given => by simp [c₁, given]
  have completes₂ : Completes o c₂ := fun q a given => by
    have different : q ≠ p₀.ask σ := fun same => by rw [same, unanswered₀] at given; cases given
    simp [c₂, different, c₁, given]
  have fits₁ : ∀ p ∈ ps, p.verdictOn (fun q => some (c₁ q)) σ = some true := by
    intro p member
    simp only [Premise.verdictOn, Option.map_some, Option.some.injEq]
    cases given : o (p.ask σ) with
    | some a =>
        have answered : p.verdictOn o σ = some (p.shape.fits a) := by simp [Premise.verdictOn, given]
        have : p.shape.fits a ≠ false := fun misfit => noFalse p member (by rw [answered, misfit])
        simpa [c₁, given] using this
    | none =>
        have found : ∃ p' ∈ ps, p'.ask σ = p.ask σ := ⟨p, member, rfl⟩
        have chosen := Classical.choose_spec found
        have same : Classical.choose found = p :=
          List.inj_on_of_nodup_map distinct chosen.1 member chosen.2
        simp only [c₁, given, Option.getD_none, fill, found, ↓reduceDIte, same, fitting, member]
        exact Classical.choose_spec (twoSided p member).1
  have yes₁ : verdict (fun q => some (c₁ q)) ps σ = some true := verdict_true_closed closed fits₁
  have no₂ : verdict (fun q => some (c₂ q)) ps σ = some false := by
    refine verdict_false_closed closed p₀ member₀ ?_
    simp only [Premise.verdictOn, c₂, ↓reduceIte, Option.map_some]
    exact congrArg some (Classical.choose_spec (twoSided p₀ member₀).2)
  exact ⟨c₁, c₂, completes₁, completes₂, by simp [yes₁, no₂]⟩

theorem firstMatch_monotoneEval (arms : List (Arm sig Label Question Result)) (t : V.Term) :
    MonotoneEval fun answer : Question → Option V.Term => decidedOutcome (firstMatch answer arms t) := by
  intro o o' extends_ r decided
  obtain ⟨matched, hr⟩ := decidedOutcome_eq_some.mp decided
  exact decidedOutcome_eq_some.mpr ⟨firstMatch_mono extends_ arms t r matched hr, hr⟩

/-- **First match is a sound policy** for the supervaluation over total completions of the oracle. -/
theorem firstMatch_sound (arms : List (Arm sig Label Question Result)) (t : V.Term) :
    Sound Completes (fun total => decidedOutcome (firstMatch (fun q => some (total q)) arms t))
      fun answer => (decidedOutcome (firstMatch answer arms t)).map some :=
  (firstMatch_monotoneEval arms t).sound

/-- A decided outcome of first match is the outcome under every total completion of the oracle. -/
theorem firstMatch_settled {answer : Question → Option V.Term} {arms : List (Arm sig Label Question Result)}
    {t : V.Term} {r : Resolution Label Result} (matched : firstMatch answer arms t = r) (decided : r.decided = true)
    (total : Question → V.Term) (completes : Completes answer total) :
    firstMatch (fun q => some (total q)) arms t = r :=
  firstMatch_mono ((completes_iff_extends answer total).mp completes) arms t r matched decided

end General

/-! ## Controls on the dispatch controls' language -/

section Controls

open DispatchControls

/-- The total oracle answering every open question with a default. -/
def completeWith (default : Term) (q : Question) : Term := (answer q).getD default

theorem completes_completeWith (default : Term) : Completes answer (completeWith default) :=
  fun q a given => by simp [completeWith, given]

/-- **Never falling through is forced**: the unanswered guard fires the arm under one completion and passes it to the
default under another, so every sound policy waits. -/
theorem guard_pending_forced :
    Disagree Completes
      (fun total => decidedOutcome (firstMatch (fun q => some (total q)) [guardedArm none, fallbackArm] (askTag a)))
      answer :=
  ⟨completeWith (decision true), completeWith (decision false), completes_completeWith _, completes_completeWith _,
    fun same => by
      have fired : decidedOutcome (firstMatch (fun q => some (completeWith (decision true) q))
          [guardedArm none, fallbackArm] (askTag a)) = some (.dispatched .guarded .ok) := rfl
      have passed : decidedOutcome (firstMatch (fun q => some (completeWith (decision false) q))
          [guardedArm none, fallbackArm] (askTag a)) = some (.dispatched .default .fallback) := rfl
      have := fired.symm.trans (same.trans passed)
      cases this⟩

/-- The policy that reads a missing answer as no, falling through to the default. -/
def fallThrough (o : Question → Option Term) : Question → Option Term := fun q => (o q).orElse fun _ => decision false

/-- **Falling through is unsound**: it dispatches to the default where a completion fires the guarded arm. -/
theorem fallThrough_unsound :
    ¬ Sound Completes
      (fun total => decidedOutcome (firstMatch (fun q => some (total q)) [guardedArm none, fallbackArm] (askTag a)))
      fun o => (decidedOutcome (firstMatch (fallThrough o) [guardedArm none, fallbackArm] (askTag a))).map some := by
  intro sound
  have decided : (decidedOutcome (firstMatch (fallThrough answer) [guardedArm none, fallbackArm] (askTag a))).map
      some = some (some (.dispatched .default .fallback)) := rfl
  have := settles_iff.mp (sound answer _ decided) (completeWith (decision true)) (completes_completeWith _)
  have fired : decidedOutcome (firstMatch (fun q => some (completeWith (decision true) q))
      [guardedArm none, fallbackArm] (askTag a)) = some (.dispatched .guarded .ok) := rfl
  have := fired.symm.trans this
  cases this

/-- The bindings of the guarded arms on `askTag a`. -/
theorem guarded_binds (first second : Option Bool) :
    (twoGuards first second).shape.binds (askTag a) = some [a] := rfl

/-- Under every total completion the second guard fails the arm, whatever the first answers. -/
theorem twoGuards_settled (total : Question → Term) (completes : Completes answer total) :
    verdict (fun q => some (total q)) (twoGuards none (some false)).premises [a] = some false := by
  have second : total (.guard (some false)) = decision false := completes _ _ rfl
  refine verdict_false_closed (fun p member => ?_) (yes [] fun _ => .guard (some false)) (by simp [twoGuards]) ?_
  · simp only [twoGuards, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · show (some (total (.guard (some false)))).map _ = some false
    rw [second]
    rfl

/-- **Premises in order are sound, not exact**: under every completion the arm's premises fail, yet premises in order
wait at the first guard. -/
theorem sequential_not_exact :
    Settles Completes (fun total => verdict (fun q => some (total q)) (twoGuards none (some false)).premises [a])
        answer (some false) ∧
      ¬ Exact Completes (fun total => verdict (fun q => some (total q)) (twoGuards none (some false)).premises [a])
        fun o => (sequential o (twoGuards none (some false)).premises [a]).map some := by
  have settled : Settles Completes
      (fun total => verdict (fun q => some (total q)) (twoGuards none (some false)).premises [a]) answer (some false) :=
    settles_iff.mpr fun total completes => twoGuards_settled total completes
  refine ⟨settled, fun exact => ?_⟩
  have := (exact answer ⟨_, completes_completeWith a⟩ _).mpr settled
  have waits : sequential answer (twoGuards none (some false)).premises [a] = none := rfl
  simp [waits] at this

/-- **Premises in parallel settle it**: the arm's verdict is the settled one, and first match falls through to the
default, as under every completion. -/
theorem parallel_settles :
    verdict answer (twoGuards none (some false)).premises [a] = some false ∧
      ∀ total : Question → Term, Completes answer total →
        firstMatch (fun q => some (total q)) [twoGuards none (some false), fallbackArm] (askTag a) =
          firstMatch answer [twoGuards none (some false), fallbackArm] (askTag a) := by
  refine ⟨rfl, fun total completes => ?_⟩
  have decided : firstMatch answer [twoGuards none (some false), fallbackArm] (askTag a) =
      .dispatched .default .fallback := rfl
  rw [decided]
  exact firstMatch_settled decided rfl total completes

/-- **A boundary that is not visible**: the second premise reads the binding of the first, and answers no whatever it
reads, so every completion fails the arm; the premise is not asked while that binding is unknown, and the verdict
waits. Waiting across a dependency is exact only where the waiting premise is visible in the outcome. -/
theorem dependent_invisible :
    Settles Completes (fun total => verdict (fun q => some (total q)) (dependent none).premises [a]) answer
        (some false) ∧
      verdict answer (dependent none).premises [a] = none := by
  refine ⟨settles_iff.mpr fun total completes => ?_, rfl⟩
  have second : total (.guard (some false)) = decision false := completes _ _ rfl
  have misfit : (Shape.con Op.yes [] : Shape Op).binds (total (.guard (some false))) = none := by rw [second]; rfl
  have first : stepPremise (fun q => some (total q))
      (⟨[], fun _ => .guard none, Sorts.decision, hole⟩ : Premise signature Question) [some a] =
      (some true, [some (total (.guard none))]) := rfl
  have next : stepPremise (fun q => some (total q)) (yes [1] fun _ => .guard (some false))
      [some a, some (total (.guard none))] = (some false, []) := by
    simp only [stepPremise, Premise.question?, yes]
    simp [unknownAt, misfit]
    rfl
  show (runKnown _ [(⟨[], fun _ => .guard none, Sorts.decision, hole⟩ : Premise signature Question),
    yes [1] fun _ => .guard (some false)] [some a]).1 = _
  simp only [runKnown, first]
  rw [show [some a] ++ [some (total (.guard none))] = [some a, some (total (.guard none))] from rfl, next]
  rfl

/-- **Strong Kleene decides it**: the order-free conjunction of the two closed guards' verdicts is false. -/
theorem kleene_decides :
    kleeneAnd ((answer (.guard none)).map (yes [] fun _ => Question.guard none).shape.fits)
      ((answer (.guard (some false))).map (yes [] fun _ => Question.guard (some false)).shape.fits) = some false := rfl

end Controls

end Mettapedia.Logic.Supervaluation.FirstMatchDispatch
