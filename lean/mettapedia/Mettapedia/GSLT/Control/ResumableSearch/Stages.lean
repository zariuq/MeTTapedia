module

public import Mettapedia.GSLT.Control.ResumableSearch.Paths
public import Mettapedia.GSLT.Compilation.Correctness.FairExecution
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
meta import Mettapedia.GSLT.Control.ResumableSearch.Paths
meta import Mettapedia.GSLT.Compilation.Correctness.FairExecution
meta import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-!
# All representatives of the paths of a filtered diagram

A question names two terms at stages `i` and `j`. A probe carries both to a common stage
along two arrows. A local search at each stage presents local witnesses, which exist exactly
when the stage has a finite path. A *representative* is the rank of a listed probe with a
local witness at its stage. Ranks are compared and arrows never are, so two routes that
happen to denote one arrow stay two representatives.

- `search`: the dependent composition of the probe listing and the local presentations.
- `reduces_of_published`: every published representative is a finite path of the realized
  diagram.
- `representative_published`: under an exact listing of probes, every local witness at every
  probe is published, with its probe.
- `reduces_iff`: under a merely cofinal listing, the realized diagram has a path exactly when
  some representative is eventually published. `published_iff_probeSearch` compares the
  existing first-success diagonal: it answers exactly when the cursor has published.
- `authored`: for diagrams of authored presentations, a local witness is the list of
  contractions of a finite path, each at a chosen representative with the reference step's
  witness, closed by a conversion to the target (`authored_adequate`).
- `Examples.later_only`: in the growing diagram every published representative lies at a stage
  after the first, and some representative is published.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Stages

open _root_.CategoryTheory
open Mettapedia.GSLT.IndexedOperational Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Control.FilteredEvaluationSearch (Probe Cofinal probeSearch naturalStages)

/-! ## Probes composed with local searches -/

section Composition

variable {J : Type} [SmallCategory J] (D : J ⥤ OperationalTheory.{0})

/-- **A local search**: at every stage and for every pair of its terms, a presentation of
local witnesses, which exist exactly when the stage has a finite path. -/
structure LocalSearch (E L : Type) where
  Valid : (k : J) → (D.obj k).theory.Term → (D.obj k).theory.Term → L → Prop
  present : (k : J) → (a b : (D.obj k).theory.Term) → Presentation E L (Valid k a b)
  adequate : ∀ k a b, (∃ l, Valid k a b l) ↔ (D.obj k).theory.MultiStep a b

variable {D} {E L : Type} (S : LocalSearch D E L) {i j : J} (probes : Nat → Option (Probe i j))
  (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term)

/-- A representative: the rank of a listed probe and a local witness at its stage, between the
two transported terms. -/
def Represents (r : Nat × L) : Prop :=
  ∃ p, probes r.1 = some p ∧
    S.Valid p.stage ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y) r.2

/-- The local offers at a listed probe, as representatives. -/
def offerAt (rank : Nat) (e : E) (n : Nat) : List (Nat × L) :=
  match probes rank with
  | none => []
  | some p =>
      ((S.present p.stage ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y)).offer e n).map
        fun l => (rank, l)

/-- **Local enumeration composed with the listed diagram search.** A description is a probe
rank and a local description; the work is the local work. -/
def search : Presentation (Nat × E) (Nat × L) (Represents S probes x y) where
  offer g n := offerAt S probes x y g.1 g.2 n
  sound := by
    rintro ⟨rank, e⟩ n ⟨rank', l⟩ member
    simp only [offerAt] at member
    cases listed : probes rank with
    | none => simp [listed] at member
    | some p =>
        rw [listed] at member
        obtain ⟨l', offered, same⟩ := List.mem_map.mp member
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact ⟨p, listed, (S.present _ _ _).sound e n l' offered⟩
  complete := by
    rintro ⟨rank, l⟩ ⟨p, listed, valid⟩
    obtain ⟨e, n, offered⟩ := (S.present _ _ _).complete l valid
    refine ⟨(rank, e), n, ?_⟩
    simp only [offerAt, listed]
    exact List.mem_map.mpr ⟨l, offered, rfl⟩

/-- An exact listing names every probe at some rank. -/
def Lists : Prop := ∀ p : Probe i j, ∃ n, probes n = some p

variable [DecidableEq L]

/-- **Every published representative is a finite path of the realized diagram.** -/
theorem reduces_of_published [IsFilteredOrEmpty J] {s : Schedule (Nat × E)}
    (c : Cursor (batchOf (search S probes x y) s)) {r : Nat × L} (published : r ∈ c.published) :
    (theory D).MultiStep (inject D i x) (inject D j y) := by
  obtain ⟨p, _, valid⟩ := (search S probes x y).published_valid s c published
  exact (FilteredEvaluationSearch.between D x y).mpr
    ⟨p.stage, p.first, p.second, (S.adequate _ _ _).mp ⟨_, valid⟩⟩

/-- **Composing local enumeration with the listed diagram search preserves eventual discovery.**
Under an exact listing, every local witness at every probe is published, with a rank of that
probe, after finitely many rounds of any cursor. -/
theorem representative_published (lists : Lists probes) {s : Schedule (Nat × E)} (covers : s.Covers)
    (c : Cursor (batchOf (search S probes x y) s)) (p : Probe i j) {l : L}
    (valid : S.Valid p.stage ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y) l) :
    ∃ n k, probes n = some p ∧ (n, l) ∈ (c.resume k).published := by
  obtain ⟨n, listed⟩ := lists p
  obtain ⟨k, seen⟩ := (search S probes x y).eventually covers c
    (show Represents S probes x y (n, l) from ⟨p, listed, valid⟩)
  exact ⟨n, k, listed, seen⟩

/-- **The realized diagram has a path exactly when a representative is eventually published.**
A cofinal listing of probes suffices. -/
theorem reduces_iff [IsFilteredOrEmpty J] (cofinal : Cofinal probes) {s : Schedule (Nat × E)}
    (covers : s.Covers) (c : Cursor (batchOf (search S probes x y) s)) :
    (theory D).MultiStep (inject D i x) (inject D j y) ↔ ∃ k r, r ∈ (c.resume k).published := by
  constructor
  · intro path
    obtain ⟨k, f, g, walk⟩ := (FilteredEvaluationSearch.between D x y).mp path
    obtain ⟨n, p, listed, u, hf, hg⟩ := cofinal ⟨k, f, g⟩
    have later := carryPath (D.map u) walk
    change f ≫ u = p.first at hf
    change g ≫ u = p.second at hg
    have transported : (D.obj p.stage).theory.MultiStep ((D.map p.first).mapTerm x)
        ((D.map p.second).mapTerm y) := by
      rw [← hf, ← hg, D.map_comp, D.map_comp]
      exact later
    obtain ⟨l, valid⟩ := (S.adequate _ _ _).mpr transported
    obtain ⟨m, seen⟩ := (search S probes x y).eventually covers c
      (show Represents S probes x y (n, l) from ⟨p, listed, valid⟩)
    exact ⟨m, _, seen⟩
  · rintro ⟨k, r, seen⟩
    exact reduces_of_published S probes x y (c.resume k) seen

/-- **The first-success interface agrees.** The existing diagonal probe search answers exactly
when the all-representative cursor has published something. -/
theorem published_iff_probeSearch [IsFilteredOrEmpty J] (cofinal : Cofinal probes)
    {s : Schedule (Nat × E)} (covers : s.Covers) (c : Cursor (batchOf (search S probes x y) s))
    (test : ∀ k, (D.obj k).theory.Term → (D.obj k).theory.Term → Nat → Bool)
    (localExact : ∀ k a b, (D.obj k).theory.MultiStep a b ↔ ∃ n, test k a b n = true) :
    (∃ k r, r ∈ (c.resume k).published) ↔ ∃ n, ∀ b ≥ n, probeSearch D probes test x y b = true :=
  (reduces_iff S probes x y cofinal covers c).symm.trans
    (FilteredEvaluationSearch.cofinal_search D probes cofinal test localExact x y)

/-- **Routes are compared as words.** Two ranks of one probe give two representatives, both
published, whatever the equality of their arrows. -/
theorem both_ranks_published {s : Schedule (Nat × E)} (covers : s.Covers)
    (c : Cursor (batchOf (search S probes x y) s)) {n n' : Nat} {p : Probe i j}
    (first : probes n = some p) (second : probes n' = some p) {l : L}
    (valid : S.Valid p.stage ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y) l) :
    ∃ k, (n, l) ∈ (c.resume k).published ∧ (n', l) ∈ (c.resume k).published := by
  obtain ⟨k, both⟩ := c.eventually_all (fun _ v => batchOf_complete (search S probes x y) covers v)
    [(n, l), (n', l)] (by
      intro r member
      rcases List.mem_cons.mp member with rfl | rest
      · exact ⟨p, first, valid⟩
      · obtain rfl := List.mem_singleton.mp rest
        exact ⟨p, second, valid⟩)
  exact ⟨k, both _ List.mem_cons_self, both _ (by simp)⟩

end Composition

/-- Over the natural numbers every probe is listed by its stage. -/
theorem naturalStages_lists (i j : Nat) : ∀ p : Probe i j, ∃ n, naturalStages i j n = some p := by
  intro p
  have reached : i ≤ p.stage ∧ j ≤ p.stage := ⟨leOfHom p.first, leOfHom p.second⟩
  refine ⟨p.stage, ?_⟩
  simp only [naturalStages, reached]
  cases p
  congr

/-- A listing of arrows that presents every arrow lists every probe exactly. -/
theorem routeProbes_lists {J : Type} [SmallCategory J] [DecidableEq J]
    {arrows : Nat → Option (ListedStageRoutes.StageArrow J)} (presents : ListedStageRoutes.Presents arrows)
    (i j : J) : ∀ p : Probe i j, ∃ n, ListedStageRoutes.routeProbes arrows i j n = some p := by
  intro p
  obtain ⟨first, firstReads⟩ := presents p.first
  obtain ⟨second, secondReads⟩ := presents p.second
  exact ListedStageRoutes.routeProbes_lists p firstReads secondReads

/-! ## Authored presentations -/

section Authored

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FilteredExecution (Stage Diagram)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence (Response answer)
open Control.FairOccurrenceEnumeration (Enumerates)

local instance : DecidableEq Witness := witnessEq

/-- A contraction of a stage: from a term, at a representative of it, by a reference step with
its witness, to the term the rule makes. -/
def Contraction (s : Stage) (a : Pattern) (evidence : Pattern × Witness) (b : Pattern) : Prop :=
  Equivalent s.provider s.language a evidence.1 ∧
    StepValid s.provider s.language evidence.1 evidence.2 b s.policy

/-- The representatives a premise of the stage may see, as its reading states. -/
def premiseSupply (s : Stage) (hints : List Pattern) : ScopedSearch.Supply :=
  match s.reading with
  | .presentation => ScopedSearch.unchanged
  | .equational => ConditionalSearch.representatives hints s.provider s.language

/-- The equations a premise of the stage may use. -/
def premiseTheory (s : Stage) : Setoid Pattern :=
  match s.reading with
  | .presentation => ⊥
  | .equational => equivalentSetoid s.provider s.language

theorem premiseSupply_exact (s : Stage) (hints : List Pattern) (t : Pattern) :
    Enumerates (fun n => premiseSupply s hints n t) ((premiseTheory s).r t) := by
  rcases s with ⟨lang, env, reading⟩
  cases reading with
  | presentation => exact ScopedSearch.unchanged_exact t
  | equational => exact ConditionalSearch.representatives_exact hints env lang t

/-- Read a returned contraction. -/
def readStep : Response → Option (Witness × Pattern)
  | .inl (.reduced result) => some result
  | _ => none

theorem readStep_iff {v : Response} {p : Witness × Pattern} : readStep v = some p ↔ v = answer p := by
  obtain ⟨w, t⟩ := p
  rcases v with (⟨⟨a, b⟩⟩ | ⟨xs, bs⟩) | bs <;> simp [readStep, answer]

/-- The witnessed contractions at a redex, found at level `n` of the compiled premise search. -/
def fired (s : Stage) (hints : List Pattern) (n : Nat) (a : Pattern) : List (Witness × Pattern) :=
  (ScopedSearch.levelWith
    (Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs.translate .schematic s.provider s.language)
    (premiseSupply s hints) hints n (.inl a)).filterMap readStep

/-- **Every reference step witness at a redex is found**, under either reading. -/
theorem fired_exact (s : Stage) (hints : List Pattern) (a : Pattern) :
    Enumerates (fun n => fired s hints n a) (fun p => StepValid s.provider s.language a p.1 p.2 s.policy) := by
  have turns := ScopedSearch.answers_with (premiseSupply_exact s hints)
    (Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs.translate .schematic
      s.provider s.language) hints (.inl a)
  have valid (w : Witness) (b : Pattern) :
      CallFirings.Returns (CallConversion.compile (premiseTheory s)
        (Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs.translate .schematic
          s.provider s.language)) (.inl a)
          (answer (w, b)) ↔ StepValid s.provider s.language a w b s.policy := by
    rw [CallConversion.returns_iff_valid_at]
    rcases s with ⟨lang, env, reading⟩
    cases reading with
    | presentation =>
        exact ⟨stepValid_presentation_of_equational (theory := ⊥) (fun _ _ => Iff.rfl) w,
          stepValid_equational_of_presentation ⊥ w⟩
    | equational => exact Iff.rfl
  constructor
  · rintro n ⟨w, b⟩ member
    obtain ⟨v, seen, read⟩ := List.mem_filterMap.mp member
    rw [readStep_iff.mp read] at seen
    exact (valid w b).mp (turns.sound n _ seen)
  · rintro ⟨w, b⟩ ok
    obtain ⟨n, later⟩ := turns.complete _ ((valid w b).mpr ok)
    exact ⟨n, fun m le => List.mem_filterMap.mpr ⟨_, later m le, readStep_iff.mpr rfl⟩⟩

/-- The contractions from a term at level `n`: a representative, then a witnessed step there. -/
def contractions (s : Stage) (hints : List Pattern) (n : Nat) (a : Pattern) :
    List ((Pattern × Witness) × Pattern) :=
  (ConditionalSearch.representatives hints s.provider s.language n a).flatMap fun r =>
    (fired s hints n r).map fun p => ((r, p.1), p.2)

theorem contractions_exact (s : Stage) (hints : List Pattern) (a : Pattern) :
    Enumerates (fun n => contractions s hints n a) (fun c => Contraction s a c.1 c.2) := by
  constructor
  · rintro n ⟨⟨r, w⟩, b⟩ member
    obtain ⟨r', at_, rest⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨w', b'⟩, firing, same⟩ := List.mem_map.mp rest
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
    exact ⟨(ConditionalSearch.representatives_exact hints s.provider s.language a).sound n r' at_,
      (fired_exact s hints r').sound n (w', b') firing⟩
  · rintro ⟨⟨r, w⟩, b⟩ ⟨pre, fire⟩
    obtain ⟨i, left⟩ := (ConditionalSearch.representatives_exact hints s.provider s.language a).complete r pre
    obtain ⟨k, right⟩ := (fired_exact s hints r).complete (w, b) fire
    exact ⟨max i k, fun n le => List.mem_flatMap.mpr ⟨r, left n (by omega),
      List.mem_map.mpr ⟨(w, b), right n (by omega), rfl⟩⟩⟩

/-- **The authored local witnesses of a stage are exactly its finite paths.** -/
theorem authored_adequate (s : Stage) (a b : Pattern) :
    (∃ path, Walk (Contraction s) a path (finish a path) ∧
        Equivalent s.provider s.language (finish a path) b) ↔ s.source.closure.Step a b := by
  rw [pathsTo_exists_iff]
  have E := (equivalentSetoid s.provider s.language).iseqv
  constructor
  · rintro ⟨c, related, last⟩
    refine ⟨c, ?_, last⟩
    induction related using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head first _ ih =>
        obtain ⟨⟨r, w⟩, pre, fire⟩ := first
        exact .step ⟨r, _, pre, ⟨w, fire⟩, E.refl _⟩ ih
  · rintro ⟨u, path, same⟩
    have shifted : ∀ start finish, s.source.MultiStep start finish →
        ∀ a', Equivalent s.provider s.language a' start →
          ∃ c, Relation.ReflTransGen (fun p q => ∃ e, Contraction s p e q) a' c ∧
            Equivalent s.provider s.language c finish := by
      intro start finish run
      refine GSLT.MultiStep.rec (S := s.source)
        (motive := fun start finish _ => ∀ a', Equivalent s.provider s.language a' start →
          ∃ c, Relation.ReflTransGen (fun p q => ∃ e, Contraction s p e q) a' c ∧
            Equivalent s.provider s.language c finish) ?_ ?_ run
      · intro t a' eq
        exact ⟨a', .refl, eq⟩
      · rintro first middle last ⟨r, c', pre, ⟨w, fire⟩, post⟩ _ ih a' eq
        obtain ⟨c, related, ends⟩ := ih c' post
        exact ⟨c, .head ⟨(r, w), E.trans eq pre, fire⟩ related, ends⟩
    obtain ⟨c, related, last⟩ := shifted a u path a (E.refl a)
    exact ⟨c, related, E.trans last same⟩

/-- **The authored local search** of a diagram of compiled presentations. A local witness is
the list of contractions of a finite path, each at its chosen representative with the
reference step's witness, closed by a conversion to the target. -/
def authored {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J) (hints : J → List Pattern) :
    LocalSearch D.system Unit (List ((Pattern × Witness) × Pattern)) where
  Valid k a b path := Walk (Contraction (D.stage k)) a path (finish a path) ∧
    Equivalent (D.stage k).provider (D.stage k).language (finish a path) b
  present k a b := pathsTo (contractions_exact (D.stage k) (hints k))
    (ConditionalSearch.representatives (hints k) (D.stage k).provider (D.stage k).language)
    (fun t => ConditionalSearch.representatives_exact (hints k) (D.stage k).provider (D.stage k).language t) a b
  adequate k a b := (authored_adequate (D.stage k) a b).trans (closure_path_iff (D.stage k).source).symm

end Authored

/-! ## A proof that needs a later stage -/

namespace Examples

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FilteredExecution.Examples (growing early)
open Mettapedia.GSLT.Compilation.Correctness.FairExecution.Examples (aliases)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.Controls (atom)

local instance : DecidableEq Witness := witnessEq

/-- The question of the growing diagram: from `Ask` to `Done`, both at the first stage. -/
abbrev question :=
  search (authored growing aliases) (naturalStages 0 0) (atom "Ask") (atom "Done")

theorem naturalStages_stage {i j n : Nat} {p : Probe i j} (listed : naturalStages i j n = some p) :
    p.stage = n := by
  unfold naturalStages at listed
  split at listed
  · cases listed
    rfl
  · cases listed

/-- The diagonal over probe ranks, with the single local description. -/
def ranks (n : Nat) : Option (Nat × Unit) := some (n, ())

theorem ranks_onto (g : Nat × Unit) : ∃ k, ranks k = some g := ⟨g.1, rfl⟩

/-- At the first stage there is no local witness: its language has no rule. -/
theorem first_stage_empty (first second : (0 : Nat) ⟶ 0) (l : List ((Pattern × Witness) × Pattern)) :
    ¬ (authored growing aliases).Valid 0 ((growing.system.map first).mapTerm (atom "Ask"))
      ((growing.system.map second).mapTerm (atom "Done")) l := by
  intro valid
  have run := ((authored growing aliases).adequate 0 _ _).mp ⟨_, valid⟩
  change early.source.closure.MultiStep (atom "Ask") (atom "Done") at run
  exact (FilteredExecution.Examples.later_answer (fun _ _ => true)).1
    ((early.run_iff _ _ _).mpr ((closure_path_iff early.source).mp run))

/-- **A proof that requires a later stage.** Some representative is eventually published, and
every published representative names a probe at a stage after the first. -/
theorem later_only (c : Cursor (batchOf question (Schedule.diagonal ranks))) :
    (∃ k r, r ∈ (c.resume k).published) ∧ ∀ k r, r ∈ (c.resume k).published → 1 ≤ r.1 := by
  constructor
  · exact (reduces_iff (authored growing aliases) (naturalStages 0 0) (atom "Ask") (atom "Done")
      (FilteredEvaluationSearch.naturalStages_cofinal 0 0) (Schedule.diagonal_covers ranks_onto) c).mp
        (FilteredExecution.Examples.later_answer (fun _ _ => true)).2
  · intro k r seen
    obtain ⟨p, listed, valid⟩ := question.published_valid _ (c.resume k) seen
    by_contra notLater
    have stage : p.stage = 0 := (naturalStages_stage listed).trans (by omega)
    obtain ⟨at_, first, second⟩ := p
    simp only at stage
    subst stage
    exact first_stage_empty first second _ valid

/-- Every later stage has a representative of the question. -/
theorem representative_at (k : Nat) :
    ∃ l, Represents (authored growing aliases) (naturalStages 0 0) (atom "Ask") (atom "Done") (k + 1, l) := by
  have path : (growing.system.obj (k + 1)).theory.MultiStep (atom "Ask") (atom "Done") := by
    change FilteredExecution.Examples.late.source.closure.MultiStep (atom "Ask") (atom "Done")
    exact (closure_path_iff _).mpr (GSLT.closure_step_of_step FilteredExecution.Examples.late_step)
  obtain ⟨l, valid⟩ := ((authored growing aliases).adequate (k + 1) _ _).mpr path
  exact ⟨l, ⟨k + 1, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _)⟩, by simp [naturalStages], valid⟩

/-- A round of the diagonal offers only representatives of the probes it has reached. -/
theorem rank_le {i : Nat} {r : Nat × List ((Pattern × Witness) × Pattern)}
    (member : r ∈ batchOf question (Schedule.diagonal ranks) i) : r.1 ≤ i := by
  obtain ⟨d, n, granted, offered⟩ := mem_batchOf.mp member
  obtain ⟨k, below, listed, rfl⟩ := Schedule.mem_diagonal.mp granted
  simp only [ranks, Option.some.injEq] at listed
  subst listed
  change r ∈ offerAt (authored growing aliases) (naturalStages 0 0) (atom "Ask") (atom "Done") k () _ at offered
  unfold offerAt at offered
  split at offered
  · cases offered
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp offered
    exact below

/-- **No round exhausts the list of representatives.** Every later stage carries its own copy of
the proof, so the receipts never stop. They are copies: compared after transport, every published
receipt meets one at the second stage (`StageClasses`, `Examples.copy_of_second`). -/
theorem never_exhausts (c : Cursor (batchOf question (Schedule.diagonal ranks))) :
    ¬ c.Exhausts (Represents (authored growing aliases) (naturalStages 0 0) (atom "Ask") (atom "Done")) := by
  intro all
  obtain ⟨l, valid⟩ := representative_at c.round
  obtain ⟨i, below, member⟩ := c.mem_published.mp (all _ valid)
  have := rank_le member
  simp only at this
  omega

/-! Executed: four rounds publish nothing, a bounded miss of a question that has answers; the
fifth publishes one representative, at the second stage. -/
#guard ((Cursor.start.resume 4 : Cursor (batchOf question (Schedule.diagonal ranks))).published.map (·.1)) == []
#guard ((Cursor.start.resume 5 : Cursor (batchOf question (Schedule.diagonal ranks))).published.map (·.1)) == [1]

/-- The question restricted to the first stage. -/
def firstOnly (n : Nat) : Option (Probe 0 0) := if n = 0 then naturalStages 0 0 0 else none

/-- **A genuine negative.** Restricted to the first stage, the question has no representative,
because the first language has no rule. Every cursor, even before its first round, has
exhausted it. -/
theorem first_stage_closed
    (c : Cursor (batchOf (search (authored growing aliases) firstOnly (atom "Ask") (atom "Done"))
      (Schedule.diagonal ranks))) :
    c.Exhausts (Represents (authored growing aliases) firstOnly (atom "Ask") (atom "Done")) := by
  rintro ⟨n, l⟩ ⟨p, listed, valid⟩
  exfalso
  have stage : p.stage = 0 := by
    unfold firstOnly at listed
    split at listed
    · exact naturalStages_stage listed
    · cases listed
  obtain ⟨at_, first, second⟩ := p
  simp only at stage
  subst stage
  exact first_stage_empty first second l valid

end Examples

#print axioms search
#print axioms reduces_of_published
#print axioms representative_published
#print axioms reduces_iff
#print axioms published_iff_probeSearch
#print axioms both_ranks_published
#print axioms naturalStages_lists
#print axioms routeProbes_lists
#print axioms fired_exact
#print axioms contractions_exact
#print axioms authored_adequate
#print axioms Examples.later_only
#print axioms Examples.never_exhausts
#print axioms Examples.first_stage_closed

end Mettapedia.GSLT.Control.ResumableSearch.Stages
