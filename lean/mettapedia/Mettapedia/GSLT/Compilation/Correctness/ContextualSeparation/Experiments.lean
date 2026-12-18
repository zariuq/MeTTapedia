module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringModal

/-!
# Contextual separation: experiments, certificates and their search

An experiment places an admitted program in a typed one-hole context and asks a finite modal
question of the plugged state. Two admitted programs are told apart when one experiment holds of
the first and fails of the second.

* **Contexts** (`ContextAction`) are indexed by the interface of their hole and of their result,
  and each interface admits its own programs. Plugging has an identity, composes, takes admitted
  programs to admitted programs and respects the equations of the theory. A context is an
  experiment, not a reduction position: no law says a step of the plugged program is a step of
  the plugged state. Which steps happen in a context is decided by the theory's own rules.
* **Contextual equivalence and bisimilarity** relate admitted programs only
  (`ContextuallyEquivalent`, `ContextBisimilar`).
* **A certificate** (`Certificate`) retains the experiment, two signed receipts of an evidence
  source (one accepting the first plugged state, one rejecting the second) and the admission of
  both programs. It is sound (`Certificate.sound`).
* **Replay** (`Certificate.replay`) takes the caller's evidence source for the same valuation and
  the caller's own admitted endpoints, equal to the producer's. It re-expresses both receipts with
  the caller's evidence (`ModalReceipts.reissue`) and reads them at the caller's plugged states
  (`reanchor`). No finiteness is needed; the replayed certificate separates the caller's
  endpoints (`Certificate.replay_sound`).
* **The unlabelled observation** is the identity context. Contextual bisimilarity is contained in
  unlabelled bisimilarity (`ContextBisimilar.bisimilar`), and it is the largest relation on
  admitted programs that is contained in bisimilarity and closed under the contexts of the class
  (`ContextBisimilar.closed`, `ContextBisimilar.largest`).
* **Finite branching.** If the theory has finitely many successors up to its equations at every
  state, two admitted programs are told apart by some experiment exactly when they are not
  contextually bisimilar (`separable_iff`). If the evidence source also supplies every true
  literal and every actual step, each such experiment has a certificate (`certificate_iff`).
* **Search.** A listing of experiments and local observations that answer with receipts are the
  explicit hypotheses. Work is interleaved fairly over experiments and bounds (`attempt`), and a
  found experiment may accept either program. Every result is certified (`attempt_certificate`,
  `attempt_sound`), and a separator in the listing whose two answers have receipts that the local
  observation eventually produces is eventually found (`eventually_found`). The native decision
  procedure supplies such local observations on admitted states (`nativeObservation_eventually`).
  A search that has not answered certifies nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation

open HennessyMilner (Formula)
open IndexedOperational (logic)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open ModalReceipts (Question Readings Receipt Supplied)

universe u v w

/-! ## Typed one-hole experiments -/

/-- **Typed one-hole contexts acting on a theory.** -/
structure ContextAction (S : GSLT.{0}) where
  /-- The interfaces at which programs are plugged and results are read. -/
  Interface : Type
  /-- Contexts with a hole of the first interface and a result of the second. -/
  Context : Interface → Interface → Type
  /-- The programs admitted at an interface. -/
  admits : Interface → S.Term → Prop
  plug : {i o : Interface} → Context i o → S.Term → S.Term
  hole : (i : Interface) → Context i i
  comp : {i m o : Interface} → Context m o → Context i m → Context i o
  plug_hole : ∀ {i : Interface} (x : S.Term), plug (hole i) x = x
  plug_comp : ∀ {i m o : Interface} (c : Context m o) (d : Context i m) (x : S.Term),
    plug (comp c d) x = plug c (plug d x)
  plug_admits : ∀ {i o : Interface} (c : Context i o) {x : S.Term},
    admits i x → admits o (plug c x)
  plug_equiv : ∀ {i o : Interface} (c : Context i o) {x y : S.Term},
    S.Equiv x y → S.Equiv (plug c x) (plug c y)

variable {S : GSLT.{0}} {Atom : Type u}

/-- **An experiment** for programs of interface `i`: a context and a finite modal question. -/
structure Experiment (A : ContextAction S) (Atom : Type u) (i : A.Interface) where
  outer : A.Interface
  context : A.Context i outer
  test : Question Atom

variable {A : ContextAction S} {i : A.Interface}

/-- The experiment holds of a program when its question holds of the plugged state. -/
def Experiment.holds (e : Experiment A Atom i) (V : Atom → EquationPredicate S) (x : S.Term) :
    Prop :=
  (logic V).sat e.test (A.plug e.context x)

/-- The identity context with a question: the unlabelled observation. -/
def Experiment.unlabelled (A : ContextAction S) (i : A.Interface) (p : Question Atom) :
    Experiment A Atom i :=
  ⟨i, A.hole i, p⟩

theorem Experiment.unlabelled_holds (p : Question Atom) (V : Atom → EquationPredicate S)
    (x : S.Term) : (Experiment.unlabelled A i p).holds V x ↔ (logic V).sat p x := by
  unfold Experiment.holds Experiment.unlabelled
  rw [A.plug_hole]

/-- An experiment **separates** `x` from `y` when it holds of `x` and fails of `y`. -/
def Separates (V : Atom → EquationPredicate S) (e : Experiment A Atom i) (x y : S.Term) : Prop :=
  e.holds V x ∧ ¬ e.holds V y

/-- **Contextual equivalence** of admitted programs: every experiment of the class answers
alike. -/
def ContextuallyEquivalent (A : ContextAction S) (V : Atom → EquationPredicate S)
    (i : A.Interface) (x y : S.Term) : Prop :=
  A.admits i x ∧ A.admits i y ∧ ∀ e : Experiment A Atom i, e.holds V x ↔ e.holds V y

/-- **Contextual bisimilarity** of admitted programs: in every context of the class the plugged
states are bisimilar. -/
def ContextBisimilar (A : ContextAction S) (V : Atom → EquationPredicate S)
    (i : A.Interface) (x y : S.Term) : Prop :=
  A.admits i x ∧ A.admits i y ∧
    ∀ (o : A.Interface) (c : A.Context i o), (logic V).Bisimilar (A.plug c x) (A.plug c y)

/-! ## Certificates -/

/-- **A certificate of separation**: an experiment, a receipt accepting the first plugged state, a
receipt rejecting the second, and the admission of both programs. -/
structure Certificate (A : ContextAction S) (R : Readings.{u,v} S Atom) (i : A.Interface)
    (x y : S.Term) where
  experiment : Experiment A Atom i
  accept : Receipt R experiment.test (A.plug experiment.context x) true
  reject : Receipt R experiment.test (A.plug experiment.context y) false
  admittedLeft : A.admits i x
  admittedRight : A.admits i y

variable {R : Readings.{u,v} S Atom} {x y : S.Term}

/-- **A certificate separates.** -/
theorem Certificate.sound (c : Certificate A R i x y) :
    Separates R.valuation c.experiment x y :=
  ⟨c.accept.sound.mpr rfl, fun holds => Bool.noConfusion (c.reject.sound.mp holds)⟩

theorem Certificate.not_equivalent (c : Certificate A R i x y) :
    ¬ ContextuallyEquivalent A R.valuation i x y :=
  fun ⟨_, _, equivalent⟩ => c.sound.2 ((equivalent c.experiment).mp c.sound.1)

theorem Certificate.not_contextBisimilar (c : Certificate A R i x y) :
    ¬ ContextBisimilar A R.valuation i x y := by
  rintro ⟨_, _, bisimilar⟩
  have same := (logic R.valuation).logicallyEquivalent_of_bisimilar
    (bisimilar c.experiment.outer c.experiment.context) c.experiment.test
  exact c.sound.2 (same.mp c.sound.1)

/-! ## Replay on the caller's endpoints and evidence -/

section Replay

variable {D : Readings.{u,w} S Atom}

/-- **A receipt read at an equal state.** With a source that supplies every true literal and every
actual step, a receipt about `z` gives one about any `z'` equal to it. Witnesses keep their
targets; complete frontiers are re-read at `z'`. -/
noncomputable def reanchor (supply : Supplied D) {p : Question Atom} {z : S.Term} {b : Bool}
    (r : Receipt D p z b) : ∀ {z' : S.Term}, S.Equiv z z' → Receipt D p z' b := by
  induction r with
  | top => intro _ _; exact .top
  | @atom a z b proof =>
      intro z' same
      exact .atom (Classical.choice (supply.literal a z' b
        (((D.valuation a).property same).symm.trans (D.valid proof))))
  | both _ _ left right => intro _ same; exact .both (left same) (right same)
  | left _ inner => intro _ same; exact .left (inner same)
  | right _ inner => intro _ same; exact .right (inner same)
  | flip _ inner => intro _ same; exact .flip (inner same)
  | @witness p z e child _ =>
      intro z' same
      have step : S.Step z' (D.target e) := by
        obtain ⟨u, move, eq⟩ := S.rewrites_resp_left same (D.checked e)
        exact S.rewrites_resp_right move (S.equations.iseqv.symm eq)
      have found := supply.step z' (D.target e) step
      refine .witness found.choose ?_
      rw [found.choose_spec]
      exact child
  | @coverage p z rows closed children _ =>
      intro z' same
      have move : ∀ e ∈ rows, S.Step z' (D.target e) := fun e _ => by
        obtain ⟨u, step, eq⟩ := S.rewrites_resp_left same (D.checked e)
        exact S.rewrites_resp_right step (S.equations.iseqv.symm eq)
      let send : {e // e ∈ rows} → D.Edge z' := fun e =>
        (supply.step z' _ (move e.1 e.2)).choose
      have sendTarget : ∀ e, D.target (send e) = D.target e.1 := fun e =>
        (supply.step z' _ (move e.1 e.2)).choose_spec
      refine .coverage (rows.attach.map send) ?_ ?_
      · intro y step
        obtain ⟨u, back, eq⟩ := S.rewrites_resp_left (S.equations.iseqv.symm same) step
        obtain ⟨e, hit, close⟩ := closed u back
        refine ⟨send ⟨e, hit⟩, List.mem_map.mpr ⟨⟨e, hit⟩, List.mem_attach .., rfl⟩, ?_⟩
        rw [sendTarget]
        exact S.equations.iseqv.trans eq close
      · intro d hd
        have preimage := List.mem_map.mp hd
        rw [← preimage.choose_spec.2, sendTarget]
        exact children preimage.choose.1 preimage.choose.2

/-- **Replay.** The caller supplies its own evidence source for the same valuation and its own
admitted endpoints, equal to the producer's. The experiment is kept; both receipts are
re-expressed with the caller's evidence and read at the caller's plugged states. -/
noncomputable def Certificate.replay (supply : Supplied D)
    (agree : ∀ a z, R.valuation a z ↔ D.valuation a z) (c : Certificate A R i x y)
    {x' y' : S.Term} (sameX : S.Equiv x x') (sameY : S.Equiv y y')
    (left : A.admits i x') (right : A.admits i y') : Certificate A D i x' y' where
  experiment := c.experiment
  accept := reanchor supply (ModalReceipts.reissue supply agree c.accept)
    (A.plug_equiv c.experiment.context sameX)
  reject := reanchor supply (ModalReceipts.reissue supply agree c.reject)
    (A.plug_equiv c.experiment.context sameY)
  admittedLeft := left
  admittedRight := right

theorem Certificate.replay_experiment (supply : Supplied D)
    (agree : ∀ a z, R.valuation a z ↔ D.valuation a z) (c : Certificate A R i x y)
    {x' y' : S.Term} (sameX : S.Equiv x x') (sameY : S.Equiv y y')
    (left : A.admits i x') (right : A.admits i y') :
    (c.replay supply agree sameX sameY left right).experiment = c.experiment := rfl

/-- **The replayed certificate separates the caller's endpoints in the caller's evidence.** -/
theorem Certificate.replay_sound (supply : Supplied D)
    (agree : ∀ a z, R.valuation a z ↔ D.valuation a z) (c : Certificate A R i x y)
    {x' y' : S.Term} (sameX : S.Equiv x x') (sameY : S.Equiv y y')
    (left : A.admits i x') (right : A.admits i y') :
    Separates D.valuation c.experiment x' y' :=
  (c.replay supply agree sameX sameY left right).sound

/-- **Two sources cannot disagree on a qualitative answer**: no experiment separates `x` from `y`
in one evidence source and `y` from `x` in another with the same valuation. -/
theorem Certificate.consistent (agree : ∀ a z, R.valuation a z ↔ D.valuation a z)
    (c : Certificate A R i x y) (d : Certificate A D i y x)
    (same : d.experiment = c.experiment) : False := by
  have values : R.valuation = D.valuation := funext fun a => Subtype.ext (funext fun z =>
    propext (agree a z))
  have holds : c.experiment.holds D.valuation x := values ▸ c.sound.1
  exact (same ▸ d.sound.2) holds

end Replay

/-! ## Contextual bisimilarity and the unlabelled observation -/

section Bisimilarity

variable (V : Atom → EquationPredicate S)

theorem contextuallyEquivalent_of_contextBisimilar (bisimilar : ContextBisimilar A V i x y) :
    ContextuallyEquivalent A V i x y :=
  ⟨bisimilar.1, bisimilar.2.1, fun e =>
    (logic V).logicallyEquivalent_of_bisimilar (bisimilar.2.2 e.outer e.context) e.test⟩

/-- **Finite branching**: contextual equivalence is contextual bisimilarity. -/
theorem contextBisimilar_of_contextuallyEquivalent (finite : (logic V).ImageFiniteModulo)
    (equivalent : ContextuallyEquivalent A V i x y) : ContextBisimilar A V i x y :=
  ⟨equivalent.1, equivalent.2.1, fun o c =>
    (logic V).bisimilar_of_logicallyEquivalent finite fun p => equivalent.2.2 ⟨o, c, p⟩⟩

theorem contextuallyEquivalent_iff (finite : (logic V).ImageFiniteModulo) :
    ContextuallyEquivalent A V i x y ↔ ContextBisimilar A V i x y :=
  ⟨contextBisimilar_of_contextuallyEquivalent V finite,
    contextuallyEquivalent_of_contextBisimilar V⟩

/-- **Finite branching**: two admitted programs are told apart by some experiment exactly when
they are not contextually bisimilar. -/
theorem separable_iff (finite : (logic V).ImageFiniteModulo) (left : A.admits i x)
    (right : A.admits i y) :
    (∃ e : Experiment A Atom i, Separates V e x y ∨ Separates V e y x) ↔
      ¬ ContextBisimilar A V i x y := by
  rw [← contextuallyEquivalent_iff V finite]
  constructor
  · rintro ⟨e, ⟨yes, no⟩ | ⟨yes, no⟩⟩ ⟨_, _, equivalent⟩
    · exact no ((equivalent e).mp yes)
    · exact no ((equivalent e).mpr yes)
  · intro different
    by_contra none
    refine different ⟨left, right, fun e => ⟨fun yes => ?_, fun yes => ?_⟩⟩
    · by_contra no
      exact none ⟨e, .inl ⟨yes, no⟩⟩
    · by_contra no
      exact none ⟨e, .inr ⟨yes, no⟩⟩

/-- The unlabelled observation is the identity context. -/
theorem ContextBisimilar.bisimilar (bisimilar : ContextBisimilar A V i x y) :
    (logic V).Bisimilar x y := by
  have := bisimilar.2.2 i (A.hole i)
  rwa [A.plug_hole, A.plug_hole] at this

/-- Contextual bisimilarity is closed under the contexts of the class. -/
theorem ContextBisimilar.closed (bisimilar : ContextBisimilar A V i x y) {o : A.Interface}
    (c : A.Context i o) : ContextBisimilar A V o (A.plug c x) (A.plug c y) := by
  refine ⟨A.plug_admits c bisimilar.1, A.plug_admits c bisimilar.2.1, fun o' d => ?_⟩
  rw [← A.plug_comp, ← A.plug_comp]
  exact bisimilar.2.2 o' (A.comp d c)

/-- **What the contextual question adds**: contextual bisimilarity is the largest relation on
admitted programs that is contained in unlabelled bisimilarity and closed under the contexts of
the class. -/
theorem ContextBisimilar.largest
    (relation : A.Interface → S.Term → S.Term → Prop)
    (admitted : ∀ {i x y}, relation i x y → A.admits i x ∧ A.admits i y)
    (contained : ∀ {i x y}, relation i x y → (logic V).Bisimilar x y)
    (closed : ∀ {i o x y} (c : A.Context i o), relation i x y →
      relation o (A.plug c x) (A.plug c y))
    (related : relation i x y) : ContextBisimilar A V i x y :=
  ⟨(admitted related).1, (admitted related).2, fun _ c => contained (closed c related)⟩

/-- **Exactly when nothing is added**: on admitted programs, contextual and unlabelled
bisimilarity coincide at every interface exactly when the contexts of the class preserve
unlabelled bisimilarity of admitted programs. -/
theorem contextBisimilar_iff_bisimilar :
    (∀ (i : A.Interface) (x y : S.Term), A.admits i x → A.admits i y →
      (ContextBisimilar A V i x y ↔ (logic V).Bisimilar x y)) ↔
      ∀ {i o : A.Interface} (c : A.Context i o) {x y : S.Term}, A.admits i x → A.admits i y →
        (logic V).Bisimilar x y → (logic V).Bisimilar (A.plug c x) (A.plug c y) := by
  constructor
  · intro same i o c x y left right bisimilar
    exact ((same i x y left right).mpr bisimilar).2.2 o c
  · intro congruence i x y left right
    exact ⟨ContextBisimilar.bisimilar V,
      fun bisimilar => ⟨left, right, fun _ c => congruence c left right bisimilar⟩⟩

end Bisimilarity

/-- **Finitely certifiable separators**: with an evidence source that supplies every true literal
and every actual step, and finite branching, admitted programs separated by an experiment have a
certificate. -/
theorem certificate_iff (supply : Supplied R) (finite : (logic R.valuation).ImageFiniteModulo) :
    Nonempty (Certificate A R i x y) ↔
      A.admits i x ∧ A.admits i y ∧ ∃ e : Experiment A Atom i, Separates R.valuation e x y := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.admittedLeft, c.admittedRight, c.experiment, c.sound⟩
  · rintro ⟨left, right, e, yes, no⟩
    obtain ⟨accept⟩ := (ModalReceipts.exists_iff (p := e.test) (x := A.plug e.context x)
      (b := true) supply finite).mpr (iff_of_true yes rfl)
    obtain ⟨reject⟩ := (ModalReceipts.exists_iff (p := e.test) (x := A.plug e.context y)
      (b := false) supply finite).mpr (iff_of_false no Bool.false_ne_true)
    exact ⟨⟨e, accept, reject, left, right⟩⟩

/-! ## Search -/

/-- **Local observations**: a bounded procedure answering a question at a state, whose answers come
with receipts. An absent answer at a bound is not evidence of either sign. -/
structure LocalObservation (R : Readings.{u,v} S Atom) where
  answer : Question Atom → S.Term → ℕ → Option Bool
  receipt : ∀ {p : Question Atom} {z : S.Term} {k : ℕ} {b : Bool}, answer p z k = some b →
    Receipt R p z b

/-- Answers that, once a receipt exists, appear at every large enough bound. -/
def LocalObservation.Eventually (O : LocalObservation R) (admitted : S.Term → Prop) : Prop :=
  ∀ (p : Question Atom) (z : S.Term) (b : Bool), admitted z → Nonempty (Receipt R p z b) →
    ∃ k, ∀ k', k ≤ k' → O.answer p z k' = some b

variable (A)

/-- **One unit of fair work**: the number `N` names an experiment and a bound. A found experiment
is returned with the side it accepts: `true` for `x`, `false` for `y`. -/
def attempt (listing : ℕ → Option (Experiment A Atom i)) (O : LocalObservation R)
    (x y : S.Term) (N : ℕ) : Option (Experiment A Atom i × Bool) :=
  match listing (Nat.unpair N).1 with
  | none => none
  | some e =>
      match O.answer e.test (A.plug e.context x) (Nat.unpair N).2,
          O.answer e.test (A.plug e.context y) (Nat.unpair N).2 with
      | some true, some false => some (e, true)
      | some false, some true => some (e, false)
      | _, _ => none

variable {A}

/-- **Every result of the search is certified**, in the direction it records. -/
noncomputable def attempt_certificate {listing : ℕ → Option (Experiment A Atom i)}
    {O : LocalObservation R} {N : ℕ} {e : Experiment A Atom i} {b : Bool}
    (left : A.admits i x) (right : A.admits i y)
    (found : attempt A listing O x y N = some (e, b)) :
    Certificate A R i x y ⊕ Certificate A R i y x := by
  unfold attempt at found
  split at found
  · exact absurd found (by simp)
  · rename_i e' _
    split at found
    · rename_i yes no
      exact .inl ⟨e', O.receipt yes, O.receipt no, left, right⟩
    · rename_i no yes
      exact .inr ⟨e', O.receipt yes, O.receipt no, right, left⟩
    · exact absurd found (by simp)

/-- **Every result of the search separates**, in the direction it records. -/
theorem attempt_sound {listing : ℕ → Option (Experiment A Atom i)} {O : LocalObservation R}
    {N : ℕ} {e : Experiment A Atom i} {b : Bool} (found : attempt A listing O x y N = some (e, b)) :
    if b then Separates R.valuation e x y else Separates R.valuation e y x := by
  unfold attempt at found
  split at found
  · exact absurd found (by simp)
  · rename_i e' _
    split at found
    · rename_i yes no
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨(O.receipt yes).sound.mpr rfl, fun h => Bool.noConfusion ((O.receipt no).sound.mp h)⟩
    · rename_i no yes
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨(O.receipt yes).sound.mpr rfl, fun h => Bool.noConfusion ((O.receipt no).sound.mp h)⟩
    · exact absurd found (by simp)

/-- **Eventual discovery.** If the listing contains an experiment whose answers on the two plugged
states have receipts of opposite signs, in either direction, and the local observations eventually
produce such receipts at the plugged states, fair work finds a separating experiment. It may find
a different one first. -/
theorem eventually_found {listing : ℕ → Option (Experiment A Atom i)} {O : LocalObservation R}
    {admitted : S.Term → Prop} (eventually : O.Eventually admitted)
    {e : Experiment A Atom i} {n : ℕ} (listed : listing n = some e)
    (admittedX : admitted (A.plug e.context x)) (admittedY : admitted (A.plug e.context y))
    (separated :
      (Nonempty (Receipt R e.test (A.plug e.context x) true) ∧
          Nonempty (Receipt R e.test (A.plug e.context y) false)) ∨
        (Nonempty (Receipt R e.test (A.plug e.context x) false) ∧
          Nonempty (Receipt R e.test (A.plug e.context y) true))) :
    ∃ N, (attempt A listing O x y N).isSome := by
  rcases separated with ⟨accept, reject⟩ | ⟨reject, accept⟩
  · obtain ⟨k₁, yes⟩ := eventually _ _ _ admittedX accept
    obtain ⟨k₂, no⟩ := eventually _ _ _ admittedY reject
    refine ⟨Nat.pair n (max k₁ k₂), ?_⟩
    simp only [attempt, Nat.unpair_pair, listed, yes _ (le_max_left k₁ k₂),
      no _ (le_max_right k₁ k₂), Option.isSome_some]
  · obtain ⟨k₁, no⟩ := eventually _ _ _ admittedX reject
    obtain ⟨k₂, yes⟩ := eventually _ _ _ admittedY accept
    refine ⟨Nat.pair n (max k₁ k₂), ?_⟩
    simp only [attempt, Nat.unpair_pair, listed, no _ (le_max_left k₁ k₂),
      yes _ (le_max_right k₁ k₂), Option.isSome_some]

/-! ## Local observations from the native decision procedure -/

section Native

open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core

/-- A finite question as a formula of the native decision procedure. -/
def toNative : Question Atom → Mettapedia.OSLF.NativeTypes.Decision.Reference.Core.Formula Atom
  | .top => .top
  | .atom a => .atom a
  | .conj p q => .conj (toNative p) (toNative q)
  | .neg p => .neg (toNative p)
  | .dia () p => .possibility (toNative p)

theorem question_toNative : ∀ p : Question Atom, ModalReceipts.Search.question (toNative p) = some p
  | .top => rfl
  | .atom _ => rfl
  | .conj p q => by
      simp only [toNative, ModalReceipts.Search.question, question_toNative p, question_toNative q,
        Option.bind_some, Option.map_some]
  | .neg p => by
      simp only [toNative, ModalReceipts.Search.question, question_toNative p, Option.map_some]
  | .dia () p => by
      simp only [toNative, ModalReceipts.Search.question, question_toNative p, Option.map_some]

variable {admitted : S.Term → Prop} (B : Backend.{0,v} S admitted)
  (tests : Atom → Test S admitted)

/-- **The native decision procedure as local observations.** -/
noncomputable def nativeObservation : LocalObservation (ModalReceipts.Search.recording B tests) where
  answer p z k := (check B tests (toNative p) z k).answer
  receipt read := Classical.choice
    (ModalReceipts.Search.of_check B tests (question_toNative _) read)

/-- **On admitted states the native answers appear at every large enough bound.** -/
theorem nativeObservation_eventually : (nativeObservation B tests).Eventually admitted := by
  intro p z b inside receipt
  refine ⟨workBound B tests (toNative p) z, fun k enough => ?_⟩
  exact (ModalReceipts.Search.check_iff B tests (question_toNative p) inside enough).mpr receipt

end Native

#print axioms Certificate.sound
#print axioms Certificate.not_contextBisimilar
#print axioms Certificate.replay
#print axioms Certificate.replay_sound
#print axioms Certificate.consistent
#print axioms separable_iff
#print axioms ContextBisimilar.largest
#print axioms contextBisimilar_iff_bisimilar
#print axioms certificate_iff
#print axioms attempt_sound
#print axioms eventually_found
#print axioms nativeObservation_eventually

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation
