module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ToldSequents

/-!
# Judgments that hold in worlds

`Meaning` says what a judgment means where some judgments of a logic are assumed. This is not enough for a judgment
about the values of its variables, such as "the number `u` is not zero". An inference that assumes it has a premise that
holds for some values of `u`, and it uses the premise at these. So `Worlds` has worlds of any kind: lists of judgments
that are assumed, or numbers for the variables, or both. It says which judgments hold in a world.

A sequent is valid if its conclusion holds in every world where its hypotheses do, for all terms for its variables
(`Worlds.Valid`). A premise with variables and hypotheses holds in a world if its judgment holds in all worlds where the
hypotheses do and where nothing is lost that holds in the given one (`Worlds.Under`). An inference is kept if its
conclusion holds in every world where its premises do (`Page.KeptIn`).

* `Page.closed_of_kept`: if all inferences of a page are kept, then the valid sequents are closed under the page. They
  admit cuts (`Worlds.cut`) and have the laws of the tests that the worlds have (`Worlds.laws_hold`).
* `Worlds.definitionsHold`: definitions hold in the set of the valid sequents, in both directions, if they are kept and
  explained in the worlds (`Page.ExplainedIn`).
* `Meaning.worlds`: a meaning is the case in which the worlds are lists of judgments of the logic.
* `Worlds.Over`: worlds over a set `D` of sequents, for judgments of which most mean what is derived. Every list of
  judgments is a world, and a usual judgment holds there exactly if `D` derives it from the list. Then an inference that
  `D` has is kept if it concludes a usual judgment (`Worlds.Over.Uses.kept`), and a definition that holds in `D` is
  explained (`Worlds.Over.explained`). So only the inferences for the other judgments need a proof of their own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query unit empty)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances)

variable {H : Sorts} {V : Type}

/-! ## Worlds -/

section Worlds
variable {cs : Schemes H Constructor} {ls rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}

/-- **Worlds for the judgments `rs`**: the worlds over a list of variables, and the judgments that hold in each. -/
structure Worlds (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) where
  At : List (Ty H V) → Type
  Holds : ∀ {Γ : List (Ty H V)}, At Γ → JudgmentAt (arities cs rs V) B Γ → Prop

namespace Worlds
variable (W : Worlds rs B)

/-- **A sequent is valid** if its conclusion holds in every world where its hypotheses do, for all terms for its
variables. -/
def Valid (q : Query rs B) : Prop :=
  ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (w : W.At Δ), (∀ h ∈ q.hypotheses, W.Holds w (moved δ h)) →
    W.Holds w (moved δ q.conclusion)

/-- **A premise holds in the world `w`**: for all terms for its variables, its judgment holds in every world that has
all that holds in `w`, and the hypotheses. -/
def Under {Ω : List (Ty H V)} (w : W.At Ω) (bs : List (Ty H V)) (hyps : Facts rs B (bs ++ Ω))
    (j : JudgmentAt (arities cs rs V) B (bs ++ Ω)) : Prop :=
  ∀ (Δ : List (Ty H V)) (ε : Local B (bs ++ Ω) Δ) (w' : W.At Δ),
    (∀ i, W.Holds w i → W.Holds w' (moved ε (i.weaken bs))) → (∀ h ∈ hyps, W.Holds w' (moved ε h)) →
      W.Holds w' (moved ε j)

variable {W}

/-- A valid sequent, at its own variables. -/
theorem Valid.here {q : Query rs B} (valid : W.Valid q) (w : W.At q.context) (given : ∀ h ∈ q.hypotheses, W.Holds w h) :
    W.Holds w q.conclusion :=
  cast (congrArg (W.Holds w) (moved_unit q.conclusion))
    (valid q.context (unit B) w fun h mem => cast (congrArg (W.Holds w) (moved_unit h).symm) (given h mem))

/-- A premise that holds, at its own variables. -/
theorem Under.here {Ω : List (Ty H V)} {w : W.At Ω} {bs : List (Ty H V)} {hyps : Facts rs B (bs ++ Ω)}
    {j : JudgmentAt (arities cs rs V) B (bs ++ Ω)} (under : W.Under w bs hyps j) (w' : W.At (bs ++ Ω))
    (known : ∀ i, W.Holds w i → W.Holds w' (i.weaken bs)) (given : ∀ h ∈ hyps, W.Holds w' h) : W.Holds w' j :=
  cast (congrArg (W.Holds w') (moved_unit j)) (under _ (unit B) w'
    (fun i holds => cast (congrArg (W.Holds w') (moved_unit _).symm) (known i holds))
    fun h mem => cast (congrArg (W.Holds w') (moved_unit h).symm) (given h mem))

/-- A premise that holds in a world holds in every world with more judgments. -/
theorem Under.mono {Ω : List (Ty H V)} {w w' : W.At Ω} (more : ∀ i, W.Holds w i → W.Holds w' i) {bs : List (Ty H V)}
    {hyps : Facts rs B (bs ++ Ω)} {j : JudgmentAt (arities cs rs V) B (bs ++ Ω)} (under : W.Under w bs hyps j) :
    W.Under w' bs hyps j :=
  fun Δ ε v known given => under Δ ε v (fun i holds => known i (more i holds)) given

variable (W)

/-- What is assumed is valid. -/
theorem valid_assumed {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j : JudgmentAt (arities cs rs V) B Γ} (mem : j ∈ hs) :
    W.Valid ⟨Γ, hs, j⟩ := fun _ _ _ given => given j mem

/-- **The valid sequents admit cuts.** -/
theorem cut : Cut W.Valid := fun {_ _} δ {_ _ _} valid given Θ ε w below => by
  rw [moved_moved]
  exact valid Θ _ w fun h mem => moved_moved δ ε h ▸ given h mem Θ ε w below

/-- A closed judgment that holds in all worlds is valid. -/
theorem valid_everywhere {j : ClosedJudgment rs B}
    (holds : ∀ (Γ : List (Ty H V)) (w : W.At Γ), W.Holds w (everywhere Γ j)) : W.Valid ⟨[], [], j⟩ :=
  fun Δ δ w _ =>
    have none : empty B = δ := funext fun _ => funext fun v => nomatch v
    cast (congrArg (W.Holds w) ((moved_closed (empty B) j).symm.trans (congrArg (moved · j) none))) (holds Δ w)
end Worlds

/-- **A meaning is a case of this**: its worlds are the lists of judgments of the logic. -/
def Meaning.worlds {D : Query ls B → Prop} (M : Meaning D rs) : Worlds rs B := ⟨Facts ls B, M.Holds⟩

theorem Meaning.valid_iff {D : Query ls B → Prop} (M : Meaning D rs) (q : Query rs B) :
    M.worlds.Valid q ↔ M.Sequent q := Iff.rfl
end Worlds

/-! ## Pages -/

section Pages
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **The inference `s` of a page is kept**: for all values of its unknowns, its conclusion holds in every world where
its premises and tests do. -/
def Page.KeptIn (K : Page cs own tests) (W : Worlds (table own tests) B) (s : K.Site) : Prop :=
  ∀ {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ) (w : W.At Ω),
    (∀ a ∈ K.asks s, W.Under w (a.binders.map (Ty.subst σ))
      (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment))) →
    (∀ c ∈ K.checks s, W.Under w (c.binders.map (Ty.subst σ))
      (c.hypotheses.map (read (rs := table own tests) σ θ c.binders)) (read σ θ c.binders (tested c.judgment))) →
      W.Holds w (answer (rs := table own tests) σ θ (K.conclusion s))

/-- A premise of a valid instance holds in the world in which it is used. -/
theorem Worlds.under_of_valid (W : Worlds (table own tests) B) {U : Type}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {Ω Δ : List (Ty H V)} (σ : U → Ty H V)
    (θ : RecordedProofs.Values (table own tests) F B Ω σ) (hs : Facts (table own tests) B Ω) {bs : List (Ty H U)}
    (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F (bs ++ [])))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F (bs ++ []))
    (valid : W.Valid (premise (rs := table own tests) σ hyps j θ hs)) (δ : Local B Ω Δ) (w : W.At Δ)
    (given : ∀ h ∈ hs, W.Holds w (moved δ h)) :
    W.Under w (bs.map (Ty.subst σ)) (hyps.map (read (rs := table own tests) σ (push δ θ) bs))
      (read σ (push δ θ) bs j) := by
  intro Θ ε w' known below
  have same (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F (bs ++ [])) :
      moved ε (read σ (push δ θ) bs j) =
        moved (fun s v => bind ε (liftSub δ (bs.map (Ty.subst σ)) s v)) (read σ θ bs j) :=
    (congrArg (moved ε) (read_push σ θ δ bs j)).trans (moved_moved _ ε _)
  refine same j ▸ valid Θ (fun s v => bind ε (liftSub δ (bs.map (Ty.subst σ)) s v)) w' fun h inside => ?_
  rcases List.mem_append.mp inside with inside | inside
  · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
    exact same k ▸ below _ (List.mem_map_of_mem there)
  · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
    refine moved_lift_weaken δ _ ε k ▸ ?_
    have holds := known _ (given k there)
    rwa [weaken_eq, moved_renamed] at holds

/-- **If all inferences of a page are kept, then the valid sequents are closed under the page.** -/
theorem Page.closed_of_kept (K : Page cs own tests) (W : Worlds (table own tests) B) (kept : ∀ s, K.KeptIn W s) :
    K.Closed B W.Valid where
  hypothesis mem := W.valid_assumed mem
  rule s _ σ θ hs asks checks := fun _ δ w given =>
    answer_push (rs := table own tests) σ θ δ (K.conclusion s) ▸ kept s σ (push δ θ) w
      (fun a mem => W.under_of_valid σ θ hs a.hypotheses (plain a.judgment) (asks a mem) δ w given)
      fun c mem => W.under_of_valid σ θ hs c.hypotheses (tested c.judgment) (checks c mem) δ w given

/-- **Laws of the tests that the worlds have, the valid sequents have**, if the laws are stable under substitution. -/
theorem Worlds.laws_hold (W : Worlds (table own tests) B) {E : Laws tests B} (stable : E.Stable)
    (kept : ∀ {Γ : List (Ty H V)} {ps j}, E Γ ps j → ∀ w : W.At Γ,
      (∀ p ∈ ps, W.Under w p.1 [] (tested (decl := own) p.2)) → W.Holds w (tested j)) :
    (E.instances own).Holds W.Valid := by
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ all Δ δ w given
  refine kept (stable δ law) w fun p mem Θ ε w' known _ => ?_
  obtain ⟨p, there, rfl⟩ := List.mem_map.mp mem
  have valid := all _ (List.mem_map_of_mem there) Θ (fun s v => bind ε (liftSub δ p.1 s v)) w' fun h inside => ?_
  · exact cast (congrArg (W.Holds w') (moved_moved (liftSub δ p.1) ε (tested p.2)).symm) valid
  · obtain ⟨k, present, rfl⟩ := List.mem_map.mp inside
    refine moved_lift_weaken δ p.1 ε k ▸ ?_
    have holds := known _ (given k present)
    rwa [weaken_eq, moved_renamed] at holds

/-- An inference that keeps a meaning is kept in its worlds. -/
theorem Page.Keeps.kept {D : Query ls B → Prop} {M : Meaning D own} {K : Page cs own tests} {s : K.Site}
    (keeps : K.Keeps M s) : K.KeptIn (M.besideTests tests).worlds s :=
  fun σ θ hs asks _ => keeps σ θ hs fun a mem Δ ε hs' known => asks a mem Δ ε hs' fun i holds => by
    rw [weaken_eq, moved_renamed]
    refine (M.besideTests tests).preserved _ (fun h there => ?_) holds
    have derived := known h there
    rwa [weaken_eq, moved_renamed] at derived
end Pages

/-! ## Definitions in worlds -/

section Definitions
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **The definition `s` of a page is explained in the worlds**: where its conclusion holds, its premises and tests
hold. -/
def Page.ExplainedIn (K : Page cs own tests) (W : Worlds (table own tests) B) (s : K.Site) : Prop :=
  ∀ {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ) (w : W.At Ω),
    W.Holds w (answer (rs := table own tests) σ θ (K.conclusion s)) →
      (∀ a ∈ K.asks s, W.Under w (a.binders.map (Ty.subst σ))
        (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment))) ∧
      ∀ c ∈ K.checks s, W.Under w (c.binders.map (Ty.subst σ))
        (c.hypotheses.map (read (rs := table own tests) σ θ c.binders)) (read σ θ c.binders (tested c.judgment))

/-- A premise is valid below its variables and hypotheses, if it holds in every world where the conclusion does. -/
theorem Worlds.valid_of_under (W : Worlds (table own tests) B) {U : Type}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {Ω : List (Ty H V)} (σ : U → Ty H V)
    (θ : RecordedProofs.Values (table own tests) F B Ω σ) (hs : Facts (table own tests) B Ω) {bs : List (Ty H U)}
    (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F (bs ++ [])))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F (bs ++ []))
    (under : ∀ {Δ : List (Ty H V)} (δ : Local B Ω Δ) (w : W.At Δ), (∀ h ∈ hs, W.Holds w (moved δ h)) →
      W.Under w (bs.map (Ty.subst σ)) (hyps.map (read (rs := table own tests) σ (push δ θ) bs))
        (read σ (push δ θ) bs j)) :
    W.Valid (premise (rs := table own tests) σ hyps j θ hs) := by
  intro Δ (δ : Local B (bs.map (Ty.subst σ) ++ Ω) Δ) w given
  replace given : ∀ h ∈ hyps.map (read (rs := table own tests) σ θ bs) ++ hs.map (·.weaken (bs.map (Ty.subst σ))),
    W.Holds w (moved δ h) := given
  have holds := under (outerPart _ δ) w (fun h mem => by
      have known := given _ (List.mem_append_right _ (List.mem_map_of_mem mem))
      rwa [moved_weakened] at known)
    Δ (innerPart _ δ) w (fun i known => (moved_innerPart_weaken _ δ i).symm ▸ known) fun h mem => ?_
  · exact moved_innerPart σ θ bs δ j ▸ holds
  · obtain ⟨k, there, rfl⟩ := List.mem_map.mp mem
    exact (moved_innerPart σ θ bs δ k).symm ▸ given _ (List.mem_append_left _ (List.mem_map_of_mem there))

/-- **If an instance of a definition that is explained in the worlds is valid, then its premises and tests are.** -/
theorem Page.premises_of_explained {K : Page cs own tests} {W : Worlds (table own tests) B} {s : K.Site}
    (explained : K.ExplainedIn W s) {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ)
    (hs : Facts (table own tests) B Ω)
    (valid : W.Valid ⟨Ω, hs, answer (rs := table own tests) σ θ (K.conclusion s)⟩) :
    (∀ a ∈ K.asks s, W.Valid (premise σ a.hypotheses (plain a.judgment) θ hs)) ∧
      ∀ c ∈ K.checks s, W.Valid (premise σ c.hypotheses (tested c.judgment) θ hs) := by
  have parts {Δ : List (Ty H V)} (δ : Local B Ω Δ) (w : W.At Δ) (given : ∀ h ∈ hs, W.Holds w (moved δ h)) :=
    explained σ (push δ θ) w (answer_push (rs := table own tests) σ θ δ (K.conclusion s) ▸ valid Δ δ w given)
  exact ⟨fun a mem =>
      W.valid_of_under σ θ hs a.hypotheses (plain a.judgment) fun δ w given => (parts δ w given).1 a mem,
    fun c mem =>
      W.valid_of_under σ θ hs c.hypotheses (tested c.judgment) fun δ w given => (parts δ w given).2 c mem⟩

/-- **Definitions that are kept and explained in the worlds hold in the set of the valid sequents, in both
directions**, if the inferences of the logic are kept. -/
theorem Worlds.definitionsHold (W : Worlds (table own tests) B) {L : Page cs decl tests}
    {e : TableMap (CollectionSplices.extend cs) decl own} {N : Page cs own tests} {I : Instances (table own tests) B}
    (logic : ∀ s, (L.within e).KeptIn W s) (defined : ∀ s, N.KeptIn W s) (explained : ∀ s, N.ExplainedIn W s)
    (further : I.Holds W.Valid) : L.DefinitionsHold e N I W.Valid where
  logic := (L.within e).closed_of_kept W logic
  defined := N.closed_of_kept W defined
  unfolded s _ σ θ hs valid := N.premises_of_explained (explained s) σ θ hs valid
  cuts := W.cut
  further := further

/-- Lines that hold in all worlds are valid. -/
theorem Worlds.lines_hold {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {B : Frame (Constructor.signature cs V)} (W : Worlds rs B) {A : ClosedJudgment rs B → Prop}
    (holds : ∀ j, A j → ∀ (Γ : List (Ty H V)) (w : W.At Γ), W.Holds w (everywhere Γ j)) : (Lines A).Holds W.Valid := by
  rintro _ _ @⟨Γ, hs, j, line⟩ - Δ δ w -
  exact cast (congrArg (W.Holds w) (moved_everywhere δ j).symm) (holds j line Δ w)
end Definitions

/-! ## Worlds over a set of sequents -/

section Over
variable {cs : Schemes H Constructor} {rs : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **Worlds over the set `D` of sequents.** Every list of judgments is a world. The judgments `old` hold there only if
they are derived from the list, and the judgments `usual`, which are some of them, exactly then. In all other worlds
the judgments `old` hold. Nothing is lost when variables and judgments are added to a list. -/
structure Worlds.Over (W : Worlds rs B) (D : Query rs B → Prop) (old usual : rs.Site → Prop) where
  world : ∀ {Γ : List (Ty H V)}, Facts rs B Γ → W.At Γ
  other : ∀ {Γ : List (Ty H V)} (w : W.At Γ), (∃ hs, w = world hs) ∨
    ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Γ, old j.head.index → W.Holds w j
  usual_old : ∀ {i}, usual i → old i
  derived : ∀ {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j : JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Γ},
    old j.head.index → W.Holds (world hs) j → D ⟨Γ, hs, j⟩
  holds : ∀ {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j : JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Γ},
    usual j.head.index → D ⟨Γ, hs, j⟩ → W.Holds (world hs) j
  grows : ∀ {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j : JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Γ}
    (bs : List (Ty H V)) (hyps : Facts rs B (bs ++ Γ)), W.Holds (world hs) j →
      W.Holds (world (hyps ++ hs.map (·.weaken bs))) (j.weaken bs)

namespace Worlds.Over
variable {W : Worlds rs B} {D : Query rs B → Prop} {old usual : rs.Site → Prop} (O : W.Over D old usual)
include O

/-- **A valid sequent is derived**, if its hypotheses hold in the world that they form, and if its conclusion is an old
judgment. -/
theorem derived_of_valid {q : Query rs B} (valid : W.Valid q)
    (given : ∀ h ∈ q.hypotheses, W.Holds (O.world q.hypotheses) h) (known : old q.conclusion.head.index) : D q :=
  O.derived known (valid.here _ given)

/-- A derived sequent of old judgments is valid, if its conclusion is a usual one. -/
theorem valid_of_derived (cut : Cut D) {q : Query rs B} (derived : D q) (known : ∀ h ∈ q.hypotheses, old h.head.index)
    (concludes : usual q.conclusion.head.index) : W.Valid q := by
  intro Δ δ w given
  rcases O.other w with ⟨hs, rfl⟩ | all
  · exact O.holds concludes (cut δ derived fun h mem => O.derived (known h mem) (given h mem))
  · exact all _ (O.usual_old concludes)

/-- A hypothesis `h` of a premise **holds where it is assumed**, whatever its unknowns stand for. -/
def Assumes {U : Type} {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {bs : List (Ty H U)}
    (h : JudgmentAt (arities (CollectionSplices.extend cs) rs U) F (bs ++ [])) : Prop :=
  ∀ {Ω : List (Ty H V)} (σ : U → Ty H V) (θ : RecordedProofs.Values rs F B Ω σ)
    (hs : Facts rs B (bs.map (Ty.subst σ) ++ Ω)), read σ θ bs h ∈ hs → W.Holds (O.world hs) (read σ θ bs h)

/-- A usual judgment holds where it is assumed. -/
theorem assumes_usual (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) {U : Type}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {bs : List (Ty H U)}
    {h : JudgmentAt (arities (CollectionSplices.extend cs) rs U) F (bs ++ [])} (known : usual h.head.index) :
    O.Assumes h := fun σ θ _ mem => O.holds (j := read σ θ bs h) known (assumed mem)

/-- **A premise that holds in the world of a list is derived from the list**, if its hypotheses hold where they are
assumed. -/
theorem derives {U : Type} {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {Ω : List (Ty H V)}
    (σ : U → Ty H V) (θ : RecordedProofs.Values rs F B Ω σ) (hs : Facts rs B Ω) {bs : List (Ty H U)}
    {hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) rs U) F (bs ++ []))}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) rs U) F (bs ++ [])} (known : old j.head.index)
    (assumed : ∀ h ∈ hyps, O.Assumes h)
    (under : W.Under (O.world hs) (bs.map (Ty.subst σ)) (hyps.map (read σ θ bs)) (read σ θ bs j)) :
    D (premise σ hyps j θ hs) :=
  O.derived (j := read σ θ bs j) known (under.here (O.world (premise σ hyps j θ hs).hypotheses)
    (fun _ holds => O.grows _ _ holds) (List.forall_mem_map.mpr fun h mem =>
      assumed h mem σ θ _ (List.mem_append_left _ (List.mem_map_of_mem mem))))
end Worlds.Over
end Over

/-! ## Pages on which everything is proved -/

section Proved
variable {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-- The worlds for a page on which everything is proved, for the judgments of the page itself. -/
def Worlds.unproved {B : Frame (Constructor.signature cs V)} (W : Worlds (table rs (nothing H)) B) : Worlds rs B :=
  ⟨W.At, fun w j => W.Holds w (plain j)⟩

theorem Worlds.unproved_valid {B : Frame (Constructor.signature cs V)} (W : Worlds (table rs (nothing H)) B) :
    W.unproved.Valid = fun q => W.Valid (allProved q) :=
  funext fun q => propext (forall₃_congr fun _ δ w => imp_congr
    (List.forall_mem_map (f := plain) (P := fun h => W.Holds w (moved δ h)) (l := q.hypotheses)).symm Iff.rfl)

variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {W : Worlds (table rs (nothing H)) B}
  {D : Query rs B → Prop} {old usual : (table rs (nothing H)).Site → Prop}

/-- They are worlds over the set of sequents itself. -/
def Worlds.Over.unproved (O : W.Over (Recorded D) old usual) :
    W.unproved.Over D (fun i => old (.inl i)) fun i => usual (.inl i) where
  world hs := O.world (hs.map plain)
  other w := (O.other w).imp (fun ⟨hs, same⟩ => ⟨hs.map alone, same.trans (congrArg O.world
    (List.map_map.trans ((List.map_congr_left fun j _ => plain_alone j).trans (List.map_id _))).symm)⟩)
      fun all j known => all (plain j) known
  usual_old := O.usual_old
  derived {_ hs j} known holds := (recorded_allProved ⟨_, hs, j⟩).mp (O.derived (j := plain j) known holds)
  holds {_ hs j} known derived := O.holds (j := plain j) known ((recorded_allProved ⟨_, hs, j⟩).mpr derived)
  grows {_ hs j} bs hyps holds := by
    have same : (hyps ++ hs.map (·.weaken bs)).map (plain (tests := nothing H)) =
        hyps.map plain ++ (hs.map plain).map (·.weaken bs) :=
      List.map_append.trans (congrArg _ (map_commute (·.weaken bs) plain plain (·.weaken bs) (fun _ => rfl) hs))
    refine show W.Holds (O.world ((hyps ++ hs.map (·.weaken bs)).map plain)) (plain (j.weaken bs)) from ?_
    rw [same]
    exact O.grows bs (hyps.map plain) holds
end Proved

/-! ## Inferences of usual judgments -/

section Usual
variable {cs : Schemes H Constructor} {own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {W : Worlds (table own tests) B}
  {D : Query (table own tests) B → Prop} {old usual : (table own tests).Site → Prop} (O : W.Over D old usual)
  {K : Page cs own tests}

/-- **An inference can be used in the worlds**: its premises and tests are old judgments, and their hypotheses hold
where they are assumed. -/
structure Worlds.Over.Uses (s : K.Site) : Prop where
  asks : ∀ a ∈ K.asks s, old (plain (tests := tests) a.judgment).head.index ∧ ∀ h ∈ a.hypotheses, O.Assumes h
  checks : ∀ c ∈ K.checks s, old (tested (decl := own) c.judgment).head.index ∧ ∀ h ∈ c.hypotheses, O.Assumes h

/-- **What such an inference concludes in the world of a list is derived from the list.** -/
theorem Worlds.Over.Uses.concludes {s : K.Site} (uses : O.Uses s) (closed : K.Closed B D) {Ω : List (Ty H V)}
    (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ) (hs : Facts (table own tests) B Ω)
    (asked : ∀ a ∈ K.asks s, W.Under (O.world hs) (a.binders.map (Ty.subst σ))
      (a.hypotheses.map (read (rs := table own tests) σ θ a.binders)) (read σ θ a.binders (plain a.judgment)))
    (checked : ∀ c ∈ K.checks s, W.Under (O.world hs) (c.binders.map (Ty.subst σ))
      (c.hypotheses.map (read (rs := table own tests) σ θ c.binders)) (read σ θ c.binders (tested c.judgment))) :
    D ⟨Ω, hs, answer (rs := table own tests) σ θ (K.conclusion s)⟩ :=
  closed.rule s σ θ hs
    (fun a mem => O.derives (j := plain a.judgment) σ θ hs (uses.asks a mem).1 (uses.asks a mem).2 (asked a mem))
    fun c mem => O.derives (j := tested c.judgment) σ θ hs (uses.checks c mem).1 (uses.checks c mem).2 (checked c mem)

/-- **An inference that the set `D` has is kept**, if it concludes a usual judgment. -/
theorem Worlds.Over.Uses.kept {s : K.Site} (uses : O.Uses s) (closed : K.Closed B D)
    (concludes : usual (K.conclusion s).head.index) : K.KeptIn W s := by
  intro Ω σ θ w asked checked
  rcases O.other w with ⟨hs, rfl⟩ | all
  · exact O.holds concludes (uses.concludes O closed σ θ hs asked checked)
  · exact all _ (O.usual_old concludes)

include O in
/-- **A definition that holds in the set `D` is explained**, if its premises are usual judgments under old
hypotheses. -/
theorem Worlds.Over.explained {s : K.Site} (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own tests) B Γ} {j},
      j ∈ hs → D ⟨Γ, hs, j⟩) (cut : Cut D)
    (unfolded : ∀ {Ω : List (Ty H V)} (σ : K.Parameters s → Ty H V) (θ : K.Values B Ω s σ)
      (hs : Facts (table own tests) B Ω), D ⟨Ω, hs, answer (rs := table own tests) σ θ (K.conclusion s)⟩ →
        (∀ a ∈ K.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) ∧
          ∀ c ∈ K.checks s, D (premise σ c.hypotheses (tested c.judgment) θ hs))
    (known : old (K.conclusion s).head.index)
    (asks : ∀ a ∈ K.asks s, usual (plain (tests := tests) a.judgment).head.index ∧
      ∀ h ∈ a.hypotheses, old h.head.index)
    (checks : ∀ c ∈ K.checks s, usual (tested (decl := own) c.judgment).head.index ∧
      ∀ h ∈ c.hypotheses, old h.head.index) : K.ExplainedIn W s := by
  intro Ω σ θ w concluded
  have single {bs : List (Ty H (K.Parameters s))}
      (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) (K.Parameters s)) (K.frame s)
        (bs ++ [])))
      (j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) (K.Parameters s)) (K.frame s) (bs ++ []))
      (concludes : usual j.head.index) (old_hyps : ∀ h ∈ hyps, old h.head.index)
      (derived : ∀ {Δ : List (Ty H V)} (δ : Local B Ω Δ) (hs : Facts (table own tests) B Δ),
        D ⟨Δ, hs, answer (rs := table own tests) σ (push δ θ) (K.conclusion s)⟩ →
          D (premise (rs := table own tests) σ hyps j (push δ θ) hs)) :
      W.Under w (bs.map (Ty.subst σ)) (hyps.map (read (rs := table own tests) σ θ bs)) (read σ θ bs j) := by
    intro Δ ε w' more given
    rcases O.other w' with ⟨hs, rfl⟩ | all
    · have here := more _ concluded
      rw [moved_weakened] at here
      have here := (answer_push (rs := table own tests) σ θ (outerPart _ ε) (K.conclusion s)).symm ▸ here
      have premise := derived (outerPart _ ε) hs (O.derived (j := answer σ _ (K.conclusion s)) known here)
      have made := cut (innerPart (bs.map (Ty.subst σ)) ε) premise (hs' := hs) fun h mem => ?_
      · exact O.holds (j := moved ε (read σ θ bs j)) concludes
          (cast (congrArg (fun j => D ⟨Δ, hs, j⟩) (moved_innerPart σ θ bs ε j)) made)
      · rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨k, there, rfl⟩ := List.mem_map.mp mem
          exact cast (congrArg (fun j => D ⟨Δ, hs, j⟩) (moved_innerPart σ θ bs ε k).symm)
            (O.derived (j := moved ε (read σ θ bs k)) (old_hyps k there) (given _ (List.mem_map_of_mem there)))
        · obtain ⟨k, there, rfl⟩ := List.mem_map.mp mem
          exact cast (congrArg (fun j => D ⟨Δ, hs, j⟩) (moved_innerPart_weaken _ ε k).symm) (assumed there)
    · exact all _ (O.usual_old concludes)
  exact ⟨fun a mem => single a.hypotheses (plain a.judgment) (asks a mem).1 (asks a mem).2 fun δ hs concluded =>
      (unfolded σ (push δ θ) hs concluded).1 a mem,
    fun c mem => single c.hypotheses (tested c.judgment) (checks c mem).1 (checks c mem).2 fun δ hs concluded =>
      (unfolded σ (push δ θ) hs concluded).2 c mem⟩

include O in
/-- **The laws that the set `D` has for the tests, the valid sequents have**, if the tests are usual judgments. -/
theorem Worlds.Over.laws_hold {E : Laws tests B} (stable : E.Stable) (laws : (E.instances own).Holds D)
    (known : ∀ t, usual (.inr t)) : (E.instances own).Holds W.Valid := by
  refine W.laws_hold stable fun {Γ ps j} law w all => ?_
  rcases O.other w with ⟨hs, rfl⟩ | rest
  · refine O.holds (known j.head.index) (laws _ _ (.mk hs law) fun p mem => ?_)
    obtain ⟨p, there, rfl⟩ := List.mem_map.mp mem
    exact O.derived (O.usual_old (known p.2.head.index)) ((all p there).here
      (O.world (([] : Facts (table own tests) B (p.1 ++ Γ)) ++ hs.map (·.weaken p.1)))
      (fun _ holds => O.grows p.1 [] holds) fun _ none => (List.not_mem_nil none).elim)
  · exact rest _ (O.usual_old (known j.head.index))

include O in
/-- **Lines of usual judgments that the set `D` has, the valid sequents have.** -/
theorem Worlds.Over.lines_hold {A : ClosedJudgment (table own tests) B → Prop} (lines : (Lines A).Holds D)
    (known : ∀ j, A j → usual j.head.index) : (Lines A).Holds W.Valid :=
  W.lines_hold fun j line Γ w => by
    rcases O.other w with ⟨hs, rfl⟩ | rest
    · exact O.holds (j := everywhere Γ j) (known j line) (lines _ _ (.line hs line) fun _ none => nomatch none)
    · exact rest _ (O.usual_old (known j line))
end Usual

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
