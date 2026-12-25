module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinedJudgments
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualitySchemes
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TableMaps

/-!
# Pages that compute in a logic

A logic can test its judgments with claims such as `a == b`, which have inferences of their own. A page that computes in
the logic has further judgments, and what they mean is said by definitions, also in terms of such claims. So here every
claim is a judgment with derivations, except those that say nothing (`silent`): they are decided in some way, and a page
can only be stopped by them.

* `Meaning.Respects`: the judgments and claims of the logic mean that they are derivable, and the silent ones always
  hold. The inferences of the logic, its laws and its lines keep such a meaning.
* `Page.definitions`: the inferences of the logic and of its claims, together with definitions of the new judgments.
* `Page.meaning_keeps`: such definitions give the new judgments a meaning. It respects the logic, it explains the
  definitions, and all inferences of the logic and of its claims keep it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query unit empty)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith)

variable {H : Sorts} {U V : Type}

/-! ## Sequents on a page without tests -/

section Alone
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  {Γ Δ : List (Ty H V)}

/-- A sequent of a page on which everything is proved. -/
def allAlone (q : Query (table rs (nothing H)) B) : Query rs B :=
  ⟨q.context, q.hypotheses.map alone, alone q.conclusion⟩

theorem map_alone (hs : Facts rs B Γ) : (hs.map plain).map alone = hs :=
  List.map_map.trans (List.map_id _)

theorem allAlone_allProved (q : Query rs B) : allAlone (allProved q) = q :=
  congrArg (fun hs => (⟨q.context, hs, q.conclusion⟩ : Query rs B)) (map_alone q.hypotheses)

theorem alone_moved (δ : Local B Γ Δ) : ∀ j : JudgmentAt (arities cs (table rs (nothing H)) V) B Γ,
    alone (moved δ j) = moved δ (alone j)
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

theorem alone_weaken (bs : List (Ty H V)) (hs : Facts (table rs (nothing H)) B Γ) :
    (hs.map (·.weaken bs)).map alone = (hs.map alone).map (·.weaken bs) :=
  map_commute _ _ _ _ (fun j => by rw [weaken_eq_moved, alone_moved, weaken_eq_moved]) hs

/-- A set of sequents, for a page on which everything is proved. -/
def Recorded (D : Query rs B → Prop) : Query (table rs (nothing H)) B → Prop := fun q => D (allAlone q)

variable {D : Query rs B → Prop}

theorem recorded_allProved (q : Query rs B) : Recorded D (allProved q) ↔ D q :=
  iff_of_eq (congrArg D (allAlone_allProved q))

/-- Cuts stay possible. -/
theorem Cut.recorded (cut : Cut D) : Cut (Recorded D) := fun {_ Δ} δ {_ hs j} derived given => by
  have made := cut δ (hs' := hs.map alone) derived
    (List.forall_mem_map.mpr fun h mem => alone_moved δ h ▸ given h mem)
  exact cast (congrArg (fun j => D ⟨Δ, hs.map alone, j⟩) (alone_moved δ j).symm) made
end Alone

/-- A set is closed under a page exactly if it is closed under the page on which everything is proved. -/
theorem Page.closed_recorded {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query (table decl tests) B → Prop}
    (L : Page cs decl tests) : L.proving.Closed B (Recorded D) ↔ L.Closed B D := by
  rw [L.closed_proving, show (fun q => Recorded D (allProved q)) = D from
    funext fun q => propext (recorded_allProved q)]

/-! ## The judgments of the logic -/

section Logic
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query (table decl tests) B → Prop}

/-- **The judgments of the logic, which stand among the given ones, mean that they are derivable**, except those that
say nothing. -/
structure Meaning.Respects (M : Meaning D own) (e : TableMap (CollectionSplices.extend cs) decl own)
    (silent : own.Site → Prop) : Prop where
  holds : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ}, D ⟨Γ, hs, plain j⟩ → M.Holds hs (e.judgment j)
  derivable : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ}, ¬ silent (e.judgment j).head.index →
      M.Holds hs (e.judgment j) → D ⟨Γ, hs, plain j⟩
  silent : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) own V) B Γ}, silent j.head.index → M.Holds hs j

/-- **The judgments of the logic mean that they are derivable, and the silent ones hold.** No other judgment holds. -/
def Meaning.logical (cut : Cut D) (e : TableMap (CollectionSplices.extend cs) decl own)
    (silent : own.Site → Prop) : Meaning D own where
  Holds hs j := (∃ i, e.judgment i = j ∧ D ⟨_, hs, plain i⟩) ∨ silent j.head.index
  preserved δ _ _ given _ := fun holds => holds.imp (fun ⟨i, same, derived⟩ =>
    ⟨moved δ i, (e.judgment_moved δ i).trans (congrArg (moved δ) same), cut δ derived given⟩) id

/-- **Definitions of other judgments do not change this.** -/
theorem Meaning.upTo_respects (cut : Cut D) {e : TableMap (CollectionSplices.extend cs) decl own}
    (injective : ∀ {Γ : List (Ty H V)}, Function.Injective (e.judgment (B := B) (Γ := Γ))) {silent : own.Site → Prop}
    {P : Page cs own tests} {level : own.Site → Nat} {defs : P.Site → Prop}
    (old : ∀ {Γ : List (Ty H V)} (j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ),
      level (e.judgment j).head.index = 0) (unleveled : ∀ i, silent i → level i = 0) (n : Nat) :
    ((Meaning.logical cut e silent).upTo P level defs cut n).Respects e silent where
  holds derived := (Meaning.upTo_old cut (old _) n).mpr (.inl ⟨_, rfl, derived⟩)
  derivable said holds := by
    rcases (Meaning.upTo_old cut (old _) n).mp holds with ⟨_, same, derived⟩ | no
    · exact injective same ▸ derived
    · exact (said no).elim
  silent quiet := (Meaning.upTo_old cut (unleveled _ quiet) n).mpr (.inr quiet)

variable {M : Meaning D own} {e : TableMap (CollectionSplices.extend cs) decl own} {silent : own.Site → Prop}
  (respects : M.Respects e silent)
include respects

theorem Meaning.Respects.holds_all {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ} :
    ∀ {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ}, D ⟨Γ, hs, j⟩ →
      (M.besideTests tests).Holds hs ((e.withTests tests).judgment j)
  | ⟨⟨.inl _, _⟩, _⟩, derived => respects.holds derived
  | ⟨⟨.inr _, _⟩, _⟩, _ => trivial

/-- **An inference of the logic keeps the meaning**, if none of its premises is silent. -/
theorem Meaning.Respects.keeps {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    {asks : List (Claim (CollectionSplices.extend cs) (table decl tests) decl F)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) F []}
    (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
    (said : ∀ a ∈ asks, ¬ silent (e.judgment a.judgment).head.index)
    (made : ∀ {Ω : List (Ty H V)} (σ : U → Ty H V) (θ : RecordedProofs.Values (table decl tests) F B Ω σ)
      (hs : Facts (table decl tests) B Ω), (∀ a ∈ asks, D (premise σ a.hypotheses (plain a.judgment) θ hs)) →
        D ⟨Ω, hs, answer (rs := table decl tests) σ θ j⟩) :
    M.KeptBy (tests := tests) F
      (asks.map fun a => ⟨a.binders, a.hypotheses.map (e.withTests tests).judgment, e.judgment a.judgment⟩)
      ((e.withTests tests).judgment j) := by
  intro Ω σ θ hs premises
  have derived : D ⟨Ω, hs, answer (rs := table decl tests) σ θ j⟩ := by
    refine made σ θ hs fun a mem => ?_
    have loud : ¬ silent (e.judgment (read (rs := decl) σ θ a.binders a.judgment)).head.index :=
      cast (congrArg (fun k => ¬ silent k.head.index) (e.judgment_read σ θ a.binders a.judgment).symm) (said a mem)
    refine respects.derivable (j := read (rs := decl) σ θ a.binders a.judgment) loud
      (cast (congrArg (M.Holds _) (e.judgment_read σ θ a.binders a.judgment).symm)
        ((premises _ (List.mem_map_of_mem mem)).here (premise σ a.hypotheses (plain a.judgment) θ hs).hypotheses
          (fun h inside => assumed (List.mem_append_right _ (List.mem_map_of_mem inside))) ?_))
    refine List.forall_mem_map.mpr (List.forall_mem_map.mpr fun h inside => ?_)
    exact cast (congrArg ((M.besideTests tests).Holds _) ((e.withTests tests).judgment_read σ θ a.binders h))
      (respects.holds_all (assumed (List.mem_append_left _ (List.mem_map_of_mem inside))))
  exact cast (congrArg ((M.besideTests tests).Holds hs) ((e.withTests tests).judgment_answer σ θ j).symm)
    (respects.holds_all derived)

/-- **The inferences of a page of the logic keep the meaning**, if they have no tests. -/
theorem Meaning.Respects.page_keeps (L : Page cs decl tests) (closed : L.Closed B D) (untested : ∀ s, L.checks s = [])
    (said : ∀ s, ∀ a ∈ L.asks s, ¬ silent (e.judgment a.judgment).head.index) (s : L.Site) : (L.within e).Keeps M s :=
  respects.keeps closed.hypothesis (said s) fun σ θ hs asks => closed.rule s σ θ hs asks fun _ mem =>
    (List.not_mem_nil (untested s ▸ mem)).elim
end Logic

/-! ## Laws, decided tests and lines -/

section Further
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query (table decl tests) B → Prop}

/-- **The sequents that hold**, on a page whose tests are judgments. -/
abbrev Meaning.Sequents (M : Meaning (Recorded D) (table own tests)) (q : Query (table own tests) B) : Prop :=
  (M.besideTests (nothing H)).Sequent (allProved q)

variable {M : Meaning (Recorded D) (table own tests)} {e : TableMap (CollectionSplices.extend cs) decl own}
  {silent : (table own tests).Site → Prop} (respects : M.Respects (e.withTests tests) silent)

include respects in
/-- **The laws of the tests hold**, if they hold in the logic and are stable under substitution. -/
theorem Meaning.Respects.laws_hold (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ} {j},
      j ∈ hs → D ⟨Γ, hs, j⟩) {E : Laws tests B} (stable : E.Stable) (laws : (E.instances decl).Holds D)
    (said : ∀ {Γ ps j}, E Γ ps j → ∀ p ∈ ps, ¬ silent (.inr p.2.head.index)) : (E.instances own).Holds M.Sequents := by
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ all Δ δ hs' given
  refine respects.holds (hs := hs') (j := tested (moved δ j)) ?_
  refine laws _ _ (.mk (hs'.map alone) (stable δ law)) fun q mem => ?_
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨p, present, rfl⟩ := List.mem_map.mp inside
  have holds := all _ (List.mem_map_of_mem present) (p.1 ++ Δ) (liftSub δ p.1) (hs'.map (·.weaken p.1))
    fun h there => ?_
  · have derived := respects.derivable (j := tested (moved (liftSub δ p.1) p.2)) (said law p present) holds
    exact cast (congrArg (fun hs => D ⟨p.1 ++ Δ, hs, tested (moved (liftSub δ p.1) p.2)⟩) (alone_weaken p.1 hs'))
      derived
  · obtain ⟨i, first, rfl⟩ := List.mem_map.mp there
    obtain ⟨k, second, rfl⟩ := List.mem_map.mp first
    have held := (M.besideTests (nothing H)).preserved
      (fun s v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) p.1 v))
      (hs' := hs'.map (·.weaken p.1)) (fun h mem => ?_) (given _ (List.mem_map_of_mem second))
    · rw [← weaken_eq_moved] at held
      exact cast (congrArg ((M.besideTests (nothing H)).Holds _)
        (moved_weaken (rs := table (table own tests) (nothing H)) δ p.1 (plain k)).symm) held
    · rw [← weaken_eq_moved]
      exact assumed (List.mem_map_of_mem (List.mem_map_of_mem mem))

include respects in
/-- **Tests that say nothing can be decided in any way.** -/
theorem Meaning.Respects.decided_hold {I : Instances (table own tests) B}
    (decided : ∀ {ps q}, I ps q → silent q.conclusion.head.index) : I.Holds M.Sequents :=
  fun _ _ use _ _ _ _ _ => respects.silent (decided use)

/-- What holds everywhere can be used as a line. -/
theorem Meaning.lines_sequents {A : ClosedJudgment (table own tests) B → Prop}
    (known : ∀ j, A j → M.Sequents ⟨[], [], j⟩) : (Lines A).Holds M.Sequents := by
  rintro _ _ @⟨Γ, hs, j, line⟩ - Δ δ hs' -
  have holds := known j line Δ (empty B) hs' fun _ none => (List.not_mem_nil none).elim
  have same : moved δ (plain (tests := nothing H) (everywhere Γ j)) = moved (empty B) (plain j) :=
    congrArg plain ((moved_everywhere δ j).trans (moved_closed (empty B) j).symm)
  exact cast (congrArg ((M.besideTests (nothing H)).Holds hs') same.symm) holds

include respects in
/-- **The lines of the logic hold.** -/
theorem Meaning.Respects.lines_hold {A : ClosedJudgment (table decl tests) B → Prop} (lines : (Lines A).Holds D) :
    (Lines fun j => ∃ i, A i ∧ (e.withTests tests).judgment i = j).Holds M.Sequents := by
  refine Meaning.lines_sequents fun j known Δ δ hs' _ => ?_
  obtain ⟨i, line, rfl⟩ := known
  have derived := lines _ _ (.line (hs'.map alone) line) fun _ none => (List.not_mem_nil none).elim
  have holds := respects.holds (hs := hs') (j := everywhere Δ i) derived
  rw [(e.withTests tests).judgment_everywhere, ← moved_closed δ] at holds
  exact holds

include respects in
/-- **What holds of the judgments of the logic is derivable.** -/
theorem Meaning.Respects.derives (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ} {j},
      j ∈ hs → D ⟨Γ, hs, j⟩) {q : Query (table decl tests) B}
    (said : ¬ silent ((e.withTests tests).judgment q.conclusion).head.index)
    (holds : M.Sequents ((e.withTests tests).sequent q)) : D q := by
  have derived := respects.derivable (hs := q.hypotheses.map plain) (j := q.conclusion) said
    (holds.here (q.hypotheses.map plain) fun h there => ?_)
  · exact (recorded_allProved q).mp derived
  · obtain ⟨i, first, rfl⟩ := List.mem_map.mp there
    obtain ⟨k, second, rfl⟩ := List.mem_map.mp first
    refine respects.holds (j := k) (assumed (hs := (q.hypotheses.map plain).map alone) (j := k) ?_)
    rwa [map_alone]
end Further

/-! ## Definitions of new judgments -/

section Definitions
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation}

/-- **The inferences of a logic and of its claims, with definitions of new judgments.** -/
def Page.definitions (L : Page cs decl tests) (X : LawSchemes cs tests)
    (e : TableMap (CollectionSplices.extend cs) decl own) (N : Page cs (table own tests) (nothing H)) :
    Page cs (table own tests) (nothing H) :=
  ((L.recording X).within (e.withTests tests)).withInferences N

/-- The definitions among them. -/
def newOnes {S T : Type} : S ⊕ T → Prop := Sum.elim (fun _ => False) fun _ => True

/-- **`N` defines new judgments**, in the frame `B`. The level of a judgment says when it is defined, `0` stands for the
judgments and claims of the logic. -/
structure Page.Introduces (N : Page cs (table own tests) (nothing H))
    (e : TableMap (CollectionSplices.extend cs) decl own) (level : (table own tests).Site → Nat)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : Prop where
  injective : ∀ {Γ : List (Ty H V)}, Function.Injective ((e.withTests tests).judgment (B := B) (Γ := Γ))
  old : ∀ {Γ : List (Ty H V)} (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ),
    level ((e.withTests tests).judgment j).head.index = 0
  claims : ∀ t, level (.inr t) = 0
  bounded : ∃ n, ∀ i, level i ≤ n
  stratified : ∀ s, N.Stratified level s
  determined : N.Determined B fun _ => True

variable (L : Page cs decl tests) (X : LawSchemes cs tests) (e : TableMap (CollectionSplices.extend cs) decl own)
  (N : Page cs (table own tests) (nothing H)) {level : (table own tests).Site → Nat}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (defines : N.Introduces e level B)

include defines in
theorem Page.Introduces.determined_among : (L.definitions X e N).Determined B newOnes := by
  rintro Ω ⟨s | s, σ, θ⟩ ⟨t | t, σ', θ'⟩ first second same
  · exact first.elim
  · exact first.elim
  · exact second.elim
  · cases defines.determined ⟨s, σ, θ⟩ ⟨t, σ', θ'⟩ trivial trivial same
    rfl

include defines in
theorem Page.Introduces.stratified_among : ∀ s, newOnes s → (L.definitions X e N).Stratified level s
  | .inl _, no => no.elim
  | .inr s, _ =>
    ⟨(defines.stratified s).conclusion, (defines.stratified s).hypotheses, (defines.stratified s).judgments⟩

variable {D : Query (table decl tests) B → Prop} (cut : Cut D) (silent : (table own tests).Site → Prop)

variable (level) in
/-- **What the judgments mean**: those of the logic that they are derivable, the new ones what the definitions say. -/
abbrev Page.meaning (n : Nat) : Meaning (Recorded D) (table own tests) :=
  (Meaning.logical cut.recorded (e.withTests tests) silent).upTo (L.definitions X e N) level newOnes
    cut.recorded n

/-- The laws of the claims are inferences of the page that records them. -/
theorem Page.closed_recording (closed : L.Closed B D) (laws : ((X.laws B).instances decl).Holds D) :
    (L.recording X).Closed B (Recorded D) := (L.joined X).closed_recorded.mpr ((L.closed_joined X D).mpr ⟨closed, laws⟩)

/-- None of the claims that the logic asks for, and that its laws ask for, is silent. -/
structure Page.Speaks (silent : (table own tests).Site → Prop) : Prop where
  judgments : ∀ i, ¬ silent (.inl i)
  checks : ∀ s, ∀ c ∈ L.checks s, ¬ silent (.inr c.judgment.head.index)
  laws : ∀ s, ∀ p ∈ X.asks s, ¬ silent (.inr p.2.head.index)

variable {silent}

theorem Page.Speaks.said (speaks : L.Speaks X silent) : ∀ s, ∀ a ∈ (L.recording X).asks s,
    ¬ silent ((e.withTests tests).judgment a.judgment).head.index := by
  rintro (s | s) a mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a, there, rfl⟩ := List.mem_map.mp mem
      exact speaks.judgments _
    · obtain ⟨c, there, rfl⟩ := List.mem_map.mp mem
      exact speaks.checks s c there
  · rcases List.mem_append.mp mem with mem | mem
    · cases mem
    · obtain ⟨c, first, rfl⟩ := List.mem_map.mp mem
      obtain ⟨p, second, rfl⟩ := List.mem_map.mp first
      exact speaks.laws s p second

variable {L X e N}
include defines

/-- **The definitions are explained by this meaning, and all inferences keep it.** -/
theorem Page.meaning_keeps (closed : L.Closed B D) (laws : ((X.laws B).instances decl).Holds D)
    (speaks : L.Speaks X silent) (unleveled : ∀ i, silent i → level i = 0) {n : Nat} (enough : ∀ i, level i ≤ n) :
    (L.meaning X e N level cut silent n).Respects (e.withTests tests) silent ∧
      (∀ s, newOnes s → (L.definitions X e N).Explained (L.meaning X e N level cut silent n) s) ∧
        ∀ s, (L.definitions X e N).Keeps (L.meaning X e N level cut silent n) s := by
  have respects : (L.meaning X e N level cut silent n).Respects (e.withTests tests) silent :=
    Meaning.upTo_respects cut.recorded (fun {_} => defines.injective) defines.old unleveled n
  have explained : ∀ s, newOnes s → (L.definitions X e N).Explained (L.meaning X e N level cut silent n) s := by
    intro s new
    refine Page.explained_upTo cut.recorded (defines.determined_among L X e N)
      (defines.stratified_among L X e N) n new ?_
    generalize ((L.definitions X e N).conclusion s).head.index = i
    rcases i with i | i
    · exact enough i
    · exact nomatch i
  refine ⟨respects, explained, ?_⟩
  rintro (s | s)
  · exact respects.page_keeps (L.recording X) (L.closed_recording X closed laws) (fun _ => rfl) (speaks.said L X e) s
  · exact Page.Explained.keeps (explained (.inr s) trivial)

end Definitions

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
