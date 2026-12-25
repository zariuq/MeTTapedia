module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputingPages

/-!
# What a computing page is told

A page that computes is used with a file, and the file tells it sequents: that a constant has a type, or that one term
may be replaced by another one where some conditions are met. A sequent that is told can be used at all terms for its
variables, and its conclusion follows from its hypotheses (`Told`). A closed judgment is the case without variables and
hypotheses (`lines_told`).

* `Page.DefinitionsHold`: a set of sequents has the inferences of the logic, and the definitions of the new judgments
  hold in it in both directions. `Page.Follows` is the least of these sets (`Page.definitionsHold_follows`).
* `Page.DefinitionsHold.closed`: such a set is closed under every page whose inferences are derivable from their
  premises by the inferences of the logic and of its claims, by the definitions, used in both directions, and by the
  inferences of any page under which the set is closed (`Page.definitionsWith`).
* `Page.told_adds_nothing`: let every inference of a computing page be derivable in this way, and let every sequent that
  the page is told follow from the lines of the logic. Then the page derives no judgment of the logic that the logic
  does not derive from these lines.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub joinSub_parts joinSub_liftSub joinSub_ambient)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query unit empty)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith)

variable {H : Sorts} {U V : Type}

/-! ## Sequents that are told -/

section Sequents
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}

/-- **The sequents `T` are used as inferences**: at all terms for the variables of such a sequent, in every context and
under all hypotheses, its conclusion follows from its hypotheses. -/
inductive Told (T : Query rs B → Prop) : Instances rs B
  | use {q : Query rs B} (told : T q) {Δ : List (Ty H V)} (δ : Local B q.context Δ) (hs : Facts rs B Δ) :
      Told T (q.hypotheses.map fun h => ⟨Δ, hs, moved δ h⟩) ⟨Δ, hs, moved δ q.conclusion⟩

variable {T : Query rs B → Prop} {D : Query rs B → Prop}

/-- Sequents of a set that admits cuts can be used. -/
theorem told_holds (cut : Cut D) (known : ∀ q, T q → D q) : (Told T).Holds D := by
  rintro _ _ @⟨q, told, Δ, δ, hs⟩ all
  exact cut δ (known q told) fun h mem => all _ (List.mem_map_of_mem mem)

/-- What is told is derived. -/
theorem told_itself (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
    (holds : (Told T).Holds D) {q : Query rs B} (told : T q) : D q := by
  refine cast (congrArg (fun j => D ⟨q.context, q.hypotheses, j⟩) (moved_unit q.conclusion))
    (holds _ _ (.use told (unit B) q.hypotheses) fun p mem => ?_)
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  exact (moved_unit h).symm ▸ assumed there

/-- What is told can be used at every place. -/
theorem told_stable (T : Query rs B → Prop) : (Told T).Stable := by
  rintro G D knows holds _ _ @⟨q, told, Γ, δ, hs⟩ all Δ μ hs' given
  have value (j : JudgmentAt (arities cs rs V) B q.context) :
      moved μ (moved δ j) = moved (fun s v => bind μ (δ s v)) j := moved_moved δ μ j
  refine cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (value q.conclusion).symm)
    (holds _ _ (.use told _ hs') fun p mem => ?_)
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (value h)) (all _ (List.mem_map_of_mem there) Δ μ hs' given)

/-- Closed judgments, as sequents. -/
def closedSequents (A : ClosedJudgment rs B → Prop) (q : Query rs B) : Prop := ∃ j, A j ∧ q = ⟨[], [], j⟩

/-- **Lines are told sequents** without variables and hypotheses. -/
theorem lines_told {A : ClosedJudgment rs B → Prop} (holds : (Told (closedSequents A)).Holds D) :
    (Lines A).Holds D := by
  rintro _ _ @⟨Γ, hs, j, line⟩ -
  exact cast (congrArg (fun j => D ⟨Γ, hs, j⟩) (moved_closed (empty B) j))
    (holds _ _ (.use (q := ⟨[], [], j⟩) ⟨j, line, rfl⟩ (empty B) hs) fun _ none => (List.not_mem_nil none).elim)

/-- A line holds without variables and hypotheses. -/
theorem line_holds {A : ClosedJudgment rs B → Prop} (holds : (Lines A).Holds D) {j : ClosedJudgment rs B} (line : A j) :
    D ⟨[], [], j⟩ :=
  have same : everywhere [] j = j := (moved_closed (empty B) j).symm.trans
    ((congrArg (moved · j) (funext fun _ => funext fun v => nomatch v)).trans (moved_unit j))
  cast (congrArg (fun j => D ⟨[], [], j⟩) same)
    (holds _ _ (.line (Γ := []) [] line) fun _ none => (List.not_mem_nil none).elim)
end Sequents

/-! ## Definitions among the sequents that hold -/

section Meanings
variable {cs : Schemes H Constructor} {ls rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  {D : Query ls B → Prop}

/-- Sequents that hold admit cuts. -/
theorem Meaning.cut (M : Meaning D rs) : Cut M.Sequent := fun {_ _} δ {_ _ _} holds given Θ ε hs' below => by
  rw [moved_moved]
  exact holds Θ _ hs' fun h mem => moved_moved δ ε h ▸ given h mem Θ ε hs' below

/-- A set that admits cuts, on a page without tests. -/
theorem Cut.allProved {D : Query (table rs (nothing H)) B → Prop} (cut : Cut D) :
    Cut fun q : Query rs B => D (JudgmentsWithProofs.allProved q) := fun {_ _} δ {_ hs' j} derived given =>
  cut δ (hs' := hs'.map plain) (j := plain j) derived (List.forall_mem_map.mpr given)
end Meanings

/-! ### A substitution in two steps -/

section Steps
variable {cs : Schemes H Constructor} {rs : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω Δ : List (Ty H V)}

/-- What a substitution does to the variables behind `bs`. -/
def outerPart (bs : List (Ty H V)) (ε : Local B (bs ++ Ω) Δ) : Local B Ω Δ := fun r v =>
  ε r (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)

/-- What a substitution does to the variables `bs`, where the others are already terms over `Δ`. -/
def innerPart (bs : List (Ty H V)) (ε : Local B (bs ++ Ω) Δ) : Local B (bs ++ Δ) Δ :=
  joinSub (S := ParameterTerms (CollectionSplices.extend cs) B)
    (fun r v => ε r (injPrefix (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)) (unit B)

/-- The first step does nothing to the variables `bs`, and the second one replaces them. -/
theorem moved_innerPart {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)} (σ : U → Ty H V)
    (θ : OpenAssignment ((change (CollectionSplices.extend cs) rs σ).frame A).arity B.arity Ω) (as : List (Ty H U))
    (ε : Local B (as.map (Ty.subst σ) ++ Ω) Δ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) rs U) A (as ++ [])) :
    moved (innerPart (as.map (Ty.subst σ)) ε) (read σ (push (outerPart (as.map (Ty.subst σ)) ε) θ) as j) =
      moved ε (read σ θ as j) := by
  rw [read_push, moved_moved]
  refine congrArg (fun ρ => moved ρ (read σ θ as j)) ?_
  refine (joinSub_liftSub (S := ParameterTerms (CollectionSplices.extend cs) B) (outerPart _ ε) _ _ (unit B)).trans ?_
  refine (congrArg (joinSub (S := ParameterTerms (CollectionSplices.extend cs) B) _) (bind_unit _)).trans ?_
  exact joinSub_parts (S := ParameterTerms (CollectionSplices.extend cs) B) ε

/-- The second step leaves a judgment that does not mention `bs`. -/
theorem moved_innerPart_weaken (bs : List (Ty H V)) (ε : Local B (bs ++ Ω) Δ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Δ) : moved (innerPart bs ε) (j.weaken bs) = j := by
  rw [moved_weakened]
  refine (congrArg (moved · j) (funext fun r => funext fun v => ?_)).trans (moved_unit j)
  exact joinSub_ambient (S := ParameterTerms (CollectionSplices.extend cs) B) _ _ (unit B) r v
end Steps

section Pages
variable {cs : Schemes H Constructor} {ls own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query ls B → Prop} {M : Meaning D own}
  {P : Page cs own tests}

/-- **Definitions that are explained can be unfolded among the sequents that hold.** -/
theorem Page.unfolding_holds (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts ls B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
    {defs : P.Site → Prop} (explained : ∀ s, defs s → P.Explained M s) :
    (P.Unfolding defs B).Holds (M.besideTests tests).Sequent := by
  rintro _ _ @⟨s, there, a, mem, Ω, Γ, σ, θ, ε, hs⟩ all Δ δ hs' given
  let bs := a.binders.map (Ty.subst σ)
  let ε₁ : Local B (bs ++ Ω) Δ := fun r v => bind δ (ε r v)
  have same (j) : moved (innerPart bs ε₁) (read (rs := table own tests) σ (push (outerPart bs ε₁) θ) a.binders j) =
      moved δ (moved ε (read (rs := table own tests) σ θ a.binders j)) :=
    (moved_innerPart σ θ a.binders ε₁ j).trans (moved_moved ε δ _).symm
  have concluded : moved δ (moved ε ((answer (rs := table own tests) σ θ (P.conclusion s)).weaken bs)) =
      answer σ (push (outerPart bs ε₁) θ) (P.conclusion s) := by
    rw [moved_weakened, moved_moved, answer_push]
    rfl
  have first := all _ List.mem_cons_self Δ δ hs' given
  have holds := (explained s there σ (push (outerPart bs ε₁) θ) hs').mp (concluded ▸ first) a mem Δ
    (innerPart bs ε₁) hs' (fun h inside => (moved_innerPart_weaken bs ε₁ h).symm ▸ assumed inside) fun h inside => ?_
  · exact same (plain a.judgment) ▸ holds
  · obtain ⟨k, present, rfl⟩ := List.mem_map.mp inside
    exact same k ▸ all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem present)) Δ δ hs' given

/-- **From the conclusion of a definition follow its premises**, below their variables and under their hypotheses, in
every set in which definitions can be unfolded and which admits cuts. -/
theorem Page.premises_of_conclusion {D : Query (table own tests) B → Prop}
    (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts (table own tests) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) (cut : Cut D)
    {defs : P.Site → Prop} (unfolds : (P.Unfolding defs B).Holds D) {s : P.Site} (there : defs s) {Ω : List (Ty H V)}
    (σ : P.Parameters s → Ty H V) (θ : P.Values B Ω s σ) (hs : Facts (table own tests) B Ω)
    (concluded : D ⟨Ω, hs, answer (rs := table own tests) σ θ (P.conclusion s)⟩) :
    ∀ a ∈ P.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs) := by
  intro a mem
  let bs := a.binders.map (Ty.subst σ)
  let hs' := (premise (rs := table own tests) σ a.hypotheses (plain a.judgment) θ hs).hypotheses
  have value (k : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) V) B Ω) :
      moved (fun s v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)) k = k.weaken bs :=
    (renamed_eq_moved _ k).symm.trans (weaken_eq bs k).symm
  have below := cut (fun s v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v))
    (hs' := hs') concluded fun h inside =>
      assumed (List.mem_append_right _ (List.mem_map.mpr ⟨h, inside, (value h).symm⟩))
  rw [value] at below
  have made := unfolds _ _ (Page.Unfolding.mk (P := P) (B := B) there mem σ θ (unit B) hs') fun p inside => ?_
  · rw [moved_unit] at made
    exact made
  · rcases List.mem_cons.mp inside with rfl | inside
    · rw [moved_unit]
      exact below
    · obtain ⟨h, present, rfl⟩ := List.mem_map.mp inside
      rw [moved_unit]
      exact assumed (List.mem_append_left _ (List.mem_map_of_mem present))
end Pages

/-! ## Sets in which definitions hold -/

section Definitions
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **The definitions `N` hold in the set `D`, in both directions.** The set has the inferences of the logic `L`, whose
judgments `e` finds among those of `N`, also under hypotheses that are no judgments of the logic, and it has the further
instances `I`. The conclusion of a definition follows from its premises and tests, and these follow from the
conclusion. -/
structure Page.DefinitionsHold (L : Page cs decl tests) (e : TableMap (CollectionSplices.extend cs) decl own)
    (N : Page cs own tests) (I : Instances (table own tests) B) (D : Query (table own tests) B → Prop) : Prop where
  logic : (L.within e).Closed B D
  defined : N.Closed B D
  unfolded : ∀ (s : N.Site) {Ω : List (Ty H V)} (σ : N.Parameters s → Ty H V) (θ : N.Values B Ω s σ)
    (hs : Facts (table own tests) B Ω), D ⟨Ω, hs, answer (rs := table own tests) σ θ (N.conclusion s)⟩ →
      (∀ a ∈ N.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) ∧
        ∀ c ∈ N.checks s, D (premise σ c.hypotheses (tested c.judgment) θ hs)
  cuts : Cut D
  further : I.Holds D

/-- **What follows from the logic, the definitions and the further inferences**: it belongs to every set in which they
hold. -/
def Page.Follows (L : Page cs decl tests) (e : TableMap (CollectionSplices.extend cs) decl own) (N : Page cs own tests)
    (I : Instances (table own tests) B) (q : Query (table own tests) B) : Prop := ∀ D, L.DefinitionsHold e N I D → D q

/-- **They hold in the set of what follows**, so it is the least such set. -/
theorem Page.definitionsHold_follows (L : Page cs decl tests) (e : TableMap (CollectionSplices.extend cs) decl own)
    (N : Page cs own tests) (I : Instances (table own tests) B) : L.DefinitionsHold e N I (L.Follows e N I) where
  logic := ⟨fun mem _ hold => hold.logic.hypothesis mem, fun s _ σ θ hs asks checks D hold =>
    hold.logic.rule s σ θ hs (fun a mem => asks a mem D hold) fun c mem => checks c mem D hold⟩
  defined := ⟨fun mem _ hold => hold.defined.hypothesis mem, fun s _ σ θ hs asks checks D hold =>
    hold.defined.rule s σ θ hs (fun a mem => asks a mem D hold) fun c mem => checks c mem D hold⟩
  unfolded s _ σ θ hs concluded :=
    ⟨fun a mem D hold => (hold.unfolded s σ θ hs (concluded D hold)).1 a mem,
      fun c mem D hold => (hold.unfolded s σ θ hs (concluded D hold)).2 c mem⟩
  cuts := fun {_ _} δ {_ _ _} derived given D hold => hold.cuts δ (derived D hold) fun h mem => given h mem D hold
  further ps q it all D hold := hold.further ps q it fun p mem => all p mem D hold

/-- A premise, on a page without tests. -/
theorem premise_allProved {rs : Schemes H Relation} {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    {Ω : List (Ty H V)} (σ : U → Ty H V) {bs : List (Ty H U)}
    (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) rs U) A (bs ++ [])))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) rs U) A (bs ++ []))
    (θ : OpenAssignment ((change (CollectionSplices.extend cs) rs σ).frame A).arity B.arity Ω) (hs : Facts rs B Ω) :
    premise (rs := table rs (nothing H)) σ (hyps.map plain) (plain j) θ (hs.map plain) =
      allProved (premise (rs := rs) σ hyps j θ hs) := by
  refine congrArg (fun hs' => (⟨bs.map (Ty.subst σ) ++ Ω, hs', plain (read (rs := rs) σ θ bs j)⟩ :
    Query (table rs (nothing H)) B)) ?_
  refine Eq.trans ?_ List.map_append.symm
  refine congrArg₂ (· ++ ·) (map_commute _ _ _ _ (fun _ => ?_) hyps) (map_commute _ _ _ _ (fun _ => ?_) hs)
  · rfl
  · rfl

/-- The claims of a page can be recorded before or after it is put among further judgments. -/
theorem Page.closed_recording_within (L : Page cs decl tests) (X : LawSchemes cs tests)
    (e : TableMap (CollectionSplices.extend cs) decl own) {D : Query (table (table own tests) (nothing H)) B → Prop} :
    ((L.recording X).within (e.withTests tests)).Closed B D ↔ ((L.within e).recording X).Closed B D := by
  have claims {ds es : Schemes H Relation} {U : Type}
      {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
      (as : List (Claim (CollectionSplices.extend cs) (table decl tests) ds F))
      (j : ∀ {Γ}, JudgmentAt (arities (CollectionSplices.extend cs) ds U) F Γ →
        JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) F Γ)
      (k : ∀ {Γ}, JudgmentAt (arities (CollectionSplices.extend cs) ds U) F Γ →
        JudgmentAt (arities (CollectionSplices.extend cs) es U) F Γ)
      (j' : ∀ {Γ}, JudgmentAt (arities (CollectionSplices.extend cs) es U) F Γ →
        JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) U) F Γ)
      (same : ∀ {Γ} (i : JudgmentAt (arities (CollectionSplices.extend cs) ds U) F Γ),
        (e.withTests tests).judgment (j i) = j' (k i)) :
      (as.map fun a => (⟨a.binders, a.hypotheses.map plain, j a.judgment⟩ :
          Claim (CollectionSplices.extend cs) (table (table decl tests) (nothing H)) (table decl tests) F)).map
        (fun a => (⟨a.binders, a.hypotheses.map ((e.withTests tests).withTests (nothing H)).judgment,
          (e.withTests tests).judgment a.judgment⟩ :
            Claim (CollectionSplices.extend cs) (table (table own tests) (nothing H)) (table own tests) F)) =
      (as.map fun a => (⟨a.binders, a.hypotheses.map (e.withTests tests).judgment, k a.judgment⟩ :
          Claim (CollectionSplices.extend cs) (table own tests) es F)).map
        fun a => ⟨a.binders, a.hypotheses.map plain, j' a.judgment⟩ := by
    refine map_commute _ _ _ _ (fun a => ?_) as
    refine congrArg₂ (fun hs i => (⟨a.binders, hs, i⟩ : Claim (CollectionSplices.extend cs)
      (table (table own tests) (nothing H)) (table own tests) F)) ?_ (same _)
    refine map_commute plain ((e.withTests tests).withTests (nothing H)).judgment (e.withTests tests).judgment plain
      (fun _ => ?_) a.hypotheses
    rfl
  have first (s : L.Site) : ((L.recording X).within (e.withTests tests)).asks (.inl s) =
      ((L.within e).recording X).asks (.inl s) :=
    List.map_append.trans (congrArg₂ (· ++ ·) (claims (L.asks s) plain e.judgment plain fun _ => rfl)
      (claims (L.checks s) tested id tested fun _ => rfl))
  have second (s : X.Site) : ((L.recording X).within (e.withTests tests)).asks (.inr s) =
      ((L.within e).recording X).asks (.inr s) := by
    have moved := claims (((X.asks s).map fun p => ⟨p.1, [], p.2⟩ :
      List (Claim (CollectionSplices.extend cs) (table decl tests) tests (X.frame s)))) tested id tested fun _ => rfl
    exact moved.trans (congrArg (List.map _) (by rw [List.map_map]; rfl))
  constructor
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    rintro (s | s) Ω σ θ hs asks -
    · exact closed.rule (.inl s) σ θ hs (fun a mem => asks a (first s ▸ mem)) fun _ none =>
        (List.not_mem_nil none).elim
    · exact closed.rule (.inr s) σ θ hs (fun a mem => asks a (second s ▸ mem)) fun _ none =>
        (List.not_mem_nil none).elim
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    rintro (s | s) Ω σ θ hs asks -
    · exact closed.rule (.inl s) σ θ hs (fun a mem => asks a ((first s).symm ▸ mem)) fun _ none =>
        (List.not_mem_nil none).elim
    · exact closed.rule (.inr s) σ θ hs (fun a mem => asks a ((second s).symm ▸ mem)) fun _ none =>
        (List.not_mem_nil none).elim

variable {L : Page cs decl tests} {X : LawSchemes cs tests} {e : TableMap (CollectionSplices.extend cs) decl own}
  {N : Page cs own tests} {I : Instances (table own tests) B}

/-- **Definitions hold in a set if this can be seen on the page where everything is proved**: the set is closed there
under the inferences and the definitions, and it has the premises of a definition if it has the conclusion. -/
theorem Page.definitionsHold_of_proving {D : Query (table (table own tests) (nothing H)) B → Prop}
    (logic : ((L.recording X).within (e.withTests tests)).Closed B D) (defined : N.proving.Closed B D)
    (premises : ∀ (s : N.Site) {Ω : List (Ty H V)} (σ : N.Parameters s → Ty H V) (θ : N.proving.Values B Ω s σ)
      (hs : Facts (table (table own tests) (nothing H)) B Ω),
      D ⟨Ω, hs, answer (rs := table (table own tests) (nothing H)) σ θ (N.proving.conclusion s)⟩ →
        ∀ a ∈ N.proving.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs))
    (cut : Cut D) (further : I.Holds fun q => D (allProved q)) :
    L.DefinitionsHold e N I fun q => D (allProved q) := by
  have recorded := (L.closed_recording_within X e).mp logic
  refine ⟨(((L.within e).closed_joined X _).mp ((((L.within e).joined X).closed_proving _).mp recorded)).1,
    (N.closed_proving D).mp defined, fun s Ω σ θ hs concluded => ?_, cut.allProved, further⟩
  have all := premises s σ θ (hs.map plain) concluded
  constructor
  · intro a mem
    exact premise_allProved σ a.hypotheses (plain a.judgment) θ hs ▸
      all _ (List.mem_append_left _ (List.mem_map_of_mem mem))
  · intro c mem
    exact premise_allProved σ c.hypotheses (tested c.judgment) θ hs ▸
      all _ (List.mem_append_right _ (List.mem_map_of_mem mem))

/-- Where definitions hold, the premises of a definition hold if its conclusion does. This is also true on the page
where everything is proved. -/
theorem Page.DefinitionsHold.unfolded_proving {D : Query (table own tests) B → Prop} (hold : L.DefinitionsHold e N I D)
    (s : N.Site) {Ω : List (Ty H V)} (σ : N.Parameters s → Ty H V) (θ : N.proving.Values B Ω s σ)
    (hs : Facts (table (table own tests) (nothing H)) B Ω)
    (concluded : Recorded D ⟨Ω, hs, answer (rs := table (table own tests) (nothing H)) σ θ (N.proving.conclusion s)⟩) :
    ∀ a ∈ N.proving.asks s, Recorded D (premise σ a.hypotheses (plain a.judgment) θ hs) := by
  have back : (hs.map alone).map (plain (tests := nothing H)) = hs :=
    List.map_map.trans ((List.map_congr_left fun j _ => plain_alone j).trans (List.map_id _))
  rw [← back] at concluded ⊢
  obtain ⟨asked, checked⟩ := hold.unfolded s σ θ (hs.map alone) ((recorded_allProved ⟨Ω, hs.map alone,
    answer (rs := table own tests) σ θ (N.conclusion s)⟩).mp concluded)
  intro a mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
    exact premise_allProved σ a.hypotheses (plain a.judgment) θ (hs.map alone) ▸
      (recorded_allProved _).mpr (asked a inside)
  · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp mem
    exact premise_allProved σ c.hypotheses (tested c.judgment) θ (hs.map alone) ▸
      (recorded_allProved _).mpr (checked c inside)

/-- The same, where the definitions unfold in the set. -/
theorem Page.definitionsHold_of_allProved {D : Query (table (table own tests) (nothing H)) B → Prop}
    (closed : (L.definitions X e N.proving).Closed B D)
    (unfolds : ((L.definitions X e N.proving).Unfolding newOnes B).Holds D) (cut : Cut D)
    (further : I.Holds fun q => D (allProved q)) : L.DefinitionsHold e N I fun q => D (allProved q) := by
  obtain ⟨logic, defined⟩ := Page.closed_withInferences.mp closed
  exact Page.definitionsHold_of_proving logic defined (fun s _ σ θ hs concluded =>
    Page.premises_of_conclusion (P := L.definitions X e N.proving) closed.hypothesis cut unfolds
      (s := .inr s) trivial σ θ hs concluded) cut further
end Definitions

/-! ## Pages whose inferences are derivable -/

section Itself
variable {cs : Schemes H Constructor} {rs : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query rs B → Prop} (cut : Cut D)

/-- Where everything is proved, a judgment that means itself holds if it is derivable. -/
theorem Meaning.itself_holds {Γ : List (Ty H V)} {hs : Facts rs B Γ} :
    ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table rs (nothing H)) V) B Γ,
      ((Meaning.itself cut).besideTests (nothing H)).Holds hs j ↔ D ⟨Γ, hs, alone j⟩
  | ⟨⟨.inl _, _⟩, _⟩ => Iff.rfl
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

variable (assumed : ∀ {Γ : List (Ty H V)} {hs : Facts rs B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
include assumed

/-- A sequent in which the judgments mean themselves holds if it is derivable. -/
theorem Meaning.itself_sequent (q : Query rs B) :
    ((Meaning.itself cut).besideTests (nothing H)).Sequent (allProved q) ↔ D q := by
  constructor
  · intro holds
    exact holds.here q.hypotheses (List.forall_mem_map.mpr fun h mem => assumed mem)
  · intro derived Δ δ hs given
    exact cut δ derived fun h mem => given _ (List.mem_map_of_mem mem)

/-- A premise holds if it is derivable below its variables and under its hypotheses. -/
theorem Meaning.itself_under {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {Ω : List (Ty H V)}
    (σ : U → Ty H V) {bs : List (Ty H U)}
    (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) (table rs (nothing H)) U) A (bs ++ [])))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table rs (nothing H)) U) A (bs ++ []))
    (θ : OpenAssignment ((change (CollectionSplices.extend cs) (table rs (nothing H)) σ).frame A).arity B.arity Ω)
    (hs : Facts rs B Ω) :
    ((Meaning.itself cut).besideTests (nothing H)).Under hs (bs.map (Ty.subst σ))
        (hyps.map (read (rs := table rs (nothing H)) σ θ bs)) (read (rs := table rs (nothing H)) σ θ bs j) ↔
      Recorded D (premise (rs := table rs (nothing H)) σ hyps j θ (hs.map plain)) := by
  have lifted (h : JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Ω) (as : List (Ty H V)) :
      alone ((plain (tests := nothing H) h).weaken as) = h.weaken as := by
    rw [weaken_eq_moved, alone_moved, weaken_eq_moved]
    rfl
  constructor
  · intro under
    refine (Meaning.itself_holds cut _).mp (under.here
      (allAlone (premise (rs := table rs (nothing H)) σ hyps j θ (hs.map plain))).hypotheses (fun h mem => ?_)
      fun h mem => (Meaning.itself_holds cut h).mpr (assumed (List.mem_map_of_mem (List.mem_append_left _ mem))))
    exact lifted h _ ▸ assumed (List.mem_map_of_mem (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_map_of_mem mem))))
  · intro derived Δ ε hs' known given
    refine (Meaning.itself_holds cut _).mpr (alone_moved ε _ ▸ cut ε derived fun h mem => ?_)
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp inside with first | second
    · exact alone_moved ε k ▸ (Meaning.itself_holds cut _).mp (given k first)
    · obtain ⟨_, third, rfl⟩ := List.mem_map.mp second
      obtain ⟨h, there, rfl⟩ := List.mem_map.mp third
      exact (lifted h _).symm ▸ known h there

include cut in
/-- **What is closed under the inferences of a page is closed under those that are derivable there.** The inferences
`defs` of the page can be used in both directions, because their premises follow from their conclusions. -/
theorem Page.closed_of_derivable {P N : Page cs rs (nothing H)} (untested : ∀ s, P.checks s = [])
    (closed : P.Closed B (Recorded D)) {defs : P.Site → Prop}
    (unfolded : ∀ s, defs s → ∀ {Ω : List (Ty H V)} (σ : P.Parameters s → Ty H V) (θ : P.Values B Ω s σ)
      (hs : Facts rs B Ω), D ⟨Ω, hs, alone (answer (rs := table rs (nothing H)) σ θ (P.conclusion s))⟩ →
        ∀ a ∈ P.asks s, Recorded D (premise σ a.hypotheses (plain a.judgment) θ (hs.map plain)))
    (derivable : ∀ s, P.DerivesInference defs (N.frame s) (N.asks s) (N.conclusion s)) :
    N.Closed B (Recorded D) := by
  have keeps : ∀ s, P.Keeps (Meaning.itself cut) s := by
    intro s Ω σ θ hs premises
    refine (Meaning.itself_holds cut _).mpr ?_
    have made := closed.rule s σ θ (hs.map plain)
      (fun a mem => (Meaning.itself_under cut assumed σ a.hypotheses (plain a.judgment) θ hs).mp (premises a mem))
      fun c mem => (List.not_mem_nil (untested s ▸ mem)).elim
    exact cast (congrArg (fun hs => D ⟨Ω, hs, _⟩) (map_alone hs)) made
  have explained : ∀ s, defs s → P.Explained (Meaning.itself cut) s := fun s there Ω σ θ hs =>
    ⟨fun concluded a mem => (Meaning.itself_under cut assumed σ a.hypotheses (plain a.judgment) θ hs).mpr
      (unfolded s there σ θ hs ((Meaning.itself_holds cut _).mp concluded) a mem), keeps s σ θ hs⟩
  have all := N.closed_of_keeps _ fun s => Page.keeps_of_derivable cut assumed keeps explained (derivable s)
  rwa [show ((Meaning.itself cut).besideTests (nothing H)).Sequent = Recorded D from funext fun q => propext (by
    obtain ⟨p, rfl⟩ := exists_allProved q
    exact (Meaning.itself_sequent cut assumed p).trans (recorded_allProved p).symm)] at all
end Itself

section Closed
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {L : Page cs decl tests} {X : LawSchemes cs tests}
  {e : TableMap (CollectionSplices.extend cs) decl own} {N : Page cs own tests} {I : Instances (table own tests) B}

/-- **The inferences of a logic and of its claims, further inferences `G`, and definitions of new judgments.** -/
def Page.definitionsWith (L : Page cs decl tests) (X : LawSchemes cs tests)
    (e : TableMap (CollectionSplices.extend cs) decl own) (G N : Page cs (table own tests) (nothing H)) :
    Page cs (table own tests) (nothing H) :=
  (((L.recording X).within (e.withTests tests)).withInferences G).withInferences N

/-- What is derivable without the inferences `G` is derivable. -/
theorem Page.derivable_with {N : Page cs (table own tests) (nothing H)}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {asks j}
    (derives : (L.definitions X e N).DerivesInference newOnes F asks j) (G : Page cs (table own tests) (nothing H)) :
    (L.definitionsWith X e G N).DerivesInference newOnes F asks j := fun D closed unfolds usable => by
  obtain ⟨first, defined⟩ := Page.closed_withInferences.mp closed
  refine derives D (Page.closed_withInferences.mpr ⟨(Page.closed_withInferences.mp first).1, defined⟩) ?_ usable
  rintro _ _ @⟨s | s, there, a, mem, Ω, Γ, σ, θ, ε, hs⟩ all
  · exact there.elim
  · exact unfolds _ _ (.mk (P := L.definitionsWith X e G N) (s := .inr s) trivial mem σ θ ε hs) all

/-- **Every set in which the definitions hold, and which is closed under the page `G`, is closed under a page whose
inferences are derivable** from these. The set has to have the laws of the claims. -/
theorem Page.DefinitionsHold.closed {D : Query (table own tests) B → Prop} (hold : L.DefinitionsHold e N I D)
    (laws : ((X.laws B).instances own).Holds D) {G : Page cs own tests} (given : G.Closed B D) (K : Page cs own tests)
    (derivable : ∀ s, (L.definitionsWith X e G.proving N.proving).DerivesInference newOnes (K.frame s)
      (K.proving.asks s) (K.proving.conclusion s)) : K.Closed B D := by
  refine K.closed_recorded.mp (Page.closed_of_derivable hold.cuts hold.defined.hypothesis
    (P := L.definitionsWith X e G.proving N.proving) ?_ ?_ ?_ derivable)
  · rintro ((s | s) | s) <;> rfl
  · refine Page.closed_withInferences.mpr ⟨Page.closed_withInferences.mpr
      ⟨(L.closed_recording_within X e).mpr ?_, G.closed_recorded.mpr given⟩, N.closed_recorded.mpr hold.defined⟩
    exact ((L.within e).joined X).closed_recorded.mpr (((L.within e).closed_joined X D).mpr ⟨hold.logic, laws⟩)
  · rintro (s | s) new Ω σ θ hs concluded a mem
    · exact new.elim
    obtain ⟨asks, checks⟩ := hold.unfolded s σ θ hs concluded
    rcases List.mem_append.mp mem with first | second
    · obtain ⟨a, there, rfl⟩ := List.mem_map.mp first
      exact (premise_allProved σ a.hypotheses (plain a.judgment) θ hs).symm ▸ (recorded_allProved _).mpr (asks a there)
    · obtain ⟨c, there, rfl⟩ := List.mem_map.mp second
      exact (premise_allProved σ c.hypotheses (tested c.judgment) θ hs).symm ▸
        (recorded_allProved _).mpr (checks c there)
end Closed

/-! ## The theorem -/

section Theorem
variable {cs : Schemes H Constructor} {decl own tests : Schemes H Relation} {L : Page cs decl tests}
  {X : LawSchemes cs tests} {e : TableMap (CollectionSplices.extend cs) decl own} {N : Page cs own tests}
  {level : (table own tests).Site → Nat} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **A page whose inferences are derivable adds nothing to the logic, whatever it is told that follows from the
logic.** Its judgments are those of the logic and new ones, which `N` defines. Every inference has to be derivable from
its premises by the inferences of the logic and of its claims and by the definitions, which can be used in both
directions. What the page is told has to follow from the lines of the logic. Silent tests can be decided in any way. -/
theorem Page.told_adds_nothing [DecidableEq V] (defines : N.proving.Introduces e level B)
    {D : Query (table decl tests) B → Prop} (cut : Cut D) (closed : L.Closed B D) {E : Laws tests B}
    (stable : E.Stable) (laws : (E.instances decl).Holds D) (schemes : ∀ {Γ ps j}, X.laws B Γ ps j → E Γ ps j)
    {silent : (table own tests).Site → Prop} (speaks : L.Speaks X silent)
    (loud : ∀ {Γ ps j}, E Γ ps j → ∀ p ∈ ps, ¬ silent (.inr p.2.head.index)) (unleveled : ∀ i, silent i → level i = 0)
    (K : Page cs own tests) (derivable : ∀ s, (L.definitions X e N.proving).DerivesInference newOnes (K.frame s)
      (K.proving.asks s) (K.proving.conclusion s))
    {A : ClosedJudgment (table decl tests) B → Prop} (lines : (Lines A).Holds D) (C : GuardedPremises.Interpretation B)
    {T : Query (table own tests) B → Prop}
    (known : ∀ q, T q → L.Follows e N (E.instances own ⊔ Lines fun j => ∃ i, A i ∧
      (e.withTests tests).judgment i = j) q)
    {I : Instances (table own tests) B} (decided : ∀ {ps q}, I ps q → silent q.conclusion.head.index)
    {q : Query (table decl tests) B} (said : ¬ silent ((e.withTests tests).judgment q.conclusion).head.index)
    (derived : DerivesWith K.logic B C (E.instances own ⊔ (I ⊔ Told T)) ((e.withTests tests).sequent q)) : D q := by
  obtain ⟨n, enough⟩ := defines.bounded
  have forms : ((X.laws B).instances decl).Holds D := by
    rintro _ _ @⟨Γ, hs, ps, j, law⟩ all
    exact laws _ _ (.mk hs (schemes law)) all
  obtain ⟨respects, explained, keeps⟩ := Page.meaning_keeps defines cut closed forms speaks unleveled enough
  have assumed {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ} {j} (mem : j ∈ hs) : D ⟨Γ, hs, j⟩ :=
    closed.hypothesis mem
  have recorded {Γ : List (Ty H V)} {hs : Facts (table (table decl tests) (nothing H)) B Γ} {j} (mem : j ∈ hs) :
      Recorded D ⟨Γ, hs, j⟩ := assumed (List.mem_map_of_mem mem)
  have all := Page.definitionsHold_of_allProved ((L.definitions X e N.proving).closed_of_keeps _ keeps)
    (Page.unfolding_holds recorded explained) (Meaning.cut _)
    ((Instances.holds_sup _ _ _).mpr ⟨respects.laws_hold assumed stable laws loud, respects.lines_hold lines⟩)
  have equal := ((Instances.holds_sup _ _ _).mp all.further).1
  have closed := all.closed (X := X) (by
    rintro _ _ @⟨Γ, hs, ps, j, law⟩ given
    exact equal _ _ (.mk hs (schemes law)) given) all.defined K fun s => Page.derivable_with (derivable s) N.proving
  exact respects.derives assumed said (derived _ ((K.closed_logic B C _).mpr closed) ((Instances.holds_sup _ _ _).mpr
    ⟨equal, (Instances.holds_sup _ _ _).mpr ⟨respects.decided_hold decided,
      told_holds all.cuts fun q told => known q told _ all⟩⟩))
end Theorem

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
