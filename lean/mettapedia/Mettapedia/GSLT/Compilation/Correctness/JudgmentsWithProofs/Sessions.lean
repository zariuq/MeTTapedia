module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SubstitutionAndCut
public import Mettapedia.GSLT.LanguageDef.UnchangedTerms

/-!
# Lemmas that are proved in a session

A session starts from lines that are given, and it proves lemmas. A line is a sequent (`Page.Line`). Its variables, its
hypotheses and its sort variables are its own. From then on it can be cited: at all sorts for its sort variables and all
terms for its variables, in every context and under all hypotheses, its conclusion follows from its hypotheses
(`Page.Cited`). A lemma has a derivation that cites lines before it (`Page.Session`).

`Page.Session.cites_iff`: what can be derived in a session can be derived from the lines that were given. So a lemma is
free. Nobody has to trust it, however many lemmas there are and in whatever order they came.

A line may mention the constants of the session. These are names without arguments, each of a sort without parameters
(`constants`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields mapFieldHeads mapHeads mapFieldHeads_eq
  mapFieldHeads_comp mapFieldHeads_same)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation Head changeHead lowerArgs_cast lowerArgs_mapArgs index_mapVar)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change strictAt)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Tree tree tree_injective)
open FamilyFormation (Instances DerivesWith)

variable {H : Sorts} {K U V W : Type}

/-! ## Constants -/

/-- A sort former without parameters. -/
abbrev ClosedSort (H : Sorts) := {name : String // H name = some 0}

/-- It is a sort over any sort variables. -/
abbrev ClosedSort.at (s : ClosedSort H) (V : Type) : Ty H V := .con s.1 [] s.2

/-- **The constants of a session**: names without arguments, each of a sort without parameters. -/
abbrev constants (cs : Schemes H Constructor) (k : K → ClosedSort H) (V : Type) : Frame (Constructor.signature cs V) :=
  ⟨K, fun c => ([], (k c).at V)⟩

/-! ## Sorts for the sort variables of a sequent -/

section Sorts
variable {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-- The change of sorts in a judgment, on trees. -/
theorem tree_strictAt {B : Frame (Constructor.signature cs V)} (τ : V → Ty H W) {Γ : List (Ty H V)}
    (j : JudgmentAt (arities cs rs V) B Γ) : tree (strictAt τ j) = (withSorts rs B τ).judgment (tree j) := by
  refine Prod.ext rfl ((lowerArgs_cast (S := ParameterTerms cs ((change cs rs τ).frame B)) _ _).trans ?_)
  refine (lowerArgs_mapArgs ((Constructor.change cs τ).withFamily B.arity) (mapVar (Ty.subst τ)) (fun s x =>
    index_mapVar (A := ParameterTerms cs ((change cs rs τ).frame B)) (Ty.subst τ) s x) j.arguments).trans ?_
  exact mapFieldHeads_eq _ _

theorem map_strict {S T : Signature} (F : SigMor S T) (fields : Fields (Head S)) :
    Fields.map (Translation.strict F).tree fields = mapFieldHeads (changeHead F) fields :=
  (mapFieldHeads_eq _ fields).symm

variable {k : K → ClosedSort H}

/-- An operation of a term, with its sort. -/
theorem head_eq (o : Constructor.Operator cs V) (s : Ty H V) (e : o.result = s) :
    (⟨s, .inl ⟨o, e⟩⟩ : Head (ParameterTerms cs (constants cs k V))) = ⟨o.result, .inl ⟨o, rfl⟩⟩ := by
  subst e
  rfl

variable (σ : U → Ty H V) (τ : V → Ty H W)

/-- Sorts for the sort variables can be chosen in two steps. -/
theorem withSorts_comp (t : Tree rs (constants cs k U)) :
    (withSorts rs (constants cs k V) τ).judgment ((withSorts rs (constants cs k U) σ).judgment t) =
      (withSorts rs (constants cs k U) fun u => (σ u).subst τ).judgment t := by
  have heads : ∀ p : Head (ParameterTerms cs (constants cs k U)),
      changeHead ((Constructor.change cs τ).withFamily (constants cs k V).arity)
        (changeHead ((Constructor.change cs σ).withFamily (constants cs k U).arity) p) =
      changeHead ((Constructor.change cs fun u => (σ u).subst τ).withFamily (constants cs k U).arity) p
    | ⟨_, .inl ⟨o, rfl⟩⟩ => by
      refine (head_eq ((o.change σ).change τ) _ _).trans
        (Eq.trans ?_ (head_eq (o.change fun u => (σ u).subst τ) _ _).symm)
      rw [Constructor.Operator.change_comp]
    | ⟨_, .inr (.mk _)⟩ => rfl
  refine Prod.ext (Occurrence.subst_comp σ τ t.1) ?_
  refine (congrArg (Fields.map _) (map_strict _ t.2)).trans ((map_strict _ _).trans ?_)
  refine (mapFieldHeads_comp _ _ t.2).trans (Eq.trans ?_ (map_strict _ t.2).symm)
  exact congrArg (mapFieldHeads · t.2) (funext heads)

/-- Every sort variable can be kept. -/
theorem withSorts_param (t : Tree rs (constants cs k V)) :
    (withSorts rs (constants cs k V) Ty.param).judgment t = t := by
  have heads : ∀ p : Head (ParameterTerms cs (constants cs k V)),
      changeHead ((Constructor.change cs Ty.param).withFamily (constants cs k V).arity) p = p
    | ⟨_, .inl ⟨o, rfl⟩⟩ => by
      refine (head_eq (o.change Ty.param) _ _).trans ?_
      rw [o.change_param]
    | ⟨_, .inr (.mk _)⟩ => rfl
  exact Prod.ext (Occurrence.subst_id t.1) ((map_strict _ t.2).trans (mapFieldHeads_same heads t.2))

theorem tree_strictAt_comp {Γ : List (Ty H U)} (j : JudgmentAt (arities cs rs U) (constants cs k U) Γ) :
    tree (B := constants cs k W) (strictAt (fun u => (σ u).subst τ) j) =
      (withSorts rs (constants cs k V) τ).judgment (tree (B := constants cs k V) (strictAt σ j)) :=
  (tree_strictAt _ j).trans ((withSorts_comp σ τ (tree j)).symm.trans
    (congrArg (withSorts rs (constants cs k V) τ).judgment (tree_strictAt σ j).symm))

/-- If the sort variables of a judgment are kept, then variables for its variables give it back. -/
theorem exists_kept (Γ : List (Ty H V)) : ∃ δ : Local (constants cs k V) (Γ.map (Ty.subst Ty.param)) Γ,
    ∀ j : JudgmentAt (arities cs rs V) (constants cs k V) Γ, moved δ (strictAt Ty.param j) = j := by
  have general {Γ' : List (Ty H V)} (same : Γ' = Γ) : ∃ δ : Local (constants cs k V) Γ' Γ,
      ∀ (j' : JudgmentAt (arities cs rs V) (constants cs k V) Γ')
        (j : JudgmentAt (arities cs rs V) (constants cs k V) Γ), tree j' = tree j → moved δ j' = j := by
    subst same
    exact ⟨unit _, fun j' j equal => (moved_unit j').trans (tree_injective equal)⟩
  obtain ⟨δ, moves⟩ := general ((List.map_congr_left fun s _ => Ty.subst_id s).trans (List.map_id Γ))
  exact ⟨δ, fun j => moves _ j ((tree_strictAt _ j).trans (withSorts_param _))⟩
end Sorts

/-! ## Lines -/

section Lines
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {k : K → ClosedSort H}

variable (cs decl tests k) in
/-- **A line of a session**: a sequent over the constants, with sort variables of its own. -/
structure Page.Line where
  SortVariables : Type
  sequent : Query (table decl tests) (constants (CollectionSplices.extend cs) k SortVariables)

/-- A judgment of the line at the sorts `σ` for its sort variables and the terms `δ` for its variables. -/
def Page.Line.at (a : Page.Line cs decl tests k) (σ : a.SortVariables → Ty H V) {Δ : List (Ty H V)}
    (δ : Local (constants (CollectionSplices.extend cs) k V) (a.sequent.context.map (Ty.subst σ)) Δ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) a.SortVariables)
      (constants _ k a.SortVariables) a.sequent.context) :
    JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) (constants _ k V) Δ :=
  moved δ (strictAt σ j)

/-- **Citing a line**: at all sorts for its sort variables and all terms for its variables, in every context and under
all hypotheses, its conclusion follows from its hypotheses. -/
inductive Page.Cited (A : List (Page.Line cs decl tests k)) :
    Instances (table decl tests) (constants (CollectionSplices.extend cs) k V)
  | cite {a : Page.Line cs decl tests k} (line : a ∈ A) (σ : a.SortVariables → Ty H V) {Δ : List (Ty H V)}
      (δ : Local (constants (CollectionSplices.extend cs) k V) (a.sequent.context.map (Ty.subst σ)) Δ)
      (hs : Facts (table decl tests) (constants (CollectionSplices.extend cs) k V) Δ) :
      Page.Cited A (a.sequent.hypotheses.map fun h => ⟨Δ, hs, a.at σ δ h⟩) ⟨Δ, hs, a.at σ δ a.sequent.conclusion⟩

/-- Lines can be cited at every place. -/
theorem Page.cited_stable (A : List (Page.Line cs decl tests k)) : (Page.Cited (V := V) A).Stable := by
  rintro G D knows holds _ _ @⟨a, line, σ, Γ, δ, hs⟩ all Δ μ hs' given
  have value (j) : moved μ (a.at σ δ j) = a.at σ (fun s v => bind μ (δ s v)) j := moved_moved δ μ (strictAt σ j)
  refine cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (value a.sequent.conclusion).symm)
    (holds _ _ (.cite line σ _ hs') fun p mem => ?_)
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (value h)) (all _ (List.mem_map_of_mem there) Δ μ hs' given)

/-- Lines can be cited at sorts for the sort variables of the caller. -/
theorem Page.cited_pulled (A : List (Page.Line cs decl tests k)) (τ : V → Ty H W)
    (D : Query (table decl tests) (constants (CollectionSplices.extend cs) k W) → Prop)
    (holds : (Page.Cited A).Holds D) :
    (Page.Cited A).Holds ((withSorts (table decl tests) (constants (CollectionSplices.extend cs) k V) τ).pulled D) := by
  rintro _ _ @⟨a, line, σ, Δ, δ, hs⟩ known ⟨Δ', hs', j'⟩ ⟨scope, hypotheses, conclusion⟩
  dsimp only at scope hypotheses conclusion
  subst scope
  obtain ⟨δ', moves⟩ := (withSorts (table decl tests) (constants (CollectionSplices.extend cs) k V) τ).exists_moved
    (Ξ' := a.sequent.context.map (Ty.subst fun u => (σ u).subst τ))
    ((List.map_congr_left fun t _ => (Ty.subst_comp σ τ t).symm).trans
      (List.map_map (g := Ty.subst τ) (f := Ty.subst σ) (l := a.sequent.context)).symm) δ
  obtain rfl := tree_injective (conclusion.trans (moves (tree_strictAt_comp σ τ a.sequent.conclusion)).symm)
  refine holds _ _ (.cite line (fun u => (σ u).subst τ) δ' hs') fun q inside => ?_
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp inside
  exact known _ (List.mem_map_of_mem there) _ ⟨rfl, hypotheses, moves (tree_strictAt_comp σ τ h)⟩

/-! ## What can be derived from lines -/

variable (E : CommonLaws cs decl tests) (L : Page cs decl tests)

/-- **What can be derived when the lines `A` can be cited.** -/
abbrev Page.Cites (A : List (Page.Line cs decl tests k)) :
    Query (table decl tests) (constants (CollectionSplices.extend cs) k V) → Prop :=
  L.DerivesBy ((E.laws _).instances decl ⊔ Page.Cited A)

variable {A G : List (Page.Line cs decl tests k)}

theorem Page.cites_stable : Instances.Stable (B := constants (CollectionSplices.extend cs) k V)
    ((E.laws _).instances decl ⊔ Page.Cited A) :=
  (Laws.Stable.instances (E.stable _)).sup (Page.cited_stable A)

/-- A line that is known can be used. -/
theorem Page.cites_apply {a : Page.Line cs decl tests k} (line : a ∈ A) (σ : a.SortVariables → Ty H V)
    {Δ : List (Ty H V)} (δ : Local (constants (CollectionSplices.extend cs) k V) (a.sequent.context.map (Ty.subst σ)) Δ)
    {hs : Facts (table decl tests) (constants (CollectionSplices.extend cs) k V) Δ}
    (all : ∀ h ∈ a.sequent.hypotheses, L.Cites E A ⟨Δ, hs, a.at σ δ h⟩) :
    L.Cites E A ⟨Δ, hs, a.at σ δ a.sequent.conclusion⟩ :=
  ((Instances.holds_sup _ _ _).mp (L.derivesBy_holds
    (I := (E.laws (constants (CollectionSplices.extend cs) k V)).instances decl ⊔ Page.Cited A))).2 _ _
      (.cite line σ δ hs) (List.forall_mem_map.mpr all)

/-- With more lines, more can be derived. -/
theorem Page.cites_mono (more : ∀ a ∈ G, a ∈ A)
    {q : Query (table decl tests) (constants (CollectionSplices.extend cs) k V)} (derived : L.Cites E G q) :
    L.Cites E A q := by
  refine Page.DerivesBy.mono L (fun {D} further => ?_) derived
  obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ D).mp further
  refine (Instances.holds_sup _ _ D).mpr ⟨laws, ?_⟩
  rintro _ _ @⟨a, line, σ, Δ, δ, hs⟩ all
  exact lines _ _ (.cite (more a line) σ δ hs) all

/-- A line can be derived by citing it. -/
theorem Page.cites_line {a : Page.Line cs decl tests k} (line : a ∈ A) : L.Cites E A a.sequent := by
  obtain ⟨δ, kept⟩ :=
    exists_kept (cs := CollectionSplices.extend cs) (rs := table decl tests) (k := k) a.sequent.context
  have cited := L.cites_apply E line Ty.param δ (hs := a.sequent.hypotheses) fun h mem =>
    cast (congrArg (fun j => L.Cites E A ⟨a.sequent.context, a.sequent.hypotheses, j⟩) (kept h).symm)
      (L.derivesBy_closed.hypothesis mem)
  exact cast (congrArg (fun j => L.Cites E A ⟨a.sequent.context, a.sequent.hypotheses, j⟩) (kept _)) cited

/-- **A derivation from lines is one at all sorts for its sort variables.** -/
theorem Page.cites_sorts (τ : V → Ty H W)
    {q : Query (table decl tests) (constants (CollectionSplices.extend cs) k V)} (derived : L.Cites E A q) :
    L.Cites E A (⟨q.context.map (Ty.subst τ), q.hypotheses.map (strictAt τ), strictAt τ q.conclusion⟩ :
      Query (table decl tests) (constants (CollectionSplices.extend cs) k W)) := fun D closed further => by
  obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ D).mp further
  refine derived ((withSorts (table decl tests) (constants (CollectionSplices.extend cs) k V) τ).pulled D)
    (Along.closed_pulled (carries_withSorts _ τ L) closed) ((Instances.holds_sup _ _ _).mpr
      ⟨Along.holds_pulled (E.sorts (constants (CollectionSplices.extend cs) k V) τ) D laws,
        Page.cited_pulled A τ D lines⟩) _ ⟨rfl, ?_, tree_strictAt τ _⟩
  exact List.map_map.trans (List.map_congr_left fun h _ => tree_strictAt τ h)

/-- **What is derivable once can be used everywhere**: at all sorts, for all terms, where its hypotheses are
derivable. -/
theorem Page.cites_used {a : Page.Line cs decl tests k} (derived : L.Cites E A a.sequent)
    (σ : a.SortVariables → Ty H V) {Δ : List (Ty H V)}
    (δ : Local (constants (CollectionSplices.extend cs) k V) (a.sequent.context.map (Ty.subst σ)) Δ)
    {hs : Facts (table decl tests) (constants (CollectionSplices.extend cs) k V) Δ}
    (all : ∀ h ∈ a.sequent.hypotheses, L.Cites E A ⟨Δ, hs, a.at σ δ h⟩) :
    L.Cites E A ⟨Δ, hs, a.at σ δ a.sequent.conclusion⟩ :=
  L.derivesBy_cut (Page.cites_stable E) δ (L.cites_sorts E σ derived) (List.forall_mem_map.mpr all)

/-- **Lines that are derivable from other lines add nothing to them.** -/
theorem Page.cites_trans (known : ∀ a ∈ A, L.Cites E G a.sequent)
    {q : Query (table decl tests) (constants (CollectionSplices.extend cs) k V)} (derived : L.Cites E A q) :
    L.Cites E G q := by
  refine derived _ L.derivesBy_closed ((Instances.holds_sup _ _ _).mpr ⟨((Instances.holds_sup _ _ _).mp
    (L.derivesBy_holds (I := (E.laws (constants (CollectionSplices.extend cs) k V)).instances decl ⊔ Page.Cited G))).1,
    ?_⟩)
  rintro _ _ @⟨a, line, σ, Δ, δ, hs⟩ all
  exact L.cites_used E (known a line) σ δ (List.forall_mem_map.mp all)

/-! ## Sessions -/

/-- **A session.** `L.Session E G A`: the lines `A` stand in a session in which the lines `G` were given. Every other
line is a lemma. It was derived when it was entered, and its derivation could cite every line before it. -/
inductive Page.Session : List (Page.Line cs decl tests k) → List (Page.Line cs decl tests k) → Prop
  | start : Page.Session [] []
  | given {G A : List (Page.Line cs decl tests k)} (a : Page.Line cs decl tests k) :
      Page.Session G A → Page.Session (a :: G) (a :: A)
  | derived {G A : List (Page.Line cs decl tests k)} (a : Page.Line cs decl tests k) :
      Page.Session G A → L.Cites E A a.sequent → Page.Session G (a :: A)

variable {E L}

/-- The lines that were given stand in the session. -/
theorem Page.Session.given_mem (session : L.Session E G A) : ∀ a ∈ G, a ∈ A := by
  induction session with
  | start => exact fun _ none => none
  | given a _ all =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (all b mem)
  | derived a _ _ all => exact fun b mem => List.mem_cons_of_mem _ (all b mem)

/-- **Every line of a session can be derived from the lines that were given.** -/
theorem Page.Session.derivable (session : L.Session E G A) : ∀ a ∈ A, L.Cites E G a.sequent := by
  induction session with
  | start => exact fun _ none => (List.not_mem_nil none).elim
  | given a _ all =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact L.cites_line E List.mem_cons_self
    · exact L.cites_mono E (fun _ => List.mem_cons_of_mem _) (all b mem)
  | derived a _ first all =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact L.cites_trans E all first
    · exact all b mem

/-- **Lemmas add nothing.** What can be derived in a session can be derived from the lines that were given. -/
theorem Page.Session.cites_iff (session : L.Session E G A)
    (q : Query (table decl tests) (constants (CollectionSplices.extend cs) k V)) :
    L.Cites E A q ↔ L.Cites E G q :=
  ⟨L.cites_trans E session.derivable, L.cites_mono E session.given_mem⟩

/-- **From nothing but lemmas, a page derives what it derives alone.** -/
theorem Page.Session.derives_iff [DecidableEq V] (session : L.Session E [] A)
    (C : GuardedPremises.Interpretation (constants (CollectionSplices.extend cs) k V))
    (q : Query (table decl tests) (constants (CollectionSplices.extend cs) k V)) :
    L.Cites E A q ↔ DerivesWith L.logic _ C ((E.laws _).instances decl) q := by
  refine (session.cites_iff q).trans ((L.derivesBy_iff C q).trans ⟨fun derived D closed further => ?_,
    DerivesWith.mono L.logic _ C fun _ _ law => Or.inl law⟩)
  exact derived D closed ((Instances.holds_sup _ _ D).mpr ⟨further, fun _ _ cited => by
    obtain ⟨line, _⟩ := cited
    exact (List.not_mem_nil line).elim⟩)
end Lines

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
