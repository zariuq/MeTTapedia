module

public import Mettapedia.OSLF.Syntax.TermTranslations
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Provability
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedInstances

/-!
# Translations of derivations

`Along` translates the judgments of one vocabulary into judgments of another one: their terms by a translation of terms,
and the forms of the judgments. `Image` says that a sequent is the translation of another one. Every sequent has exactly
one translation (`exists_image`, `Image.unique`).

If every inference of a page, at all values of its unknowns, becomes an inference of a second page (`Carries`), and the
same is true for the further inferences, then the translation of a derivable sequent is derivable (`derivesWith_along`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lowerArgs lowerArgs_cast lowerArgs_rename index_weaken)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (substituteFields)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Tree Instance tree tree_injective treeAt tree_concluded tree_asked trees_asked)
open FamilyFormation (Instances DerivesWith)

variable {H K : Sorts} {V W : Type}

section Judgments
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation} {ts : Schemes K Relation}

/-- **A translation of judgments**: of their terms, and of their forms. -/
structure Along (rs : Schemes H Relation) (ts : Schemes K Relation) (B : Frame (Constructor.signature cs V))
    (B' : Frame (Constructor.signature ds W)) where
  terms : Translation (ParameterTerms cs B) (ParameterTerms ds B')
  form : Occurrence rs V → Occurrence ts W
  arity : ∀ o, arities ds ts W (form o) = mapArities terms.sort (arities cs rs V o)

namespace Along
variable {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature ds W)} (φ : Along rs ts B B')

/-- The translation of a judgment that is given as a tree. -/
def judgment (t : Tree rs B) : Tree ts B' := (φ.form t.1, Fields.map φ.terms.tree t.2)

theorem exists_judgment {Γ : List (Ty H V)} {Γ' : List (Ty K W)} (scope : Γ' = Γ.map φ.terms.sort)
    (j : JudgmentAt (arities cs rs V) B Γ) :
    ∃ j' : JudgmentAt (arities ds ts W) B' Γ', tree j' = φ.judgment (tree j) := by
  subst scope
  obtain ⟨xs, same⟩ := φ.terms.typedArgs j.arguments
  exact ⟨⟨φ.form j.head, castArgsArity (T := ParameterTerms ds B') (φ.arity j.head).symm xs⟩,
    Prod.ext rfl ((lowerArgs_cast (S := ParameterTerms ds B') _ _).trans same)⟩

/-! ## Sequents -/

/-- **`q'` is the translation of the sequent `q`.** -/
structure Image (q : Query rs B) (q' : Query ts B') : Prop where
  context : q'.context = q.context.map φ.terms.sort
  hypotheses : q'.hypotheses.map tree = q.hypotheses.map fun j => φ.judgment (tree j)
  conclusion : tree q'.conclusion = φ.judgment (tree q.conclusion)

variable {φ}

theorem exists_hypotheses (φ : Along rs ts B B') {Γ : List (Ty H V)} : ∀ hs : Facts rs B Γ,
    ∃ hs' : Facts ts B' (Γ.map φ.terms.sort), hs'.map tree = hs.map fun j => φ.judgment (tree j)
  | [] => ⟨[], rfl⟩
  | j :: hs => by
      obtain ⟨j', first⟩ := φ.exists_judgment rfl j
      obtain ⟨hs', others⟩ := exists_hypotheses φ hs
      exact ⟨j' :: hs', congrArg₂ List.cons first others⟩

theorem exists_image (φ : Along rs ts B B') (q : Query rs B) : ∃ q', φ.Image q q' := by
  obtain ⟨hs', hypotheses⟩ := exists_hypotheses φ q.hypotheses
  obtain ⟨j', conclusion⟩ := φ.exists_judgment rfl q.conclusion
  exact ⟨⟨_, hs', j'⟩, rfl, hypotheses, conclusion⟩

/-- **A sequent has only one translation.** -/
theorem Image.unique {q : Query rs B} {q₁ q₂ : Query ts B'} (first : φ.Image q q₁) (second : φ.Image q q₂) :
    q₁ = q₂ := by
  obtain ⟨Γ₁, hs₁, j₁⟩ := q₁
  obtain ⟨Γ₂, hs₂, j₂⟩ := q₂
  obtain rfl : Γ₁ = Γ₂ := first.context.trans second.context.symm
  obtain rfl := List.map_injective_iff.mpr tree_injective (first.hypotheses.trans second.hypotheses.symm)
  obtain rfl := tree_injective (first.conclusion.trans second.conclusion.symm)
  rfl

/-! ## New variables -/

/-- The tree of a judgment below new variables. -/
def shift (n : Nat) (t : Tree rs B) : Tree rs B := (t.1, substituteFields (fun i => .idx (i + n)) t.2)

theorem tree_weaken {Γ : List (Ty H V)} (bs : List (Ty H V)) (j : JudgmentAt (arities cs rs V) B Γ) :
    tree (j.weaken bs) = shift bs.length (tree j) := by
  rw [weaken_eq]
  exact Prod.ext rfl (lowerArgs_rename (S := ParameterTerms cs B) _ (· + bs.length)
    (fun _ x => index_weaken (S := ParameterTerms cs B) bs x) j.arguments)

theorem judgment_shift (n : Nat) (t : Tree rs B) : φ.judgment (shift n t) = shift n (φ.judgment t) := by
  refine Prod.ext rfl ((φ.terms.map_substituteFields _ _).trans ?_)
  exact congrArg (substituteFields · _) (funext fun i => φ.terms.tree_idx _)

/-! ## Premises -/

/-- At these instances of two inferences, the second premise asks for the translation of what the first one asks for. -/
structure Asks {U U' : Type} {A : Frame (Constructor.signature cs U)} {A' : Frame (Constructor.signature ds U')}
    {Ω : List (Ty H V)} {Ω' : List (Ty K W)} (φ : Along rs ts B B') (I : Instance rs A B Ω) (I' : Instance ts A' B' Ω')
    (p : HypotheticalPremise (arities cs rs U) A []) (p' : HypotheticalPremise (arities ds ts U') A' []) : Prop where
  binders : p'.binders.map (Ty.subst I'.1) = (p.binders.map (Ty.subst I.1)).map φ.terms.sort
  hypotheses : p'.hypotheses.map (treeAt I' p'.binders.length) =
    p.hypotheses.map fun j => φ.judgment (treeAt I p.binders.length j)
  judgment : treeAt I' p'.binders.length p'.judgment = φ.judgment (treeAt I p.binders.length p.judgment)

theorem Asks.image {U U' : Type} {A : Frame (Constructor.signature cs U)} {A' : Frame (Constructor.signature ds U')}
    {Ω : List (Ty H V)} {Ω' : List (Ty K W)} {I : Instance rs A B Ω} {I' : Instance ts A' B' Ω'}
    {p : HypotheticalPremise (arities cs rs U) A []} {p' : HypotheticalPremise (arities ds ts U') A' []}
    (asks : φ.Asks I I' p p') (scope : Ω' = Ω.map φ.terms.sort) {hs : Facts rs B Ω} {hs' : Facts ts B' Ω'}
    (given : hs'.map tree = hs.map fun j => φ.judgment (tree j)) :
    φ.Image (premise I.1 p.hypotheses p.judgment I.2 hs) (premise I'.1 p'.hypotheses p'.judgment I'.2 hs') := by
  have old : premise I.1 p.hypotheses p.judgment I.2 hs = RecordedProofs.asked I hs p := (request_read I.1 I.2 hs p).symm
  have new : premise I'.1 p'.hypotheses p'.judgment I'.2 hs' = RecordedProofs.asked I' hs' p' :=
    (request_read I'.1 I'.2 hs' p').symm
  have depth : p'.binders.length = p.binders.length := by
    simpa only [List.length_map] using congrArg List.length asks.binders
  rw [old, new]
  refine ⟨?_, ?_, ?_⟩
  · change p'.binders.map (Ty.subst I'.1) ++ Ω' = (p.binders.map (Ty.subst I.1) ++ Ω).map φ.terms.sort
    rw [List.map_append, asks.binders, scope]
  · have twice : ((RecordedProofs.asked I hs p).hypotheses.map fun j => φ.judgment (tree j)) =
        ((RecordedProofs.asked I hs p).hypotheses.map tree).map φ.judgment :=
      (List.map_map (g := φ.judgment) (f := tree)).symm
    rw [twice, trees_asked, trees_asked, List.map_append]
    refine congrArg₂ (· ++ ·) (asks.hypotheses.trans
      (List.map_map (g := φ.judgment) (f := treeAt I p.binders.length)).symm) ?_
    have below : (hs'.map fun h => tree (h.weaken (p'.binders.map (Ty.subst I'.1)))) =
        (hs'.map tree).map (shift p'.binders.length) := by
      rw [List.map_map]
      exact List.map_congr_left fun h _ => (tree_weaken _ h).trans (by rw [List.length_map]; rfl)
    rw [below, given, List.map_map, List.map_map, depth]
    refine List.map_congr_left fun h _ => ?_
    refine (φ.judgment_shift _ _).symm.trans (congrArg φ.judgment ?_)
    exact ((tree_weaken _ h).trans (by rw [List.length_map])).symm
  · rw [tree_asked, tree_asked]
    exact asks.judgment
end Along
end Judgments

/-! ## Pages -/

section Pages
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {decl tests : Schemes H Relation}
  {decl' tests' : Schemes K Relation} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {B' : Frame (Constructor.signature (CollectionSplices.extend ds) W)}

/-- A judgment to be proved, as a premise. -/
abbrev Claim.asking {U : Type} {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    (a : Claim (CollectionSplices.extend cs) (table decl tests) decl A) :
    HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) U) A [] :=
  ⟨a.binders, a.hypotheses, plain a.judgment⟩

/-- A test, as a premise. -/
abbrev Claim.testing {U : Type} {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    (c : Claim (CollectionSplices.extend cs) (table decl tests) tests A) :
    HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) U) A [] :=
  ⟨c.binders, c.hypotheses, tested c.judgment⟩

namespace Along
variable (φ : Along (table decl tests) (table decl' tests') B B')

/-- **Every inference of `L`, at all values of its unknowns, becomes an inference of `L'`**: the conclusion is the
translation, and every premise of the inference of `L'` is the translation of a premise. -/
def Carries (L : Page cs decl tests) (L' : Page ds decl' tests') : Prop :=
  ∀ (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ),
    ∃ (s' : L'.Site) (σ' : L'.Parameters s' → Ty K W) (θ' : L'.Values B' (Ω.map φ.terms.sort) s' σ'),
      treeAt (rs := table decl' tests') ⟨σ', θ'⟩ 0 (L'.conclusion s') =
        φ.judgment (treeAt (rs := table decl tests) ⟨σ, θ⟩ 0 (L.conclusion s)) ∧
      (∀ a' ∈ L'.asks s', ∃ a ∈ L.asks s, φ.Asks ⟨σ, θ⟩ ⟨σ', θ'⟩ a.asking a'.asking) ∧
      ∀ c' ∈ L'.checks s', ∃ c ∈ L.checks s, φ.Asks ⟨σ, θ⟩ ⟨σ', θ'⟩ c.testing c'.testing

/-- The sequents whose translation is in a set. -/
def pulled (D : Query (table decl' tests') B' → Prop) (q : Query (table decl tests) B) : Prop :=
  ∀ q', φ.Image q q' → D q'

variable {φ}

theorem closed_pulled {L : Page cs decl tests} {L' : Page ds decl' tests'} (carries : φ.Carries L L')
    {D : Query (table decl' tests') B' → Prop} (closed : L'.Closed B' D) : L.Closed B (φ.pulled D) where
  hypothesis := by
    rintro Γ hs j mem ⟨Γ', hs', j'⟩ ⟨_, hypotheses, conclusion⟩
    have inside : φ.judgment (tree j) ∈ hs'.map tree := hypotheses ▸ List.mem_map_of_mem mem
    obtain ⟨k, present, same⟩ := List.mem_map.mp inside
    obtain rfl := tree_injective (same.trans conclusion.symm)
    exact closed.hypothesis present
  rule := by
    rintro s Ω σ θ hs asks checks ⟨Ω', hs', j'⟩ ⟨scope, hypotheses, conclusion⟩
    obtain rfl : Ω' = Ω.map φ.terms.sort := scope
    obtain ⟨s', σ', θ', concluded, asked, checked⟩ := carries s σ θ
    have derived := closed.rule s' σ' θ' hs'
      (fun a' mem => by
        obtain ⟨a, present, same⟩ := asked a' mem
        exact asks a present _ (same.image rfl hypotheses))
      (fun c' mem => by
        obtain ⟨c, present, same⟩ := checked c' mem
        exact checks c present _ (same.image rfl hypotheses))
    have same : tree (answer (rs := table decl' tests') σ' θ' (L'.conclusion s')) = tree j' :=
      (tree_concluded (rs := table decl' tests') ⟨σ', θ'⟩ _).trans (concluded.trans ((congrArg φ.judgment
        (tree_concluded (rs := table decl tests) ⟨σ, θ⟩ _).symm).trans conclusion.symm))
    exact tree_injective same ▸ derived

/-- **The translation of a derivable sequent is derivable.** -/
theorem derivesWith_along [DecidableEq V] [DecidableEq W] {L : Page cs decl tests} {L' : Page ds decl' tests'}
    (carries : φ.Carries L L') {C : GuardedPremises.Interpretation B} {C' : GuardedPremises.Interpretation B'}
    {I : Instances (table decl tests) B} {I' : Instances (table decl' tests') B'}
    (laws : ∀ D, I'.Holds D → I.Holds (φ.pulled D)) {q : Query (table decl tests) B}
    {q' : Query (table decl' tests') B'} (image : φ.Image q q') (derived : DerivesWith L.logic B C I q) :
    DerivesWith L'.logic B' C' I' q' := fun D closed further =>
  derived (φ.pulled D) ((L.closed_logic B C _).mpr (closed_pulled carries ((L'.closed_logic B' C' D).mp closed)))
    (laws D further) q' image
end Along
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
