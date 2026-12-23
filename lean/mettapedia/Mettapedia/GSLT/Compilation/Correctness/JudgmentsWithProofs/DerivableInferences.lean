module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SortsForParameters
public import Mettapedia.GSLT.Compilation.Correctness.StructuralEquality

/-!
# Derivable inferences add nothing

A lemma has unknowns, sort parameters and premises like an inference of a page. It is proved once: its conclusion is
derived over its own unknowns and parameters, where its premises can be used as inferences. Then it holds at all sorts,
at all values of its unknowns, open or closed, and under all hypotheses (`Page.derivable_holds`).

So a page to which such inferences are added derives the same sequents as before (`Page.lemmas_add_nothing`), and the
same is true for a whole library in which every lemma may use the ones before it
(`Page.library_of_lemmas_adds_nothing`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change under atContext)
open GuardedPremises (Local Facts Query unit empty request)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith derivesWith_closed)

variable {H : Sorts} {U V W : Type}

/-! ## Inferences of the tests that every frame has -/

/-- **Inferences of the tests, given at every frame**, such as those of equality. They can be read at sorts for the
parameters and at values for the names of a frame. -/
structure CommonLaws (cs : Schemes H Constructor) (decl tests : Schemes H Relation) where
  laws : ∀ {V : Type} (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)), Laws tests B
  stable : ∀ {V : Type} (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)), (laws B).Stable
  supplied : ∀ {V : Type} {F G : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)}
    (η : OpenAssignment F.arity G.arity Ω), (laws F).SuppliedBy η (laws G) decl
  sorts : ∀ {V W : Type} (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) (τ : V → Ty H W),
    (withSorts (table decl tests) B τ).CarriesLaws (laws B)
      (laws ((change (CollectionSplices.extend cs) (table decl tests) τ).frame B))

/-- Tests without inferences of their own. -/
def CommonLaws.none (cs : Schemes H Constructor) (decl tests : Schemes H Relation) : CommonLaws cs decl tests where
  laws _ := noLaws tests
  stable _ := noLaws_stable
  supplied η := noLaws_suppliedBy η
  sorts _ _ := Along.noLaws_along

/-- The inferences of equality. -/
def CommonLaws.equality (cs : Schemes H Constructor) (decl : Schemes H Relation) : CommonLaws cs decl (claims H) where
  laws _ := JudgmentsWithProofs.equality
  stable _ := equality_stable
  supplied η := equality_suppliedBy η
  sorts B τ := Along.equality_along (φ := withSorts (table decl (claims H)) B τ) (fun _ _ => rfl)
    (Mettapedia.OSLF.Binding.CommonABT.Translation.strict_uniform _)

section Pages
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (E : CommonLaws cs decl tests)

/-- Derivability on a page in a frame where the lines `A` are known. -/
abbrev Page.Known (L : Page cs decl tests) [DecidableEq V]
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) (C : GuardedPremises.Interpretation B)
    (A : ClosedJudgment (table decl tests) B → Prop) :
    Query (table decl tests) B → Prop :=
  DerivesWith L.logic B C ((E.laws B).instances decl ⊔ Lines A)

/-- **A derivable inference holds at all its instances.** Let `j` be derivable over the unknowns of a frame `F`, where
the premises `P` can be used as inferences. Then for all sorts `σ`, all values `θ` in any context and all hypotheses
`hs`: if the instances of the premises are derivable, so is the instance of `j`. -/
theorem Page.derivable_holds [DecidableEq U] [DecidableEq V] (L : Page cs decl tests)
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)} {C : GuardedPremises.Interpretation F}
    {P : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) U) F [] → Prop}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) F []}
    (derived : DerivesWith L.logic F C ((E.laws F).instances decl ⊔ Citing P) ⟨[], [], j⟩)
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (C' : GuardedPremises.Interpretation B)
    (A : ClosedJudgment (table decl tests) B → Prop) {Ω : List (Ty H V)} (σ : U → Ty H V)
    (θ : RecordedProofs.Values (table decl tests) F B Ω σ) (hs : Facts (table decl tests) B Ω)
    (known : ∀ p, P p → L.Known E B C' A (premise σ p.hypotheses p.judgment θ hs)) :
    L.Known E B C' A ⟨Ω, hs, answer σ θ j⟩ := by
  classical
  have sorted := L.derivesWith_withSorts F σ (C' := ⟨PremiseValues.canonical _, fun _ => none⟩) (E.sorts F σ) derived
  refine L.derivesWith_supplied θ _ C' (E.stable B) (E.supplied θ) sorted hs ?_
  rintro _ ⟨p, mem, rfl⟩
  exact (request_read σ θ hs p).symm ▸ known p mem

/-! ## Pages with derived inferences -/

/-- **The page `L` with the inferences of `M` added.** -/
def Page.withInferences (L M : Page cs decl tests) : Page cs decl tests where
  Site := L.Site ⊕ M.Site
  Parameters := Sum.elim L.Parameters M.Parameters
  frame
    | .inl s => L.frame s
    | .inr s => M.frame s
  asks
    | .inl s => L.asks s
    | .inr s => M.asks s
  checks
    | .inl s => L.checks s
    | .inr s => M.checks s
  conclusion
    | .inl s => L.conclusion s
    | .inr s => M.conclusion s

/-- What an inference of a page asks: the judgments to be proved, and the tests. -/
inductive Page.Asked (M : Page cs decl tests) (s : M.Site) : HypotheticalPremise
    (arities (CollectionSplices.extend cs) (table decl tests) (M.Parameters s)) (M.frame s) [] → Prop
  | ask {a} (mem : a ∈ M.asks s) : M.Asked s a.asking
  | check {c} (mem : c ∈ M.checks s) : M.Asked s c.testing

/-- **Every inference of `M` is derivable on the page `L`**: its conclusion is derived over its own unknowns and sort
parameters, where its premises can be used as inferences. -/
def Page.Derives (L M : Page cs decl tests) : Prop :=
  ∀ s : M.Site, ∃ (_ : DecidableEq (M.Parameters s)) (C : GuardedPremises.Interpretation (M.frame s)),
    DerivesWith L.logic (M.frame s) C ((E.laws (M.frame s)).instances decl ⊔ Citing (M.Asked s))
      ⟨[], [], M.conclusion s⟩

theorem Page.closed_withInferences {L M : Page cs decl tests}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {D : Query (table decl tests) B → Prop} :
    (L.withInferences M).Closed B D ↔ L.Closed B D ∧ M.Closed B D := by
  refine ⟨fun both => ⟨⟨both.hypothesis, fun s => both.rule (.inl s)⟩, ⟨both.hypothesis, fun s => both.rule (.inr s)⟩⟩,
    fun ⟨first, second⟩ => ⟨first.hypothesis, ?_⟩⟩
  rintro (s | s)
  · exact first.rule s
  · exact second.rule s

/-- **Inferences that are derivable add nothing.** A page to which derivable inferences are added derives the same
sequents, in every frame, whatever lines are known there. -/
theorem Page.lemmas_add_nothing [DecidableEq V] (L M : Page cs decl tests) (derivable : L.Derives E M)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) (C C' : GuardedPremises.Interpretation B)
    (A : ClosedJudgment (table decl tests) B → Prop) (q : Query (table decl tests) B) :
    (L.withInferences M).Known E B C A q ↔ L.Known E B C' A q := by
  constructor
  · intro derived
    obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C' ((E.laws B).instances decl ⊔ Lines A)
    have rules := (L.closed_logic B C' _).mp closed
    refine derived (L.Known E B C' A) (((L.withInferences M).closed_logic B C _).mpr (closed_withInferences.mpr
      ⟨rules, rules.hypothesis, fun s Ω σ θ hs asks checks => ?_⟩)) further
    obtain ⟨_, C₀, proved⟩ := derivable s
    refine L.derivable_holds E proved C' A σ θ hs ?_
    rintro _ (@⟨a, mem⟩ | @⟨c, mem⟩)
    · exact asks a mem
    · exact checks c mem
  · intro derived D closed further
    have rules := (closed_withInferences.mp (((L.withInferences M).closed_logic B C D).mp closed)).1
    exact derived D ((L.closed_logic B C' D).mpr rules) further

/-- The page with all inferences of a library. -/
def Page.withLibrary (L : Page cs decl tests) : List (Page cs decl tests) → Page cs decl tests
  | [] => L
  | M :: rest => (L.withInferences M).withLibrary rest

/-- **A library of lemmas**: each part is derivable from the page and the parts before it. -/
inductive Page.LemmaLibrary : Page cs decl tests → List (Page cs decl tests) → Prop
  | nil (L) : LemmaLibrary L []
  | cons {L M rest} (first : L.Derives E M) (others : LemmaLibrary (L.withInferences M) rest) :
      LemmaLibrary L (M :: rest)

/-- **A library of lemmas adds nothing**, however long it is. -/
theorem Page.library_of_lemmas_adds_nothing [DecidableEq V] {L : Page cs decl tests} {parts : List (Page cs decl tests)}
    (library : Page.LemmaLibrary E L parts) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
    (C C' : GuardedPremises.Interpretation B) (A : ClosedJudgment (table decl tests) B → Prop)
    (q : Query (table decl tests) B) : (L.withLibrary parts).Known E B C A q ↔ L.Known E B C' A q := by
  induction library with
  | nil L =>
    exact ⟨fun derived D closed => derived D ((L.closed_logic B C D).mpr ((L.closed_logic B C' D).mp closed)),
      fun derived D closed => derived D ((L.closed_logic B C' D).mpr ((L.closed_logic B C D).mp closed))⟩
  | cons first _ others => exact others.trans (Page.lemmas_add_nothing E _ _ first B C' C' A q)
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
