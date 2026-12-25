module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DerivableInferences

/-!
# The judgments of a table among those of another one

A page can be read in a table that has further judgments. `TableMap cs rs ts` sends every judgment of the table `rs` to
one of the table `ts`, in a way that agrees with substitution and with the values of unknowns. `TableMap.along` gives
such a map from the positions at which the forms of judgments stand in the longer table.

`Page.within` is the page among the further judgments. A set of sequents that is closed under it is closed under the
page (`Page.closed_within`), and so is it for the inferences for tests (`TableMap.laws_sequent`) and for known lines
(`TableMap.lines_sequent`).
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
open GuardedPremises (Local Facts Query empty)
open ParametricSource (ParameterTerms)
open SuppliedJudgments

variable {H : Sorts} {U V : Type}

/-- **A map of tables of judgments**: every judgment of `rs` becomes one of `ts`, before or after a substitution, and
before or after its unknowns get values. -/
structure TableMap (cs : Schemes H Constructor) (rs ts : Schemes H Relation) where
  judgment : ∀ {V : Type} {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)},
    JudgmentAt (arities cs rs V) B Γ → JudgmentAt (arities cs ts V) B Γ
  judgment_moved : ∀ {V : Type} {B : Frame (Constructor.signature cs V)} {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ)
    (j : JudgmentAt (arities cs rs V) B Γ), judgment (moved δ j) = moved δ (judgment j)
  judgment_read : ∀ {U V : Type} {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)}
    {Γ : List (Ty H V)} (σ : U → Ty H V) (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Γ)
    (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])),
    judgment (read σ θ bs j) = read (rs := ts) σ θ bs (judgment j)

namespace TableMap
section
variable {cs : Schemes H Constructor} {rs ts : Schemes H Relation} (e : TableMap cs rs ts)
  {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- A sequent, among the further judgments. -/
def sequent (q : Query rs B) : Query ts B := ⟨q.context, q.hypotheses.map e.judgment, e.judgment q.conclusion⟩

theorem judgment_weaken (bs : List (Ty H V)) (j : JudgmentAt (arities cs rs V) B Γ) :
    e.judgment (j.weaken bs) = (e.judgment j).weaken bs := by
  rw [weaken_eq_moved, weaken_eq_moved, e.judgment_moved]

theorem judgments_weaken (bs : List (Ty H V)) (hs : Facts rs B Γ) :
    (hs.map (·.weaken bs)).map e.judgment = (hs.map e.judgment).map (·.weaken bs) :=
  List.map_map.trans ((List.map_congr_left fun h _ => e.judgment_weaken bs h).trans
    (List.map_map (g := (·.weaken bs)) (f := e.judgment)).symm)

theorem judgment_everywhere (Γ : List (Ty H V)) (j : ClosedJudgment rs B) :
    e.judgment (everywhere Γ j) = everywhere Γ (e.judgment j) := by
  rw [← moved_closed (empty B) j, ← moved_closed (empty B) (e.judgment j), e.judgment_moved]

variable {A : Frame (Constructor.signature cs U)} (σ : U → Ty H V)
  (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Γ)

theorem judgment_answer (j : JudgmentAt (arities cs rs U) A []) :
    answer (rs := ts) σ θ (e.judgment j) = e.judgment (answer (rs := rs) σ θ j) :=
  (answer_read (rs := ts) σ θ _).trans ((e.judgment_read σ θ [] j).symm.trans
    (congrArg e.judgment (answer_read (rs := rs) σ θ j).symm))

/-- A premise is asked among the further judgments as before. -/
theorem sequent_premise {bs : List (Ty H U)} (hyps : List (JudgmentAt (arities cs rs U) A (bs ++ [])))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) (hs : Facts rs B Γ) :
    e.sequent (premise σ hyps j θ hs) =
      premise (rs := ts) σ (hyps.map e.judgment) (e.judgment j) θ (hs.map e.judgment) := by
  refine congrArg₂ (fun hs' j' => (⟨_, hs', j'⟩ : Query ts B)) ?_ (e.judgment_read σ θ bs j)
  refine List.map_append.trans (congrArg₂ List.append ?_ (e.judgments_weaken _ hs))
  exact List.map_map.trans ((List.map_congr_left fun h _ => e.judgment_read σ θ bs h).trans
    (List.map_map (g := read (rs := ts) σ θ bs) (f := e.judgment)).symm)
end

/-! ## Forms of judgments at other positions -/

section Positions
variable {cs : Schemes H Constructor} {rs ts : Schemes H Relation}

/-- The places of a form of judgments, at chosen sorts. -/
abbrev _root_.Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.placesOf (s : Scheme H Relation)
    (σ : Parameter s.names → Ty H V) : List (List (Ty H V) × Ty H V) :=
  ((Relation.fields s.body).map (Field.map (Ty.subst σ))).map Field.arity

/-- The judgment of the form that stands at the position `i`. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.judgmentAt
    {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} (i : ts.Site) :
    ∀ {s : Scheme H Relation}, ts.entry i = s → ∀ σ : Parameter s.names → Ty H V,
      Args (ParameterTerms cs B) (placesOf s σ) Γ → JudgmentAt (arities cs ts V) B Γ
  | _, rfl, σ, xs => ⟨⟨i, σ⟩, xs⟩

theorem judgmentAt_index {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} {i : ts.Site} :
    ∀ {s : Scheme H Relation} (same : ts.entry i = s) (σ : Parameter s.names → Ty H V)
      (xs : Args (ParameterTerms cs B) (placesOf s σ) Γ), (judgmentAt i same σ xs).head.index = i
  | _, rfl, _, _ => rfl

/-- **Judgments whose forms stand at other positions of a table.** -/
def along (place : rs.Site → ts.Site) (same : ∀ i, ts.entry (place i) = rs.entry i) : TableMap cs rs ts where
  judgment j := judgmentAt (place j.head.index) (same j.head.index) j.head.arguments j.arguments
  judgment_moved δ j := by
    obtain ⟨Site, entry⟩ := rs
    change Site → ts.Site at place
    obtain rfl : (fun i => ts.entry (place i)) = entry := funext same
    rfl
  judgment_read σ θ bs j := by
    obtain ⟨Site, entry⟩ := rs
    change Site → ts.Site at place
    obtain rfl : (fun i => ts.entry (place i)) = entry := funext same
    rfl

/-- Judgments at different positions are different. -/
theorem along_injective {place : rs.Site → ts.Site} (injective : Function.Injective place)
    (same : ∀ i, ts.entry (place i) = rs.entry i) {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} :
    Function.Injective ((TableMap.along (cs := cs) place same).judgment (B := B) (Γ := Γ)) := by
  obtain ⟨Site, entry⟩ := rs
  change Site → ts.Site at place
  obtain rfl : (fun i => ts.entry (place i)) = entry := funext same
  rintro ⟨⟨i, τ⟩, xs⟩ ⟨⟨k, υ⟩, ys⟩ equal
  change (⟨⟨place i, τ⟩, xs⟩ : JudgmentAt (arities cs ts V) B Γ) = ⟨⟨place k, υ⟩, ys⟩ at equal
  obtain rfl : i = k := injective (congrArg (fun j => j.head.index) equal)
  injection equal with heads fields
  injection heads with _ arguments
  subst arguments
  obtain rfl := eq_of_heq fields
  rfl
end Positions

/-! ## Tests beside the judgments -/

section Tests
variable {cs : Schemes H Constructor} {rs ts : Schemes H Relation}

/-- The same map with tests beside the judgments. -/
def withTests (e : TableMap cs rs ts) (tests : Schemes H Relation) : TableMap cs (table rs tests) (table ts tests) where
  judgment
    | ⟨⟨.inl i, τ⟩, xs⟩ => plain (e.judgment ⟨⟨i, τ⟩, xs⟩)
    | ⟨⟨.inr i, τ⟩, xs⟩ => tested ⟨⟨i, τ⟩, xs⟩
  judgment_moved δ
    | ⟨⟨.inl i, τ⟩, xs⟩ => congrArg plain (e.judgment_moved δ ⟨⟨i, τ⟩, xs⟩)
    | ⟨⟨.inr _, _⟩, _⟩ => rfl
  judgment_read σ θ bs
    | ⟨⟨.inl i, τ⟩, xs⟩ => congrArg plain (e.judgment_read σ θ bs ⟨⟨i, τ⟩, xs⟩)
    | ⟨⟨.inr _, _⟩, _⟩ => rfl

/-- Judgments beside tests are different if they are different without them. -/
theorem withTests_injective {tests : Schemes H Relation} {e : TableMap cs rs ts}
    {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}
    (injective : Function.Injective (e.judgment (B := B) (Γ := Γ))) :
    Function.Injective ((e.withTests tests).judgment (B := B) (Γ := Γ)) := by
  have parts : ∀ j j' : JudgmentAt (arities cs (table ts tests) V) B Γ, j = j' → j.head.index = j'.head.index :=
    fun _ _ same => congrArg (fun j => j.head.index) same
  have judgments : ∀ a b : JudgmentAt (arities cs ts V) B Γ, plain (tests := tests) a = plain b → a = b := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ same
    cases same
    rfl
  have claims : ∀ a b : JudgmentAt (arities cs tests V) B Γ, tested (decl := ts) a = tested b → a = b := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ same
    cases same
    rfl
  rintro ⟨⟨i | i, τ⟩, xs⟩ ⟨⟨i' | i', τ'⟩, ys⟩ same
  · exact congrArg plain (injective (judgments (e.judgment ⟨⟨i, τ⟩, xs⟩) (e.judgment ⟨⟨i', τ'⟩, ys⟩) same))
  · exact nomatch parts _ _ same
  · exact nomatch parts _ _ same
  · exact congrArg tested (claims ⟨⟨i, τ⟩, xs⟩ ⟨⟨i', τ'⟩, ys⟩ same)
end Tests
end TableMap

/-! ## Pages among further judgments -/

section Pages
variable {cs : Schemes H Constructor} {decl tests ts : Schemes H Relation}

/-- **The page `L` among further judgments.** Its inferences do not mention them. -/
def Page.within (L : Page cs decl tests) (e : TableMap (CollectionSplices.extend cs) decl ts) : Page cs ts tests where
  Site := L.Site
  Parameters := L.Parameters
  frame := L.frame
  asks s := (L.asks s).map fun a => ⟨a.binders, a.hypotheses.map (e.withTests tests).judgment, e.judgment a.judgment⟩
  checks s := (L.checks s).map fun c => ⟨c.binders, c.hypotheses.map (e.withTests tests).judgment, c.judgment⟩
  conclusion s := (e.withTests tests).judgment (L.conclusion s)

/-- A set that is closed under the page among further judgments is closed under the page. -/
theorem Page.closed_within {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (L : Page cs decl tests)
    (e : TableMap (CollectionSplices.extend cs) decl ts) {D : Query (table ts tests) B → Prop}
    (closed : (L.within e).Closed B D) : L.Closed B fun q => D ((e.withTests tests).sequent q) where
  hypothesis mem := closed.hypothesis (List.mem_map_of_mem mem)
  rule s Ω σ θ hs asks checks := by
    have made := closed.rule s σ θ (hs.map (e.withTests tests).judgment)
      (List.forall_mem_map.mpr fun a mem =>
        cast (congrArg D ((e.withTests tests).sequent_premise σ θ a.hypotheses (plain a.judgment) hs)) (asks a mem))
      (List.forall_mem_map.mpr fun c mem =>
        cast (congrArg D ((e.withTests tests).sequent_premise σ θ c.hypotheses (tested c.judgment) hs)) (checks c mem))
    exact cast (congrArg (fun j => D ⟨Ω, hs.map (e.withTests tests).judgment, j⟩)
      ((e.withTests tests).judgment_answer σ θ (L.conclusion s))) made

variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {E : Laws tests B}

/-- The inferences for tests among further judgments. -/
theorem TableMap.laws_sequent (e : TableMap (CollectionSplices.extend cs) decl ts)
    {D : Query (table ts tests) B → Prop} (laws : (E.instances ts).Holds D) :
    (E.instances decl).Holds fun q => D ((e.withTests tests).sequent q) := by
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ all
  refine laws _ _ (.mk (hs.map (e.withTests tests).judgment) law) (List.forall_mem_map.mpr fun p mem => ?_)
  exact cast (congrArg (fun hs' => D ⟨p.1 ++ Γ, hs', tested p.2⟩) ((e.withTests tests).judgments_weaken p.1 hs))
    (all _ (List.mem_map_of_mem mem))

/-- Known lines among further judgments. -/
theorem TableMap.lines_sequent (e : TableMap (CollectionSplices.extend cs) decl ts)
    {A : ClosedJudgment (table decl tests) B → Prop} {A' : ClosedJudgment (table ts tests) B → Prop}
    (kept : ∀ j, A j → A' ((e.withTests tests).judgment j)) {D : Query (table ts tests) B → Prop}
    (lines : (Lines A').Holds D) : (Lines A).Holds fun q => D ((e.withTests tests).sequent q) := by
  rintro _ _ @⟨Γ, hs, j, line⟩ -
  exact cast (congrArg (fun j => D ⟨Γ, hs.map (e.withTests tests).judgment, j⟩)
    ((e.withTests tests).judgment_everywhere Γ j).symm)
      (lines _ _ (.line (hs.map (e.withTests tests).judgment) (kept j line)) fun _ none => (List.not_mem_nil none).elim)
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
