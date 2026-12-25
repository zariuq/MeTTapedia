module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DefinitionsAtTerms

/-!
# Judgments that differ where no inference looks

Two judgments can differ in a place that no inference of a text looks at. Then the text derives the same from the one
as from the other. Only a judgment that shows this place can come out different.

* `Likeness`: which judgments are alike. Every judgment is like itself, the relation is symmetric, and it is kept by
  substitution.
* `Likeness.Exact`: a judgment that is like no other one.
* `Likeness.upTo D`: the sequents that a set `D` contains up to likeness. If each hypothesis is replaced by one that is
  alike, then `D` contains a conclusion that is alike.
* `Likeness.Respects`: an inference respects a likeness if it holds up to likeness wherever it holds.
  `respects_of_exact`: it does if it asks only for exact judgments.
* `answers_alike`, `answers_iff_of_alike`: if all inferences of a text respect a likeness, then the text answers an
  exact judgment from one list of hypotheses and lines exactly if it does from the other list, where each hypothesis and
  each line is replaced by one that is alike.

Whether a judgment is exact can be seen on the inferences in numbers. `shape` is a judgment without its names, in
numbers, and the shape of an instance is computed from the inference (`shape_read`). So `respects_of_test` asks for a
test on the premises in numbers, and `logic_premise` finds the judgments of an imported text among them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapHeads mapFieldHeads)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (lower lowerArgs)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (ClosedOf Equality EqualityLaw Instances Reading closed_iff_readings derivesWith_closed
  equality_iff equation equations readings reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Facts Local Query empty)
open HypotheticalJudgments (JudgmentAt)
open ParametricDecode (Declarations)
open ParametricSource (ParameterTerms constructors frame objects relations)
open SortInstantiation (arities)
open SuppliedJudgments

/-! ## Judgments that are alike -/

section Alike
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-- **Which judgments are alike.** -/
structure Likeness (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) where
  Like : ∀ {Γ : List (Ty H V)}, JudgmentAt (arities cs rs V) B Γ → JudgmentAt (arities cs rs V) B Γ → Prop
  refl : ∀ {Γ : List (Ty H V)} (j : JudgmentAt (arities cs rs V) B Γ), Like j j
  symm : ∀ {Γ : List (Ty H V)} {i j : JudgmentAt (arities cs rs V) B Γ}, Like i j → Like j i
  moved : ∀ {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ) {i j : JudgmentAt (arities cs rs V) B Γ},
    Like i j → Like (moved δ i) (moved δ j)

namespace Likeness
variable {B : Frame (Constructor.signature cs V)} (L : Likeness rs B) {Γ : List (Ty H V)}

/-- A judgment that is like no other one. -/
def Exact (j : JudgmentAt (arities cs rs V) B Γ) : Prop := ∀ i, L.Like j i → i = j

/-- Every judgment of the first list has one in the second list that is alike. -/
def Covers (hs hs' : Facts rs B Γ) : Prop := ∀ h ∈ hs, ∃ h' ∈ hs', L.Like h h'

/-- **The sequents that belong to `D` up to likeness**: whatever hypotheses that are alike stand for the given ones, `D`
contains a conclusion that is alike. -/
def upTo (D : Query rs B → Prop) (q : Query rs B) : Prop :=
  ∀ hs' : Facts rs B q.context, L.Covers q.hypotheses hs' → ∃ i, L.Like q.conclusion i ∧ D ⟨q.context, hs', i⟩

variable {L}

theorem covers_refl (hs : Facts rs B Γ) : L.Covers hs hs := fun h mem => ⟨h, mem, L.refl h⟩

theorem Covers.append {hs₁ hs₂ hs₁' hs₂' : Facts rs B Γ} (first : L.Covers hs₁ hs₁') (second : L.Covers hs₂ hs₂') :
    L.Covers (hs₁ ++ hs₂) (hs₁' ++ hs₂') := fun h mem => by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨h', there, like⟩ := first h mem
    exact ⟨h', List.mem_append_left _ there, like⟩
  · obtain ⟨h', there, like⟩ := second h mem
    exact ⟨h', List.mem_append_right _ there, like⟩

/-- Below new variables the same judgments are alike. -/
theorem Covers.weaken {hs hs' : Facts rs B Γ} (cover : L.Covers hs hs') (bs : List (Ty H V)) :
    L.Covers (hs.map (·.weaken bs)) (hs'.map (·.weaken bs)) := by
  intro _ mem
  obtain ⟨h, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨h', inside, like⟩ := cover h there
  refine ⟨_, List.mem_map_of_mem inside, ?_⟩
  rw [weaken_eq_moved, weaken_eq_moved]
  exact L.moved _ like

theorem everywhere_alike {i j : ClosedJudgment rs B} (like : L.Like i j) (Γ : List (Ty H V)) :
    L.Like (everywhere Γ i) (everywhere Γ j) := by
  rw [← moved_closed (empty B) i, ← moved_closed (empty B) j]
  exact L.moved _ like

/-- An exact judgment that belongs to `D` up to likeness belongs to `D`. -/
theorem of_upTo {D : Query rs B → Prop} {hs hs' : Facts rs B Γ} {j : JudgmentAt (arities cs rs V) B Γ}
    (exact : L.Exact j) (holds : L.upTo D ⟨Γ, hs, j⟩) (cover : L.Covers hs hs') : D ⟨Γ, hs', j⟩ := by
  obtain ⟨i, like, there⟩ := holds hs' cover
  exact exact i like ▸ there
end Likeness
end Alike

/-! ## Texts whose inferences respect a likeness -/

section Texts
variable {K : Sorts} {k : Declarations K} {V : Type} [DecidableEq V] {B : Frame (objects k V)}

namespace Likeness
variable (L : Likeness (table (declared k.judgments) (claims K)) B)

set_option smartUnfolding false in
/-- **An inference respects a likeness** if it holds up to likeness wherever it holds. -/
def Respects (C : GuardedPremises.Interpretation B) (r : Reading k) : Prop :=
  ∀ D : Query (table (declared k.judgments) (claims K)) B → Prop, r.Holds B C D → r.Holds B C (L.upTo D)

variable {L} {C : GuardedPremises.Interpretation B}

set_option smartUnfolding false in
/-- **An inference that asks only for exact judgments respects the likeness.** -/
theorem respects_of_exact {r : Reading k} (fit : fitting r = true)
    (exact : ∀ (Ω : List (Ty K V)) (σ : Parameter r.names → Ty K V)
      (θ : OpenAssignment ((SortInstantiation.change (constructors k) (relations k) σ).frame (frame r.scope)).arity
        B.arity Ω), ∀ q, .claim q ∈ r.body.1 → L.Exact (read (rs := relations k) σ θ q.binders q.judgment)) :
    L.Respects C r := by
  intro D holds Ω σ θ hs premises hs' cover
  refine ⟨_, L.refl _, holds Ω σ θ hs' fun a mem => ?_⟩
  obtain ⟨q, rfl⟩ := claims_of_fitting fit a mem
  have given := (requires_claim C σ θ (L.upTo D) hs q).mp (premises _ mem)
  exact (requires_claim C σ θ D hs' q).mpr
    (of_upTo (exact Ω σ θ q mem) given ((covers_refl _).append (cover.weaken _)))

variable (L) in
set_option smartUnfolding false in
/-- An equation is like no other judgment. -/
def ExactEquations : Prop := ∀ {Γ : List (Ty K V)} {s : Ty K V}
  (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) Γ s),
    L.Exact (equation (js := k.judgments) l r)

section
variable (claimed : L.ExactEquations)
include claimed

omit [DecidableEq V] in
set_option smartUnfolding false in
theorem equations_upTo {D : Query (table (declared k.judgments) (claims K)) B → Prop} {Γ : List (Ty K V)}
    {hs hs' : Facts (table (declared k.judgments) (claims K)) B Γ} (cover : L.Covers hs hs') :
    ∀ {places : List (List (Ty K V) × Ty K V)}
      (xs ys : Args (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B) places Γ),
        (∀ q ∈ equations (js := k.judgments) hs xs ys, L.upTo D q) →
          ∀ q ∈ equations (js := k.judgments) hs' xs ys, D q
  | _, .nil, .nil, _, _, mem => (List.not_mem_nil mem).elim
  | _, .cons x xs, .cons y ys, all, q, mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact of_upTo (claimed x y) (all _ List.mem_cons_self) (cover.weaken _)
      · exact equations_upTo cover xs ys (fun q mem => all q (List.mem_cons_of_mem _ mem)) q mem

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- The laws of equality hold up to likeness. -/
theorem equality_upTo {D : Query (table (declared k.judgments) (claims K)) B → Prop}
    (laws : Equality (js := k.judgments) D) : Equality (js := k.judgments) (L.upTo D) where
  refl _ _ t hs' _ := ⟨_, L.refl _, laws.refl hs' t⟩
  symm e _ cover := ⟨_, L.refl _, laws.symm (of_upTo (claimed _ _) e cover)⟩
  trans e₁ e₂ _ cover := ⟨_, L.refl _, laws.trans (of_upTo (claimed _ _) e₁ cover) (of_upTo (claimed _ _) e₂ cover)⟩
  congr := @fun _ _ _ o xs ys all _ cover => ⟨_, L.refl _, laws.congr o (equations_upTo claimed cover xs ys all)⟩

variable (accepted : (readings k).isOk = true) (respects : ∀ r ∈ found k, L.Respects C r)
include accepted respects

set_option smartUnfolding false in
/-- **What a text answers from judgments, it answers from judgments that are alike.** Each hypothesis and each line is
replaced by one that is alike, and the conclusion is exact. -/
theorem answers_alike {A A' : ClosedJudgment (table (declared k.judgments) (claims K)) B → Prop}
    (lines : ∀ a, A a → ∃ a', A' a' ∧ L.Like a a') {Γ : List (Ty K V)}
    {hs hs' : Facts (table (declared k.judgments) (claims K)) B Γ} (cover : L.Covers hs hs')
    {j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors))
      (table (declared k.judgments) (claims K)) V) B Γ} (exact : L.Exact j)
    (answered : AnswersWith k C (Lines A) ⟨Γ, hs, j⟩) : AnswersWith k C (Lines A') ⟨Γ, hs', j⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed (reconstructed k) B C (EqualityLaw ⊔ Lines A')
  obtain ⟨laws, known⟩ := (Instances.holds_sup _ _ _).mp further
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_found accepted) B C _).mp closed
  refine of_upTo exact (answered _ ((closed_iff_readings (readings_found accepted) B C _).mpr
    ⟨fun mem hs' cover => ?_, fun r mem => respects r mem _ (holds r mem)⟩) ((Instances.holds_sup _ _ _).mpr
      ⟨(equality_iff _).mpr (equality_upTo claimed ((equality_iff _).mp laws)), ?_⟩)) cover
  · obtain ⟨i, there, like⟩ := cover _ mem
    exact ⟨i, like, assumed there⟩
  · rintro _ _ ⟨_, line⟩ - hs' -
    obtain ⟨a', there, like⟩ := lines _ line
    exact ⟨_, everywhere_alike like _, known _ _ (.line hs' there) fun _ none => (List.not_mem_nil none).elim⟩

set_option smartUnfolding false in
/-- **So it answers the same.** -/
theorem answers_iff_of_alike {A A' : ClosedJudgment (table (declared k.judgments) (claims K)) B → Prop}
    (lines : ∀ a, A a → ∃ a', A' a' ∧ L.Like a a') (lines' : ∀ a', A' a' → ∃ a, A a ∧ L.Like a' a)
    {Γ : List (Ty K V)} {hs hs' : Facts (table (declared k.judgments) (claims K)) B Γ} (cover : L.Covers hs hs')
    (cover' : L.Covers hs' hs) {j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors))
      (table (declared k.judgments) (claims K)) V) B Γ} (exact : L.Exact j) :
    AnswersWith k C (Lines A) ⟨Γ, hs, j⟩ ↔ AnswersWith k C (Lines A') ⟨Γ, hs', j⟩ :=
  ⟨answers_alike claimed accepted respects lines cover exact,
    answers_alike claimed accepted respects lines' cover' exact⟩
end
end Likeness
end Texts

/-! ## The shape of a judgment -/

section Shapes
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (N : Numbers H cs decl tests)
  {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)}

/-- A term in numbers, without the names in it: each of them gets the number 0. -/
def shapeOf {Γ : List (Ty H V)} {s : Ty H V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) : Tree :=
  mapHeads (codeHead N (fun _ => 0) fun _ => 0) (lower t)

/-- **A judgment in numbers, without the names in it.** -/
def shape {Γ : List (Ty H V)} (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
    Tree :=
  .node (codeSite N (fun _ => 0) j.head) (mapFieldHeads (codeHead N (fun _ => 0) fun _ => 0) (lowerArgs j.arguments))

/-- **The shape of an instance is computed from the inference in numbers**, from the same sorts and values for all its
judgments. -/
theorem shape_read {W : Type} (Y : Listed W) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
    (L : Listed F.Names) (σ : W → Ty H V) (θ : RecordedProofs.Values (table decl tests) F B Ω σ) :
    ∃ sorts values, ∀ (bs : List (Ty H W))
      (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F (bs ++ [])),
        shape N (read (rs := table decl tests) σ θ bs j) =
          instanceOf sorts values bs.length (codeScheme N Y.number L.number j) := by
  refine ⟨Y.all.map fun w => codeTy N.formers (fun _ => 0) (σ w),
    L.all.map fun n => mapHeads (codeHead N (fun _ => 0) fun _ => 0) (lower (θ n)), fun bs j => ?_⟩
  have asked := RecordedProofs.tree_asked (rs := table decl tests) ⟨σ, θ⟩ [] ⟨bs, [], j⟩
  have same := congrArg (fun q : Query (table decl tests) B => RecordedProofs.tree q.conclusion)
    (request_read (rs := table decl tests) σ θ [] ⟨bs, [], j⟩)
  refine (congrArg (fun t : RecordedProofs.Tree (table decl tests) B => (.node (codeSite N (fun _ => 0) t.1)
    (mapFieldHeads (codeHead N (fun _ => 0) fun _ => 0) t.2) : Tree)) (same.symm.trans asked)).trans
      (code_treeAt ?_ ?_ bs.length j)
  · exact fun w => by rw [List.getElem?_map, Y.found w]; rfl
  · exact fun n => by rw [List.getElem?_map, L.found n]; rfl
end Shapes

/-! ## Premises in numbers -/

section Premises
variable {K : Sorts} {k : Declarations K} {F : FormerPlaces K}

set_option smartUnfolding false in
/-- The judgment of a premise stands among the premises in numbers. -/
theorem premise_coded {r : Reading k} {q}
    (mem : .claim q ∈ premisesOf (d := k) (js := k.judgments) (is := k.rules) r) :
    ∃ a ∈ (clauseOf F r).premises, a.judgment = codeScheme (provedNumbers F k.constructors k.judgments)
      (Listed.parameters r.names).number (Places.fin r.scope.context.length).number (plain q.judgment) := by
  obtain ⟨bs, hs, ⟨⟨i, τ⟩, xs⟩⟩ := q
  cases i with
  | inl i =>
      exact ⟨_, List.mem_map_of_mem (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))), rfl⟩
  | inr c =>
      exact ⟨_, List.mem_map_of_mem (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))), rfl⟩

variable {V : Type} [DecidableEq V] {B : Frame (objects k V)}
  {L : Likeness (table (declared k.judgments) (claims K)) B} {C : GuardedPremises.Interpretation B}

set_option smartUnfolding false in
/-- **An inference respects a likeness if a test finds that all judgments in its premises are exact.** The test is made
on the inference in numbers. It has to be right about every instance of what it accepts. -/
theorem respects_of_test {test : SchemeTree → Bool}
    (right : ∀ t, test t = true → ∀ (sorts : List SortCode) (values : List Tree) (depth : Nat) {Γ : List (Ty K V)}
      (j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors))
        (table (declared k.judgments) (claims K)) V) B Γ),
      shape (provedNumbers F k.constructors k.judgments) (plain j) = instanceOf sorts values depth t → L.Exact j)
    {r : Reading k} (fit : fitting r = true)
    (passes : ((clauseOf F r).premises.all fun a => test a.judgment) = true) : L.Respects C r := by
  refine Likeness.respects_of_exact fit fun Ω σ θ q mem => ?_
  obtain ⟨a, there, same⟩ := premise_coded (F := F) mem
  obtain ⟨sorts, values, shapes⟩ := shape_read (provedNumbers F k.constructors k.judgments)
    (Listed.parameters r.names) (Places.fin r.scope.context.length).toListed σ θ
  exact right a.judgment (List.all_eq_true.mp passes a there) sorts values q.binders.length _
    ((shapes q.binders (plain q.judgment)).trans (congrArg (instanceOf sorts values q.binders.length) same.symm))
end Premises

section Imported
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {F : FormerPlaces K}
  {E : Embedding h d k}

set_option smartUnfolding false in
/-- **The judgments that an inference of an imported text asks for** stand among its premises in numbers of the longer
text. -/
theorem logic_premise {r : Reading d} {q}
    (mem : .claim q ∈ premisesOf (d := d) (js := d.judgments) (is := d.rules) r) {i : Fin d.judgments.length}
    (head : q.judgment.head.index = .inl i) :
    ∃ a ∈ (codeLogic F E r).premises, judgmentOf a.judgment = some (E.heads.map i).val := by
  obtain ⟨bs, hs, ⟨⟨_, τ⟩, xs⟩⟩ := q
  obtain rfl := head
  refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))))), ?_⟩
  refine (judgmentOf_code _ _ _ _).trans (congrArg some ?_)
  exact congrArg (provedNumbers F k.constructors k.judgments).judgment
    (congrArg Sum.inl (TableMap.judgmentAt_index _ _ _))
end Imported

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
