module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Definitions

/-!
# The definitions in a library

A library over a language definition `d` is a set of closed judgments, its lines. `d` derives from them, and the checker
that is computed from `d` takes them as hypotheses (`checked_lines_iff`).

* `derivesWith_read`: let the names of a library `A` be read as terms, and let the reading of each of its lines be
  derivable from the lines `A'`. Then the reading of everything that is derivable from `A` is derivable from `A'`.
* `derivesWith_library_iff`: if moreover `A'` is a part of `A`, both libraries derive the same sequents among those that
  the reading leaves as they are.
* `definitions_add_nothing`, `checked_definitions_iff`: new names `k` with lines `k == t`, for closed terms `t` over the
  old names, add nothing, neither to what `d` derives nor to what its checker accepts.
* `definitions_unfold`: a sequent that mentions the new names is derivable exactly when it is derivable after every new
  name has been replaced by its definition. The judgments of the sequent must have forms in which equal terms can be
  exchanged. `equation_unfolds` is the case of an equation, where this holds on every page.

`derivesOf_read` and `derivesOf_library_iff` say the same for the inferences of `d` alone, without those of equality.

A definition with arguments is no closed judgment. For such definitions see
`Page.definitions_with_arguments_add_nothing`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding hiding instantiate
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment instantiate generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open FamilyFormation

variable {H : Sorts} {V : Type} {name : String}

theorem Lines.mono {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
    {A A' : ClosedJudgment rs B → Prop} (part : ∀ j, A' j → A j) : Lines A' ≤ Lines A := by
  rintro _ _ ⟨hs, line⟩
  exact .line hs (part _ line)

/-! ## What a definition derives -/

section Derived
set_option smartUnfolding false

variable {d : Declarations H} (fit : fits d = true) [DecidableEq V]
include fit

/-- With the inferences of equality a language definition derives what its page derives. -/
theorem derivesWith_pageOf_iff {B : Frame (objects d V)} (C : GuardedPremises.Interpretation B)
    (A : ClosedJudgment (ParametricSource.relations d) B → Prop) (q : Query (ParametricSource.relations d) B) :
    DerivesWith (pageOf d).logic B C ((equality (B := B)).instances (declared d.judgments) ⊔ Lines A) q ↔
      DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A) q := by
  rw [equality_instances]
  exact derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) q

/-- So it does by its own inferences. -/
theorem derivesOf_pageOf_iff {B : Frame (objects d V)} (C : GuardedPremises.Interpretation B)
    (A : ClosedJudgment (ParametricSource.relations d) B → Prop) (q : Query (ParametricSource.relations d) B) :
    DerivesWith (pageOf d).logic B C ((noLaws (claims H)).instances (declared d.judgments) ⊔ Lines A) q ↔
      DerivesWith (reconstructed d) B C (Lines A) q := by
  have none : (noLaws (claims H)).instances (declared d.judgments) ⊔ Lines A = Lines A :=
    (congrArg (· ⊔ Lines A) noLaws_instances).trans (bot_sup_eq _)
  exact (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) q).trans
    (Iff.of_eq (congrArg (fun I => DerivesWith (reconstructed d) B C I q) none))

/-- What is derivable from the lines of a library is derivable under further hypotheses. -/
theorem derivesOf_weaken {B : Frame (objects d V)} (C : GuardedPremises.Interpretation B)
    {A : ClosedJudgment (ParametricSource.relations d) B → Prop} {Γ : List (Ty H V)}
    {hs hs' : Facts (ParametricSource.relations d) B Γ} {j}
    (derived : DerivesWith (reconstructed d) B C (Lines A) ⟨Γ, hs, j⟩) (more : ∀ h ∈ hs, h ∈ hs') :
    DerivesWith (reconstructed d) B C (Lines A) ⟨Γ, hs', j⟩ :=
  (derivesOf_pageOf_iff fit C A _).mp (Substitutive.more ((pageOf d).derivesWith_substitutive C noLaws_stable A)
    ((derivesOf_pageOf_iff fit C A _).mpr derived) more)

/-- A line is derivable from its library. -/
theorem derivesOf_line {B : Frame (objects d V)} (C : GuardedPremises.Interpretation B)
    {A : ClosedJudgment (ParametricSource.relations d) B → Prop} {j} (line : A j) :
    DerivesWith (reconstructed d) B C (Lines A) ⟨[], [], j⟩ :=
  (derivesOf_pageOf_iff fit C A _).mp (derivesWith_line (pageOf d).logic C line)

/-! ### Names that are read as terms -/

section Read
variable {F G : Frame (objects d V)} (C : GuardedPremises.Interpretation F) (C' : GuardedPremises.Interpretation G)
  (a : Assignment F.arity G.arity) (b : Assignment G.arity F.arity)
  {A : ClosedJudgment (ParametricSource.relations d) F → Prop}
  {A' : ClosedJudgment (ParametricSource.relations d) G → Prop}

/-- **The names of a library can be read as terms.** If the reading of every line of `A` is derivable from the lines
`A'`, the reading of everything that is derivable from `A` is derivable from `A'`. -/
theorem derivesWith_read
    (lines : ∀ j, A j → DerivesWith (reconstructed d) G C' (EqualityLaw ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    {q : Query (ParametricSource.relations d) F}
    (derived : DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) q) :
    DerivesWith (reconstructed d) G C' (EqualityLaw ⊔ Lines A') (q.instantiate a) :=
  (derivesWith_pageOf_iff fit C' A' _).mp ((pageOf d).derivesWith_read a C C' equality_stable (equality_readBy a)
    (fun j line => (derivesWith_pageOf_iff fit C' A' _).mpr (lines j line))
    ((derivesWith_pageOf_iff fit C A q).mpr derived))

theorem derivesOf_read
    (lines : ∀ j, A j → DerivesWith (reconstructed d) G C' (Lines A') ⟨[], [], j.instantiate a⟩)
    {q : Query (ParametricSource.relations d) F} (derived : DerivesWith (reconstructed d) F C (Lines A) q) :
    DerivesWith (reconstructed d) G C' (Lines A') (q.instantiate a) :=
  (derivesOf_pageOf_iff fit C' A' _).mp ((pageOf d).derivesWith_read a C C' noLaws_stable (noLaws_readBy a)
    (fun j line => (derivesOf_pageOf_iff fit C' A' _).mpr (lines j line))
    ((derivesOf_pageOf_iff fit C A q).mpr derived))

/-- What `d` derives without a library is derivable when its names are read, and so it is under further hypotheses. -/
theorem derives_read {q : Query (ParametricSource.relations d) F} (derived : Derives d F C q)
    {hs' : Facts (ParametricSource.relations d) G q.context} (more : ∀ h ∈ q.hypotheses, h.instantiate a ∈ hs') :
    Derives d G C' ⟨q.context, hs', q.conclusion.instantiate a⟩ := by
  have read := derivesOf_weaken fit C' (hs' := hs') (derivesOf_read fit C C' a (A := fun _ => False)
    (A' := fun _ => False) (fun _ none => none.elim) (q := q) fun D closed _ => derived D closed)
      (List.forall_mem_map.mpr more)
  exact fun D closed => read D closed fun _ _ step => by
    cases step with
    | line _ none => exact none.elim

/-- **Two libraries with readings into each other.** They derive the same about every sequent that comes back
unchanged. -/
theorem derivesWith_read_iff
    (lines : ∀ j, A j → DerivesWith (reconstructed d) G C' (EqualityLaw ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    (kept : ∀ j, A' j → DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) ⟨[], [], j.instantiate b⟩)
    {q : Query (ParametricSource.relations d) G} (back : (q.instantiate b).instantiate a = q) :
    DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) (q.instantiate b) ↔
      DerivesWith (reconstructed d) G C' (EqualityLaw ⊔ Lines A') q :=
  ⟨fun h => back ▸ derivesWith_read fit C C' a lines h, derivesWith_read fit C' C b kept⟩

theorem derivesOf_read_iff
    (lines : ∀ j, A j → DerivesWith (reconstructed d) G C' (Lines A') ⟨[], [], j.instantiate a⟩)
    (kept : ∀ j, A' j → DerivesWith (reconstructed d) F C (Lines A) ⟨[], [], j.instantiate b⟩)
    {q : Query (ParametricSource.relations d) G} (back : (q.instantiate b).instantiate a = q) :
    DerivesWith (reconstructed d) F C (Lines A) (q.instantiate b) ↔ DerivesWith (reconstructed d) G C' (Lines A') q :=
  ⟨fun h => back ▸ derivesOf_read fit C C' a lines h, derivesOf_read fit C' C b kept⟩
end Read

section OneFrame
variable {B : Frame (objects d V)} (C : GuardedPremises.Interpretation B) (a : Assignment B.arity B.arity)
  {A A' : ClosedJudgment (ParametricSource.relations d) B → Prop} (part : ∀ j, A' j → A j)
include part

/-- **When a larger library adds nothing.** Let `A` contain the lines `A'`, and let the reading of each line of `A` be
derivable from `A'`. Then a sequent that the reading leaves as it is, is derivable from `A` exactly when it is derivable
from `A'`. -/
theorem derivesWith_library_iff
    (lines : ∀ j, A j → DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    {q : Query (ParametricSource.relations d) B} (same : q.instantiate a = q) :
    DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A) q ↔
      DerivesWith (reconstructed d) B C (EqualityLaw ⊔ Lines A') q :=
  ⟨fun h => same ▸ derivesWith_read fit C C a lines h,
    fun h => DerivesWith.mono _ _ _ (sup_le_sup_left (Lines.mono part) _) h⟩

theorem derivesOf_library_iff
    (lines : ∀ j, A j → DerivesWith (reconstructed d) B C (Lines A') ⟨[], [], j.instantiate a⟩)
    {q : Query (ParametricSource.relations d) B} (same : q.instantiate a = q) :
    DerivesWith (reconstructed d) B C (Lines A) q ↔ DerivesWith (reconstructed d) B C (Lines A') q :=
  ⟨fun h => same ▸ derivesOf_read fit C C a lines h, fun h => DerivesWith.mono _ _ _ (Lines.mono part) h⟩
end OneFrame

/-! ### New names with definitions -/

/-- An equation has a form that respects equality. -/
theorem equation_respects {F : Frame (objects d V)} (C : GuardedPremises.Interpretation F)
    (A : ClosedJudgment (ParametricSource.relations d) F → Prop) {Γ : List (Ty H V)} {s : Ty H V}
    (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList d.constructors)) F) Γ s) :
    RespectsEquality (decl := declared d.judgments) (DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A))
      (equation l r) := by
  have same : DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) =
      DerivesWith (pageOf d).logic F C (equality.instances (declared d.judgments) ⊔ Lines A) :=
    funext fun q => propext (derivesWith_pageOf_iff fit C _ q).symm
  exact same ▸ ((pageOf d).derivesWith_congruent C equality_stable (fun h => h) A).respects l r

/-- **Unfolding is exact.** Let two libraries have readings into each other, and let every name of the larger one be
equal to what it is read as. Then a sequent is derivable from the larger library exactly when its reading is derivable
from the other, if its judgments have forms that respect equality. -/
theorem derivesWith_unfolded_iff {F G : Frame (objects d V)} (C : GuardedPremises.Interpretation F)
    (C' : GuardedPremises.Interpretation G) (a : Assignment F.arity G.arity) (b : Assignment G.arity F.arity)
    {A : ClosedJudgment (ParametricSource.relations d) F → Prop}
    {A' : ClosedJudgment (ParametricSource.relations d) G → Prop}
    (lines : ∀ j, A j → DerivesWith (reconstructed d) G C' (EqualityLaw ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    (kept : ∀ j, A' j → DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) ⟨[], [], j.instantiate b⟩)
    (defined : ∀ n, DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A)
      ⟨(F.arity n).1, [], equation (generator F.arity n) (instantiate b (a n))⟩)
    {q : Query (ParametricSource.relations d) F}
    (respects : ∀ j ∈ q.conclusion :: q.hypotheses, RespectsEquality (decl := declared d.judgments)
      (DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A)) j) :
    DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) q ↔
      DerivesWith (reconstructed d) G C' (EqualityLaw ⊔ Lines A') (q.instantiate a) := by
  have same : DerivesWith (reconstructed d) F C (EqualityLaw ⊔ Lines A) =
      DerivesWith (pageOf d).logic F C (equality.instances (declared d.judgments) ⊔ Lines A) :=
    funext fun q => propext (derivesWith_pageOf_iff fit C _ q).symm
  refine (derivesWith_pageOf_iff fit C A _).symm.trans (Iff.trans ?_ (derivesWith_pageOf_iff fit C' A' _))
  exact (pageOf d).derivesWith_unfolded_iff a b C C' equality_stable equality_stable (equality_readBy a)
    (equality_readBy b) (fun h => h) (fun j line => (derivesWith_pageOf_iff fit C' A' _).mpr (lines j line))
    (fun j line => (derivesWith_pageOf_iff fit C A _).mpr (kept j line))
    (fun n => (derivesWith_pageOf_iff fit C A _).mpr (defined n)) (same ▸ respects)

section Definitions
variable {B : Frame (objects d V)} {N : Type} {sort : N → Ty H V}
  (body : ∀ k, Term (ParameterTerms (CollectionSplices.extend (.ofList d.constructors)) B) [] (sort k))
  (C : GuardedPremises.Interpretation (extended B fun k => ([], sort k))) (C' : GuardedPremises.Interpretation B)
  (A : ClosedJudgment (ParametricSource.relations d) B → Prop)

omit fit [DecidableEq V] in
/-- **The library `A` with definitions**: each new name `k` has the line `k == t`, where `t` is its definition. -/
abbrev defining : ClosedJudgment (ParametricSource.relations d) (extended B fun k => ([], sort k)) → Prop :=
  WithDefinitions (decl := declared d.judgments) body A

/-- **A library of definitions adds nothing.** Let each new name `k` have a line `k == t`, where `t` is a closed term
over the old names. A sequent over the old names is derivable with these lines exactly when it is derivable without
them. -/
theorem definitions_add_nothing {q : Query (ParametricSource.relations d) B} :
    DerivesWith (reconstructed d) (extended B fun k => ([], sort k)) C (EqualityLaw ⊔ Lines (defining body A))
        (q.instantiate (kept fun k => ([], sort k))) ↔
      DerivesWith (reconstructed d) B C' (EqualityLaw ⊔ Lines A) q := by
  exact (derivesWith_pageOf_iff fit C _ _).symm.trans
    (((pageOf d).definitions_add_nothing body A C C').trans (derivesWith_pageOf_iff fit C' A q))

/-- **Definitions can be unfolded.** A sequent that mentions the new names is derivable exactly when it is derivable
after every new name has been replaced by its definition, if its judgments have forms that respect equality. -/
theorem definitions_unfold {q : Query (ParametricSource.relations d) (extended B fun k => ([], sort k))}
    (respects : ∀ j ∈ q.conclusion :: q.hypotheses, RespectsEquality (decl := declared d.judgments)
      (DerivesWith (reconstructed d) _ C (EqualityLaw ⊔ Lines (defining body A))) j) :
    DerivesWith (reconstructed d) (extended B fun k => ([], sort k)) C (EqualityLaw ⊔ Lines (defining body A)) q ↔
      DerivesWith (reconstructed d) B C' (EqualityLaw ⊔ Lines A) (q.instantiate (unfolding body)) := by
  have same : DerivesWith (reconstructed d) _ C (EqualityLaw ⊔ Lines (defining body A)) =
      DerivesWith (pageOf d).logic _ C (equality.instances (declared d.judgments) ⊔ Lines (defining body A)) :=
    funext fun q => propext (derivesWith_pageOf_iff fit C _ q).symm
  exact (derivesWith_pageOf_iff fit C _ _).symm.trans
    (((pageOf d).definitions_unfold body A C C' (same ▸ respects)).trans (derivesWith_pageOf_iff fit C' A _))

/-- **An equation can always be unfolded.** -/
theorem equation_unfolds {Γ : List (Ty H V)} {s : Ty H V}
    (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList d.constructors))
      (extended B fun k => ([], sort k))) Γ s) :
    DerivesWith (reconstructed d) (extended B fun k => ([], sort k)) C (EqualityLaw ⊔ Lines (defining body A))
        ⟨Γ, [], equation l r⟩ ↔
      DerivesWith (reconstructed d) B C' (EqualityLaw ⊔ Lines A)
        ⟨Γ, [], equation (instantiate (unfolding body) l) (instantiate (unfolding body) r)⟩ :=
  definitions_unfold fit body C C' A fun _ mem => List.mem_singleton.mp mem ▸ equation_respects fit C _ l r
end Definitions
end Derived

/-! ## What the computed checker accepts -/

/-- `P` holds of the sequent `q`, with finitely many lines of the library `A` as further hypotheses. -/
def FromLines {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
    (A : ClosedJudgment rs B → Prop) (P : Query rs B → Prop) (q : Query rs B) : Prop :=
  ∃ used : List (ClosedJudgment rs B), (∀ a ∈ used, A a) ∧
    P ⟨q.context, q.hypotheses ++ used.map (everywhere q.context), q.conclusion⟩

section Checker
set_option smartUnfolding false

variable {d : Declarations H} (fit : fits d = true) (fresh : H name = none) [DecidableEq V] (some_sort : Ty H V)
include fit some_sort

section OneFrame
variable {B : Frame (objects d V)} (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
  (a : Assignment B.arity B.arity) {A A' : ClosedJudgment (ParametricSource.relations d) B → Prop}
  (part : ∀ j, A' j → A j)
include part

/-- **When a larger library adds nothing for the checker.** Let `A` contain the lines `A'`, and let the checker accept
the reading of each line of `A` from the lines `A'`. Then it accepts a sequent that the reading leaves as it is from
`A` exactly when it accepts it from `A'`. -/
theorem checked_library_iff (lines : ∀ j, A j → FromLines A' (Checked d fresh C) ⟨[], [], j.instantiate a⟩)
    {q : Query (ParametricSource.relations d) B} (same : q.instantiate a = q) :
    FromLines A (Checked d fresh C) q ↔ FromLines A' (Checked d fresh C) q := by
  obtain ⟨C'⟩ := exists_interpretation B
  exact (checked_lines_iff fit fresh some_sort C' C A).trans ((derivesWith_library_iff fit C' a part
    (fun j line => (checked_lines_iff fit fresh some_sort C' C A').mp (lines j line)) same).trans
      (checked_lines_iff fit fresh some_sort C' C A').symm)

/-- **The same for a language definition without equations.** -/
theorem checkedByInferences_library_iff
    (lines : ∀ j, A j → FromLines A' (CheckedByInferences d fresh C) ⟨[], [], j.instantiate a⟩)
    {q : Query (ParametricSource.relations d) B} (same : q.instantiate a = q) :
    FromLines A (CheckedByInferences d fresh C) q ↔ FromLines A' (CheckedByInferences d fresh C) q := by
  obtain ⟨C'⟩ := exists_interpretation B
  exact (checkedByInferences_lines_iff fit fresh some_sort C' C A).trans ((derivesOf_library_iff fit C' a part
    (fun j line => (checkedByInferences_lines_iff fit fresh some_sort C' C A').mp (lines j line)) same).trans
      (checkedByInferences_lines_iff fit fresh some_sort C' C A').symm)
end OneFrame

variable {B : Frame (objects d V)} {N : Type} {sort : N → Ty H V}
  (body : ∀ k, Term (ParameterTerms (CollectionSplices.extend (.ofList d.constructors)) B) [] (sort k))
  (C : GuardedPremises.Interpretation (checkerFrame d fresh (extended B fun k => ([], sort k))))
  (C' : GuardedPremises.Interpretation (checkerFrame d fresh B))
  (A : ClosedJudgment (ParametricSource.relations d) B → Prop)

/-- **Definitions add nothing for the checker.** It accepts a sequent over the old names from the lines `A` and the
definitions `k == t` exactly when it accepts it from the lines `A`. -/
theorem checked_definitions_iff {q : Query (ParametricSource.relations d) B} :
    FromLines (defining body A) (Checked d fresh C) (q.instantiate (kept fun k => ([], sort k))) ↔
      FromLines A (Checked d fresh C') q := by
  obtain ⟨I⟩ := exists_interpretation (extended B fun k => ([], sort k))
  obtain ⟨I'⟩ := exists_interpretation B
  exact (checked_lines_iff fit fresh some_sort I C _).trans ((definitions_add_nothing fit body I I' A).trans
    (checked_lines_iff fit fresh some_sort I' C' A).symm)

/-- **It accepts an equation that mentions the new names** exactly when it accepts the unfolded one without the
definitions. -/
theorem checked_equation_iff {Γ : List (Ty H V)} {s : Ty H V}
    (l r : Term (ParameterTerms (CollectionSplices.extend (.ofList d.constructors))
      (extended B fun k => ([], sort k))) Γ s) :
    FromLines (defining body A) (Checked d fresh C) ⟨Γ, [], equation l r⟩ ↔
      FromLines A (Checked d fresh C')
        ⟨Γ, [], equation (instantiate (unfolding body) l) (instantiate (unfolding body) r)⟩ := by
  obtain ⟨I⟩ := exists_interpretation (extended B fun k => ([], sort k))
  obtain ⟨I'⟩ := exists_interpretation B
  exact (checked_lines_iff fit fresh some_sort I C _).trans ((equation_unfolds fit body I I' A l r).trans
    (checked_lines_iff fit fresh some_sort I' C' A).symm)
end Checker

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
