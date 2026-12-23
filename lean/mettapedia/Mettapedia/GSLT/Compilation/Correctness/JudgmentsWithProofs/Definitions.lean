module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesAsTerms
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers

/-!
# What a user's definition may be

A library adds nothing when its names can be read as terms over the old vocabulary in such a way that every one of its
lines becomes derivable. `Page.derivesWith_read_iff` says this for every page: a sequent over the old vocabulary is
derivable with the library exactly when it is derivable without it. The names may have arguments. Then they are read as
terms with places for these.

**Definitions.** Let every new name `k` have a definition `t`, a term over the old names. When `k` is read as `t`, the
line `k == t` becomes `t == t`.

* `Page.definitions_add_nothing`: a sequent over the old names is derivable with the lines `k == t` exactly when it is
  derivable without them.
* `Page.definitions_unfold`: a sequent that mentions the new names is derivable exactly when it is derivable after every
  new name has been replaced by its definition.
* `Page.definitions_with_arguments_add_nothing` and `Page.definitions_with_arguments_unfold`: the same for definitions
  `k(x₁, …) == t`. Such a definition is no closed judgment, hence no line of a library. It is an inference here, with
  every choice of terms for `x₁, …`.

That a definition mentions no new name is part of the statements: `t` is a term over the frame of the old names. For
definitions that build on each other, use the theorems for one after the other.

Unfolding has a condition. The judgments of the sequent must have forms in which equal terms can be exchanged
(`RespectsEquality`). An equation has such a form on every page (`Congruent.respects`). But let the page have a judgment
`t : A` and no inference that exchanges equal terms in it. Then `t : A` can be derivable, and `k : A` is not, although
`k == t` is a definition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding hiding instantiate
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment instantiate instantiateArgs generator instantiate_generator
  instantiate_comp instantiateArgs_comp instantiate_identity instantiateArgs_identity bindArgs_selfArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith DerivesOf Instances EqualityLaw reconstructed derivesWith_closed)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {F G : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- A line of a library is derivable from the library. -/
theorem derivesWith_line [DecidableEq V] {rs : Schemes H Relation} (Ω : FamilyFormation.ElaboratedFamily cs rs)
    (C : GuardedPremises.Interpretation F) {I : Instances rs F} {A : ClosedJudgment rs F → Prop}
    {j : ClosedJudgment rs F} (line : A j) : DerivesWith Ω F C (I ⊔ Lines A) ⟨[], [], j⟩ := by
  have same : everywhere [] j = j := (congrArg (fun r => renamed r j) (funext fun _ => funext fun v => nomatch v)).trans
    (congrArg (JudgmentAt.mk j.head) (renameArgs_id j.arguments))
  exact fun D _ further => cast (congrArg (fun j => D ⟨[], [], j⟩) same)
    (((Instances.holds_sup _ _ _).mp further).2 _ _ (.line [] line) fun _ none => (List.not_mem_nil none).elim)

/-! ## Old judgments -/

/-- If every name comes back unchanged, so does every judgment, -/
theorem judgment_back {rs : Schemes H Relation} (a : Assignment F.arity G.arity) (b : Assignment G.arity F.arity)
    (back : ∀ n, instantiate a (b n) = generator G.arity n) {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) rs V) G Γ) : (j.instantiate b).instantiate a = j :=
  (JudgmentAt.instantiate_instantiate b a j).trans (congrArg (JudgmentAt.mk j.head)
    ((congrArg (fun e => instantiateArgs e j.arguments) (funext back)).trans (instantiateArgs_identity j.arguments)))

/-- and every sequent. -/
theorem sequent_back {rs : Schemes H Relation} (a : Assignment F.arity G.arity) (b : Assignment G.arity F.arity)
    (back : ∀ n, instantiate a (b n) = generator G.arity n) (q : Query rs G) : (q.instantiate b).instantiate a = q :=
  congrArg₂ (HypotheticalJudgments.Sequent.mk q.context)
    (List.map_map.trans ((List.map_congr_left fun h _ => judgment_back a b back h).trans (List.map_id _)))
    (judgment_back a b back q.conclusion)

section Conservative
variable [DecidableEq V] (L : Page cs decl tests) (a : Assignment F.arity G.arity) (b : Assignment G.arity F.arity)
  (C : GuardedPremises.Interpretation F) (C' : GuardedPremises.Interpretation G) {E : Laws tests F} {E' : Laws tests G}
  (stable : E.Stable) (stable' : E'.Stable) (laws : E.ReadBy a E' decl) (laws' : E'.ReadBy b E decl)
  {A : ClosedJudgment (table decl tests) F → Prop} {A' : ClosedJudgment (table decl tests) G → Prop}

include stable stable' laws laws' in
/-- **A library whose names can be read as terms adds nothing.** The names of `F` are read as terms over `G`, and those
of `G` as terms over `F`. Let every line of the one library be derivable from the other in this reading. Then a sequent
over `G` that comes back unchanged is derivable from the lines `A` exactly when it is derivable from `A'`. -/
theorem Page.derivesWith_read_iff
    (lines : ∀ j, A j → DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    (kept : ∀ j, A' j → DerivesWith L.logic F C (E.instances decl ⊔ Lines A) ⟨[], [], j.instantiate b⟩)
    {q : Query (table decl tests) G} (back : (q.instantiate b).instantiate a = q) :
    DerivesWith L.logic F C (E.instances decl ⊔ Lines A) (q.instantiate b) ↔
      DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') q :=
  ⟨fun h => back ▸ L.derivesWith_read a C C' stable' laws lines h, L.derivesWith_read b C' C stable laws' kept⟩
end Conservative

/-! ## All judgments that respect equality -/

/-- **The form of the judgment `j` respects equality** in `D`: in every derivable judgment of this form, arguments can
be replaced by equal ones. -/
def RespectsEquality (D : Query (table decl (claims H)) F → Prop) {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl (claims H)) V) F Γ) : Prop :=
  ∀ ⦃Δ : List (Ty H V)⦄ ⦃hs : Facts (table decl (claims H)) F Δ⦄ (xs ys),
    (∀ p ∈ places (cs := cs) xs ys, D ⟨p.1 ++ Δ, hs.map (·.weaken p.1), tested p.2⟩) →
      D ⟨Δ, hs, ⟨j.head, xs⟩⟩ → D ⟨Δ, hs, ⟨j.head, ys⟩⟩

namespace Congruent
variable {D : Query (table decl (claims H)) F → Prop} (equal_terms : Congruent D) {Γ : List (Ty H V)}
include equal_terms

/-- An equation respects equality. -/
theorem respects {s : Ty H V} (l r : Term (ParameterTerms (CollectionSplices.extend cs) F) Γ s) :
    RespectsEquality D (tested (decl := decl) (equal l r)) := by
  rintro Δ hs (_ | ⟨l, _ | ⟨r, _ | _⟩⟩) (_ | ⟨l', _ | ⟨r', _ | _⟩⟩) same derived
  obtain ⟨left, right⟩ := List.forall_mem_cons.mp same
  have left : D ⟨Δ, hs, tested (equal l l')⟩ :=
    cast (congrArg (fun hs => D ⟨Δ, hs, tested (equal l l')⟩) (JudgmentAt.map_weaken_nil hs)) left
  have right : D ⟨Δ, hs, tested (equal r r')⟩ :=
    cast (congrArg (fun hs => D ⟨Δ, hs, tested (equal r r')⟩) (JudgmentAt.map_weaken_nil hs))
      (right _ List.mem_cons_self)
  exact equal_terms.trans (equal_terms.symm left) (equal_terms.trans derived right)

theorem places_symm {hs : Facts (table decl (claims H)) F Γ} : ∀ {ps : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) F) ps Γ),
    (∀ p ∈ places xs ys, D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩) →
      ∀ p ∈ places ys xs, D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩
  | _, .nil, .nil, _ => fun _ none => (List.not_mem_nil none).elim
  | _, .cons _ xs, .cons _ ys, all => List.forall_mem_cons.mpr ⟨equal_terms.symm (all _ List.mem_cons_self),
      places_symm xs ys fun p mem => all p (List.mem_cons_of_mem _ mem)⟩
end Congruent

mutual
/-- **If every name equals the term that it is read as, then every term equals its reading.** -/
theorem instantiate_same {D : Query (table decl (claims H)) F → Prop} (equal_terms : Congruent D)
    (e : Assignment F.arity F.arity)
    (defined : ∀ n : F.Names, D ⟨(F.arity n).1, [], tested (equal (generator F.arity n) (e n))⟩) :
    ∀ {Γ : List (Ty H V)} {s : Ty H V} (hs : Facts (table decl (claims H)) F Γ)
      (t : Term (ParameterTerms (CollectionSplices.extend cs) F) Γ s), D ⟨Γ, hs, tested (equal t (instantiate e t))⟩
  | _, _, hs, .var v => equal_terms.refl hs (.var v)
  | _, _, hs, .op (.inl o) xs => equal_terms.congr (.inl o) _ _ (instantiateArgs_same equal_terms e defined hs xs)
  | Γ, _, hs, .op (.inr (.mk n)) xs => by
      refine equal_terms.trans (equal_terms.congr (.inr (.mk n)) _ _
        (instantiateArgs_same equal_terms e defined hs xs)) ?_
      have there := equal_terms.substitutive (hs' := hs) (argsToSub (instantiateArgs e xs)) (defined n)
        fun _ none => (List.not_mem_nil none).elim
      refine cast (congrArg (fun t => D ⟨Γ, hs, tested (equal t (instantiate e (.op (.inr (.mk n)) xs)))⟩) ?_) there
      exact congrArg (Term.op _) (bindArgs_selfArgs _ _)

theorem instantiateArgs_same {D : Query (table decl (claims H)) F → Prop} (equal_terms : Congruent D)
    (e : Assignment F.arity F.arity)
    (defined : ∀ n : F.Names, D ⟨(F.arity n).1, [], tested (equal (generator F.arity n) (e n))⟩) :
    ∀ {Γ : List (Ty H V)} {ps : List (List (Ty H V) × Ty H V)} (hs : Facts (table decl (claims H)) F Γ)
      (xs : Args (ParameterTerms (CollectionSplices.extend cs) F) ps Γ),
      ∀ p ∈ places xs (instantiateArgs e xs), D ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩
  | _, _, _, .nil => fun _ none => (List.not_mem_nil none).elim
  | _, _, hs, .cons x xs => List.forall_mem_cons.mpr
      ⟨instantiate_same equal_terms e defined _ x, instantiateArgs_same equal_terms e defined hs xs⟩
end

/-- What a page derives is closed under the laws of equality and under substitution. -/
theorem Page.derivesWith_congruent [DecidableEq V] (L : Page cs decl (JudgmentsWithProofs.claims H))
    (C : GuardedPremises.Interpretation F) {E : Laws (JudgmentsWithProofs.claims H) F} (stable : E.Stable)
    (equations : ∀ {D}, (E.instances decl).Holds D → ((equality (cs := cs) (B := F)).instances decl).Holds D)
    (A : ClosedJudgment (table decl (JudgmentsWithProofs.claims H)) F → Prop) :
    Congruent (DerivesWith L.logic F C (E.instances decl ⊔ Lines A)) :=
  ⟨equations ((Instances.holds_sup _ _ _).mp (derivesWith_closed L.logic F C (E.instances decl ⊔ Lines A)).2).1,
    L.derivesWith_substitutive C stable A⟩

section Exact
variable [DecidableEq V] (L : Page cs decl (JudgmentsWithProofs.claims H)) (a : Assignment F.arity G.arity)
  (b : Assignment G.arity F.arity) (C : GuardedPremises.Interpretation F) (C' : GuardedPremises.Interpretation G)
  {E : Laws (JudgmentsWithProofs.claims H) F} {E' : Laws (JudgmentsWithProofs.claims H) G} (stable : E.Stable)
  (stable' : E'.Stable) (laws : E.ReadBy a E' decl) (laws' : E'.ReadBy b E decl)
  (equations : ∀ {D}, (E.instances decl).Holds D → ((equality (cs := cs) (B := F)).instances decl).Holds D)
  {A : ClosedJudgment (table decl (JudgmentsWithProofs.claims H)) F → Prop}
  {A' : ClosedJudgment (table decl (JudgmentsWithProofs.claims H)) G → Prop}

include stable stable' laws laws' equations in
/-- **Unfolding is exact.** Let in addition every name of `F` be equal to its reading. Then a sequent over `F` is
derivable exactly when its reading is, if its conclusion and its hypotheses have forms that respect equality. -/
theorem Page.derivesWith_unfolded_iff
    (lines : ∀ j, A j → DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') ⟨[], [], j.instantiate a⟩)
    (kept : ∀ j, A' j → DerivesWith L.logic F C (E.instances decl ⊔ Lines A) ⟨[], [], j.instantiate b⟩)
    (defined : ∀ n : F.Names, DerivesWith L.logic F C (E.instances decl ⊔ Lines A)
      ⟨(F.arity n).1, [], tested (equal (generator F.arity n) (instantiate b (a n)))⟩)
    {q : Query (table decl (JudgmentsWithProofs.claims H)) F}
    (respects : ∀ j ∈ q.conclusion :: q.hypotheses,
      RespectsEquality (DerivesWith L.logic F C (E.instances decl ⊔ Lines A)) j) :
    DerivesWith L.logic F C (E.instances decl ⊔ Lines A) q ↔
      DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A') (q.instantiate a) := by
  refine ⟨L.derivesWith_read a C C' stable' laws lines, fun h => ?_⟩
  have closed := (derivesWith_closed L.logic F C (E.instances decl ⊔ Lines A)).1
  have equal_terms := L.derivesWith_congruent C stable equations A
  have same {ps} (xs : Args (ParameterTerms (CollectionSplices.extend cs) F) ps q.context) :=
    instantiateArgs_same equal_terms (fun n => instantiate b (a n)) defined q.hypotheses xs
  have back (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl (JudgmentsWithProofs.claims H)) V) F
      q.context) : (j.instantiate a).instantiate b =
        ⟨j.head, instantiateArgs (fun n => instantiate b (a n)) j.arguments⟩ :=
    JudgmentAt.instantiate_instantiate a b j
  have cut := L.derivesWith_lines_cut C stable A (hs' := q.hypotheses) (fun h mem => ?_)
    (L.derivesWith_read b C' C stable laws' kept h)
  · exact respects q.conclusion List.mem_cons_self _ _ (equal_terms.places_symm _ _ (same _))
      (cast (congrArg (fun j => DerivesWith L.logic F C _ ⟨q.context, q.hypotheses, j⟩) (back q.conclusion)) cut)
  · obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨h, there, rfl⟩ := List.mem_map.mp inside
    exact cast (congrArg (fun j => DerivesWith L.logic F C _ ⟨q.context, q.hypotheses, j⟩) (back h).symm)
      (respects h (List.mem_cons_of_mem _ there) _ _ (same _) (((L.closed_logic F C _).mp closed).hypothesis there))
end Exact

/-! ## New names -/

section NewNames
variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {N : Type}
  {new : N → List (Ty H V) × Ty H V}

/-- The names of `B`, in a frame with new names. -/
abbrev kept (new : N → List (Ty H V) × Ty H V) : Assignment B.arity (extended B new).arity :=
  fun n => generator (extended B new).arity (.inl n)

variable (body : ∀ k, Term (ParameterTerms (CollectionSplices.extend cs) B) (new k).1 (new k).2)

/-- **Each new name is read as its definition**, and each name of `B` as itself. -/
def unfolding : Assignment (extended B new).arity B.arity
  | .inl n => generator B.arity n
  | .inr k => body k

/-- An old name comes back unchanged, -/
theorem unfolding_name (n : B.Names) : instantiate (unfolding body) (kept new n) = generator B.arity n :=
  instantiate_generator (unfolding body) (.inl n)

/-- and so does a term over the old names. -/
theorem unfolding_kept {Γ : List (Ty H V)} {s : Ty H V}
    (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
    instantiate (unfolding body) (instantiate (kept new) t) = t :=
  (instantiate_comp (kept new) (unfolding body) t).trans
    ((congrArg (fun a => instantiate a t) (funext (unfolding_name body))).trans (instantiate_identity t))

/-- A new name with its arguments. -/
abbrev applied {Γ : List (Ty H V)} (k : N)
    (xs : Args (ParameterTerms (CollectionSplices.extend cs) (extended B new)) ((new k).1.map fun s => ([], s)) Γ) :
    Term (ParameterTerms (CollectionSplices.extend cs) (extended B new)) Γ (new k).2 :=
  .op (S := ParameterTerms (CollectionSplices.extend cs) (extended B new))
    (.inr (ContextualFamily.Operator.mk (declaration := (extended B new).arity) (.inr k))) xs

/-- **The definitions `k(x₁, …) == t`** of the new names, with all terms for `x₁, …`, in every context. The places for
`x₁, …` are the variables of `t`. -/
inductive definitions : Laws (claims H) (extended B new)
  | unfold {Γ : List (Ty H V)} (k : N)
      (xs : Args (ParameterTerms (CollectionSplices.extend cs) (extended B new)) ((new k).1.map fun s => ([], s)) Γ) :
      definitions Γ [] (equal (applied k xs) (bind (argsToSub xs) (instantiate (kept new) (body k))))

theorem definitions_stable : (definitions body).Stable := by
  rintro Γ Δ δ _ _ ⟨k, xs⟩
  refine cast (congrArg (fun t => definitions body Δ [] (equal (applied k (bindArgs δ xs)) t)) ?_)
    (definitions.unfold k (bindArgs δ xs))
  refine Eq.trans (congrArg (fun σ => bind σ _) ?_) (bind_comp _ δ _).symm
  exact funext fun s => funext fun v => argsToSub_bindArgs δ _ xs s v

/-- The two sides of a definition are read as the same term. -/
theorem definitions_readBy : (definitions body).ReadBy (unfolding body) equality decl := by
  intro D laws substitutive Γ ps j law hs _
  cases law with | unfold k xs => ?_
  refine cast (congrArg (fun t => D ⟨Γ, hs, tested (equal
    (instantiate (unfolding body) (applied k xs)) t)⟩) ?_) (Congruent.refl ⟨laws, substitutive⟩ hs _)
  refine Eq.trans ?_ (ContextualFamily.instantiate_bind (unfolding body) _ _).symm
  refine congrArg₂ (fun σ t => bind (S := ParameterTerms (CollectionSplices.extend cs) B) σ t) ?_
    (unfolding_kept body (body k)).symm
  exact funext fun s => funext fun v => ContextualFamily.argsToSub_instantiateArgs (unfolding body) _ xs s v
end NewNames

/-! ### They add nothing, and they can be unfolded -/

theorem Laws.instances_sup (E E' : Laws tests F) : (E ⊔ E').instances decl = E.instances decl ⊔ E'.instances decl := by
  funext ps q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hs, law | law⟩
    exacts [.inl ⟨hs, law⟩, .inr ⟨hs, law⟩]
  · rintro (⟨hs, law⟩ | ⟨hs, law⟩)
    exacts [⟨hs, .inl law⟩, ⟨hs, .inr law⟩]

section Definitions
variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {N : Type}
  {new : N → List (Ty H V) × Ty H V}
  (body : ∀ k, Term (ParameterTerms (CollectionSplices.extend cs) B) (new k).1 (new k).2)

/-- The lines of a library, in a frame with new names. -/
inductive KeptLines (new : N → List (Ty H V) × Ty H V) {rs : Schemes H Relation} (A : ClosedJudgment rs B → Prop) :
    ClosedJudgment rs (extended B new) → Prop
  | kept {j : ClosedJudgment rs B} : A j → KeptLines new A (j.instantiate (kept new))

/-- The inferences of equality and the definitions of the new names. -/
abbrev definedEquality : Laws (claims H) (extended B new) := equality ⊔ definitions body

theorem definedEquality_stable : (definedEquality body).Stable := fun δ _ _ law =>
  law.imp (equality_stable δ) (definitions_stable body δ)

theorem holds_definedEquality {D : Query (table decl (claims H)) (extended B new) → Prop} :
    ((definedEquality body).instances decl).Holds D ↔
      ((equality (cs := cs) (B := extended B new)).instances decl).Holds D ∧
        ((definitions body).instances decl).Holds D :=
  (Iff.of_eq (congrArg (Instances.Holds · D) (Laws.instances_sup _ _))).trans (Instances.holds_sup _ _ _)

theorem definedEquality_readBy : (definedEquality body).ReadBy (unfolding body) equality decl :=
  fun D laws substitutive _ _ _ law => law.elim (equality_readBy (unfolding body) D laws substitutive)
    (definitions_readBy body D laws substitutive)

theorem equality_readBy_kept : (equality (cs := cs) (B := B)).ReadBy (kept new) (definedEquality body) decl :=
  fun D laws => equality_readBy (kept new) D ((holds_definedEquality body).mp laws).1

variable [DecidableEq V] (L : Page cs decl (JudgmentsWithProofs.claims H))
  (C : GuardedPremises.Interpretation (extended B new)) (C' : GuardedPremises.Interpretation B)
  {A : ClosedJudgment (table decl (JudgmentsWithProofs.claims H)) B → Prop}

/-- An old line is read as itself. -/
theorem derivesWith_kept {j : ClosedJudgment (table decl (claims H)) (extended B new)} (line : KeptLines new A j) :
    DerivesWith L.logic B C' ((equality (cs := cs) (B := B)).instances decl ⊔ Lines A)
      ⟨[], [], j.instantiate (unfolding body)⟩ := by
  obtain ⟨line⟩ := line
  rename_i j
  exact (judgment_back _ _ (unfolding_name body) j).symm ▸ derivesWith_line L.logic C' line

/-- **Definitions add nothing.** Let each new name be defined by a term over the old names, with places for its
arguments. A sequent over the old names is derivable with the definitions exactly when it is derivable without them.
-/
theorem Page.definitions_with_arguments_add_nothing {q : Query (table decl (JudgmentsWithProofs.claims H)) B} :
    DerivesWith L.logic (extended B new) C ((definedEquality body).instances decl ⊔ Lines (KeptLines new A))
      (q.instantiate (kept new)) ↔
        DerivesWith L.logic B C' ((equality (cs := cs) (B := B)).instances decl ⊔ Lines A) q :=
  L.derivesWith_read_iff (unfolding body) (kept new) C C' (definedEquality_stable body) equality_stable
    (definedEquality_readBy body) (equality_readBy_kept body) (fun _ line => derivesWith_kept body L C' line)
    (fun _ line => derivesWith_line L.logic C (.kept line)) (sequent_back _ _ (unfolding_name body) q)

/-- Each name of the larger frame equals the term that it is read as. -/
theorem unfolding_same (n : (extended B new).Names) : DerivesWith L.logic (extended B new) C
    ((definedEquality body).instances decl ⊔ Lines (KeptLines new A)) ⟨((extended B new).arity n).1, [],
      tested (equal (generator (extended B new).arity n) (instantiate (kept new) (unfolding body n)))⟩ := by
  intro D _ further
  obtain ⟨equations, unfolds⟩ := (holds_definedEquality body).mp ((Instances.holds_sup _ _ _).mp further).1
  cases n with
  | inl n =>
    refine cast (congrArg (fun t => D ⟨(B.arity n).1, [], tested (equal (kept new n) t)⟩) ?_)
      (Laws.instances.apply equations (.refl (kept new n)) [] fun _ none => (List.not_mem_nil none).elim)
    exact (instantiate_generator (kept new) n).symm
  | inr k =>
    refine cast (congrArg (fun t => D ⟨(new k).1, [], tested (equal (generator (extended B new).arity (.inr k)) t)⟩) ?_)
      (Laws.instances.apply unfolds (.unfold k (ContextualFamily.selfArgs _)) [] fun _ none =>
        (List.not_mem_nil none).elim)
    refine Eq.trans (congrArg (fun σ => bind σ _) ?_) (bind_id _)
    exact funext fun s => funext fun v => ContextualFamily.argsToSub_selfArgs _ s v

/-- **Definitions can be unfolded.** A sequent that mentions the new names is derivable with the definitions exactly
when it is derivable after every new name has been replaced by its definition, if its judgments have forms that
respect equality. -/
theorem Page.definitions_with_arguments_unfold {q : Query (table decl (JudgmentsWithProofs.claims H)) (extended B new)}
    (respects : ∀ j ∈ q.conclusion :: q.hypotheses, RespectsEquality (DerivesWith L.logic (extended B new) C
      ((definedEquality body).instances decl ⊔ Lines (KeptLines new A))) j) :
    DerivesWith L.logic (extended B new) C ((definedEquality body).instances decl ⊔ Lines (KeptLines new A)) q ↔
      DerivesWith L.logic B C' ((equality (cs := cs) (B := B)).instances decl ⊔ Lines A)
        (q.instantiate (unfolding body)) :=
  L.derivesWith_unfolded_iff (unfolding body) (kept new) C C' (definedEquality_stable body) equality_stable
    (definedEquality_readBy body) (equality_readBy_kept body) (fun h => ((holds_definedEquality body).mp h).1)
    (fun _ line => derivesWith_kept body L C' line) (fun _ line => derivesWith_line L.logic C (.kept line))
    (unfolding_same body L C) respects
end Definitions

/-! ### A definition without arguments is a line -/

section ClosedLines
variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {N : Type} {sort : N → Ty H V}
  (body : ∀ k, Term (ParameterTerms (CollectionSplices.extend cs) B) [] (sort k))
  (A : ClosedJudgment (table decl (JudgmentsWithProofs.claims H)) B → Prop)

/-- **A library with definitions**: the lines of `A`, and for each new name `k` the line `k == t`, where `t` is its
definition. -/
inductive WithDefinitions : ClosedJudgment (table decl (claims H)) (extended B fun k => ([], sort k)) → Prop
  | kept {j : ClosedJudgment (table decl (claims H)) B} : A j → WithDefinitions (j.instantiate (kept _))
  | definition (k : N) : WithDefinitions (tested (equal (applied k .nil) (instantiate (kept _) (body k))))

theorem definition_everywhere (Γ : List (Ty H V)) (k : N) :
    everywhere Γ (tested (decl := decl) (equal (applied (new := fun k => ([], sort k)) k .nil)
        (instantiate (kept fun k => ([], sort k)) (body k)))) =
      tested (equal (applied (new := fun k => ([], sort k)) k .nil)
        (bind (argsToSub .nil) (instantiate (kept fun k => ([], sort k)) (body k)))) :=
  (moved_closed (GuardedPremises.empty _) _).symm.trans (congrArg (fun σ => tested (decl := decl)
    (equal (applied (new := fun k => ([], sort k)) k .nil) (bind σ _))) (funext fun _ => funext fun v => nomatch v))

/-- The definitions of new names without arguments are these lines. -/
theorem definedEquality_lines : (definedEquality (new := fun k => ([], sort k)) body).instances decl ⊔
      Lines (KeptLines (fun k => ([], sort k)) A) =
    (equality (cs := cs) (B := extended B fun k => ([], sort k))).instances decl ⊔ Lines (WithDefinitions body A) := by
  rw [Laws.instances_sup]
  funext ps q
  refine propext ⟨?_, ?_⟩
  · rintro ((law | ⟨hs, ⟨k, xs⟩⟩) | ⟨hs, ⟨line⟩⟩)
    · exact .inl law
    · obtain ⟨⟩ := xs
      exact .inr (definition_everywhere body _ k ▸ .line hs (.definition k))
    · exact .inr (.line hs (.kept line))
  · rintro (law | ⟨hs, line | k⟩)
    · exact .inl (.inl law)
    · exact .inr (.line hs (.kept line))
    · exact .inl (.inr (definition_everywhere body _ k ▸ ⟨hs, definitions.unfold k .nil⟩))

variable [DecidableEq V] (L : Page cs decl (JudgmentsWithProofs.claims H))
  (C : GuardedPremises.Interpretation (extended B fun k => ([], sort k))) (C' : GuardedPremises.Interpretation B)

/-- **A library of definitions adds nothing.** What can be derived with the lines `k == t` about the old names can be
derived without them. -/
theorem Page.definitions_add_nothing {q : Query (table decl (JudgmentsWithProofs.claims H)) B} :
    DerivesWith L.logic (extended B fun k => ([], sort k)) C
        (equality.instances decl ⊔ Lines (WithDefinitions body A)) (q.instantiate (kept fun k => ([], sort k))) ↔
      DerivesWith L.logic B C' (equality.instances decl ⊔ Lines A) q := by
  rw [← definedEquality_lines]
  exact L.definitions_with_arguments_add_nothing body C C'

/-- **Definitions can be unfolded.** A sequent that mentions the new names is derivable with the lines `k == t`
exactly when it is derivable after every `k` has been replaced by `t`, if its judgments have forms that respect
equality. -/
theorem Page.definitions_unfold
    {q : Query (table decl (JudgmentsWithProofs.claims H)) (extended B fun k => ([], sort k))}
    (respects : ∀ j ∈ q.conclusion :: q.hypotheses, RespectsEquality (DerivesWith L.logic
      (extended B fun k => ([], sort k)) C (equality.instances decl ⊔ Lines (WithDefinitions body A))) j) :
    DerivesWith L.logic (extended B fun k => ([], sort k)) C
        (equality.instances decl ⊔ Lines (WithDefinitions body A)) q ↔
      DerivesWith L.logic B C' (equality.instances decl ⊔ Lines A) (q.instantiate (unfolding body)) := by
  rw [← definedEquality_lines] at respects ⊢
  exact L.definitions_with_arguments_unfold body C C' respects
end ClosedLines

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
