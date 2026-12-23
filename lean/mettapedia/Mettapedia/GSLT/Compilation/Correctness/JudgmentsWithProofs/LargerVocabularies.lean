module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SequentTranslations
public import Mettapedia.GSLT.Compilation.Correctness.FamilyImports

/-!
# A page in a larger vocabulary

`Page.along f` is the page `L` with its sorts and operations read in a larger vocabulary, given by an inclusion `f`.
Its inferences are the same. Only the sorts and the terms that a caller can supply are more.

`into` translates every judgment of `L` into a judgment of the larger page, and `carries_into` says that every
inference of `L` becomes an inference there. So everything that `L` derives, the larger page derives.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Operations and skeletons -/

namespace Mettapedia.GSLT.LanguageDef.Parametric.Inclusion

variable {H K : Sorts} {V W : Type} {h : Extends H K} {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h cs ds)

/-- The sort parameters of an operation can be chosen before or after it is read in the larger vocabulary. -/
theorem operator_change (τ : V → Ty H W) (o : Constructor.Operator cs V) :
    f.operator (o.change τ) = (f.operator o).change (Ty.weaken h ∘ τ) := by
  cases o with
  | declared o => exact congrArg Constructor.Operator.declared (f.occurrence_subst o τ)
  | _ => simp only [operator, Constructor.Operator.change, Ty.weaken_subst]

end Mettapedia.GSLT.LanguageDef.Parametric.Inclusion

namespace Mettapedia.OSLF.Binding.ContextualFamily.CommonABT

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapFieldHeads mapFieldHeads_comp)
open Mettapedia.OSLF.Binding.CommonABT (lowerArgs lowerArgs_mapArgs index changeHead)

/-- **A map of signatures changes the operations of a scheme and leaves its unknowns.** -/
theorem skeletonArgs_mapArgs {S T : Signature} {V : Type} (F : SigMor S T) (d : V → MetaArity S) {Γ : Ctx S} {Δ : Ctx T}
    (ν : VarMap F.sortMap Γ Δ)
    (places : ∀ s (x : Var Γ s), index (S := ContextualFamily.signature T (F.toDerived.mapDeclaration d)) (ν s x) =
      index (S := ContextualFamily.signature S d) x)
    {as : List (MetaArity S)} (xs : Args (ContextualFamily.signature S d) as Γ) :
    skeletonArgs (S := T) (d := F.toDerived.mapDeclaration d) (mapArgs (F.withFamily d) ν xs) =
      mapFieldHeads (Sum.map (changeHead F) id) (skeletonArgs xs) := by
  unfold skeletonArgs
  rw [lowerArgs_mapArgs (F.withFamily d) ν places xs, mapFieldHeads_comp, split_change, ← mapFieldHeads_comp]

theorem skeletonArgs_cast {S : Signature} {V : Type} {d : V → MetaArity S} {Γ : Ctx S} {as bs : List (MetaArity S)}
    (same : as = bs) (xs : Args (ContextualFamily.signature S d) as Γ) :
    skeletonArgs (castArgsArity (T := ContextualFamily.signature S d) same xs) = skeletonArgs xs := by
  subst same
  rfl

end Mettapedia.OSLF.Binding.ContextualFamily.CommonABT

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fillFields fillFields_mapHeads)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower index changeHead exists_context Head Trees)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (skeletonArgs skeletonArgs_mapArgs skeletonArgs_cast)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open FamilyImports (RelationMap)
open SuppliedJudgments
open RecordedProofs (Instance treeAt value chosen)
open FamilyFormation (Instances DerivesWith)

variable {H K : Sorts} {h : Extends H K} {U V : Type}

/-! ## Judgments in a larger vocabulary -/

section Judgments
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} (f : Inclusion h cs ds)
  {rs : Schemes H Relation} {ts : Schemes K Relation} (g : RelationMap h rs ts)

/-- The unknowns of a frame, with their sorts read in the larger vocabulary. -/
abbrev movedFrame (A : Frame (Constructor.signature cs U)) : Frame (Constructor.signature ds U) :=
  ⟨A.Names, (f.morphism U).toDerived.mapDeclaration A.arity⟩

/-- The binders of a premise keep their places. -/
abbrev below (h : Extends H K) (bs : List (Ty H U)) :
    VarMap (Ty.weaken h) (bs ++ []) (bs.map (Ty.weaken h) ++ []) :=
  liftVarMap (Ty.weaken h) (fun _ (x : Var [] _) => nomatch x) bs

theorem index_below {A : Frame (Constructor.signature cs U)} : ∀ (bs : List (Ty H U)) (s : Ty H U) (x : Var (bs ++ []) s),
    index (S := ParameterTerms ds (movedFrame f A)) (below h bs s x) = index (S := ParameterTerms cs A) x
  | [], _, x => nomatch x
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ x => congrArg Nat.succ (index_below (A := A) bs s x)

variable {A : Frame (Constructor.signature cs U)}

/-- **A judgment of a premise, read in the larger vocabulary.** -/
def carried (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    JudgmentAt (arities ds ts U) (movedFrame f A) (bs.map (Ty.weaken h) ++ []) :=
  ⟨g.occurrence j.head, castArgsArity (T := ParameterTerms ds (movedFrame f A)) (g.arity j.head).symm
    (mapArgs ((f.morphism U).withFamily A.arity) (below h bs) j.arguments)⟩

theorem skeleton_carried (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    skeletonArgs (carried f g bs j).arguments =
      Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapFieldHeads (Sum.map (changeHead (f.morphism U)) id)
        (skeletonArgs j.arguments) :=
  (skeletonArgs_cast _ _).trans (skeletonArgs_mapArgs (f.morphism U) A.arity (below h bs)
    (fun s x => index_below f (A := A) bs s x) j.arguments)

/-! ## The values of the unknowns -/

/-- Two ways around a square of sorts give the same arity. -/
theorem moved_arity {A B C D : Type} (into : A → B) (first : A → C) (after : C → D) (second : B → D)
    (square : ∀ a, second (into a) = after (first a)) (a : List A × A) :
    mapArity second (mapArity into a) = mapArity after (mapArity first a) := by
  refine Prod.ext (List.map_map.trans (Eq.trans ?_ List.map_map.symm)) (square a.2)
  exact List.map_congr_left fun s _ => square s

/-- Values can be translated one by one. -/
theorem exists_values {S T : Signature} {N M M' : Type} {d : N → MetaArity S} {d' : N → MetaArity T}
    {e : M → MetaArity S} {e' : M' → MetaArity T}
    (φ : Translation (ContextualFamily.signature S e) (ContextualFamily.signature T e'))
    (sorts : ∀ n, d' n = mapArity φ.sort (d n)) {Γ : Ctx S} (θ : OpenAssignment d e Γ) :
    ∃ θ' : OpenAssignment (S := T) d' e' (Γ.map φ.sort), ∀ n, lower (θ' n) = φ.tree (lower (θ n)) := by
  have each (n : N) : ∃ t : Term (ContextualFamily.signature T e') ((d' n).1 ++ Γ.map φ.sort) (d' n).2,
      lower t = φ.tree (lower (θ n)) := by
    rw [sorts n]
    obtain ⟨t, same⟩ := φ.typed (θ n)
    obtain ⟨t', same'⟩ := exists_context (List.map_append (f := φ.sort) (l₁ := (d n).1) (l₂ := Γ)) t
    exact ⟨t', same'.trans same⟩
  exact ⟨fun n => (each n).choose, fun n => (each n).choose_spec⟩

/-! ## The instances of a judgment in the larger vocabulary -/

variable {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature ds V)} {Ω : List (Ty H V)}
  {Ω' : List (Ty K V)}

/-- From the small to the large vocabulary. -/
theorem treeAt_into (φ : Along rs ts B B') (I : Instance rs A B Ω) (I' : Instance ts (movedFrame f A) B' Ω')
    (heads : ∀ o : Occurrence rs U, (g.occurrence o).subst I'.1 = φ.form (o.subst I.1))
    (operations : ∀ p fields, φ.terms.tree (.node (chosen B I.1 p) fields) =
      .node (chosen B' I'.1 (changeHead (f.morphism U) p)) (Fields.map φ.terms.tree fields))
    (values : ∀ n : A.Names, value I' n = φ.terms.tree (value I n)) (n : Nat) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    treeAt I' n (carried f g bs j) = φ.judgment (treeAt I n j) := by
  refine Prod.ext (heads j.head) ?_
  change fillFields (chosen B' I'.1) (value I') n (skeletonArgs (carried f g bs j).arguments) =
    Fields.map φ.terms.tree (fillFields (chosen B I.1) (value I) n (skeletonArgs j.arguments))
  rw [skeleton_carried, fillFields_mapHeads, φ.terms.map_fillFields
    (operation' := chosen B' I'.1 ∘ changeHead (f.morphism U)) operations]
  exact congrArg (fun v => fillFields _ v n _) (funext values)

/-- From the large to the small vocabulary. -/
theorem treeAt_back (φ : Along ts rs B' B) (I' : Instance ts (movedFrame f A) B' Ω') (I : Instance rs A B Ω)
    (heads : ∀ o : Occurrence rs U, o.subst I.1 = φ.form ((g.occurrence o).subst I'.1))
    (operations : ∀ p fields, φ.terms.tree (.node (chosen B' I'.1 (changeHead (f.morphism U) p)) fields) =
      .node (chosen B I.1 p) (Fields.map φ.terms.tree fields))
    (values : ∀ n : A.Names, value I n = φ.terms.tree (value I' n)) (n : Nat) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    treeAt I n j = φ.judgment (treeAt I' n (carried f g bs j)) := by
  refine Prod.ext (heads j.head) ?_
  change fillFields (chosen B I.1) (value I) n (skeletonArgs j.arguments) =
    Fields.map φ.terms.tree (fillFields (chosen B' I'.1) (value I') n (skeletonArgs (carried f g bs j).arguments))
  rw [skeleton_carried, fillFields_mapHeads, φ.terms.map_fillFields
    (operation := chosen B' I'.1 ∘ changeHead (f.morphism U)) (operation' := chosen B I.1) operations]
  exact congrArg (fun v => fillFields _ v n _) (funext values)
end Judgments

/-! ## Pages in a larger vocabulary -/

/-- The same declarations of judgments, over more sorts. -/
abbrev weakened (h : Extends H K) (rs : Schemes H Relation) : Schemes K Relation where
  Site := rs.Site
  entry i := (rs.entry i).weaken h Relation.map

/-- Every declaration keeps its place. -/
abbrev same (h : Extends H K) (rs : Schemes H Relation) : RelationMap h rs (weakened h rs) :=
  ⟨id, fun _ _ e => e, fun _ => rfl⟩

/-- The same for judgments that are proved together with tests. -/
abbrev both (h : Extends H K) (decl tests : Schemes H Relation) :
    RelationMap h (table decl tests) (table (weakened h decl) (weakened h tests)) :=
  ⟨id, fun _ _ e => e, by rintro (_ | _) <;> rfl⟩

section Pages
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) {decl tests : Schemes H Relation}

section Claims
variable {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}

/-- What an inference asks, read in the larger vocabulary. -/
def Claim.along {T : Schemes H Relation} (a : Claim (CollectionSplices.extend cs) (table decl tests) T A) :
    Claim (CollectionSplices.extend ds) (table (weakened h decl) (weakened h tests)) (weakened h T) (movedFrame f A) :=
  ⟨a.binders.map (Ty.weaken h), a.hypotheses.map (carried f (both h decl tests) a.binders),
    carried f (same h T) a.binders a.judgment⟩
end Claims

/-- **The page in the larger vocabulary.** -/
def Page.along (L : Page cs decl tests) : Page ds (weakened h decl) (weakened h tests) where
  Site := L.Site
  Parameters := L.Parameters
  frame s := movedFrame f (L.frame s)
  asks s := (L.asks s).map (Claim.along f)
  checks s := (L.checks s).map (Claim.along f)
  conclusion s := carried f (both h decl tests) [] (L.conclusion s)

/-- What a premise of the larger page asks at an instance, if judgments are translated along the inference. -/
theorem asks_along {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    {B' : Frame (Constructor.signature (CollectionSplices.extend ds) V)} {Ω : List (Ty H V)} {Ω' : List (Ty K V)}
    (φ : Along (table decl tests) (table (weakened h decl) (weakened h tests)) B B')
    {I : Instance (table decl tests) A B Ω}
    {I' : Instance (table (weakened h decl) (weakened h tests)) (movedFrame f A) B' Ω'}
    (sorts : ∀ s : Ty H U, (s.weaken h).subst I'.1 = φ.terms.sort (s.subst I.1))
    (trees : ∀ n bs (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A (bs ++ [])),
      treeAt I' n (carried f (both h decl tests) bs j) = φ.judgment (treeAt I n j))
    (bs : List (Ty H U)) (hs : List (JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A (bs ++ [])))
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A (bs ++ [])) :
    φ.Asks I I' ⟨bs, hs, j⟩
      ⟨bs.map (Ty.weaken h), hs.map (carried f (both h decl tests) bs), carried f (both h decl tests) bs j⟩ where
  binders := by
    refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
    exact List.map_congr_left fun s _ => sorts s
  hypotheses := by
    refine List.map_map.trans (List.map_congr_left fun k _ => ?_)
    change treeAt I' (bs.map (Ty.weaken h)).length _ = φ.judgment (treeAt I bs.length k)
    rw [List.length_map]
    exact trees _ _ _
  judgment := by
    change treeAt I' (bs.map (Ty.weaken h)).length _ = φ.judgment (treeAt I bs.length j)
    rw [List.length_map]
    exact trees _ _ _

/-! ## Into the larger vocabulary -/

section Into
variable (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

/-- **Every judgment is a judgment of the larger vocabulary.** -/
def into (decl tests : Schemes H Relation) :
    Along (table decl tests) (table (weakened h decl) (weakened h tests)) B (movedFrame f B) where
  terms := Translation.strict ((f.morphism V).withFamily B.arity)
  form := (both h decl tests).occurrence
  arity := (both h decl tests).arity

/-- An operation at chosen sorts, read in the larger vocabulary. -/
theorem changeHead_chosen (σ : U → Ty H V) (p : Head (Constructor.signature (CollectionSplices.extend cs) U)) :
    changeHead ((f.morphism V).withFamily B.arity) (chosen B σ p) =
      chosen (movedFrame f B) (Ty.weaken h ∘ σ) (changeHead (f.morphism U) p) := by
  obtain ⟨_, o, rfl⟩ := p
  have packed : ∀ (o' : Constructor.Operator (CollectionSplices.extend ds) V) (t : Ty K V) (e : o'.result = t),
      (⟨t, .inl ⟨o', e⟩⟩ : Head (ParameterTerms (CollectionSplices.extend ds) (movedFrame f B))) =
        ⟨o'.result, .inl ⟨o', rfl⟩⟩ := by
    rintro o' _ rfl
    rfl
  refine (packed (f.operator (o.change σ)) _ _).trans (Eq.trans ?_
    (packed ((f.operator o).change (Ty.weaken h ∘ σ)) _ _).symm)
  rw [f.operator_change]

/-- **Every inference of a page is an inference of the larger page.** -/
theorem carries_into (L : Page cs decl tests) : (into f B decl tests).Carries L (L.along f) := by
  intro s Ω σ θ
  obtain ⟨θ', values⟩ := exists_values (into f B decl tests).terms
    (d := ((SortInstantiation.change (CollectionSplices.extend cs) (table decl tests) σ).frame (L.frame s)).arity)
    (d' := ((SortInstantiation.change (CollectionSplices.extend ds) (table (weakened h decl) (weakened h tests))
      (Ty.weaken h ∘ σ)).frame (movedFrame f (L.frame s))).arity)
    (fun n => moved_arity (Ty.weaken h) (Ty.subst σ) (Ty.weaken h) (Ty.subst (Ty.weaken h ∘ σ))
      (fun t => (Ty.weaken_subst h σ t).symm) ((L.frame s).arity n)) θ
  have trees := treeAt_into f (both h decl tests) (into f B decl tests) ⟨σ, θ⟩ ⟨Ty.weaken h ∘ σ, θ'⟩
    (fun o => ((both h decl tests).occurrence_subst o σ).symm)
    (fun p fields => (Translation.strict_node _ _ _).trans
      (congrArg (fun p => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node p _) (changeHead_chosen f B σ p)))
    values
  have asks := asks_along f (into f B decl tests) (I := ⟨σ, θ⟩) (I' := ⟨Ty.weaken h ∘ σ, θ'⟩)
    (fun t => (Ty.weaken_subst h σ t).symm) trees
  refine ⟨s, Ty.weaken h ∘ σ, θ', trees 0 [] _, fun a' mem => ?_, fun c' mem => ?_⟩
  · obtain ⟨a, present, rfl⟩ := List.mem_map.mp mem
    exact ⟨a, present, asks a.binders a.hypotheses (plain a.judgment)⟩
  · obtain ⟨c, present, rfl⟩ := List.mem_map.mp mem
    exact ⟨c, present, asks c.binders c.hypotheses (tested c.judgment)⟩
end Into
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
