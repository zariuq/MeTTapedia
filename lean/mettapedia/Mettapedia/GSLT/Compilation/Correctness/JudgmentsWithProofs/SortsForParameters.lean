module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ValuesForUnknowns
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LargerVocabularies
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TranslatedLaws

/-!
# Sorts for the parameters of a derivation

A derivation whose sorts mention parameters stays a derivation when these parameters get sorts
(`Page.derivesWith_withSorts`). The premises that it uses as inferences get the same sorts.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Operations at sorts -/

namespace Mettapedia.GSLT.LanguageDef.Parametric.Constructor.Operator

variable {H : Sorts} {U V W : Type} {cs : Schemes H Constructor}

/-- Sorts for the parameters of an operation can be chosen in two steps. -/
theorem change_comp (σ : U → Ty H V) (τ : V → Ty H W) (o : Operator cs U) :
    (o.change σ).change τ = o.change fun u => (σ u).subst τ := by
  cases o with
  | declared o => exact congrArg declared (Occurrence.subst_comp σ τ o)
  | _ => simp only [change, Ty.subst_comp]

end Mettapedia.GSLT.LanguageDef.Parametric.Constructor.Operator

/-! ## Substitutions as assignments of trees -/

namespace Mettapedia.OSLF.Binding.CommonABT

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (substituteFields)

variable {S T : Signature}

/-- The trees that a substitution gives to the positions of its variables. -/
def assigned {Γ : Ctx S} : ∀ {Ξ : Ctx S}, Sub S Ξ Γ → Nat → Trees S
  | [], _, i => .idx i
  | _ :: _, δ, 0 => lower (δ _ .zero)
  | _ :: _, δ, i + 1 => assigned (fun s x => δ s (.succ x)) i

theorem lower_assigned {Γ : Ctx S} : ∀ {Ξ : Ctx S} (δ : Sub S Ξ Γ) (s : S.Srt) (x : Var Ξ s),
    lower (δ s x) = assigned δ (index x)
  | _ :: _, _, _, .zero => rfl
  | _ :: _, δ, _, .succ x => lower_assigned (fun s x => δ s (.succ x)) _ x

/-- A substitution in arguments, as a substitution in trees. -/
theorem lowerArgs_bind {Γ Ξ : Ctx S} (δ : Sub S Ξ Γ) {as : List (MetaArity S)} (xs : Args S as Ξ) :
    lowerArgs (bindArgs δ xs) = substituteFields (assigned δ) (lowerArgs xs) := by
  have moved := lowerSortedArgs_bindArgs δ (fun _ i => SignatureIndexedABT.SingleSort.encode (assigned δ i))
    (fun s x => congrArg SignatureIndexedABT.SingleSort.encode (lower_assigned δ s x)) xs
  exact (SignatureIndexedABT.SingleSort.decode_encodeFields _).symm.trans
    (congrArg SignatureIndexedABT.SingleSort.decodeFields moved)

/-- **A substitution can be translated.** -/
theorem Translation.exists_assigned (φ : Translation S T) {Γ : Ctx S} : ∀ {Ξ : Ctx S} (δ : Sub S Ξ Γ),
    ∃ δ' : Sub T (Ξ.map φ.sort) (Γ.map φ.sort), assigned δ' = fun i => φ.tree (assigned δ i)
  | [], _ => ⟨(fun _ x => nomatch x), funext fun i => (φ.tree_idx i).symm⟩
  | b :: Ξ, δ => by
      obtain ⟨t, first⟩ := φ.typed (δ b .zero)
      obtain ⟨δ', others⟩ := φ.exists_assigned (fun s x => δ s (.succ x))
      refine ⟨(fun s x => match s, x with
        | _, .zero => t
        | _, .succ x => δ' _ x), funext fun i => ?_⟩
      cases i with
      | zero => exact first
      | succ i => exact congrFun others i

end Mettapedia.OSLF.Binding.CommonABT

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation Head lower lowerArgs lowerArgs_cast lowerArgs_mapArgs index
  index_mapVar changeHead assigned lowerArgs_bind)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (skeletonArgs)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (substituteFields)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change under atContext strictAt under_strict atContext_strict)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (Tree Instance tree tree_injective treeAt value chosen)
open FamilyFormation (Instances DerivesWith)

variable {H K : Sorts} {U V W : Type}

/-! ## Premises that are used as inferences -/

section Premises
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation} {ts : Schemes K Relation}
  {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature ds W)} (φ : Along rs ts B B')

namespace Along

/-- Values for the variables of a judgment can be translated. -/
theorem exists_moved {Ξ Γ : List (Ty H V)} {Ξ' : List (Ty K W)} (scope : Ξ' = Ξ.map φ.terms.sort) (δ : Local B Ξ Γ) :
    ∃ δ' : Local B' Ξ' (Γ.map φ.terms.sort), ∀ {j : JudgmentAt (arities cs rs V) B Ξ}
      {j' : JudgmentAt (arities ds ts W) B' Ξ'}, tree j' = φ.judgment (tree j) →
        tree (moved δ' j') = φ.judgment (tree (moved δ j)) := by
  subst scope
  obtain ⟨δ', same⟩ := φ.terms.exists_assigned δ
  refine ⟨δ', fun {j j'} equal => Prod.ext (show j'.head = φ.form j.head from congrArg Prod.fst equal) ?_⟩
  change lowerArgs (bindArgs δ' j'.arguments) = Fields.map φ.terms.tree (lowerArgs (bindArgs δ j.arguments))
  rw [lowerArgs_bind, lowerArgs_bind, φ.terms.map_substituteFields, same]
  exact congrArg (substituteFields _) (congrArg Prod.snd equal)

/-- **`p'` is the translation of the premise `p`.** -/
structure Premise (p : HypotheticalPremise (arities cs rs V) B []) (p' : HypotheticalPremise (arities ds ts W) B' []) :
    Prop where
  binders : p'.binders = p.binders.map φ.terms.sort
  hypotheses : p'.hypotheses.map tree = p.hypotheses.map fun h => φ.judgment (tree h)
  judgment : tree p'.judgment = φ.judgment (tree p.judgment)

/-- **Premises that are used as inferences can be translated.** -/
theorem citing_pulled {P : HypotheticalPremise (arities cs rs V) B [] → Prop}
    {P' : HypotheticalPremise (arities ds ts W) B' [] → Prop} (all : ∀ p, P p → ∃ p', P' p' ∧ φ.Premise p p')
    (D : Query ts B' → Prop) (holds : (Citing P').Holds D) : (Citing P).Holds fun q => ∀ q', φ.Image q q' → D q' := by
  rintro _ _ @⟨p, mem, Γ, δ, hs⟩ known ⟨Γ', hs', k⟩ ⟨scope, hypotheses, conclusion⟩
  dsimp only at scope hypotheses conclusion
  subst scope
  obtain ⟨⟨bs', asked, judged⟩, mem', binders, hyps, same⟩ := all p mem
  dsimp only at binders hyps same
  subst binders
  obtain ⟨δ', moves⟩ := φ.exists_moved (Ξ' := p.binders.map φ.terms.sort ++ [])
    (List.map_append (f := φ.terms.sort) (l₁ := p.binders) (l₂ := [])).symm δ
  obtain rfl := tree_injective (conclusion.trans (moves same).symm)
  refine holds _ _ (.use mem' δ' hs') fun q inside => ?_
  obtain ⟨h', there, rfl⟩ := List.mem_map.mp inside
  have found : tree h' ∈ p.hypotheses.map fun h => φ.judgment (tree h) := hyps ▸ List.mem_map_of_mem there
  obtain ⟨h, present, equal⟩ := List.mem_map.mp found
  exact known _ (List.mem_map_of_mem present) _ ⟨rfl, hypotheses, moves equal.symm⟩
end Along
end Premises

/-! ## Sorts for the parameters of the caller -/

section Sorts
variable {cs : Schemes H Constructor} (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V))
  (τ : V → Ty H W)

/-- **Judgments with sorts for the parameters of the caller.** The names of its frame stay. -/
def withSorts : Along rs rs B ((change cs rs τ).frame B) where
  terms := Translation.strict ((Constructor.change cs τ).withFamily B.arity)
  form := Occurrence.subst τ
  arity := Occurrence.arity_subst Relation.fields τ

/-- An operation at chosen sorts, when the parameters in these sorts get sorts. -/
theorem changeHead_withSorts (σ : U → Ty H V) (p : Head (Constructor.signature cs U)) :
    changeHead ((Constructor.change cs τ).withFamily B.arity) (chosen B σ p) =
      chosen ((change cs rs τ).frame B) (fun u => (σ u).subst τ) p := by
  obtain ⟨_, o, rfl⟩ := p
  have packed : ∀ (o' : Constructor.Operator cs W) (t : Ty H W) (e : o'.result = t),
      (⟨t, .inl ⟨o', e⟩⟩ : Head (ParameterTerms cs ((change cs rs τ).frame B))) = ⟨o'.result, .inl ⟨o', rfl⟩⟩ := by
    rintro o' _ rfl
    rfl
  refine (packed ((o.change σ).change τ) _ _).trans (Eq.trans ?_
    (packed (o.change fun u => (σ u).subst τ) _ _).symm)
  rw [Constructor.Operator.change_comp]

/-- An instance of a judgment, when the parameters of the caller get sorts. -/
theorem treeAt_withSorts {A : Frame (Constructor.signature cs U)} {Ω : List (Ty H V)} {Ω' : List (Ty H W)}
    {σ : U → Ty H V} {θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω}
    {θ' : OpenAssignment ((change cs rs fun u => (σ u).subst τ).frame A).arity ((change cs rs τ).frame B).arity Ω'}
    (values : ∀ n, value (rs := rs) (A := A) (B := (change cs rs τ).frame B) ⟨fun u => (σ u).subst τ, θ'⟩ n =
      (withSorts rs B τ).terms.tree (value (rs := rs) (A := A) (B := B) ⟨σ, θ⟩ n)) (n : Nat) {Ξ : List (Ty H U)}
    (j : JudgmentAt (arities cs rs U) A Ξ) :
    treeAt (rs := rs) (B := (change cs rs τ).frame B) ⟨fun u => (σ u).subst τ, θ'⟩ n j =
      (withSorts rs B τ).judgment (treeAt (rs := rs) (B := B) ⟨σ, θ⟩ n j) := by
  refine Prod.ext (Occurrence.subst_comp σ τ j.head).symm ?_
  refine Eq.trans ?_ ((withSorts rs B τ).terms.map_fillFields
    (operation' := chosen ((change cs rs τ).frame B) fun u => (σ u).subst τ)
    (fun p fields => (Translation.strict_node _ _ _).trans
      (congrArg (fun p => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node p _)
        (changeHead_withSorts rs B τ σ p))) _ n (skeletonArgs j.arguments)).symm
  exact congrArg (fun v => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme.fillFields _ v n _) (funext values)

/-- A premise at sorts is its translation. -/
theorem premise_under (p : HypotheticalPremise (arities cs rs V) B []) : (withSorts rs B τ).Premise p (under τ p) := by
  have strict {Γ : List (Ty H V)} (j : JudgmentAt (arities cs rs V) B Γ) :
      tree (strictAt τ j) = (withSorts rs B τ).judgment (tree j) := by
    refine Prod.ext rfl ((lowerArgs_cast (S := ParameterTerms cs ((change cs rs τ).frame B)) _ _).trans ?_)
    refine (lowerArgs_mapArgs ((Constructor.change cs τ).withFamily B.arity) (mapVar (Ty.subst τ)) (fun s x =>
      index_mapVar (A := ParameterTerms cs ((change cs rs τ).frame B)) (Ty.subst τ) s x) j.arguments).trans ?_
    exact Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapFieldHeads_eq _ _
  have cast {Γ Γ' : List (Ty H W)} (same : Γ = Γ') (j : JudgmentAt (arities cs rs W) ((change cs rs τ).frame B) Γ) :
      tree (same ▸ j) = tree j := by
    subst same
    rfl
  rw [under_strict]
  refine ⟨rfl, ?_, (cast _ _).trans (strict _)⟩
  exact List.map_map.trans (List.map_congr_left fun h _ => (cast _ _).trans (strict h))
end Sorts

/-! ## Pages -/

section Pages
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) (τ : V → Ty H W)

/-- **An instance of an inference stays one when the parameters in it get sorts.** -/
theorem carries_withSorts (L : Page cs decl tests) : (withSorts (table decl tests) B τ).Carries L L := by
  intro s Ω σ θ
  obtain ⟨θ', values⟩ := exists_values (withSorts (table decl tests) B τ).terms
    (d := ((change (CollectionSplices.extend cs) (table decl tests) σ).frame (L.frame s)).arity)
    (d' := ((change (CollectionSplices.extend cs) (table decl tests) fun u => (σ u).subst τ).frame (L.frame s)).arity)
    (fun n => (congrArg (fun f => mapArity f ((L.frame s).arity n)) (funext fun t => (Ty.subst_comp σ τ t).symm)).trans
      (mapArity_comp (Ty.subst σ) (Ty.subst τ) ((L.frame s).arity n)).symm) θ
  have trees (n : Nat) {Ξ : List (Ty H (L.Parameters s))} (j) :=
    treeAt_withSorts (table decl tests) B τ (A := L.frame s) (σ := σ) (θ := θ) (θ' := θ') values n (Ξ := Ξ) j
  have asks (p : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) _) (L.frame s) []) :
      (withSorts (table decl tests) B τ).Asks ⟨σ, θ⟩ ⟨fun u => (σ u).subst τ, θ'⟩ p p :=
    ⟨(List.map_congr_left fun t _ => (Ty.subst_comp σ τ t).symm).trans
      (List.map_map (g := Ty.subst τ) (f := Ty.subst σ) (l := p.binders)).symm,
      List.map_congr_left fun h _ => trees _ h, trees _ _⟩
  exact ⟨s, _, θ', trees 0 _, fun a mem => ⟨a, mem, asks _⟩, fun c mem => ⟨c, mem, asks _⟩⟩

/-- **A derivation is one at all sorts for its parameters.** -/
theorem Page.derivesWith_withSorts [DecidableEq V] [DecidableEq W] (L : Page cs decl tests)
    {C : GuardedPremises.Interpretation B}
    {C' : GuardedPremises.Interpretation ((change (CollectionSplices.extend cs) (table decl tests) τ).frame B)}
    {E : Laws tests B} {E' : Laws tests ((change (CollectionSplices.extend cs) (table decl tests) τ).frame B)}
    (laws : (withSorts (table decl tests) B τ).CarriesLaws E E')
    {P : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) V) B [] → Prop}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B []}
    (derived : DerivesWith L.logic B C (E.instances decl ⊔ Citing P) ⟨[], [], j⟩) :
    DerivesWith L.logic _ C' (E'.instances decl ⊔ Citing fun p' => ∃ p, P p ∧ under τ p = p')
      ⟨[], [], atContext τ j⟩ := by
  refine Along.derivesWith_along (carries_withSorts B τ L) (fun D holds => ?_)
    ⟨rfl, rfl, ?_⟩ derived
  · obtain ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
    exact (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled laws D first,
      Along.citing_pulled _ (fun p mem => ⟨_, ⟨p, mem, rfl⟩, premise_under (table decl tests) B τ p⟩) D second⟩
  · have found := (premise_under (table decl tests) B τ ⟨[], [], j⟩).judgment
    exact found
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
