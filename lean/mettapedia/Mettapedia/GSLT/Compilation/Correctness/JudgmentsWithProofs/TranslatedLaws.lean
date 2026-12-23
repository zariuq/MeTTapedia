module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SequentTranslations
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualityAsLaws

/-!
# Translations of the further inferences

The tests of a page have inferences of their own, such as those of equality. `Along.CarriesLaws` says that a translation
takes every one of them to one of them, and `holds_pulled` is what the theorem about derivations needs.

`equality_along`: equality is carried by every translation that is uniform, that is, which either changes an operation
into another one or replaces it, with all its arguments, by one fixed term.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Uniform translations -/

namespace Mettapedia.OSLF.Binding.CommonABT.Translation

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)

variable {S T : Signature}

/-- **Every operation becomes an operation, or its arguments do not matter.** -/
def Uniform (φ : Translation S T) : Prop :=
  ∀ {s : S.Srt} (o : S.Op s),
    (∃ o' : T.Op (φ.sort s), T.arity o' = mapArities φ.sort (S.arity o) ∧
      ∀ fields, φ.tree (.node ⟨s, o⟩ fields) = .node ⟨φ.sort s, o'⟩ (Fields.map φ.tree fields)) ∨
    ∀ fields fields', φ.tree (.node ⟨s, o⟩ fields) = φ.tree (.node ⟨s, o⟩ fields')

theorem strict_uniform (F : SigMor S T) : (strict F).Uniform := fun o =>
  .inl ⟨F.opMap o, F.carriesArity o, fun fields => strict_node F ⟨_, o⟩ fields⟩

theorem partial_uniform (sort : S.Srt → T.Srt) (op : ∀ {s : S.Srt} (o : S.Op s), Image T sort o) :
    («partial» sort op).Uniform := fun {s} o => by
  cases found : op o with
  | inl o' => exact .inl ⟨o'.1, o'.2, fun fields => partial_node found fields⟩
  | inr t => exact .inr fun fields fields' => (partial_given found fields).trans (partial_given found fields').symm

end Mettapedia.OSLF.Binding.CommonABT.Translation

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower lowerArgs lowerArgs_cast lower_injective)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open RecordedProofs (tree tree_injective)
open FamilyFormation (Instances)

variable {H K : Sorts} {V W : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {B' : Frame (Constructor.signature (CollectionSplices.extend ds) W)}

namespace Along

/-! ## Laws -/

section Laws
variable {decl tests : Schemes H Relation} {decl' tests' : Schemes K Relation}
  (φ : Along (table decl tests) (table decl' tests') B B')

/-- **Every further inference becomes a further inference**: its conclusion is the translation, and everything that it
asks is the translation of something that was asked. -/
def CarriesLaws (E : Laws tests B) (E' : Laws tests' B') : Prop :=
  ∀ {Γ ps j}, E Γ ps j → ∃ ps' j', E' (Γ.map φ.terms.sort) ps' j' ∧
    tree (tested (decl := decl') j') = φ.judgment (tree (tested (decl := decl) j)) ∧
    ∀ p' ∈ ps', ∃ p ∈ ps, p'.1 = p.1.map φ.terms.sort ∧
      tree (tested (decl := decl') p'.2) = φ.judgment (tree (tested (decl := decl) p.2))

variable {φ}

theorem holds_pulled {E : Laws tests B} {E' : Laws tests' B'} (carries : φ.CarriesLaws E E')
    (D : Query (table decl' tests') B' → Prop) (holds : (E'.instances decl').Holds D) :
    (E.instances decl).Holds (φ.pulled D) := by
  rintro _ _ @⟨Γ, hs, ps, j, law⟩ all ⟨Γ', hs', k⟩ ⟨scope, hypotheses, conclusion⟩
  dsimp only at scope hypotheses conclusion
  subst scope
  obtain ⟨ps', j', law', same, asked⟩ := carries law
  obtain rfl := tree_injective (conclusion.trans same.symm)
  refine holds _ _ (.mk hs' law') fun q mem => ?_
  obtain ⟨⟨bs', k'⟩, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨bs, k⟩, present, binders, judged⟩ := asked _ inside
  dsimp only at binders judged
  subst binders
  refine all _ (List.mem_map_of_mem present) _ ⟨List.map_append.symm, ?_, judged⟩
  refine List.map_map.trans ((List.map_congr_left fun h _ => (tree_weaken (bs.map φ.terms.sort) h).trans
    (congrArg (fun n => shift n (tree h)) (List.length_map _))).trans ?_)
  refine (List.map_map (g := shift bs.length) (f := tree)).symm.trans ?_
  rw [hypotheses, List.map_map]
  refine Eq.trans (List.map_congr_left fun h _ => ?_) List.map_map.symm
  exact (φ.judgment_shift _ _).symm.trans (congrArg φ.judgment (tree_weaken bs h).symm)

/-- Without further inferences there is nothing to carry. -/
theorem noLaws_along : φ.CarriesLaws (noLaws tests) (noLaws tests') := fun law => law.elim
end Laws

/-! ## Equality -/

section Equality
variable {decl : Schemes H Relation} {decl' : Schemes K Relation}
  {φ : Along (table decl (claims H)) (table decl' (claims K)) B B'}
  (forms : ∀ (e : Judgments.Claim) (τ), φ.form ⟨.inr e, τ⟩ = ⟨.inr e, φ.terms.sort ∘ τ⟩)

include forms in
theorem tree_equal {Γ : List (Ty H V)} {Γ' : List (Ty K W)} {s : Ty H V}
    {l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s}
    {l' r' : Term (ParameterTerms (CollectionSplices.extend ds) B') Γ' (φ.terms.sort s)}
    (left : lower l' = φ.terms.tree (lower l)) (right : lower r' = φ.terms.tree (lower r)) :
    tree (tested (decl := decl') (equal l' r')) = φ.judgment (tree (tested (decl := decl) (equal l r))) := by
  refine Prod.ext (forms (.holds .equation) fun _ => s).symm ?_
  change Fields.cons 0 (lower l') (.cons 0 (lower r') .nil) =
    Fields.cons 0 (φ.terms.tree (lower l)) (.cons 0 (φ.terms.tree (lower r)) .nil)
  rw [left, right]

include forms in
theorem places_along {Γ : List (Ty H V)} : ∀ {as : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) as Γ)
    (xs' ys' : Args (ParameterTerms (CollectionSplices.extend ds) B') (mapArities φ.terms.sort as)
      (Γ.map φ.terms.sort)),
    lowerArgs xs' = Fields.map φ.terms.tree (lowerArgs xs) → lowerArgs ys' = Fields.map φ.terms.tree (lowerArgs ys) →
      ∀ p' ∈ places xs' ys', ∃ p ∈ places xs ys, p'.1 = p.1.map φ.terms.sort ∧
        tree (tested (decl := decl') p'.2) = φ.judgment (tree (tested (decl := decl) p.2))
  | _, .nil, .nil, .nil, .nil, _, _, _, mem => by cases mem
  | _, .cons (bs := bs) x xs, .cons y ys, .cons x' xs', .cons y' ys', first, second, p', mem => by
      obtain ⟨_, left, first⟩ := Fields.cons.inj first
      obtain ⟨_, right, second⟩ := Fields.cons.inj second
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, rfl, tree_equal forms left right⟩
      · obtain ⟨p, present, same⟩ := places_along xs ys xs' ys' first second p' mem
        exact ⟨p, List.mem_cons_of_mem _ present, same⟩

theorem places_cast {Γ : List (Ty H V)} {as bs : List (List (Ty H V) × Ty H V)} (same : as = bs)
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) as Γ) :
    places (castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) B) same xs)
      (castArgsArity (T := ParameterTerms (CollectionSplices.extend cs) B) same ys) = places xs ys := by
  subst same
  rfl

include forms in
/-- **Equality is carried by every uniform translation.** -/
theorem equality_along (uniform : φ.terms.Uniform) : φ.CarriesLaws equality equality := by
  intro Γ ps j law
  cases law with
  | refl t =>
      obtain ⟨t', same⟩ := φ.terms.typed t
      exact ⟨[], _, .refl t', tree_equal forms same same, nofun⟩
  | symm l r =>
      obtain ⟨l', left⟩ := φ.terms.typed l
      obtain ⟨r', right⟩ := φ.terms.typed r
      refine ⟨_, _, .symm l' r', tree_equal forms right left, fun p' mem => ?_⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, List.mem_singleton_self _, rfl, tree_equal forms left right⟩
  | trans l m r =>
      obtain ⟨l', left⟩ := φ.terms.typed l
      obtain ⟨m', middle⟩ := φ.terms.typed m
      obtain ⟨r', right⟩ := φ.terms.typed r
      refine ⟨_, _, .trans l' m' r', tree_equal forms left right, fun p' mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, rfl, tree_equal forms left middle⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, tree_equal forms middle right⟩
  | congr o xs ys =>
      rcases uniform o with ⟨o', arity, node⟩ | constant
      · obtain ⟨xs', first⟩ := φ.terms.typedArgs xs
        obtain ⟨ys', second⟩ := φ.terms.typedArgs ys
        have applied {zs : Args (ParameterTerms (CollectionSplices.extend cs) B) _ Γ}
            {zs' : Args (ParameterTerms (CollectionSplices.extend ds) B') _ (Γ.map φ.terms.sort)}
            (same : lowerArgs zs' = Fields.map φ.terms.tree (lowerArgs zs)) :
            lower (.op (S := ParameterTerms (CollectionSplices.extend ds) B') o'
              (castArgsArity (T := ParameterTerms (CollectionSplices.extend ds) B') arity.symm zs')) =
                φ.terms.tree (lower (.op (S := ParameterTerms (CollectionSplices.extend cs) B) o zs)) := by
          refine Eq.trans ?_ (node _).symm
          exact congrArg (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node _)
            ((lowerArgs_cast (S := ParameterTerms (CollectionSplices.extend ds) B') _ _).trans same)
        refine ⟨_, _, .congr o' _ _, tree_equal forms (applied first) (applied second), ?_⟩
        rw [places_cast]
        exact places_along forms xs ys xs' ys' first second
      · obtain ⟨t, left⟩ := φ.terms.typed (.op (S := ParameterTerms (CollectionSplices.extend cs) B) o xs)
        have right : lower t = φ.terms.tree (lower (.op (S := ParameterTerms (CollectionSplices.extend cs) B) o ys)) :=
          left.trans (constant _ _)
        exact ⟨[], _, .refl t, tree_equal forms left right, nofun⟩
end Equality
end Along

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
