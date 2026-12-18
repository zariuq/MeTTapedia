module

public import Mettapedia.GSLT.Compilation.Correctness.CodedWalks

/-!
# Families of languages beyond a finite catalogue

`CodedWalks.catalogue` computes the offers of a family of stages whose languages are drawn from a finite catalogue
by a computable selection. The public checker is computable on codes uniformly in the language
(`EngineCoded.Schematic.Uniform.checkStep_uniform`), so no finite catalogue is needed: the offers are computable on
codes whenever the stage's rules are computable on codes in the index (`offers_uniform`). A finite catalogue with a
computable selection has rules computable in the index (`catalogue_rewrites`), so `CodedWalks.catalogue` and
`CodedWalks.catalogue_iff` are special cases (`catalogue_of_uniform`, `family_iff`, `catalogue_iff_of_family`).

The generalization is strict: the family whose stage `k` has the one rule stepping the numeral `k` to `Done` has
rules computable in the index, its steps are enumerable on codes (`numbered_enumerable`), and it is drawn from no
finite catalogue (`numbered_not_catalogue`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchematicFamilies

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep PatternCode
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (tableOr_computable)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (TuplesComputable)

/-! ## Offers of a computably coded family -/

section Offers

variable {I : Type} [Coded I] (env : I → RelationEnv) (lang : I → LanguageDef)

/-- **The offers of a computably coded family of languages are computable on codes**: for a family of environments
whose tuples are computable on codes and a family of languages whose rules are, in the bound, the stage and the
source. -/
theorem offers_uniform (relations : TuplesComputable env) (rewrites : CodeComputable fun i => (lang i).rewrites) :
    CodeComputable₂ (CodedWalks.offers env lang) :=
  ((SchematicEnumeration.listing_uniform env lang relations rewrites).comp
    (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq fun _ => rfl

/-- **A finite catalogue with a computable selection has rules computable in the index.** -/
theorem catalogue_rewrites (base : LanguageDef) (languages : List LanguageDef) {select : I → ℕ}
    (choice : CodeComputable select) (atStage : ∀ i, lang i = languages.getD (select i) base) :
    CodeComputable fun i => (lang i).rewrites := by
  have table := tableOr_computable (α := I) (β := List RewriteRule) (fallback := fun _ => base.rewrites) (const _)
    (languages.map fun L => fun _ : I => L.rewrites) (by
      intro f member
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp member
      exact const _)
  refine (table.comp (pair choice CodeComputable.id)).of_eq fun i => ?_
  change (languages.map fun L => fun _ : I => L.rewrites).getD (select i) (fun _ => base.rewrites) i =
    (lang i).rewrites
  rw [atStage, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases languages[select i]? <;> rfl

/-- `CodedWalks.catalogue` is the special case of a finite catalogue. -/
theorem catalogue_of_uniform (relations : TuplesComputable env) (base : LanguageDef) (languages : List LanguageDef)
    {select : I → ℕ} (choice : CodeComputable select) (atStage : ∀ i, lang i = languages.getD (select i) base) :
    CodeComputable₂ (CodedWalks.offers env lang) :=
  offers_uniform env lang relations (catalogue_rewrites lang base languages choice atStage)

end Offers

/-! ## Diagrams -/

section Diagrams

open _root_.CategoryTheory
open IndexedOperational.OperationalColimits (Reduction)
open Control.FilteredEvaluationSearch (Probe Cofinal)
open IndExecution (programs runAt)

variable {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J) [Coded J]

theorem plain_uniform (relations : TuplesComputable (fun k => (D.stage k).provider))
    (rewrites : CodeComputable fun k => (D.stage k).language.rewrites) : CodeComputable₂ (CodedWalks.plain D) :=
  list_cons (pair option_none (snd.comp snd))
    (list_map (image := fun (_ : ℕ × J × Pattern) (p : Witness × Pattern) => (some p.1, p.2))
      (offers_uniform (fun k => (D.stage k).provider) (fun k => (D.stage k).language) relations rewrites)
      (pair (option_some (fst.comp snd)) (snd.comp snd)))

/-- **`CodedWalks.catalogue_iff` for a computably coded family of languages**: the hypotheses that the stage
languages are drawn from a finite catalogue by a computable selection are replaced by the single hypothesis that the
stage's rules are computable on codes in the stage, which `catalogue_rewrites` derives from them. -/
theorem family_iff [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (rewrites : CodeComputable fun k => (D.stage k).language.rewrites)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (CodedWalks.Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
    ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
      ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes (CodedWalks.plain D) b (x,y) := by
  have list := CodedWalks.plain_iff D free
  have step := plain_uniform D relations rewrites
  refine ⟨CodedWalks.evidence D probes prepare step list,
    CodedWalks.reductions D probes focus covers prepare step list, ?_⟩
  intro x y
  rw [CodedWalks.realized D probes focus covers]
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨n, seen⟩ := (CodedWalks.turns D probes list _).complete p h
    exact ⟨n, p, seen⟩
  · rintro ⟨n, p, hit⟩
    exact ⟨p, (CodedWalks.turns D probes list _).sound n p (hit n le_rfl)⟩

/-- **`CodedWalks.catalogue_iff` is the finite-catalogue case of `family_iff`**: a finite catalogue with a computable
selection has rules computable in the stage (`catalogue_rewrites`). -/
theorem catalogue_iff_of_family [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (base : LanguageDef) (languages : List LanguageDef) {select : J → ℕ} (choice : CodeComputable select)
    (atStage : ∀ k, (D.stage k).language = languages.getD (select k) base)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (CodedWalks.Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
    ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
      ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes (CodedWalks.plain D) b (x,y) :=
  family_iff D probes focus covers prepare relations
    (catalogue_rewrites (fun k => (D.stage k).language) base languages choice atStage) free

end Diagrams

/-! ## A family drawn from no finite catalogue -/

/-- The rule of stage `k`: the numeral `k`, a closed term, steps to `Done`. -/
def numberRule (k : ℕ) : RewriteRule :=
  ⟨"Number", [], [], GSLT.LanguageDef.PartialRecursive.num k, .apply "Done" [], none⟩

/-- Stage `k` of the numbered family. -/
def numbered (k : ℕ) : LanguageDef := LanguageDef.ofCore "Numbered" [] [] [] [numberRule k]

theorem rule_mk : CodeComputable fun x : String × List (String × TypeExpr) × List Premise × Pattern × Pattern ×
    Option RuleBindingSpec => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ : RewriteRule) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem numbered_rewrites : CodeComputable fun k => (numbered k).rewrites :=
  (list_cons (rule_mk.comp (pair (const "Number") (pair (const []) (pair (const []) (pair
    GSLT.LanguageDef.RewritingUniversality.num_codeComputable (pair (const (Pattern.apply "Done" [])) (const none)))))))
    (const [])).of_eq fun _ => rfl

/-- **The numbered family is listed by one program.** -/
theorem numbered_enumerable :
    EnumerableOnCodes (fun (x : ℕ × Pattern) (t : Pattern) => Step RelationEnv.empty (numbered x.1) x.2 t) :=
  (SchematicEnumeration.family_steps_enumerable (fun _ : ℕ => RelationEnv.empty) numbered
    ((const []).of_eq fun _ => rfl) numbered_rewrites).2

theorem numbered_injective : Function.Injective numbered := by
  intro a b same
  have rules := congrArg LanguageDef.rewrites same
  simp only [numbered, LanguageDef.ofCore, numberRule, List.cons.injEq, RewriteRule.mk.injEq] at rules
  exact GSLT.LanguageDef.RewritingUniversality.num_injective rules.1.2.2.2.1

theorem getD_mem_cons {α : Type} (items : List α) (index : ℕ) (fallback : α) :
    items.getD index fallback ∈ fallback :: items := by
  rw [List.getD_eq_getElem?_getD]
  cases found : items[index]? with
  | none => exact List.mem_cons_self
  | some item => exact List.mem_cons_of_mem _ (List.mem_of_getElem? found)

/-- **The numbered family is drawn from no finite catalogue**: its stages are pairwise distinct, while a catalogue
offers finitely many languages. -/
theorem numbered_not_catalogue :
    ¬ ∃ (base : LanguageDef) (languages : List LanguageDef) (select : ℕ → ℕ),
      ∀ k, numbered k = languages.getD (select k) base := by
  rintro ⟨base, languages, select, atStage⟩
  have finite : (Set.range numbered).Finite :=
    (List.finite_toSet (base :: languages)).subset (by
      rintro _ ⟨k, rfl⟩
      rw [atStage k]
      exact getD_mem_cons languages (select k) base)
  exact Set.infinite_range_of_injective numbered_injective finite

#print axioms offers_uniform
#print axioms catalogue_rewrites
#print axioms family_iff
#print axioms catalogue_iff_of_family
#print axioms numbered_enumerable
#print axioms numbered_not_catalogue

end Mettapedia.GSLT.Compilation.Correctness.SchematicFamilies
