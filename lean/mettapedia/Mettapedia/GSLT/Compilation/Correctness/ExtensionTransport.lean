module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions
public import Mettapedia.GSLT.LanguageDef.ExtensionAlongMorphisms

/-!
# Transport and assembly of compiled judgment layers

A declaration may be reindexed over another typed language when its
names remain legal. Admission and combination of layers then reduce to
the independent compatibility tests on the authored documents.
At the level of proofs, inclusion by rule occurrences preserves every
answer. A policy adding only new judgment heads gives reflection on
the old judgments. Over a structural coproduct, the disjoint pieces
remain independently conservative at their transported judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker (Derivation checkRaw)
open Mettapedia.GSLT.LanguageDef.InferenceExtension (ProofCalculus CalculusSyntax
  elaborate elaborate_append elaborate_quote)
open Mettapedia.GSLT.LanguageDef.CalculusExtension (admit? admitCalculus? admit?_eq_map_admitCalculus?)
open Mettapedia.GSLT.LanguageDef.SourcePreservingCalculusCoproduct (reindexProofCalculus)
open Mettapedia.GSLT.LanguageDef.ExtensionComposition (Compatible)
open Mettapedia.GSLT.LanguageDef.ExtensionAlongMorphisms
open IdentityPremises (Readable presentation lift label label_surjective)

theorem read_iff (L : Syntax.LanguageDef.Source) (d : CalculusSyntax) :
    (read? L d).isSome ↔ ∃ c, elaborate d = some c ∧
      (CalculusLanguageDef.extend L c).isValid = true := by
  rw [read_eq, admit?_eq_map_admitCalculus?]
  cases h : elaborate d with
  | none => simp [admitCalculus?, h]
  | some c =>
    by_cases valid : (CalculusLanguageDef.extend L c).isValid = true <;>
      simp [admitCalculus?, h, valid]

theorem read_quote (L : Syntax.LanguageDef.Source) (c : ProofCalculus) :
    (read? L (InferenceExtension.quote c)).isSome ↔
      (CalculusLanguageDef.extend L c).isValid = true := by
  simp [read_iff, elaborate_quote]

theorem read_append (L : Syntax.LanguageDef.Source) {a b : CalculusSyntax}
    {first second : ProofCalculus} (ha : elaborate a = some first)
    (hb : elaborate b = some second) :
    (read? L (a ++ b)).isSome ↔ ∃ c, first.append? second = some c ∧
      (CalculusLanguageDef.extend L c).isValid = true := by
  rw [read_iff, elaborate_append, ha, hb]
  rfl

/-- Two separately admitted documents on the same core compile together
precisely when their namespaces and conversion authority are compatible. -/
theorem compatible_iff (L : ValidatedLanguageDef) {a b : CalculusSyntax}
    {first second : ValidatedCalculusLanguageDef}
    (ha : admit? L.language a = some first) (hb : admit? L.language b = some second) :
    (read? L.language (a ++ b)).isSome ↔
      Compatible first.val.toCalculus second.val.toCalculus := by
  obtain ⟨x, hx⟩ := Option.map_eq_some_iff.mp
    ((admit?_eq_map_admitCalculus? L.language a) ▸ ha :
      (admitCalculus? L.language a).map (CalculusExtension.AdmittedCalculusAt.checked _) = some first)
  obtain ⟨y, hy⟩ := Option.map_eq_some_iff.mp
    ((admit?_eq_map_admitCalculus? L.language b) ▸ hb :
      (admitCalculus? L.language b).map (CalculusExtension.AdmittedCalculusAt.checked _) = some second)
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  exact (read_append L.language (CalculusExtension.admitted_calculus_eq ha)
    (CalculusExtension.admitted_calculus_eq hb)).trans (equalCore_union_iff L x.property y.property)

/-- Admission moves along typed changes of base precisely under the
freshness and namespace tests of the receiving core. -/
theorem reindex_iff {L M : ValidatedLanguageDef} (f : TypingMorphism L M)
    (rename : NamespaceMap) (c : CalculusExtension.AdmittedCalculusAt L.language) :
    (read? M.language (InferenceExtension.quote
      (reindexProofCalculus (layerSymbols f.symbols rename) c.val))).isSome ↔
      NamesValid M.language rename c.val :=
  (read_quote _ _).trans (admitted_layer_iff f rename c.property)

/-- The diagrams may start at distinct cores. Compatibility is tested
after assigning the namespaces of the two declaration layers. -/
theorem union_iff {L R M : ValidatedLanguageDef} (f : TypingMorphism L M)
    (g : TypingMorphism R M) (l r : NamespaceMap)
    (a : CalculusExtension.AdmittedCalculusAt L.language)
    (b : CalculusExtension.AdmittedCalculusAt R.language)
    (ha : NamesValid M.language l a.val) (hb : NamesValid M.language r b.val) :
    (read? M.language (InferenceExtension.quote
       (reindexProofCalculus (layerSymbols f.symbols l) a.val) ++
      InferenceExtension.quote (reindexProofCalculus (layerSymbols g.symbols r) b.val))).isSome ↔
    Compatible (reindexProofCalculus (namespaceSymbols l) a.val)
      (reindexProofCalculus (namespaceSymbols r) b.val) :=
  (read_append M.language (elaborate_quote _) (elaborate_quote _)).trans
    (union_layer_admitted_iff f g l r a.property b.property ha hb)

section Inclusions

/-- Include by the positions of the rules, retaining duplicate occurrences.
All the identity premises keep their original depths. -/
def byPosition {xs ys : List RuleSchema}
    (hx : ∀ r ∈ xs, Readable r) (hy : ∀ r ∈ ys, Readable r)
    (position : Fin xs.length → Fin ys.length)
    (same : ∀ i, ys[position i] = xs[i]) :
    Presentation.Hom (presentation xs hx) (presentation ys hy) where
  map := Sum.map position id
  rule_map := by
    rintro (i | n)
    · exact Option.some.inj
        ((IdentityPremises.elaborate_eq ys[position i] (hy _ (List.getElem_mem _))).symm.trans
          ((congrArg IdentityPremises.elaborate (same i)).trans
            (IdentityPremises.elaborate_eq xs[i] (hx _ (List.getElem_mem _)))))
    · rfl

theorem carry {p q : Program} (h : Presentation.Hom p q) {goal : Pattern}
    (derived : Answer p goal) : Answer q goal := by
  obtain ⟨x, read, proof⟩ := derived
  exact ⟨x, read, p.transform_map label h label_surjective proof⟩

/-- Both sides of an ordered append map into the result, preserving
the rule occurrence rather than looking the rule up by name. -/
def injections {xs ys : List RuleSchema} (hx : ∀ r ∈ xs, Readable r)
    (hy : ∀ r ∈ ys, Readable r) (h : ∀ r ∈ xs ++ ys, Readable r) :
    Presentation.Hom (presentation xs hx) (presentation _ h) ×
      Presentation.Hom (presentation ys hy) (presentation _ h) :=
  ⟨byPosition hx h (fun i => ⟨i.val, by simp; omega⟩)
     (fun i => List.getElem_append_left i.isLt),
   byPosition hy h (fun i => ⟨xs.length + i.val, by simp⟩)
     (fun i => by
       simp only [Fin.getElem_fin]
       rw [List.getElem_append_right (by omega)]
       simp)⟩

/-- If the joint declaration is admitted, each original Transform
proof is supported by the compiled union. -/
theorem union_carries {D E F : ValidatedCalculusLanguageDef}
    (eq : F.val.rules = D.val.rules ++ E.val.rules) {x : Pattern}
    (proof : Answer (compile D) x ∨ Answer (compile E) x) : Answer (compile F) x := by
  have transport (rules : List RuleSchema) (h : ∀ r ∈ rules, Readable r)
      (same : rules = D.val.rules ++ E.val.rules) : Answer (presentation rules h) x := by
    subst rules
    let pair := injections (IdentityPremises.readable_of_validated D)
      (IdentityPremises.readable_of_validated E) h
    exact proof.elim (carry pair.1) (carry pair.2)
  exact transport _ (IdentityPremises.readable_of_validated F) eq

/-- Compatibility alone suffices at the authored level. Compilation
admits the concatenated declaration, and a checked proof in either
component gives a checked proof in the combined calculus. -/
theorem combine (L : ValidatedLanguageDef) {a b : CalculusSyntax}
    {D E : ValidatedCalculusLanguageDef}
    (ha : admit? L.language a = some D) (hb : admit? L.language b = some E)
    (compatible : Compatible D.val.toCalculus E.val.toCalculus) :
    ∃ F, admit? L.language (a ++ b) = some F ∧ read? L.language (a ++ b) = some (compile F) ∧
      ∀ x, (Answer (compile D) x ∨ Answer (compile E) x) → ∃ p, checkRaw F x p = true := by
  have ok := (compatible_iff L ha hb).mpr compatible
  rw [read_eq, Option.isSome_map] at ok
  obtain ⟨F, both⟩ := Option.isSome_iff_exists.mp ok
  have rules := CalculusExtension.admitted_calculus_eq both
  rw [elaborate_append, CalculusExtension.admitted_calculus_eq ha,
    CalculusExtension.admitted_calculus_eq hb] at rules
  change ExtensionComposition.proofCalculusMonoid.op D.val.toCalculus E.val.toCalculus =
    some F.val.toCalculus at rules
  rw [ExtensionGluing.append_eq_mergeOf compatible] at rules
  have ordered : F.val.rules = D.val.rules ++ E.val.rules :=
    congrArg ProofCalculus.rules (Option.some.inj rules).symm
  exact ⟨F, both, by rw [read_eq, both]; rfl,
    fun x p => (replay_iff _ _).mp (union_carries ordered p)⟩

/-- Adding only new judgment heads cannot change previously available
answers. The same submitted proof works in either calculus. -/
theorem new_heads_iff {D : ValidatedCalculusLanguageDef}
    (e : ValidatedCalculusLanguageExtension D)
    (policy : e.policy = CalculusLanguageExtension.ConservativityPolicy.newJudgmentsOnly)
    {x : Pattern} (shape : D.val.hasJudgmentShape x = true) :
    Answer (compile e.target) x ↔ Answer (compile D) x := by
  rw [replay_iff, replay_iff]
  exact exists_congr fun p =>
    InferenceNewJudgmentConservativity.ValidatedCalculusLanguageExtension.checkRaw_iff_base_of_newJudgmentsOnly
      e policy shape p

end Inclusions

section Coproduct

variable {name : String} {l r : LanguageDefSymbolMap} {L R : ValidatedLanguageDef}
  {base : StructuralCoproduct.Compatibility name l r L R}
  {a b : ProofCalculus} (ok : UnionConditions base a b) {x : Pattern}

/-- On either side of a compatible structural coproduct, old goals are
answered exactly as in that side's reindexed theory. -/
theorem coproduct_left (shape : (coproductLeftPart ok).val.hasJudgmentShape x = true) :
    Answer (compile (coproductUnion ok)) x ↔ Answer (compile (coproductLeftPart ok)) x := by
  rw [replay_iff, replay_iff]
  exact exists_congr fun p => coproductUnion_conservative_left ok shape p

theorem coproduct_right (shape : (coproductRightPart ok).val.hasJudgmentShape x = true) :
    Answer (compile (coproductUnion ok)) x ↔ Answer (compile (coproductRightPart ok)) x := by
  rw [replay_iff, replay_iff]
  exact exists_congr fun p => coproductUnion_conservative_right ok shape p

end Coproduct

end Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions
