module

public import Mettapedia.GSLT.Compilation.Correctness.PureTypeCalls

/-!
# Changing the formation profile in Transform

An extension of the profile preserves the actual returned proof tree,
including its positions. A more general sort morphism transports every
derivable query to the appropriately reindexed context. Neither operation
asserts reflection for a larger profile.

The standard LF and Calculus of Constructions profiles illustrate the
strict difference. Their common dependent formation rules suffice for
the old fragment. The polymorphic identity requires a product with
domain Kind, codomain Type and result Type. The historical kind-result
profile lacks this triple too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PureTypeCalls

open Dedukti.GenericPureTypeSystem
open Mettapedia.TypeTheory.JudgmentDerivation (SignatureMap Derivation)
open JudgmentCalls (Tree emit returns)
open LanguageDef

variable {S T : Type} {P Q : Profile S}

/-- Extending a profile adds sort or product declarations over the
same underlying sort names. -/
structure Includes (P Q : Profile S) : Prop where
  axiomMap : ∀ {s t}, P.Axiom s t → Q.Axiom s t
  productMap : ∀ {r}, P.Product r → Q.Product r

namespace Includes

variable (h : Includes P Q)

def rule {x ps} : Rule P x ps → Rule Q x ps
  | .sort e => .sort (h.axiomMap e)
  | .pi e => .pi (h.productMap e)
  | .ofTerm e => .ofTerm (h.axiomMap e)
  | .toTerm e => .toTerm (h.axiomMap e)
  | .var e => .var e
  | .lam e => .lam (h.productMap e)
  | .app e => .app (h.productMap e)
  | .conv => .conv
  | .beta => .beta
  | .under c => .under c
  | .reduce => .reduce
  | .refl => .refl
  | .symm => .symm
  | .trans => .trans

theorem same_site {x ps} (r : Rule P x ps) : (h.rule r).site = r.site := by
  cases r <;> rfl

def signatureMap : SignatureMap (signature P) (signature Q) where
  judgment j := j
  rule r := ⟨r.1, h.rule r.2⟩
  position _ p := p
  hypothesis _ _ := rfl

def tree : Tree (signature P) → Tree (signature Q)
  | .node j r children => .node j ⟨r.1, h.rule r.2⟩ (children.map tree)

theorem emit_tree {j} (d : Derivation (signature P) j) :
    emit (layout Q) (h.signatureMap.translate d) = h.tree (emit (layout P) d) := by
  induction d with
  | @node j r ds ih =>
    change JudgmentCalls.Tree.node (S := signature Q) _ ⟨r.1, h.rule r.2⟩
      (List.ofFn fun i : Fin r.1.length => emit (layout Q) (h.signatureMap.translate (ds i))) =
        h.tree (JudgmentCalls.Tree.node j r (List.ofFn fun i : Fin r.1.length => emit (layout P) (ds i)))
    rw [tree, List.map_ofFn]
    exact congrArg (JudgmentCalls.Tree.node _ _) (congrArg List.ofFn (funext ih))

/-- A returned tree remains a returned tree by the pointwise change of
profile. The receiving program still checks every rule instance. -/
theorem carries {g : Goal S} {t : Tree (signature P)}
    (p : returns (layout P) g t) : returns (layout Q) g (h.tree t) := by
  obtain ⟨d, rfl, _⟩ := (JudgmentCalls.returns_iff _ _ _).mp p
  rw [← h.emit_tree d]
  exact (JudgmentCalls.returns_iff _ _ _).mpr
    ⟨_, rfl, fun _ same => JudgmentCalls.emit_injective _ same⟩

include h in
theorem answers {g : Goal S} (p : Answers P g) : Answers Q g := by
  obtain ⟨t, h₁⟩ := p
  exact ⟨h.tree t, h.carries h₁⟩

end Includes

def Goal.rename (f : S → T) : Goal S → Goal T
  | .typing Γ j => .typing (mapContext f Γ) (j.map f)
  | .step x y => .step (x.map f) (y.map f)
  | .equal x y => .equal (x.map f) (y.map f)

/-- A signature interpretation can change the set of sorts, including
identifying sorts. It preserves applications under binders by the
substitution and context laws of the generic pure type system. -/
theorem map_answer {R : Profile T} (f : Morphism P R) {g : Goal S}
    (h : Answers P g) : Answers R (g.rename f.onSort) := by
  apply (answers_iff _ _).mpr
  have valid := (answers_iff _ _).mp h
  cases g with
  | typing => exact Derives.map f valid
  | step => exact Step.map f.onSort valid
  | equal => exact Conv.map f.onSort valid

section TwoSort

open TwoSort (ofLFProfile ofLFContext ofLFJudgment)
open Dedukti (constructions kindTypeType)
open Dedukti.Example (polymorphicIdentity polymorphicIdentityType)
open LFProfile (standardLF mettaKernelKindResultPrototype)

abbrev types (P : LFProfile.Profile) (Γ : Dedukti.SortedCtx) (j : Dedukti.Judgment) :=
  Answers (ofLFProfile P) (.typing (ofLFContext Γ) (ofLFJudgment j))

theorem types_iff (P : LFProfile.Profile) (Γ : Dedukti.SortedCtx) (j : Dedukti.Judgment) :
    types P Γ j ↔ Dedukti.Derives P Γ j :=
  (answers_iff _ _).trans TwoSort.derives_iff.symm

/-- Raw typing is a consequence of the sorted result. This direction
needs no uniqueness of the recovered annotations. -/
theorem raw {P : LFProfile.Profile} {Γ : Dedukti.SortedCtx} {j : Dedukti.Judgment}
    (p : types P Γ j) :
    Dedukti.HasType P Dedukti.Theory.empty (Dedukti.eraseCtx Γ) j.erased.1 j.erased.2 :=
  ((types_iff _ _ _).mp p).erase

theorem lf_in_coc : Includes (ofLFProfile standardLF) (ofLFProfile constructions) where
  axiomMap h := h
  productMap := by
    intro r h
    change TwoSort.toLFRule r ∈ standardLF.products at h
    change TwoSort.toLFRule r ∈ constructions.products
    simp [standardLF] at h
    simp [constructions]
    exact h.imp_right Or.inl

theorem no_product {P : LFProfile.Profile} (no : kindTypeType ∉ P.products) :
    ¬ types P [] (.type polymorphicIdentityType .type) := by
  intro proof
  exact no (((types_iff _ _ _).mp proof).pi_rule_mem (rule := kindTypeType) rfl)

/-- An old dependent type formation in the local context transfers
by the profile inclusion, with the original derivation tree. -/
theorem old_product :
    let j := Dedukti.Judgment.type (.pi LFProfile.typeTypeType (.var 0) (.var 1)) .type
    let Γ : Dedukti.SortedCtx := [(.sort .type, .kind)]
    types standardLF Γ j ∧ types constructions Γ j := by
  intro j Γ
  have lf : types standardLF Γ j :=
    (types_iff _ _ _).mpr (.pi (.ofTerm (.var rfl) rfl) (.ofTerm (.var rfl) rfl) (by decide))
  exact ⟨lf, lf_in_coc.answers lf⟩

/-- Substitution carries a free argument past the inner binder. A single
contraction cannot capture it, in either profile. -/
theorem under_binder (P : LFProfile.Profile) :
    let t : Term LF.Srt :=
      .app (.lam .type (.sort .type) (.lam .type (.sort .type) (.var 1))) (.var 0)
    Answers (ofLFProfile P) (.equal t (.lam .type (.sort .type) (.var 1))) ∧
    ¬ Answers (ofLFProfile P) (.step t (.lam .type (.sort .type) (.var 0))) := by
  intro t
  rw [answers_iff, answers_iff]
  constructor
  · exact Relation.EqvGen.rel _ _ (Step.beta LF.Srt.type (.sort .type)
      (.lam .type (.sort .type) (.var 1)) (.var 0))
  · intro h
    change Step t _ at h
    unfold t at h
    generalize he : (Term.lam LF.Srt.type (.sort .type) (.var 0)) = z at h
    cases h with
    | beta => cases he
    | appFunction red =>
      cases red with
      | lamDomain red => cases red
      | lamBody red =>
        cases red with
        | lamDomain red => cases red
        | lamBody red => cases red
    | appArgument red => cases red

/-- A single input query separates LF and the historical prototype from
CoC, while CoC also admits the actual inhabitant of the type. -/
theorem strict_extension :
    ¬ types standardLF [] (.type polymorphicIdentityType .type) ∧
    ¬ types mettaKernelKindResultPrototype [] (.type polymorphicIdentityType .type) ∧
    types constructions [] (.type polymorphicIdentityType .type) ∧
    types constructions [] (.term polymorphicIdentity polymorphicIdentityType .type) := by
  have inner : Dedukti.Derives constructions
      [(.sort .type, .kind)] (.type (.pi LFProfile.typeTypeType (.var 0) (.var 1)) .type) :=
    .pi Dedukti.Example.variable_is_type Dedukti.Example.outer_variable_is_type (by decide)
  exact ⟨no_product (by decide), no_product (by decide),
    (types_iff _ _ _).mpr (.pi (.sort rfl) inner (by decide)),
    (types_iff _ _ _).mpr Dedukti.Example.polymorphicIdentity_typed⟩

end TwoSort

end Mettapedia.GSLT.Compilation.Correctness.PureTypeCalls
