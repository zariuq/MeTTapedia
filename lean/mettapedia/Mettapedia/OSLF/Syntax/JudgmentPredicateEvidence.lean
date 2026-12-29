module

public import Mettapedia.OSLF.Syntax.JudgmentPredicates
public import Mettapedia.OSLF.Syntax.ContextualRootEvents

/-!
# Evidence at a judgment predicate

A derivation projects to its entire ordered tuple of arguments. Pulling
back its image states that a proof exists. The fibre of the projection
retains each proof. For a root rewrite the fibre is equivalent to the
existing contextual event type, including every unused parameter.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.JudgmentPredicates

open _root_.CategoryTheory
open BindingSubstitutionAlgebra IntrinsicScopedConditionalPresheaf FreeBindingTerms
open Mettapedia.GSLT.Topos

universe u

variable {S : Signature} {A : BindingCloneAlgebra.Algebra.{u} S}
variable {s : S.Srt} {ports : List (MetaArity S)}

section Proofs

variable {D : Base A ⥤ Type u} (conclusion : D ⟶ BindingOperationPresheaf.arguments A ports)
    (q : Template A s ports) {X Y Z : Base A}

/-- The proof, with its projection to the instantiated judgment. -/
abbrev Evidence (x : (semanticPrograms A s).obj X) :=
  {d : D.obj X // conclusion.app X d = (observe q).app X x}

theorem mem_iff_evidence (x : (semanticPrograms A s).obj X) :
    x ∈ (holds q (Subfunctor.range conclusion)).obj X ↔
      Nonempty (Evidence conclusion q x) := by
  constructor
  · rintro ⟨d, eq⟩
    exact ⟨⟨d, eq⟩⟩
  · rintro ⟨⟨d, eq⟩⟩
    exact ⟨d, eq⟩

theorem negative_iff_no_future_evidence (x : (semanticPrograms A s).obj X) :
    x ∈ (holds q (Subfunctor.range conclusion) ⇨ ⊥).obj X ↔
      ∀ (Y : Base A) (f : X ⟶ Y),
        IsEmpty (Evidence conclusion q ((semanticPrograms A s).map f x)) := by
  rw [PredicateRecovery.negative_iff]
  refine forall_congr' fun Y => forall_congr' fun f => ?_
  exact (not_congr (mem_iff_evidence conclusion q _)).trans not_nonempty_iff

variable {conclusion q} {x : (semanticPrograms A s).obj X}

/-- Reindex the entire proof before projecting to its conclusion. -/
def Evidence.map (f : X ⟶ Y) (e : Evidence conclusion q x) :
    Evidence conclusion q ((semanticPrograms A s).map f x) :=
  ⟨D.map f e.val, by rw [NatTrans.naturality_apply, e.property, NatTrans.naturality_apply]⟩

theorem Evidence.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (e : Evidence conclusion q x) :
    (e.map (f ≫ g)).val = ((e.map f).map g).val := by
  change D.map (f ≫ g) e.val = D.map g (D.map f e.val)
  rw [Functor.map_comp_apply]

/-- A left inverse on the whole change of stage suffices to keep
different derivations distinct, even with identical conclusions. -/
theorem Evidence.map_injective (f : X ⟶ Y) (g : Y ⟶ X) (back : f ≫ g = 𝟙 X) :
    Function.Injective (Evidence.map (conclusion := conclusion) (q := q) (x := x) f) := by
  intro first second eq
  have mapped := congrArg (fun e => D.map g e.val) eq
  change D.map g (D.map f first.val) = D.map g (D.map f second.val) at mapped
  rw [← D.map_comp_apply, ← D.map_comp_apply, back, D.map_id_apply, D.map_id_apply] at mapped
  exact Subtype.ext mapped

end Proofs

namespace Rewrite

open ContextualRootEvents

variable {M : List (MetaArity S)} (rule : UnpositionedRewrite (withMetas S M))

abbrev endpointPorts (s : S.Srt) : List (MetaArity S) := [([], s), ([], s)]

def pair {Γ : Ctx S} (x y : Term S Γ s) : FamilyArgs S (Term S) (endpointPorts s) Γ :=
  .cons x (.cons y .nil)

theorem pair_inj {Γ : Ctx S} {x y u v : Term S Γ s} :
    pair x y = pair u v ↔ x = u ∧ y = v := by
  simp [pair]

/-- Change base on the already constructed presheaf of firing instances. -/
def instances : Base (BindingCloneAlgebra.terms S) ⥤ Type :=
  ((semanticTermsToTermClone S).contextFunctor ⋙ cloneContextToSyntactic S).op ⋙
    instancePresheaf rule

def endpoints : instances rule ⟶
    BindingOperationPresheaf.arguments (BindingCloneAlgebra.terms S) (endpointPorts rule.sort) where
  app X := TypeCat.ofHom fun (d : Instance rule X.unop.context) => pair d.source d.target
  naturality X Y change := by
    apply ConcreteCategory.hom_ext
    intro d
    let i : Instance rule X.unop.context := d
    let σ : Sub S X.unop.context Y.unop.context := substVar change.unop
    change pair (i.map σ).source (i.map σ).target =
      pair (bind (fromPositions X.unop.context change.unop) i.source)
           (bind (fromPositions X.unop.context change.unop) i.target)
    have compare : fromPositions X.unop.context change.unop = σ := by
      funext sort v
      exact fromPositions_terms_apply change.unop v
    rw [Instance.source_map, Instance.target_map]
    exact congrArg (fun τ : Sub S X.unop.context Y.unop.context =>
      pair (bind τ i.source) (bind τ i.target)) compare.symm

/-- The two endpoints can use the same subject in different ways. -/
def template (first last : Term S [s] rule.sort) :
    Template (BindingCloneAlgebra.terms S) s (endpointPorts rule.sort) := pair first last

def events {Γ : Ctx S} (first last : Term S [s] rule.sort) (x : Term S Γ s) :
    Evidence (endpoints rule) (template rule first last)
      (X := stage (BindingCloneAlgebra.terms S) Γ) x ≃
      Event rule (bind (supply (A := BindingCloneAlgebra.terms S) x) first)
                 (bind (supply (A := BindingCloneAlgebra.terms S) x) last) where
  toFun e := by
    have eq := e.property.trans
      (observe_apply (template rule first last) (stage (BindingCloneAlgebra.terms S) Γ) x)
    exact ⟨e.val, (pair_inj.mp eq).1, (pair_inj.mp eq).2⟩
  invFun e := by
    refine ⟨e.firing, ?_⟩
    refine Eq.trans ?_
      (observe_apply (template rule first last) (stage (BindingCloneAlgebra.terms S) Γ) x).symm
    exact pair_inj.mpr ⟨e.source_eq, e.target_eq⟩
  left_inv _ := Subtype.ext rfl
  right_inv e := by cases e; rfl

end Rewrite

end Mettapedia.OSLF.Binding.JudgmentPredicates
