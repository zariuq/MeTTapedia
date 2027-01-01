module

public import Mettapedia.GSLT.LanguageDef.SchemaPremises

/-!
# Ordinary sorted rules at typed premise sites

The sorted step judgment checks both endpoints of a call, all arguments
of a relation and the carrier of a universal premise. Its local context
is supplied from outside. A scoped call must use the binders it states,
an in-place call may extend the current scope, and the subject of a
freshness test needs its own typing. These facts are recorded separately
below. No annotation about the reconstruction algorithm is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope)
open SortedRewriting

variable {l : LanguageDef.Source} {r : RewriteRule} {D : BinderScope}
  {δ : Declarations} {Γ Δ : List TypeExpr} {s : TypeExpr} {relations : List LogicRelationDecl}
  {i q : Nat} {p : Premise}

/-- The additional source facts at actual addresses. A relation in an
open quantified body needs the argument typings in that body. -/
def Aligned (l : LanguageDef.Source) (relations : List LogicRelationDecl) (D : BinderScope)
    (bound : List TypeExpr) : Declarations → List TypeExpr → Premise → Prop
  | _,ambient,.congruence .. => ambient <:+ bound
  | _,ambient,.scopedStep step => bound = step.binders ++ ambient
  | δ,ambient,.relationQuery j xs => ambient = [] ∨ ∀ ts,
      relationArgTypes? relations j xs.length = some ts →
        List.Forall₂ (ScopedHasType l (captureContext D δ) ambient) xs ts
  | δ,ambient,.freshness guard => ∃ a t, FreeTypeContext.ofList δ guard.varName = some a ∧
      ScopedHasType l (weakeningContext D δ) ambient guard.term t
  | δ,ambient,.forAll xs x p => ∃ localScope, Joined ambient (D xs) localScope ∧
      ∀ k a, FreeTypeContext.ofList δ xs = some (.collection k a) →
        Aligned l relations D bound ((x,a) :: δ) localScope p

theorem fields_of_typing :
    ∀ {xs : List Pattern} {ts : List TypeExpr},
      List.Forall₂ (ScopedHasType l (captureContext D δ) Γ) xs ts →
        ∀ j, Nonempty (Fields (Typed l) (implicitUses D) δ Γ i q j xs ts)
  | [],[],.nil,_ => ⟨.nil⟩
  | _ :: _,_ :: _,.cons x xs,j => by
    obtain ⟨tail⟩ := fields_of_typing xs (j+1)
    exact ⟨.cons (.capture supplies_capture x) tail⟩

theorem shadow_eq (D : BinderScope) (x : String) (Δ : List TypeExpr) (h : D x = Δ) :
    shadow D x Δ = D := by
  funext y
  by_cases eq : y = x
  · simp [shadow,eq,h]
  · simp [shadow,eq]

theorem condition_of_typing (typed : PremiseTyping l relations D δ Δ p)
    (aligned : Aligned l relations D Δ δ Γ p) :
    Nonempty (Condition (Typed l) relations i D (implicitUses D) δ Γ q p) := by
  induction typed generalizing Γ q with
  | congruence h =>
    exact ⟨.call aligned (.capture supplies_capture h.sourceTyped)
      (.capture supplies_capture h.targetTyped)⟩
  | scopedStep h =>
    rw [Aligned] at aligned
    subst_vars
    exact ⟨.localStep (.capture supplies_capture h.sourceTyped)
      (.capture supplies_capture h.targetTyped)⟩
  | relationQuery signature fields =>
    rw [Aligned] at aligned
    have inScope := aligned.elim (fun h => h.symm ▸ fields) (fun h => h _ signature)
    obtain ⟨xs⟩ := fields_of_typing (i := i) (q := q) inScope 0
    exact ⟨.relation signature xs⟩
  | freshness =>
    obtain ⟨a,t,name,subject⟩ := aligned
    exact ⟨.fresh name (.capture supplies_weakening subject)⟩
  | @forAll _ _ xs x body k a coll eq _ ih =>
    obtain ⟨Θ,joined,extended⟩ := aligned
    obtain ⟨child⟩ := ih (q := q+1) (extended k a coll)
    refine ⟨.each coll joined ?_⟩
    rw [under_implicit,shadow_eq D x (D xs) eq]
    exact child

/-- Each obligation can have its own local telescope. -/
def PremisesTyped (l : LanguageDef.Source) (relations : List LogicRelationDecl)
    (D : BinderScope) (δ : Declarations) (ps : List Premise) : Prop :=
  ∀ p ∈ ps, ∃ Δ, PremiseTyping l relations D δ Δ p ∧ Aligned l relations D Δ δ [] p

theorem conditions_of_typing {ps : List Premise}
    (typed : PremisesTyped l relations D δ ps) :
    Nonempty (Conditions (Typed l) relations D (implicitUses D) δ i ps) := by
  induction ps generalizing i with
  | nil => exact ⟨.nil⟩
  | cons p ps ih =>
    obtain ⟨_,formed,aligned⟩ := typed p (List.mem_cons_self ..)
    obtain ⟨head⟩ := condition_of_typing (i := i) (q := 0) formed aligned
    obtain ⟨tail⟩ := ih (i := i+1) (fun _ h => typed _ (List.mem_cons_of_mem _ h))
    exact ⟨.cons head tail⟩

theorem ordinary (binding : r.bindings = none) (typed : RuleTyping l r D s)
    (premises : PremisesTyped l relations D (premiseContext r) r.premises) :
    Nonempty (Schema (Typed l) relations r D s s) := by
  have pair := typed_sides binding typed
  refine ⟨⟨pair.left,pair.right,?_⟩⟩
  rw [convention,binding]
  exact Classical.choice (conditions_of_typing premises)

theorem ordinary_reads (binding : r.bindings = none) (typed : RuleTyping l r D s)
    (premises : PremisesTyped l relations D (premiseContext r) r.premises) :
    Nonempty (Schema (Reading l) relations r D s s) :=
  (ordinary binding typed premises).map (Schema.map chooseReading)

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.ordinary_reads
