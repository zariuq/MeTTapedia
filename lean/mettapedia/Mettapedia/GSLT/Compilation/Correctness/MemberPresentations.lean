module

public import Mettapedia.GSLT.Compilation.Correctness.MemberClasses
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mathlib.Data.List.Perm.Basic

/-!
# Transporting member proofs between presentations of a collection

Execution visits actual operands. The key used to compare two operands
forgets binder displays and applies the intrinsic laws of their nested
collections. A set has one position per key, a bag keeps each occurrence,
and a vector also fixes its position. The representation can choose any
order permitted by those laws.

Only a declared collection at a valid source occurrence licenses the
corresponding equation. A further user equation can make two additional
values equal, so the converse assumes the intrinsic theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

open Mettapedia.OSLF.MeTTaIL Syntax CanonicalBags ReferenceStep
open PremiseValues (Classes)

mutual

/-- Compute the member's key while descending into its fields. Binder
names are erased before their enclosing collection is ordered. -/
def key : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply op args => .apply op (keys args)
  | .lambda _ body => .lambda none (key body)
  | .multiLambda n _ body => .multiLambda n [] (key body)
  | .subst body arg => .subst (key body) (key arg)
  | .collection k xs rest => .collection k (arrange k (keys xs)) rest
termination_by structural p => p

def keys : List Pattern → List Pattern
  | [] => []
  | x :: xs => key x :: keys xs
termination_by structural xs => xs

end

theorem keys_eq_map (xs : List Pattern) : keys xs = xs.map key := by
  induction xs <;> simp_all [keys]

/-- The single traversal implements the existing structural theory
modulo binder spelling, including collections below binders. -/
theorem key_eq (p : Pattern) : key p = canon p.eraseBinderMetadata := by
  induction p using key.induct (motive_2 :=
    fun xs => keys xs = (Pattern.eraseBinderMetadataList xs).map canon) <;>
    simp_all only [key, keys, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList,
      List.map_cons, List.map_nil, canon]

#print axioms key_eq

def classes : Classes Pattern :=
  ⟨Setoid.ker key, fun p q => key p == key q, fun _ _ => beq_iff_eq⟩

def members (k : CollType) (xs : List Pattern) : List Pattern := classes.visits k xs

/-- Only the key changes. Every member is an actual source operand. -/
theorem operands (k : CollType) (xs : List Pattern) : (members k xs).Sublist xs := by
  cases k with
  | hashSet => exact classes.sublist xs
  | vec | hashBag => exact List.Sublist.refl _

def unique (k : CollType) (xs : List Pattern) := k = .hashSet → (xs.map key).Nodup

structure View (k : CollType) (xs ys : List Pattern) : Prop where
  contents : Presents k (xs.map key) (ys.map key)
  irredundant : unique k ys

variable {k : CollType} {xs ys zs : List Pattern}

def carrier (k : CollType) (xs : List Pattern) := Pattern.collection k xs none

theorem key_iff :
    key (carrier k xs) = key (carrier k ys) ↔ Presents k (xs.map key) (ys.map key) := by
  simp only [carrier, key, keys_eq_map, Pattern.collection.injEq, true_and, and_true]
  exact ⟨presents_of_arrange_eq,arrange_eq_of_presents⟩

def check (k : CollType) (xs ys : List Pattern) : Bool :=
  key (carrier k xs) == key (carrier k ys) &&
    (k != .hashSet || decide (ys.map key).Nodup)

theorem check_iff : check k xs ys ↔ View k xs ys := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,key_iff,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,fun set => h.2.resolve_left (not_not.mpr set)⟩,
    fun h => ⟨h.contents,or_iff_not_imp_left.mpr fun set => h.irredundant (not_not.mp set)⟩⟩

theorem computed (k : CollType) (xs : List Pattern) : View k xs (members k xs) := by
  cases k with
  | vec => exact ⟨rfl,fun h => nomatch h⟩
  | hashBag => exact ⟨List.Perm.refl _,fun h => nomatch h⟩
  | hashSet =>
    constructor
    · intro a
      constructor
      · intro found
        obtain ⟨x,seen,rfl⟩ := List.mem_map.mp found
        obtain ⟨y,mem,same⟩ := classes.classes xs x seen
        exact List.mem_map.mpr ⟨y,mem,Eq.symm (show key x = key y from same)⟩
      · exact fun present => (List.Sublist.map key (operands .hashSet xs)).subset present
    · intro _
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact classes.unique xs

theorem View.same (a : View k xs ys) (b : View k xs zs) :
    Presents k (ys.map key) (zs.map key) :=
  presents_of_arrange_eq ((arrange_eq_of_presents a.contents).symm.trans
    (arrange_eq_of_presents b.contents))

theorem View.order (a : View k xs ys) (b : View k xs zs) :
    (ys.map key).Perm (zs.map key) := by
  cases k with
  | vec => exact List.Perm.of_eq (a.same b)
  | hashBag => exact a.same b
  | hashSet =>
    exact (List.perm_ext_iff_of_nodup (a.irredundant rfl) (b.irredundant rfl)).mpr (a.same b)

open Mettapedia.GSLT.LanguageDef.EquationSemantics
open DerivedContexts (OneHoleContext)

private theorem law {l m : LanguageDef.Source} {s t : Pattern} (included : l.terms ⊆ m.terms)
    (derived : DerivedInstance l s t) : DerivedInstance m s t := by
  have algebra {r k a} (h : AlgebraRule l r k a) : AlgebraRule m r k a := by
    refine ⟨included h.authored,h.declared,h.selfSorted,?_⟩
    intro unit stated
    obtain ⟨u,mem,ok⟩ := h.unitAuthored unit stated
    exact ⟨u,included mem,ok⟩
  have typed {p c} (ok : SortedAt l p c) : SortedAt m p c := by
    obtain ⟨free,bound,h⟩ := ok
    exact ⟨free,bound,h.of_terms_subset included⟩
  cases derived with
  | bagPerm h v perm => exact .bagPerm (included h) (v.of_terms_subset included) perm
  | setPerm h v perm => exact .setPerm (included h) (v.of_terms_subset included) perm
  | setDedup h v => exact .setDedup (included h) (v.of_terms_subset included)
  | flatten h flag v => exact .flatten (algebra h) flag (typed v)
  | singleton h flag v => exact .singleton (algebra h) flag (typed v)
  | unitElim h flag v => exact .unitElim (algebra h) flag (typed v)
  | emptyUnit h flag v => exact .emptyUnit (algebra h) flag (typed v)

/-- A finite derivation using just structural equations is available
also under arbitrary additional conditional equations. The declared
grammar still licenses each collection operation at its actual site. -/
theorem structural {l : LanguageDef.Source} {env : Engine.RelationEnv} {s t : Pattern}
    (c : OneHoleContext) (registered : SourceCollections l s) (same : Same s t) :
    Equivalent env l (c.fill s) (c.fill t) := by
  let bare := {l with equations := []}
  have localSite : SourceCollections bare s :=
    registered.of_terms_subset (first := l) (second := bare) (fun _ h => h)
  have old := equivalent_fill c (equivalent_of_same (relEnv := env) localSite same)
  unfold Equivalent
  rw [← equivalent_fixed]
  generalize c.fill s = x at old ⊢
  generalize c.fill t = y at old ⊢
  induction old with
  | rel _ _ step =>
    cases step with
    | inContext focus h =>
      rcases h with written | derived
      · cases written <;> simp [bare] at *
      · exact Relation.EqvGen.rel _ _ (.apply focus (.inl (law (l := bare) (m := l) (fun _ h => h) derived)))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem View.reference {l : LanguageDef.Source} {env : Engine.RelationEnv} (v : View k xs ys)
    (c : OneHoleContext) (registered : SourceCollections l (carrier k xs).eraseBinderMetadata) :
    Equivalent env l (c.fill (carrier k xs).eraseBinderMetadata) (c.fill (carrier k ys).eraseBinderMetadata) :=
  structural c registered (by
    rw [Same, ← key_eq, ← key_eq]
    exact key_iff.mpr v.contents)

theorem view_iff {l : LanguageDef.Source} (env : Engine.RelationEnv) (plain : l.equations = [])
    (intrinsic : l.hasAlgebraDeclarations = false)
    (registered : SourceCollections l (carrier k xs).eraseBinderMetadata) :
    View k xs ys ↔ Equivalent env l (carrier k xs).eraseBinderMetadata
      (carrier k ys).eraseBinderMetadata ∧ unique k ys := by
  unfold Equivalent
  rw [equivalentSetoid_structural env l plain]
  change View k xs ys ↔ OnePass.Equivalent env l _ _ ∧ unique k ys
  rw [equivalent_iff_same plain intrinsic registered, Same, ← key_eq, ← key_eq]
  exact ⟨fun a => ⟨key_iff.mpr a.contents,a.irredundant⟩,
    fun a => ⟨key_iff.mp a.1,a.2⟩⟩

/-- Every checked proof stays available at exactly the corresponding
occurrence. Duplicate proofs need no common choice. A vector keeps the
original sequence of proofs. -/
theorem View.transport {E : Type} {R : Pattern → E → Prop} {source : List E}
    (a : View k xs ys) (b : View k xs zs)
    (respects : ∀ {p q e}, key p = key q → R p e → R q e)
    (proofs : List.Forall₂ R ys source) :
    ∃ target, target.Perm source ∧ (k = .vec → target = source) ∧ List.Forall₂ R zs target := by
  let byKey := fun t e => ∃ p, key p = t ∧ R p e
  have indexed : List.Forall₂ byKey (ys.map key) source :=
    List.forall₂_map_left_iff.mpr (proofs.imp fun p _ h => ⟨p,rfl,h⟩)
  have read {target} (checked : List.Forall₂ byKey (zs.map key) target) :
      List.Forall₂ R zs target := by
    refine (List.forall₂_map_left_iff.mp checked).imp ?_
    rintro z e ⟨p,same,old⟩
    exact respects same old
  by_cases vector : k = .vec
  · subst k
    have same : ys.map key = zs.map key := a.same b
    exact ⟨source,.refl _,fun _ => rfl,read (same ▸ indexed)⟩
  · obtain ⟨target,checked,reorder⟩ := List.perm_comp_forall₂ (b.order a) indexed
    exact ⟨target,reorder,fun h => (vector h).elim,read checked⟩

end Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.check_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.computed
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.View.reference
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.view_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.View.transport
