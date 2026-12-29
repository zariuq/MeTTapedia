module

public import Mettapedia.Languages.Lean.Spec.TelescopeComparison
public import Mettapedia.Languages.Lean.Spec.MethodConclusion
public import Mettapedia.Languages.Lean.Spec.Versions.CanonicalRecursion

/-!
# Comparing method binders as written and as declared

Recursive fields are displayed by a telescope ending in a use of the
abstract family. The declaration may instead use a convertible domain.
Keep the declaration's field and method contexts throughout, and move
the comparison of each domain across the earlier motives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.DisplayedMethods

open Expr Lean4Lean Revision Block
open ConstructorStage (Data)
open MotiveTyping (params context)
open RecursivePremise (fields types)
open MethodConclusion (body object result ihs afterFields methods)
open Recursors (Policy)
open TelescopeComparison (Related)
open CanonicalRecursion (display constructor)

variable {t : Theory} {r : Layout.Request} {i j : Nat} {c : Constructor}

theorem count (d : InductDecl) : (display d).nminors = d.nminors := by
  rw [InductDecl.nminors,CanonicalRecursion.constructors,List.length_map,InductDecl.nminors]

theorem motive (d : InductDecl) (p : Policy) : p.motive (display d) = p.motive d := by
  funext j
  rw [Policy.motive,CanonicalRecursion.indices,CanonicalRecursion.applied,Policy.motive]
  rfl

theorem motives (d : InductDecl) (p : Policy) : p.motives (display d) = p.motives d := by
  rw [Policy.motives,CanonicalRecursion.ntypes,motive,Policy.motives]

theorem major (d : InductDecl) (p : Policy) :
    MotiveTyping.major (display d) p = MotiveTyping.major d p := by
  funext j
  simp only [MotiveTyping.major,MotiveTyping.indices,CanonicalRecursion.indices,
    CanonicalRecursion.ntypes,CanonicalRecursion.applied,count]
  rfl

theorem recursive (d : InductDecl) (p : Policy) (call : Bool) (nf : Nat) :
    p.recursiveField (display d) call nf = p.recursiveField d call nf := by
  funext ⟨k,xs,j,is⟩
  simp only [Policy.recursiveField,Policy.head,CanonicalRecursion.recursor,CanonicalRecursion.ntypes,count]
  rfl

theorem hypotheses (d : InductDecl) (p : Policy) (c : Constructor) :
    ihs (display d) p (constructor d c) = ihs d p c := by
  simp only [ihs,RecursivePremise.hypotheses,constructor,CanonicalRecursion.locations,
    CanonicalRecursion.length,recursive]

theorem unchanged (d : InductDecl) (p : Policy) (i k : Nat) (c : Constructor) :
    body (display d) p i k (constructor d c) = body d p i k c := by
  have length : (constructor d c).fields.length = c.fields.length := CanonicalRecursion.length d 0 _
  simp only [body,object,result,MotiveTyping.variableAt,CanonicalRecursion.ntypes,
    length,CanonicalRecursion.constant]
  rfl

theorem domains (stage : Data t r) (entry : (i,c) ∈ r.d.ctors) (p : Policy) (Δ : List Expr) :
    (familyJ t r.safety).TelDefEq (p.arity r.d) (Δ ++ params r.d p)
      (fields (display r.d) p Δ.length (constructor r.d c).fields)
      (fields r.d p Δ.length c.fields) := by
  have original := (ConstructorTelescopes.constructor_domains (stage.constructor entry)).2.1
  rw [← CanonicalRecursion.types] at original
  have moved := TelescopeComparison.reindex (d := r.d) p original
  rw [List.map_reverse,List.map_map,List.map_map] at moved
  exact TelescopeComparison.shift stage.closed (TelescopeMovement.insert _ Δ) moved

theorem end_type (stage : Data t r) (entry : (i,c) ∈ r.d.ctors) (p : Policy) :
    (familyJ t r.safety).IsType (p.arity r.d) (afterFields r.d p c)
      (forallTel (ihs r.d p c) (body r.d p i (ihs r.d p c).length c)) := by
  apply FamilyDomains.close
  · have ready := RecursivePremise.all stage.closed (stage.constructor entry).1 p
    simpa only [ihs,context,afterFields,List.append_assoc] using ready
  · simpa only [List.length_reverse] using MethodConclusion.conclusion stage entry p (ihs r.d p c).reverse

theorem method (stage : Data t r) (entry : (i,c) ∈ r.d.ctors) (p : Policy) :
    Related t r.safety (p.arity r.d) ((p.motives r.d).reverse ++ params r.d p)
      (p.minor (display r.d) i (constructor r.d c)) (p.minor r.d i c) := by
  have tel := domains stage entry p (p.motives r.d).reverse
  rw [List.length_reverse,MotiveTyping.amount] at tel
  rw [MethodConclusion.form,MethodConclusion.form,hypotheses,unchanged,CanonicalRecursion.ntypes]
  exact TelescopeComparison.compare tel (end_type stage entry p)


theorem all_methods (stage : Data t r) (p : Policy) :
    (familyJ t r.safety).TelDefEq (p.arity r.d) ((p.motives r.d).reverse ++ params r.d p)
      (methods (display r.d) p) (methods r.d p) := by
  let J := Related t r.safety (p.arity r.d) ((p.motives r.d).reverse ++ params r.d p)
  have pairs (rows : List (Nat × Constructor)) (subset : rows ⊆ r.d.ctors) :
      List.Forall₂ J (rows.map fun q => p.minor (display r.d) q.1 (constructor r.d q.2))
        (rows.map fun q => p.minor r.d q.1 q.2) := by
    induction rows with
    | nil => exact .nil
    | cons h rows ih =>
      exact .cons (method stage (subset List.mem_cons_self) p)
        (ih (fun _ m => subset (List.mem_cons_of_mem _ m)))
  have rows := TelescopeComparison.independent stage.closed
    (pairs r.d.ctors (List.Subset.refl _)) []
  rw [methods,methods,CanonicalRecursion.constructors,List.map_map]
  exact rows

theorem binders (stage : Data t r) (p : Policy) :
    (familyJ t r.safety).TelDefEq (p.arity r.d) [] (p.prefixTel (display r.d)) (p.prefixTel r.d) := by
  have original := MethodConclusion.binders stage p
  rw [Policy.prefixTel,FamilyDomains.split] at original
  rw [Policy.prefixTel,Policy.prefixTel,motives]
  refine TelescopeComparison.append (TelescopeComparison.reflexive original.1) ?_
  rw [List.reverse_append,List.append_nil]
  exact all_methods stage p

/-- Conversion between the actual recursor's type and the signature
whose recursive argument domains the source presentation reads.
Only premises of a checked block are required. -/
theorem signature (stage : Data t r) (inside : i < r.d.ntypes) (p : Policy) :
    Related t r.safety (p.arity r.d) [] (p.signature (display r.d) i) (p.signature r.d i) := by
  have item := List.getElem?_eq_getElem (show i < r.d.types.length from inside)
  have tail := MotiveTyping.major_type stage.toHeaderStage item p (methods r.d p).reverse
    ((List.length_reverse ..).trans (MethodConclusion.amount ..))
  rw [Policy.signature,Policy.signature,forallTel_append,forallTel_append]
  change Related t r.safety (p.arity r.d) []
    (forallTel (p.prefixTel (display r.d)) (MotiveTyping.major (display r.d) p i))
    (forallTel (p.prefixTel r.d) (MotiveTyping.major r.d p i))
  rw [major]
  refine TelescopeComparison.compare (binders stage p) ?_
  rw [List.append_nil,Policy.prefixTel,List.reverse_append,List.reverse_append,← List.append_assoc]
  exact tail

end Mettapedia.Languages.Lean.Spec.DisplayedMethods
