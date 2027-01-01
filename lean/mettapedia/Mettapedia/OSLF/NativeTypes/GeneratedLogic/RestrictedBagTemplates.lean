module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagLanguage
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagTransfer
public import Mettapedia.OSLF.MeTTaIL.RigidSorts

/-!
# Sorted input and output patterns for reactions under restriction

Every capture comes from a data position of a declared sort. It may
occur under more local names in a product than at its binding site.
The added names are a weakening, while the original ones remain usable.
This includes a continuation changing its parent constructor and
enclosing body sort. Repeated inputs are tested in the rigid name sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match ReferenceStep

/-- All the local names of a template are bound at the declared name sort. -/
def locals (b : Block) (n : ℕ) (bound : List TypeExpr) : List TypeExpr :=
  List.replicate n (.base b.name) ++ bound

def declares (r : RewriteRule) (key : String) : Option TypeExpr :=
  (r.typeContext.find? (·.1 == key)).map Prod.snd

def captures (r : RewriteRule) (key : String) := captureDepth key 0 (captureSites r)

def relevant (r : RewriteRule) (key : String) := RigidArguments.repeated r.left key

structure Site (b : Block) (r : RewriteRule) (input : Bool) (n : ℕ) (ty : TypeExpr) (key : String) :
    Prop where
  sort : declares r key = some ty
  linear : relevant r key → ty = .base b.name
  present : key ∈ MatchOrder.pattern r.left
  place : ∃ k, captures r key = some k ∧ k ≤ n ∧ (input = true → k = n)

mutual
  inductive Shape (language : LanguageDef.Source) (b : Block) (r : RewriteRule) (input : Bool) :
      ℕ → TypeExpr → Pattern → Prop
    | slot {n sort key} : Site b r input n (.base sort) key →
        Shape language b r input n (.base sort) (.fvar key)
    | bound {n k} : k < n →
        Shape language b r input n (.base b.name) (.bvar k)
    | node {n op args} : op ∈ language.terms → ¬ UsesBareCollection op →
        Fields language b r input n op.params args →
        Shape language b r input n (.base op.category) (.apply op.label args)
    | bind {n out p} : Shape language b r input (n+1) (.base out) p →
        Shape language b r input n (.arrow (.base b.name) (.base out)) (.lambda none p)
    | parallel {n xs} : input = false → Terms language b r input n xs →
        Shape language b r input n (.base b.proc) (.collection .hashBag xs none)

  inductive Fields (language : LanguageDef.Source) (b : Block) (r : RewriteRule) (input : Bool) :
      ℕ → List TermParam → List Pattern → Prop
    | nil {n} : Fields language b r input n [] []
    | cons {n arg args param params ty} : MatchesParameterRepresentation param arg →
        parameterType? param = some ty → Shape language b r input n ty arg →
        Fields language b r input n params args →
        Fields language b r input n (param :: params) (arg :: args)

  inductive Terms (language : LanguageDef.Source) (b : Block) (r : RewriteRule) (input : Bool) :
      ℕ → List Pattern → Prop
    | nil {n} : Terms language b r input n []
    | cons {n p ps} : Shape language b r input n (.base b.proc) p →
        Terms language b r input n ps → Terms language b r input n (p :: ps)
end

variable (language : LanguageDef.Source) (b : Block) (r : RewriteRule) (input : Bool)

def site (n : ℕ) (ty : TypeExpr) (key : String) : Bool :=
  declares r key == some ty && (!relevant r key || ty == .base b.name) &&
    decide (key ∈ MatchOrder.pattern r.left) &&
    (captures r key).any (fun k => decide (k ≤ n) && (!input || k == n))

mutual
  def shape : ℕ → TypeExpr → Pattern → Bool
    | n, .base sort, .fvar key => site b r input n (.base sort) key
    | n, .base sort, .bvar k => sort == b.name && decide (k < n)
    | n, .base sort, .apply f xs => language.terms.any fun op =>
        op.label == f && op.category == sort && !usesBareCollection? op &&
          fields n op.params xs
    | n, .arrow (.base dom) (.base out), .lambda none p =>
        dom == b.name && shape (n+1) (.base out) p
    | n, .base sort, .collection .hashBag xs none =>
        !input && sort == b.proc && terms n xs
    | _,_,_ => false

  def fields : ℕ → List TermParam → List Pattern → Bool
    | _, [], [] => true
    | n, param :: ps, x :: xs =>
        matchesParameterRepresentation? param x &&
        (parameterType? param).any (fun ty => shape n ty x) && fields n ps xs
    | _,_,_ => false

  def terms : ℕ → List Pattern → Bool
    | _, [] => true
    | n, p :: ps => shape n (.base b.proc) p && terms n ps
end

variable {language b r input} {ty : TypeExpr} {n : ℕ}

theorem checked_site {key : String} (ok : site b r input n ty key) : Site b r input n ty key := by
  simp only [site,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true',Option.any_eq_true] at ok
  obtain ⟨⟨⟨decl,rigid⟩,present⟩,k,place,le,same⟩ := ok
  exact ⟨decl,fun h => rigid.resolve_left (by simp [h]),present,k,place,le,
    fun h => same.resolve_left (by simp [h])⟩

mutual
  theorem checked_shape {n : ℕ} {ty : TypeExpr} {p : Pattern} (ok : shape language b r input n ty p) :
      Shape language b r input n ty p := by
    unfold shape at ok
    split at ok
    · exact .slot (checked_site ok)
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨rfl,k⟩ := ok
      exact .bound k
    · simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
      obtain ⟨op,mem,⟨⟨rfl,rfl⟩,bare⟩,args⟩ := ok
      exact .node mem (fun use => by rw [(usesBareCollection?_eq_true_iff op).mpr use] at bare; contradiction)
        (checked_fields args)
    · simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,body⟩ := ok
      exact .bind (checked_shape body)
    · simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
      obtain ⟨⟨out,rfl⟩,ps⟩ := ok
      exact .parallel out (checked_terms ps)
    · contradiction
  termination_by sizeOf p

  theorem checked_fields {n : ℕ} {params : List TermParam} {ps : List Pattern}
      (ok : fields language b r input n params ps) : Fields language b r input n params ps := by
    unfold fields at ok
    split at ok
    · exact .nil
    · simp only [Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨⟨rep,ty,expected,head⟩,tail⟩ := ok
      exact .cons ((matchesParameterRepresentation?_eq_true_iff ..).mp rep) expected
        (checked_shape head) (checked_fields tail)
    · contradiction
  termination_by sizeOf ps

  theorem checked_terms {n : ℕ} {ps : List Pattern} (ok : terms language b r input n ps) :
      Terms language b r input n ps := by
    unfold terms at ok
    split at ok
    · exact .nil
    · obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (checked_shape head) (checked_terms tail)
  termination_by sizeOf ps
end

theorem Terms.each {ps : List Pattern} (rows : Terms language b r input n ps) :
    ∀ p ∈ ps, Shape language b r input n (.base b.proc) p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases rows with
    | cons h t =>
      intro q mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact h
      · exact ih t _ m

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
