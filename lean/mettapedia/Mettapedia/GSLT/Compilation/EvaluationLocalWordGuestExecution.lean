module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuest
public import Mettapedia.GSLT.Compilation.DemandFrameCompression
public import Mettapedia.OSLF.MeTTaIL.ScopedStepPremise

/-! # Public beta queries through capture-avoiding scope operations

A request from the native reader erases binder displays. On each recognized
source root, the compact demand closure answers with precisely its reference
reduct under that erasure. Additional genuine demands may share the store.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest
open Mettapedia.OSLF.MeTTaIL Syntax Substitution
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (encode)
open Uniform.DemandTransformation (answer demand)

theorem erase_contract (a b : Pattern) :
    (instantiateBVar a b).eraseBinderMetadata = instantiateBVar a.eraseBinderMetadata b.eraseBinderMetadata := by
  rw [←ContextSubstitution.substitute_single_eq_instantiateBVar, ←ContextSubstitution.substitute_single_eq_instantiateBVar,
    eraseBinderMetadata_substitute]
  congr 1
  funext i
  cases i <;> rfl

private theorem abs_erased {h : String} {f b : Pattern}
    (eq : f.eraseBinderMetadata = .apply h [.lambda none b]) :
    ∃ d b₀, f = .apply h [.lambda d b₀] ∧ b₀.eraseBinderMetadata = b := by
  cases f <;> simp only [Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map] at eq <;> try contradiction
  rename_i label args
  obtain ⟨rfl,slots⟩ := Pattern.apply.inj eq
  cases args with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨el,tail⟩ := List.cons.inj slots
    obtain rfl : xs = [] := by simpa using tail
    cases x <;> simp only [Pattern.eraseBinderMetadata] at el <;> try contradiction
    exact ⟨_,_,rfl,(Pattern.lambda.inj el).2⟩

private theorem operands_erased {n : Beta.Names} {t g a}
    (eq : t.eraseBinderMetadata = n.app g a) :
    ∃ f x, t = n.app f x ∧ f.eraseBinderMetadata = g ∧ x.eraseBinderMetadata = a := by
  cases t <;> simp only [Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,Beta.Names.app] at eq <;>
    try contradiction
  rename_i h args
  obtain ⟨rfl,slots⟩ := Pattern.apply.inj eq
  cases args with
  | nil => cases layout : n.functionLast <;> simp [layout] at slots
  | cons x more =>
    cases more with
    | nil => cases layout : n.functionLast <;> simp [layout] at slots
    | cons y rest =>
      cases layout : n.functionLast <;> simp [layout] at slots <;> obtain ⟨hx,hy,rfl⟩ := slots
      · exact ⟨x,y,by simp [Beta.Names.app,layout],hx,hy⟩
      · exact ⟨y,x,by simp [Beta.Names.app,layout],hy,hx⟩

private theorem erase_app (n : Beta.Names) (f a : Pattern) :
    (n.app f a).eraseBinderMetadata = n.app f.eraseBinderMetadata a.eraseBinderMetadata := by
  cases h : n.functionLast <;> simp [Beta.Names.app,h,Pattern.eraseBinderMetadata]

/-- Every physical guest request has the same outputs as the actual ordered
reference frontier after canonicalizing the binder displays at the boundary. -/
theorem compact_root_iff (p : Program) {rule n} (table : p.presentation.rewrites = [rule])
    (recognized : Beta.read rule = some n) (R : Relations) (requests : Multiset (Nat × Expr)) (t : Pattern)
    (asked : (relation,encode t.eraseBinderMetadata) ∈ requests) (output : Expr) :
    answer relation (encode t.eraseBinderMetadata) output ∈ RuleSyntax.SetStoreClosure.closure
      (DemandFrameCompression.compactConsequence (R := R) (p := program n))
      (requests.map (fun q => demand q.1 q.2)).toFinset ↔
      ∃ w v, (w,v) ∈ p.interface.roots t ∧ output = encode v.eraseBinderMetadata := by
  rw [DemandFrameCompression.answers_iff R _ _ _ _ _ asked,derives_iff,Beta.scan p table recognized]
  constructor
  · rintro ⟨b,a,shape,out⟩
    obtain ⟨f,x,rfl,head,arg⟩ := operands_erased shape
    obtain ⟨d,y,rfl,body⟩ := abs_erased head
    have read := (Beta.redex_iff n _ y x d).mpr rfl
    refine ⟨ReferenceStep.Witness.rule 0 (n.captures y x) [],instantiateBVar x y,by simp [Beta.contractum,read],?_⟩
    simpa [erase_contract,arg,body] using out
  · rintro ⟨w,v,atRoot,out⟩
    cases read : Beta.redex? n t with
    | none => simp [Beta.contractum,read] at atRoot
    | some triple =>
      obtain ⟨d,b,a⟩ := triple
      obtain rfl := (Beta.redex_iff ..).mp read
      obtain ⟨_,rfl⟩ := (by simpa [Beta.contractum,read] using atRoot :
        w = _ ∧ v = instantiateBVar a b)
      exact ⟨_,_,by simp [erase_app,Pattern.eraseBinderMetadata],out.trans (congrArg encode (erase_contract ..))⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest
