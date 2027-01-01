module

public import Mettapedia.GSLT.Compilation.Correctness.IntrinsicTemplate
public import Mettapedia.GSLT.Compilation.Correctness.DeclaredRuleExecution

/-!
# Relating the pattern signature, the language signature and conditional execution

The pattern interpretation runs by binding in the intrinsic signature.
For a well-scoped schema its erasure is the scoped instantiator, at
every premise or result position and including failure. The language
typing and binding data then identify a term of the authored signature
with the same erasure as the intrinsic result of a conditional rewrite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IntrinsicTemplate

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.Binding PatternPresentation Execution
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open ScopedPatterns ScopedPremiseCorrespondence TypedTemplate

abbrev Key := String × List ℕ

def address : Annotate Key := fun x path _ => (x,path)

def openSlot (ambient : ℕ) (values : ScopedRuleMatching.Assignment) (fields : Operands) :
    Read Key ambient :=
  fun d slot => do
    let body ← ScopedRuleMatching.lookup values slot.1
    let args ← fields slot.1 slot.2 d
    Execution.apply body ambient d args

theorem view_exact (a : ℕ) (values : ScopedRuleMatching.Assignment) (fields : Operands) :
    view (openSlot a values fields) address = instanceAt a values fields := by
  funext x pos d
  simp only [view,openSlot,address,instanceAt,Option.bind_eq_bind]
  cases ScopedRuleMatching.lookup values x with
  | none => rfl
  | some v =>
    cases fields x pos d with
    | none => rfl
    | some args => exact erase_apply v a d args

def instantiate (a : ℕ) (values : ScopedRuleMatching.Assignment) (fields : Operands)
    (path : List ℕ) (d : ℕ) (p : Pattern) : Option (At a d) :=
  interpret (openSlot a values fields) d (lowerAt address path d p)

theorem erased (a : ℕ) (values : ScopedRuleMatching.Assignment) (fields : Operands)
    (path : List ℕ) (d : ℕ) (p : Pattern) (scope : p.isWellScopedAt (d + a)) :
    (instantiate a values fields path d p).map erase =
      (contextual a values fields).evaluate path d p := by
  rw [instantiate,sound _ _ _ _ _ scope,view_exact]
  rfl

theorem written_exact (a : ℕ) (values : ScopedRuleMatching.Assignment)
    (r : RewriteRule) (b : RuleBindingSpec) (site : RulePatternSite)
    (path : List ℕ) (d : ℕ) (p : Pattern) (scope : p.isWellScopedAt (d + a)) :
    (instantiate a values (written r b site) path d p).map erase =
      ScopedRuleMatching.instantiateAt? r b a site path d values p := by
  rw [erased _ _ _ _ _ _ scope, contextual_written]

theorem written_refusal (a : ℕ) (values : ScopedRuleMatching.Assignment)
    (r : RewriteRule) (b : RuleBindingSpec) (site : RulePatternSite)
    (path : List ℕ) (d : ℕ) (p : Pattern) (scope : p.isWellScopedAt (d + a)) :
    instantiate a values (written r b site) path d p = none ↔
      ScopedRuleMatching.instantiateAt? r b a site path d values p = none := by
  rw [← written_exact _ _ _ _ _ _ _ _ scope,Option.map_eq_none_iff]

variable {l : LanguageDef.Source} {f δ : FreeTypeContext} {A Γ : List TypeExpr}
    {s : TypeExpr} {p : Pattern} {bs : Bindings}
    {values : ScopedRuleMatching.Assignment} {fields : Operands}
    {r : RewriteRule} {b : RuleBindingSpec} {frame : Frame}

theorem scoped_at (a : ℕ) (typed : RestAwareTyping.HasType l δ Γ p s) :
    p.isWellScopedAt (Γ.length + a) := by
  have fits := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp typed.forget.isWellScopedAt
  exact (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)

theorem typed_field (port : ℕ) (path : List ℕ)
    (typed : RestAwareTyping.HasType l δ Γ p s) (canon : p.hasCanonicalBinderMetadata)
    (ok : Covers l δ (Applies l f A bs values fields (frame.sending bs port)) path Γ p s) :
    ∃ (obj : OpenPattern l f (Γ ++ A) s) (v : At A.length Γ.length),
      instantiate A.length values fields path Γ.length p = some v ∧
        erase v = obj.val ∧ frame.instantiate port bs path Γ.length p = some (erase v) := by
  obtain ⟨obj,direct,compiled⟩ := field port path typed canon ok
  rw [← erased _ _ _ _ _ _ (scoped_at A.length typed)] at direct
  obtain ⟨v,start,eq⟩ := Option.map_eq_some_iff.mp direct
  exact ⟨obj,v,start,eq,eq.symm ▸ compiled⟩

theorem typed_step {env : Engine.RelationEnv} {i : Fin l.rewrites.length}
    {subject : Pattern} {initial : Bindings} {proofs : List Witness}
    (member : l.rewrites.get i = r) (decl : r.bindings = some b)
    (matched : initial ∈ Inputs.schematic.matchLeft r subject)
    (conditions : PremisesValid env l (Inputs.schematic.start r) initial r.premises proofs bs)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext)
      (Declared l FreeTypeContext.empty A r b bs) [] [] r.right s) :
    ∃ (obj : Term (BindingSyntax.signatureOf l) A s) (v : At A.length 0),
      instantiate A.length (bodies r b bs A) (resultArgs r b bs) [] 0 r.right = some v ∧
      erase v = BindingSyntax.erase obj ∧
      StepValid env l subject (.rule i.val initial proofs) (erase v) ∧
      emit ((RequestInputs.translate .schematic env l).rules.get i).right bs = some (erase v) := by
  obtain ⟨obj,step,direct,compiled⟩ := declared_step member decl matched conditions typed canon ok
  rw [← erased _ _ _ _ 0 _ (scoped_at A.length typed)] at direct
  obtain ⟨v,start,eq⟩ := Option.map_eq_some_iff.mp direct
  refine ⟨obj,v,start,eq,?_⟩
  rw [eq]
  exact ⟨step,compiled⟩

end Mettapedia.GSLT.Compilation.Correctness.IntrinsicTemplate
