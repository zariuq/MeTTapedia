module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap

/-! # An open part shared inside and outside the binder

These controls construct a finite heap, rather than assuming a read from
a possibly nonexistent world. The outside occurrence points directly to the
very same handle as the selected child of the abstraction. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap
open Presentation.Payloads (Term Head)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Position (Context exportTerm?)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term (supportedAt)

theorem shared_world (c : Context Head) (t : Term) :
    ∃ w : World Bool, w.sees true = some (encode (c.fill t)) ∧ w.sees false = some (encode t) ∧
      follow? w.heap (w.roots.target true) (shell c).path = some (w.roots.target false) := by
  obtain ⟨h,vs,i,lay,entry⟩ := allocate_value (encode (c.fill t)) Layout.empty
  have layout : Layout h vs := by simpa using lay
  have hit : vs[i]? = some (encode (c.fill t)) := by simpa using entry
  have reaches := (follow_exact layout hit (shell c).path).trans (focus_exact c t)
  cases child : follow? h i (shell c).path with
  | none => simp [child] at reaches
  | some j =>
    have atJ : vs[j]? = some (encode t) := by simpa [child] using reaches
    let roots : Roots Bool Nat := ⟨Finset.univ, fun b => if b then i else j⟩
    let w : World Bool := ⟨h,vs,layout,roots, fun b _ => by
      cases b
      · exact (List.getElem?_eq_some_iff.mp atJ).choose
      · exact (List.getElem?_eq_some_iff.mp hit).choose⟩
    exact ⟨w,by simpa [w,World.sees,Roots.read,roots] using hit,
      by simpa [w,World.sees,Roots.read,roots] using atJ,child⟩

def lam : Context Head := .child (.symbol 1) [] 1 .hole .nil

/-- An ambient index zero must become one inside the lambda. Raw, unshifted
plugging would ALSO pass a scope check, but silently capture the index. -/
theorem scope_alone_misses_capture :
    supportedAt 1 (lam.fill (.idx 0)) = true ∧
    supportedAt 1 (lam.fill (lam.importTerm (.idx 0))) = true ∧
    exportTerm? 0 1 (.idx 0 : Term) = none ∧
    exportTerm? 0 1 (lam.importTerm (.idx 0)) = some (.idx 0) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem alias_across_binder :
    ∃ w next : World Bool,
      follow? w.heap (w.roots.target true) (shell lam).path = some (w.roots.target false) ∧
      w.sees true = some (encode (lam.fill (.idx 0))) ∧
      Changes w true (shell lam).path (encode (.idx 1)) next ∧
      next.sees true = some (encode (lam.fill (.idx 1))) ∧
      next.sees false = some (encode (.idx 0)) := by
  obtain ⟨w,src,outer,shared⟩ := shared_world lam (.idx 0)
  obtain ⟨_,next,run,views⟩ := import_exact w true lam (.idx 0) (.idx 0) 1 src rfl rfl
  have shifted : lam.importTerm (.idx 0) = .idx 1 := rfl
  exact ⟨w,next,shared,src,run,by simpa [shifted] using views true,by simpa [outer] using views false⟩

/-- A two-binder field crosses two scopes in ONE graph descent. Inside the
imported term, its own binder's zero stays zero while the free one moves. -/
theorem multibinder_nested_rhs :
    let c : Context Head := .child (.symbol 2) [] 2 .hole .nil
    let rhs : Term := .node (.symbol 3) (.cons 1 (.idx 0) (.cons 1 (.idx 1) .nil))
    c.importTerm rhs = .node (.symbol 3) (.cons 1 (.idx 0) (.cons 1 (.idx 3) .nil)) ∧
      exportTerm? 0 2 (c.importTerm rhs) = some rhs := ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap
