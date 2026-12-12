module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegrationSyntax
public import Mettapedia.Machines.ResourceWeakInterning

/-! # Live interning of binding trees and capture-avoiding application
A handle denotes structural content in its heap. Binding fields retain their
declared depths. The caller supplies live inputs and fresh storage on a miss.
No address law crosses heaps or reclamation. This is a specification at the
content boundary, not a proof of an in-place native DAG traversal.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning
open Mettapedia.Machines.ResourceWeakInterning
open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax

protected abbrev Tree := Presentation.Payloads.Term
protected abbrev Bank := Mettapedia.Machines.ResourceWeakInterning.State Nat Nat Interning.Tree
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning (Bank)

protected instance treeEq : DecidableEq Interning.Tree := fun a b =>
  decidable_of_iff (Presentation.Payloads.termPattern a = Presentation.Payloads.termPattern b)
    ⟨fun h => Option.some.inj (by
      simpa only [Presentation.Payloads.readTerm_pattern] using congrArg Presentation.Payloads.readTerm h),
      congrArg _⟩

/-- Look up all input handles; a refused graft never creates an output entry. -/
def applyHandles (bank : Bank) (owner fresh arity : Nat) (args : List Nat) (body : Nat) :
    Option (Nat × Bank) := do
  let bodyTree ← readContent bank.heap body
  let argTrees ← args.mapM (readContent bank.heap)
  let result ← SignatureIndexedABT.ScopedApplication.graft arity argTrees bodyTree
  return intern bank owner result 1 fresh

theorem decoded_graft (bank : Bank) (owner fresh arity body : Nat) (args : List Nat)
    (bt : Interning.Tree) (atrees : List Interning.Tree) (bodyLive : readContent bank.heap body = some bt)
    (argLive : args.mapM (readContent bank.heap) = some atrees) (valid : CacheValid bank.heap bank.cache)
    (room : fresh ∉ bank.heap.allocated) :
    (applyHandles bank owner fresh arity args body).bind (fun r => readContent r.2.heap r.1) =
      SignatureIndexedABT.ScopedApplication.graft arity atrees bt := by
  cases h : SignatureIndexedABT.ScopedApplication.graft arity atrees bt with
  | none => simp [applyHandles,bodyLive,argLive,h]
  | some value =>
    simpa [applyHandles,bodyLive,argLive,h] using
      (intern_correct bank owner value 1 fresh valid (fun _ => room)).1

theorem intrinsic_readback {S : Signature} [DecidableEq S.Srt]
    (code : Presentation.Intrinsic.HeadPresentation S)
    {ps ctx : Ctx S} {sort : S.Srt} (term : Term S ps sort)
    (args : Args S (ps.map (fun p => ([],p))) ctx)
    (bank : Bank) (owner fresh body : Nat) (handles : List Nat)
    (bodyLive : readContent bank.heap body = some (Presentation.Intrinsic.lower code term))
    (argLive : handles.mapM (readContent bank.heap) = some
      ((CommonABT.lowerSpine args).map (SignatureIndexedABT.mapHeads (code.view (sort := ())))))
    (valid : CacheValid bank.heap bank.cache) (room : fresh ∉ bank.heap.allocated) :
    (applyHandles bank owner fresh ps.length handles body).bind (fun r => readContent r.2.heap r.1) =
      some (Presentation.Intrinsic.lower code (bind (argsToSub args) term)) :=
  (decoded_graft bank owner fresh _ _ _ _ _ bodyLive argLive valid room).trans (Syntax.intrinsic_graft code term args)

theorem no_handle_on_refusal (bank : Bank) (owner fresh arity body : Nat) (args : List Nat)
    (bt : Interning.Tree) (atrees : List Interning.Tree) (bodyLive : readContent bank.heap body = some bt)
    (argLive : args.mapM (readContent bank.heap) = some atrees)
    (refused : SignatureIndexedABT.ScopedApplication.graft arity atrees bt = none) :
    applyHandles bank owner fresh arity args body = none := by simp [applyHandles,bodyLive,argLive,refused]

/-- At one live table, a returned address is the previously interned
one iff the two authored patterns are alpha-equivalent. Equality of hash
buckets is not a premise; addresses of unequal immutable trees cannot alias. -/
theorem live_address_iff_alpha (bank : Bank) (owner fresh addr : Nat) (x y : Pattern)
    (entry : find (Presentation.Binding.lowerPattern x) bank.cache = some addr)
    (valid : CacheValid bank.heap bank.cache) (room : fresh ∉ bank.heap.allocated) :
    (intern bank owner (Presentation.Binding.lowerPattern y) 1 fresh).1 = addr ↔ x.AlphaEquiv y := by
  rw [← Presentation.Binding.lowerPattern_eq_iff_alpha]
  have old := find_reads_content _ _ valid _ _ entry
  cases hy : find (Presentation.Binding.lowerPattern y) bank.cache with
  | none =>
    simp only [intern,hy]
    constructor
    · intro same
      exact False.elim (room (same ▸ readContent_allocated _ _ _ old))
    · intro same
      rw [← same,entry] at hy
      contradiction
  | some other =>
    simp only [intern,hy]
    constructor
    · intro same
      subst other
      exact Option.some.inj (old.symm.trans (find_reads_content _ _ valid _ _ hy))
    · intro same
      rw [← same,entry] at hy
      exact (Option.some.inj hy).symm

#print axioms intrinsic_readback
#print axioms live_address_iff_alpha

namespace Controls
protected def emptyBank : Bank := Mettapedia.Machines.ResourceWeakInterning.Controls.empty
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning.Controls (emptyBank)
protected def openBody : Interning.Tree := .node (.symbol 0) (.cons 1 (.idx 1) .nil)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning.Controls (openBody)
protected def shifted : Interning.Tree := .node (.symbol 0) (.cons 1 (.idx 3) .nil)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning.Controls (shifted)
protected def ready : Bank :=
  let first := intern emptyBank 0 openBody 1 4
  (intern first.2 0 (.idx 2) 1 5).2
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning.Controls (ready)

/-- Inserting an open argument under one binder shifts its index, not its
head. An unavailable argument or the wrong arity cannot return any handle. -/
theorem open_application :
    ((applyHandles ready 1 6 1 [5] 4).bind (fun r => readContent r.2.heap r.1)) = some shifted ∧
      (applyHandles ready 1 6 1 [99] 4).isNone ∧ (applyHandles ready 1 6 2 [5] 4).isNone := by decide +kernel

protected def bound (name : String) : Pattern := .lambda (some name) (.bvar 0)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning.Controls (bound)
protected def outer : Pattern := .lambda (some "unused") (.bvar 1)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning.Controls (outer)

theorem alpha_shares_but_scope_separates :
    let first := intern emptyBank 0 (Presentation.Binding.lowerPattern (bound "x")) 1 4
    (intern first.2 1 (Presentation.Binding.lowerPattern (bound "y")) 1 5).1 = first.1 ∧
      (intern first.2 1 (Presentation.Binding.lowerPattern outer) 1 5).1 ≠ first.1 := by
  dsimp only
  have hEntry : find (Presentation.Binding.lowerPattern (bound "x"))
      (intern emptyBank 0 (Presentation.Binding.lowerPattern (bound "x")) 1 4).2.cache =
      some (intern emptyBank 0 (Presentation.Binding.lowerPattern (bound "x")) 1 4).1 :=
    find_after_intern emptyBank 0 _ 1 4
  have hValid : CacheValid
      (intern emptyBank 0 (Presentation.Binding.lowerPattern (bound "x")) 1 4).2.heap
      (intern emptyBank 0 (Presentation.Binding.lowerPattern (bound "x")) 1 4).2.cache :=
    (intern_correct emptyBank 0 _ 1 4 Mettapedia.Machines.ResourceWeakInterning.Controls.empty_cache_valid
      (by simp [emptyBank, Mettapedia.Machines.ResourceWeakInterning.Controls.empty,
        Mettapedia.Machines.ResourceWeakInterning.Controls.emptyHeap])).2.2
  have hRoom : (5 : Nat) ∉ (intern emptyBank 0 (Presentation.Binding.lowerPattern (bound "x")) 1 4).2.heap.allocated := by
    simp [intern, find, emptyBank, Mettapedia.Machines.ResourceWeakInterning.Controls.empty,
      Mettapedia.Machines.ResourceWeakInterning.Controls.emptyHeap, putLeaf]
  refine ⟨(live_address_iff_alpha _ 1 5 _ (bound "x") (bound "y") hEntry hValid hRoom).mpr rfl, ?_⟩
  intro hSame
  have hAlpha := (live_address_iff_alpha _ 1 5 _ (bound "x") outer hEntry hValid hRoom).mp hSame
  simp [Pattern.AlphaEquiv, bound, outer, Pattern.eraseBinderMetadata] at hAlpha
end Controls
#print axioms Controls.open_application
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegration.Interning
