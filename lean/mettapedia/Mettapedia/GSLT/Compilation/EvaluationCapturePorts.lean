module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
public import Mettapedia.GSLT.Compilation.EvaluationScopedFocusedCommit
import all Mettapedia.GSLT.Compilation.EvaluationScopedFocusedCommit
public import Mettapedia.Data.List.OptionMapM

/-! # The retained reads of a capture rule lie inside the selected redex -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.Binding Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedEncoding (BindingContext fillContext)
open EvaluationScopedSchemaTerms (toFamily headsWith)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open private appended from Mettapedia.GSLT.Compilation.EvaluationScopedFocusedCommit

private theorem proper_site {S : Signature} {Γ : Ctx S} {ty : S.Srt} (term : Term S Γ ty)
    {p : List Nat} {part : PartTransfer.Located S (Γ,ty)} (proper : p ≠ [])
    (hit : PartTransfer.locate term p = some part) : EvaluationScopedRootRule.proper part.context = true := by
  cases p with
  | nil => exact (proper rfl).elim
  | cons i more =>
    cases term with
    | var => cases hit
    | op f args =>
      by_cases good : i < (S.arity f).length
      · cases child : PartTransfer.locate (ScopedEncoding.argumentsAt args ⟨i,good⟩) more with
        | none => simp [PartTransfer.locate,good,child] at hit
        | some v => simp [PartTransfer.locate,good,child] at hit; cases hit; rfl
      · simp [PartTransfer.locate,good] at hit

variable {l : LanguageDef.Source} {O : Type} {outer sort : TypeExpr}

/-- Each selected address is distinct from the take and yields the specified
subtree on the current live root. Repeated addresses are allowed for reads. -/
theorem captureReads_valid (table : List Nat) (o : O)
    (ctx : BindingContext (ObjectFamily l) ([],sort) ([],outer)) (red : Term (ObjectFamily l) [] sort)
    (ports : List Path) (proper : ∀ p ∈ ports, p ≠ []) (store : Store O) (live : o ∈ store.live)
    (label : store.label o = coded (headsWith l [] table) (fillContext ctx red)) {reads}
    (found : captureReads table o (EvaluationScopedRootRule.physicalPath (headsWith l [] table) ctx) red ports = some reads) :
    EvaluationReadReplacement.ValidReads store (o,EvaluationScopedRootRule.physicalPath (headsWith l [] table) ctx) reads := by
  let hc := headsWith l [] table
  let root := EvaluationScopedRootRule.physicalPath hc ctx
  intro x mem
  obtain ⟨p,member,hit⟩ := Mettapedia.Data.List.option_mapM_origin _ _ _ found x mem
  obtain ⟨part,located,last⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj last
  have inside := (EvaluationScopedRootRule.proper_iff hc part.context).mp (proper_site red (proper p member) located)
  refine ⟨fun eq => inside (List.append_right_eq_self.mp (congrArg Prod.snd eq)),live,?_⟩
  change part? (store.label o) (root ++ _) = some _
  rw [label,appended,EvaluationScopedRootRule.see_fill,Option.bind_some]
  have restored := PartTransfer.locate_readback red p part located
  exact restored ▸ EvaluationScopedRootRule.see_fill hc part.context part.value

/-- The footprint exists precisely when each requested position resolves, in
the order supplied. No default tree or fabricated position fills a missing read. -/
theorem captureReads_present (table : List Nat) (o : O) (root : Path) (red : Term (ObjectFamily l) [] sort)
    (ports : List Path) : (captureReads table o root red ports).isSome ↔
      ∀ p ∈ ports, (PartTransfer.locate red p).isSome := by
  induction ports with
  | nil => simp [captureReads]
  | cons p ps ih =>
    unfold captureReads at ih ⊢
    rw [List.mapM_cons]
    cases part : PartTransfer.locate red p with
    | none => simp [part]
    | some a => simp [part,Option.isSome_bind]

/-- Every captured position in a typed instance is accessible. One valuation
can supply multiple occurrences at different binder depths. -/
theorem captureReads_instance {j : Fin l.rewrites.length}
    (a : ScopedElaboration.SchemaElaboration.AuthoredSchema l j .left sort)
    (bodies : EvaluationCapturePaths.Body (signatureOf l) (ScopedElaboration.metaArities (l.rewrites.get j) a.spec))
    (table : List Nat) (o : O) (root : Path) :
    (captureReads table o root (toFamily (embed (instantiate bodies a.compiled.term))) (inputPorts a)).isSome :=
  (captureReads_present ..).mpr (EvaluationCapturePaths.accessible bodies a.compiled.term)

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
