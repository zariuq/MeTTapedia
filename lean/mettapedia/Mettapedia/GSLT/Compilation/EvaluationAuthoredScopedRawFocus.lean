module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedPlug
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSingleRaw

/-! # The raw source word at a licensed port of the physical machine

A canonical outer input determines a canonical object at the focus sort.
On an unrestricted write, the physical output word is the raw source
match/reduct word at the focus with the original continuation plugged
around each result. The claimed scope is one source row at that sort.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax ScopedRuleMatching
open ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open ScopedEncoding (BindingContext fillContext)
open EvaluationScopedSchemaTerms (object toFamily toListSchema list_roundtrip)
open Control.AuthoredEvaluation (Spec)
open Mettapedia.Machines.Refocusing (Context)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr} (c : Program l n ty)
variable {s : Spec} {k} (ctx : Context s.declaration.signature () k) {root : String} (focus : Pattern)

private theorem local_value (child : Term (signatureOf l) [] ty) (canon : CanonicalObject child) (view : erase child = focus)
    (v : Pattern) : c.run? focus = some v ↔
      ∃ u, EvaluationScopedRootRule.Contracts c.generated.rule (object child) u ∧ readback (toListSchema u) = v := by
  obtain ⟨z,read⟩ := Option.isSome_iff_exists.mp <|
    (reifyTarget?_canonical_iff l (l.rewrites.get n) c.input.spec [] focus ty).mpr ⟨child,canon,view⟩
  have same : z.term = child := CanonicalObject.erase_injective (l.rewrites.get n) c.input.spec z.canonical canon (z.readback.trans view.symm)
  have incoming : toFamily z.compiled.term = object child :=
    (congrArg toFamily z.projection.embedding.symm).trans (congrArg (fun t => object t) same)
  rw [c.run_exact,read]; simp only [Option.some.injEq,exists_eq_left',incoming]

private theorem at_sort {r d} {obj : Term (signatureOf l) [] (.base root)}
    (cut : EvaluationScopedFocusReadback.Cut obj r d ctx focus) (requested : TypeExpr) (same : .base cut.sort = requested) :
    ∃ (child : Term (signatureOf l) [] requested)
      (f : BindingContext (EvaluationScopedFocusReadback.Sig l r d) ([],requested) ([],.base root)),
      CanonicalObject child ∧ erase child = focus ∧
      PartTransfer.atAs? (object obj) (PositionedEvaluation.shell s.declaration ctx).path ([],requested) = some (f,object child) ∧
      ∀ v, readback (toListSchema (fillContext f v)) = ctx.plug (readback (toListSchema v)) := by
  cases same
  exact ⟨cut.child,cut.context,cut.typed,cut.view,cut.atPort,cut.replace⟩

/-- The source focus sort selects the row instance. The context determines
the address and plugs the raw results after binder-label erasure. -/
theorem Program.raw_focus_word (derived : derive? l n ty = some c)
    {shape : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some shape)
    (base : EvaluationMachineLowering.BaseSlotsFor l s)
    (obj : Term (signatureOf l) [] (.base root)) (typed : CanonicalObject obj) (whole : erase obj = ctx.plug focus)
    {O : Type} [DecidableEq O] (table : List Nat) (store : Store O) (o : O) (history : EquationStore Tree)
    (live : o ∈ store.live) (original : store.label o = coded (c.headsAt table) (object obj))
    (ok : consistent? history = true) :
    ∃ cut : EvaluationScopedFocusReadback.Cut obj (l.rewrites.get n) c.input.spec ctx focus,
      TypeExpr.base cut.sort = ty →
        ((c.fireAt? table (object obj) (PositionedEvaluation.shell s.declaration ctx).path focus store o history
          (fun _ => true)).map Event.answer).toList =
        (((matchRuleAt (l.rewrites.get n) c.input.spec 0 focus).filterMap
          (fun raw => (reduct? (l.rewrites.get n) c.input.spec 0 raw).map Pattern.eraseBinderMetadata)).map ctx.plug) := by
  obtain ⟨cut⟩ := EvaluationScopedFocusReadback.context_cut (r := l.rewrites.get n) (d := c.input.spec)
    base ctx obj typed focus whole
  refine ⟨cut,fun agrees => ?_⟩
  obtain ⟨child,f,canon,view,at_,rebuild⟩ := at_sort ctx focus cut ty agrees
  have reified := (reifyTarget?_canonical_iff l (l.rewrites.get n) c.input.spec [] focus ty).mpr ⟨child,canon,view⟩
  rw [c.single_raw_word derived syntax_ focus reified]
  refine Eq.trans (congrArg Option.toList ?_) (Option.toList_map (o := c.run? focus) (f := fun t => ctx.plug t))
  apply Option.ext
  intro v
  refine Option.map_eq_some_iff.trans (Iff.trans ?_ (Option.map_eq_some_iff (f := fun t => ctx.plug t) (x := c.run? focus)).symm)
  rw [c.fireAt_exact]
  have ref : readback (toListSchema (object (M := ScopedElaboration.metaArities (language := l) (l.rewrites.get n) c.input.spec) child)) = focus :=
    (congrArg readback (list_roundtrip _)).trans ((readback_embed child).trans view)
  constructor
  · rintro ⟨_,_,_,cx,red,t,found,_,law,_,rfl⟩
    cases Option.some.inj (at_.symm.trans found)
    exact ⟨_,(local_value c focus child canon view _).mpr ⟨t,law,rfl⟩,(rebuild t).symm⟩
  · rintro ⟨u,run,rfl⟩
    obtain ⟨t,law,rfl⟩ := (local_value c focus child canon view u).mp run
    exact ⟨live,original,(consistent_iff _).mp ok,f,object child,t,at_,ref,law,rfl,rebuild t⟩

#print axioms Program.raw_focus_word
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
