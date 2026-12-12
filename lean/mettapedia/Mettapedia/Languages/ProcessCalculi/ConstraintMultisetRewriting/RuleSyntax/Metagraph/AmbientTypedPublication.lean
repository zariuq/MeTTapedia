module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientTypedAlignment
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearchReplay

@[expose] public section

/-!
# A transported typed choice publishes in the reached presentation

Typing and the bag equations supply the occurrence transport. They
do not grant a write. The target rule matches the reached bag and the
ordinary publisher still checks the chosen enclosing replacement.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.Compilation.Hosting.Nested (Context)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (toProcess)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Search (Grant Key offered result search)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)

theorem publish_typed_choice {O : Type} [DecidableEq O] (g : Grant) (law : Respects g)
    {free : FreeTypeContext} {bound : List TypeExpr} {xs ys : List Pattern}
    (typed : ∀ p ∈ xs, TypedObject free bound p) (equivalent : BagSame xs ys)
    (d : Direction) (choice : Key) (u : Pattern) (selected : result g xs d choice = some u)
    (w : AmbientWorld) (ctx : Context Pattern) (reached : toProcess w = bag ys)
    (s : Store O) (root : O) (live : root ∈ s.live) (read : s.label root = wire (toProcess (ctx.fill w)))
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) (can : Write O → Bool) :
    ∃ (t : Transport xs ys) (v : Pattern),
      t.key d choice ∈ search g ys d ∧ result g ys d (t.key d choice) = some v ∧ Same u v ∧
      ∃ path, CollectionWire.resolve (toProcess (ctx.fill w)) (position ctx) = some path ∧
        (can (.put (root,path) (wire v)) = true →
          Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
            (Search.rule g d (t.key d choice)))) ground
            ⟨(),k,s.live,s.label⟩
            ⟨(),k++[(wire (toProcess w),wire (toProcess w))],s.live,
              Function.update s.label root (wire (embed ctx w v))⟩ can) := by
  obtain ⟨t⟩ := typed_transport typed equivalent
  have seen := result_transport g law t d choice
  rw [selected] at seen
  cases found : result g ys d (t.key d choice) with
  | none => rw [found] at seen; cases seen
  | some v =>
    rw [found] at seen
    have present : (offered g ys d (t.key d choice)).isSome = true := by
      have hasResult := congrArg Option.isSome found
      simpa only [result,Option.isSome_map,Option.isSome_some] using hasResult
    exact ⟨t,v,(Search.search_exact ..).mpr present,found,Option.some.inj seen,
      Search.publish g d (t.key d choice) w ctx ys reached v found s root live read k valid can⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

end
