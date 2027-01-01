import Mettapedia.Languages.MeTTa.Relay.RootBeta

/-! Emit closed articles for differential checking through the language surface.
The expression and proof are independent of the runtime's search strategy. -/

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef
open InferenceChecker InferenceCettaWire
open Mettapedia.Languages.MeTTa.Relay.RootBeta

private def offer (body arg result : Pattern) : RawProof :=
  .node (rootNode body arg result) []

private def one (b a t : Pattern) : Pattern × RawProof :=
  let s := redex b a
  (s, .node (oneNode s t) [offer b a t])

private def extend (goal : Pattern) (w : Pattern × RawProof) : Pattern × RawProof :=
  let s := redex (.bvar 0) w.1
  (s, .node (nextNode s w.1 goal) [offer (.bvar 0) w.1 w.1, w.2])

private def emit (kind : String) (s t : Pattern) (p : RawProof) : IO Unit := do
  let expected := match packet s t p with
    | some true => "yes"
    | some false => "no"
    | none => "malformed"
  IO.println <| String.intercalate "\t"
    [kind, expected, CettaTerm.render (encodePattern (path s t)), CettaTerm.render (encodeRawProof p)]

private def disagree (p : RawProof) : RawProof :=
  match p with
  | .node i [l,r] => .node i [r,l]
  | .node i children => .node i (children ++ children)

/-- Use the inference interchange format for Relay builds whose admission
    boundary takes an inference language. The authority catalog has its own tag. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => IO.println (InferencePresentationWire.renderDefinition definition)
  | ["--interchange"] => IO.println (CettaTerm.render (InferenceCettaWire.encodeDefinition definition))
  | _ => throw (IO.userError "usage: relay_beta_articles.lean [--interchange]")
  let a := Pattern.apply "a" []
  let b := Pattern.apply "b" []
  let bodies : List Pattern := [
    lam (.bvar 1), lam (.bvar 0), lam (lam (.bvar 2)),
    lam (.apply "App" [.bvar 1, .bvar 0]),
    lam (.apply "App" [.bvar 0, .bvar 1]),
    .apply "App" [.bvar 0,.bvar 0], .bvar 0]
  for body in bodies do
    for argument in [freeY, a, b] do
      let target := instantiateBVar argument body
      let wrong := if target = a then b else a
      let mut trace := one body argument target
      let fake := one body argument wrong
      emit "subst" fake.1 wrong fake.2
      let swap := RawProof.node (oneNode trace.1 target)
        [offer body (if argument = a then b else a) target]
      emit "arg" trace.1 target swap
      for _ in [:4] do
        emit "ok" trace.1 target trace.2
        emit "order" trace.1 target (disagree trace.2)
        emit "goal" trace.1 wrong trace.2
        trace := extend target trace
