import Mettapedia.Languages.MeTTa.Relay.DependentArticles

/-! Emit typed application packets from the mathematical checker. -/

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open InferenceChecker InferenceCettaWire
open Mettapedia.Languages.MeTTa.Relay.DependentArticles
open Mettapedia.Languages.MeTTa.Relay.DependentArticles.Example

private def emit (n : Nat) (key : String) (g : Pattern) (p : RawProof) : IO Unit := do
  let accepted := certify (.const 0) 48 definition g p
  IO.println <| String.intercalate "\t" [toString n, key, toString accepted,
    CettaTerm.render (encodePattern g), CettaTerm.render (encodeRawProof p)]

/-- Use the inference interchange format for Relay builds whose admission
    boundary takes an inference language. The authority catalog has its own tag. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => IO.println (InferencePresentationWire.renderDefinition definition)
  | ["--interchange"] => IO.println (CettaTerm.render (InferenceCettaWire.encodeDefinition definition))
  | _ => throw (IO.userError "usage: relay_typing_articles.lean [--interchange]")
  let mut x := origin
  let mut proof := useRule "first"
  for i in [:12] do
    let goal := has (app reflexive x) (familyAt x)
    let correct := article x proof (familyAt x)
    emit i "valid" goal correct
    let other := familyAt (.apply "succ" [origin])
    emit i "substitution" (has (app reflexive x) other) (article x proof other)
    emit i "premise" goal (article x (useRule "next") (familyAt x))
    emit i "goal" (has (app reflexive x) number) correct
    proof := invoke successor x number number (useRule "next") proof
    x := app successor x
