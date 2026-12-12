import Lean.Data.Json
import Mettapedia.Logic.TierZero.Adequacy.DeduktiMicromathRecipes

open Lean
open Mettapedia.Languages.Micromath
open InstructionSemantics
open Mettapedia.Logic.TierZero.Adequacy.DeduktiMicromathRecipes

structure Input where
  facts : Array (List Nat)
  recipes : List (List Nat)
  goal : List Nat
  deriving FromJson

def claimOf : List Nat → Except String Claim
  | [o, f, x, y] => pure ⟨o, f, x, y⟩
  | _ => throw "expected four Micromath symbols"

def recipeOf : List Nat → Except String Recipe
  | [0, a] => pure (.refl a)
  | [1, a, b, p] => pure (.sym a b p)
  | [2, a, b, c, p, q] => pure (.trans a b c p q)
  | [3, f, l, r, a, b, x, y, ld, rd, p, q] =>
    pure (.congr f l r a b x y ld rd p q)
  | _ => throw "unknown pointwise equality recipe or wrong arity"

def wordsOf : Instruction → Except String (List Nat)
  | .infer (.refl a) w => pure [5, a, w]
  | .infer (.subst1 a b c d) w => pure [6, a, b, c, d, w]
  | .infer (.subst2 a b c d) w => pure [7, a, b, c, d, w]
  | _ => throw "unexpected instruction in pointwise lowering"

def translate (input : Input) : Except String (List (List Nat)) := do
  let facts ← input.facts.mapM claimOf
  let recipes ← input.recipes.mapM recipeOf
  let goal ← claimOf input.goal
  let some last := recipes.getLast? | throw "no proof supplied"
  if last.conclusion != goal then throw "last proof has the wrong goal"
  let some _ := checkFrom facts recipes | throw "recipe cites a missing or changed premise"
  (lower facts.size recipes).mapM wordsOf

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let request ← IO.ofExcept (Json.parse input >>= fromJson? (α := Input))
  let code ← IO.ofExcept (translate request)
  IO.println (toJson code).compress
