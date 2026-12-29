module

public import Mettapedia.Languages.MeTTa.Relay.ConversionArticle
public import Lean.Data.Json

/-!
# Numbered source at the natural tower

Conversion extends the literal staging fragment with based identity
elimination and ascription. Staging must not mistake a lowered
ascription for a literal application in the quoted program. The two
constructor methods of a natural eliminator are addressed by name.
Queries that observe literal order must compare the original fields
as well as their reading here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.NaturalTerms

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality.Normalization.TowerNumbersModel
open Mettapedia.Languages.MeTTa.Relay.ConversionArticle

abbrev J := Lean.Json

def expression : J → Option (List J)
  | .arr xs => some xs.toList
  | _ => none

def method (name : String) (branch : J) : Option J := do
  let [.str "Case",.str constructor,body] ← expression branch | none
  guard (constructor == name)
  return body

inductive Region where
  | literal
  | conversion

def readTerm (region : Region) : ℕ → J → Option Input
  | 0, _ => none
  | _, .str "Nat" => some (.const num)
  | _, .str "zero" => some (.const zero)
  | n+1, node => do
    let read := readTerm region n
    match ← expression node with
    | [.str "idx",i] => return .var (← i.getNat?.toOption)
    | [.str "Sort",l] => return .head (.sort (.const (← l.getNat?.toOption)))
    | [.str "Pi",a,b] => return .pi (← read a) (← read b)
    | [.str "Sigma",a,b] => return .sigma (← read a) (← read b)
    | [.str "Id",t,a,b] => return .id (← read t) (← read a) (← read b)
    | [.str "Lam",body] => return .lamBare (← read body)
    | [.str "Lam",ty,body] => return .lamTyped (← read ty) (← read body)
    | [.str "App",f,x] => return .app (← read f) (← read x)
    | [.str "Pair",x,y] => return .pair (← read x) (← read y)
    | [.str "Fst",p] => return .fst (← read p)
    | [.str "Snd",p] => return .snd (← read p)
    | [.str "Refl",x] => return .refl (← read x)
    | [.str "Ann",A,t] =>
      let .conversion := region | none
      return .app (.lamTyped (← read A) (.var 0)) (← read t)
    | [.str "J",A,x,P,d,y,p] =>
      let .conversion := region | none
      let args ← [A,x,P,d,y,p].mapM read
      return args.foldl NativeSyntax.Raw.app (.const TypedEquality.Normalization.NumbersWithIdentity.J)
    | [.str "succ",x] => return .app (.const succ) (← read x)
    | [.str "IndG",.str "Nat",params,motive,cases,indices,x] =>
      let [.str "Params"] ← expression params | none
      let [.str "Indices"] ← expression indices | none
      let [.str "Cases",a,b] ← expression cases | none
      let base ← method "zero" a <|> method "zero" b
      let step ← method "succ" a <|> method "succ" b
      return .app (.app (.app (.app (.const numRec) (← read motive))
        (← read base)) (← read step)) (← read x)
    | _ => none

end Mettapedia.Tools.Formats.MeTTa.NaturalTerms
