module

public import Mettapedia.Tools.Formats.MeTTa.InductionPrinciple
public import Mettapedia.Validation.MeTTa.Relay.MaterialWitness

/-!
# Optional combined reading of family declarations

Keep the formation and kernel readers independent of material semantics.
MaterialFamily asks for both constructions. MaterialMember also
reads a ground constructor expression at specified natural indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.MaterialSignature

open Induction SignatureFormation
open Mettapedia.Languages.MeTTa.Relay.IndexExpansion (cost)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Item)

def review (line : String) : Except Verdict String := do
  let fuel := line.utf8ByteSize
  let j ← requireSome .outside (Lean.Json.parse line).toOption
  let (limit,decl,claim) ← match items j with
    | some [.str "MaterialFamily",n,a] => pure (n,a,none)
    | some [.str "MaterialMember",n,a,visits,goal] => pure (n,a,some (visits,goal))
    | _ => return (← InductionPrinciple.reviewInput fuel j).print
  let budget ← readOptions limit
  let (cap,itemsToCheck) ← match items decl with
    | some [.str "Using",allowance,rows] => do
      let .str "Declarations" :: ds ← requireSome .outside (items rows) | throw .outside
      pure (some (← requireSome .outside allowance.getNat?.toOption),ds)
    | some [.str "Declarations",first,row] => pure (none,[first,row])
    | _ => pure (none,[decl])
  let (names,parsed) ← block fuel base itemsToCheck
  let Item.family d :: rest := parsed.reverse | throw .outside
  let (prior,defs) := match rest.reverse with
    | Item.family a :: more => (some a,more)
    | more => (none,more)
  let bs ← defs.mapM bindings
  if cap.isNone && !bs.isEmpty then throw .outside
  let bill := cost d (fun _ => 1) bs
  let allowance := cap.getD bill
  if allowance < bill then throw .expansionLimit
  match Mettapedia.Validation.MeTTa.Relay.MaterialSignature.check budget d prior bs allowance with
  | .ok (some r) =>
    let some (visits,goal) := claim | return "MaterialFamily"
    let [.str "Has",t,T] ← requireSome .outside (items goal) | throw .outside
    let steps ← requireSome .outside visits.getNat?.toOption
    surface names fuel t
    surface names fuel T
    let w ← requireSome .outside (telescopeTerm fuel t)
    let A ← requireSome .outside (telescopeTerm fuel T)
    match Mettapedia.Validation.MeTTa.Relay.MaterialWitness.review r steps w A with
    | .ok _ => return "MaterialMember"
    | .error .outside => throw .outside
    | .error .mismatch => return "WitnessMismatch"
    | .error .clock => return "IndexLimit"
  | .ok none => throw .outside
  | .error why => throw (failed why)

end Mettapedia.Tools.Formats.MeTTa.MaterialSignature
