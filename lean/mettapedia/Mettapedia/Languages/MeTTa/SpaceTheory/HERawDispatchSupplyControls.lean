module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# Names introduced by the caller merge of an equation lookup

The reader supplies its word before the caller merge runs. A grounded
comparison then mentions the name a subsequent opening would otherwise
choose. Even rejecting a looping result cannot erase that read.
-/

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 3000000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.SupplyControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open HERawEquationEntry (Call)
open OrderedSpaceReads (Reader)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Profile structural newlyAssigned)

def caller : Frame := [newlyAssigned "shared" (.symbol "ask")]
def call : Call := ⟨.expression .active [.symbol "probe"],Atom.undefinedType,[],[],caller⟩
def before : Supply := ⟨[],0⟩
def reached := (queryTarget call before).supply
def introduced :=
  instanceName reached.used ["following"] reached.next "following"
def held : Value := .expression .held [.symbol "kept-body"]

def reader : Reader := fun _ _ target =>
  some ([⟨9,[newlyAssigned "shared" (.grounded (.custom "Grounded" "has-binding")),
    newlyAssigned target.output held]⟩],target.supply)

def offered (loop : Bool) : Frame :=
  [newlyAssigned introduced (if loop then .expression .held [.symbol "Loop",.var introduced] else .symbol "witness")]

def withReply (loop : Bool) : Profile := {structural with matchGrounded := fun _ _ => some [offered loop]}

def choosesIntroduced (supply : Supply) : Bool :=
  (IndexedSpaceQuery.allocate ⟨[],supply⟩ "following").cache.lookup "following" == some introduced

def report (loop : Bool) : Option (List Nat × List Value × Bool × Bool × Bool) :=
  (dispatchFrom reader (withReply loop) 16 call before).map fun (decision,after) =>
    let hits := match decision with
      | .unchanged _ => []
      | .bodies _ first rest => first :: rest
    (hits.map Hit.position,hits.map Hit.result,after.used.contains introduced,
      after.next == reached.next,choosesIntroduced after)

theorem the_caller_merge_can_expose_a_name_not_protected_by_the_space_read :
    choosesIntroduced reached = true ∧ report false = some ([9],[held],true,true,false) := by cbv

theorem a_rejected_cyclic_merge_still_prevents_reuse_of_its_name :
    report true = some ([],[],true,true,false) := by cbv

def aliased : Call :=
  {call with frame := [⟨["unbound-alias"],"query-result#0",none⟩]}

theorem a_raw_representative_is_fenced_even_if_not_listed_as_a_member :
    (protectedNames aliased before).contains "query-result#0" = true ∧
      ((queryTarget aliased before).output == "query-result#0") = false := by cbv

#print axioms the_caller_merge_can_expose_a_name_not_protected_by_the_space_read
#print axioms a_rejected_cyclic_merge_still_prevents_reuse_of_its_name
#print axioms a_raw_representative_is_fenced_even_if_not_listed_as_a_member

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.SupplyControls

end
