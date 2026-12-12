module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedWorlds

/-! # Two closed worlds in a private bag
Both copies of a token are legal ways to transfer one token. Dropping
the source consumes a single world occurrence with all its contents,
not every equal world or every other reference to its members. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedWorlds.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open CollectionRoutes (Selector)
def name_ (n : String) := Pattern.apply n []
def a := name_ "a"
def b := name_ "b"
def token := name_ "credit"
def marker := name_ "marker"
def rights : Grant := ⟨fun src dst value => src == a && dst == b && value == token,fun src => src == a⟩
def none_ : Grant := ⟨fun _ _ _ => false,fun _ => false⟩
def old := bag [world a [token,token],world b [],marker]
def moved := bag [world a [token],world b [token],marker]
def gone := bag [world b [token],marker]
def box (p : Pattern) := Pattern.apply "private" [p]

theorem transfer_once : transfer rights a b token old = [moved,moved] := by decide_cbv
theorem drop_whole : discard rights a moved = [gone] := by
  simp [discard,moved,gone,CollectionMembers.split,unpack,world,bag,a,b,marker,name_,rights,canon]
theorem denied : transfer none_ a b token old = [] ∧ discard none_ a moved = [] := by
  constructor
  · decide_cbv
  · simp [discard,moved,CollectionMembers.split,unpack,world,bag,a,b,marker,name_,none_]

theorem distinct_world_occurrences :
    let same := bag [world a [token],world a [token]]
    let one := bag [world a [token]]
    let all_ : Grant := ⟨fun _ _ _ => true,fun _ => true⟩
    (transfer all_ a a token same).length = 2 ∧ transfer all_ a a token one = [] ∧
    discard all_ a same = [one,one] := by decide_cbv

def inBox (rule : Pattern → List Pattern) (p q : Pattern) : Prop :=
  let store : Publication.Store Unit := ⟨{()},fun _ => wire (box p)⟩
  RuleDomains.Fires (E := CollectionPublication.E) (.parts RulePositions.anywhere (CollectionPublication.program rule))
    RuleDomains.ClosedValues.ground ⟨(),[],store.live,store.label⟩
    ⟨(),[(wire p,wire p)],store.live,Function.update store.label () (wire (box q))⟩ (fun _ => true)

theorem one_publication (rule : Pattern → List Pattern) (p q : Pattern) (hit : q ∈ rule p) : inBox rule p q := by
  let s : Publication.Store Unit := ⟨{()},fun _ => wire (box p)⟩
  have selected : CollectionRoutes.Selects (box p) [.field 0] [0] p :=
    .descend rfl rfl .here
  obtain ⟨_,_,commit⟩ := CollectionPublication.issue s [] (by intro _ mem; cases mem)
    rule () (Finset.mem_singleton_self ()) (host := box p) (result := box q) rfl selected hit (by rfl) (fun _ => true)
  exact commit rfl

theorem move_and_discard :
    inBox (transfer rights a b token) old moved ∧ inBox (discard rights a) moved gone :=
  ⟨one_publication _ _ _ (by rw [transfer_once]; exact .head _),
    one_publication _ _ _ (by rw [drop_whole]; exact .head _)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedWorlds.Controls
