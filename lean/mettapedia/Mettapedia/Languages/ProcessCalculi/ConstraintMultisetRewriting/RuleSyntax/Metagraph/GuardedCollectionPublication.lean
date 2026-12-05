import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedBagSearch
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication
import Mettapedia.OSLF.MeTTaIL.CanonicalBags

/-! # Publish a guarded bag contraction at a selected part of a host
The key used here is an explicit choice of atom observation. The common
canonical collection equations supply one instance. Surviving atoms and
new literals retain their original presentation; only matching uses keys.
One publication updates the containing bag; its write ticket is not a
substitute for the original per-port witnesses. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication
open StableCountGuards (Guard)
open StableCountRuns (Law Full)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.Framework.RedexPosition (Position plug subtermAt childAt withChildAt children)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication
variable {I A : Type} [DecidableEq I] [DecidableEq A]

def mapGuard (key : I → A) : Guard I → Guard A
  | .yes => .yes | .exactly i n => .exactly (key i) n | .atLeast i n => .atLeast (key i) n
  | .not g => .not (mapGuard key g)
  | .both g h => .both (mapGuard key g) (mapGuard key h)
  | .either g h => .either (mapGuard key g) (mapGuard key h)

def onKeys (key : I → A) (r : Law I) : Law A :=
  ⟨⟨r.body.take.map key,r.body.read.map key,r.body.atLeast.map key,r.body.make.map key⟩,mapGuard key r.guard⟩

def outputs (key : I → A) (rs : List (Law I)) (xs : List I) : List (List I) :=
  rs.flatMap fun r => (GuardedBagSearch.walk key xs (onKeys key r)).map (fun p => r.body.make ++ p.rest)

theorem outputs_exact (key : I → A) (rs : List (Law I)) (xs : List I) (out : Multiset A) :
    (∃ ys ∈ outputs key rs xs, (ys.map key : Multiset A) = out) ↔
      Full (rs.map (onKeys key)) (xs.map key : Multiset A) out := by
  constructor
  · rintro ⟨ys,mem,eq⟩
    obtain ⟨r,rule,found⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp found
    have result : out = ((onKeys key r).body.make : Multiset A)+(p.rest.map key : Multiset A) := by
      simpa [onKeys,← Multiset.coe_add] using eq.symm
    obtain ⟨guard,step⟩ := (GuardedBagSearch.endpoint key xs (onKeys key r) out).mp ⟨p,h,result⟩
    exact ⟨_,List.mem_map.mpr ⟨r,rule,rfl⟩,by simpa using guard,step⟩
  · rintro ⟨_,mem,guard,step⟩
    obtain ⟨r,rule,rfl⟩ := List.mem_map.mp mem
    obtain ⟨p,hit,ans⟩ := (GuardedBagSearch.endpoint key xs (onKeys key r) out).mpr ⟨by simpa using guard,step⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨r,rule,List.mem_map.mpr ⟨p,hit,rfl⟩⟩,by simpa [onKeys,← Multiset.coe_add] using ans.symm⟩

def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def localRule (rs : List (Law Pattern)) : Pattern → List Pattern
  | .collection .hashBag xs none => (outputs canon rs xs).map bag
  | _ => []

theorem readback (rs : List (Law Pattern)) (xs ys : List Pattern) :
    bag ys ∈ localRule rs (bag xs) ↔ ys ∈ outputs canon rs xs := by
  simp [localRule,bag]

private theorem child_present {host part : Pattern} {i : Nat} (hit : childAt host i = some part) (new_ : Pattern) :
    (withChildAt host i new_).isSome := by
  have lt : i < (children host).length := (List.getElem?_eq_some_iff.mp hit).choose
  cases host <;> cases i with
  | zero => simp_all [withChildAt,children]
  | succ i => cases i <;> simp_all [withChildAt,children]

theorem can_rebuild (p : Position) {host part : Pattern} (hit : subtermAt host p = some part) (new_ : Pattern) :
    ∃ target, plug host p new_ = some target := by
  induction p generalizing host with
  | nil => exact ⟨_,rfl⟩
  | cons i p ih =>
    obtain ⟨child,look,sub⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨next,chg⟩ := ih sub
    obtain ⟨target,end_⟩ := Option.isSome_iff_exists.mp (child_present look next)
    exact ⟨target,by simp [plug,look,chg,end_]⟩

/-- Every abstract successor at the chosen bag has a concrete result
presentation. The rule has not identified duplicate sibling ports, granted
descent under a binder, or acquired write authority by matching. -/
theorem publish {rs : List (Law Pattern)} {xs : List Pattern} {keys : List CollectionRoutes.Selector} {host : Pattern} {p : Position}
    (site : CollectionRoutes.Selects host keys p (bag xs)) (out : Multiset Pattern)
    (step : Full (rs.map (onKeys canon)) (xs.map canon : Multiset Pattern) out)
    {O : Type} [DecidableEq O] (s : Store O) (o : O) (live : o ∈ s.live) (input : s.label o = wire host)
    (k : EquationStore Tree) (valid : ClosedValues.ground.Models (a := ()) (b := ()) () k) (auth : Write O → Bool) :
    ∃ ys, (ys.map canon : Multiset Pattern) = out ∧ ys ∈ outputs canon rs xs ∧
      ∃ final, plug host p (bag ys) = some final ∧
      ∃ path, CollectionWire.resolve host p = some path ∧ (auth (.put (o,path) (wire (bag ys))) = true →
        Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program (localRule rs))) ClosedValues.ground
          ⟨(),k,s.live,s.label⟩ ⟨(),k++[(wire (bag xs),wire (bag xs))],s.live,Function.update s.label o (wire final)⟩ auth) := by
  obtain ⟨ys,found,observed⟩ := (outputs_exact ..).mpr step
  obtain ⟨final,commit⟩ := can_rebuild p (CollectionRoutes.selects_reads site) (bag ys)
  exact ⟨ys,observed,found,final,commit,CollectionPublication.issue s k valid (localRule rs) o live input site
    ((readback ..).mpr found) commit auth⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication
