module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCollectionMovement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IndependentBatches

/-!
# Disjoint collection movements interchange

For the fixed anywhere placement policy, an unrelated batch leaves
both selected parts readable. The local move is already justified by
those values. This result uses a fixed writer predicate; a state-reading
writer needs the separate live read-footprint agreement theorem.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement.Addressing.Interchange

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.ClosedValues
open RuleDomains.Interchange (state)
open CollectionRoutes (Selector)
open CollectionMovement

variable {O : Type} [DecidableEq O]

def retainSite {s t : Store O} {p : Pattern} {writes : List (Write O)} {can : Write O → Bool}
    (site : Site anywhere s p) (published : Batch can s writes t)
    (apart : ∀ w ∈ writes, separated w.address site.address = true) :
    Site anywhere t p := by
  have original : s.read site.address = some (wire p) := by
    simpa only [Store.read,ite_eq_left site.live,← anywhere_exact] using site.read
  have reached := (read_batch published site.address apart).trans original
  have live : site.address.1 ∈ t.live := by
    by_contra absent
    simp only [Store.read,ite_eq_right absent] at reached
    cases reached
  refine ⟨site.address,live,?_⟩
  simpa only [Store.read,ite_eq_left live,anywhere_exact] using reached

/-- Only the addressed evidence is tied to the entry store.
Its rule and two replacement values do not have to be recomputed. -/
structure LocatedMove (s : Store O) where
  carry : Pattern → Option Pattern
  grant : Pattern → Pattern → Pattern → Pattern → Bool
  selector : Selector
  placement : Placement
  source : Pattern
  target : Pattern
  result : Move
  allowed : result ∈ moves carry grant source target selector placement
  left : Site anywhere s source
  right : Site anywhere s target
  distinct : separated left.address right.address = true

def LocatedMove.rule {s : Store O} (m : LocatedMove s) :=
  program m.carry m.grant m.selector m.placement

def LocatedMove.edits {s : Store O} (m : LocatedMove s) : List (Write O) :=
  [.put m.left.address (wire m.result.remaining),.put m.right.address (wire m.result.destination)]

def LocatedMove.reads {s : Store O} (m : LocatedMove s) :=
  [(wire m.source,wire m.source),(wire m.target,wire m.target)]

theorem LocatedMove.consistent {s : Store O} (m : LocatedMove s) :
    ground.Models (a:=()) (b:=()) () m.reads := by
  intro eq member
  simp only [LocatedMove.reads,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl <;> rfl

theorem LocatedMove.fire {s t : Store O} (m : LocatedMove s) (k : EquationStore _)
    (valid : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (written : Batch can s m.edits t) :
    Fires (E:=PairPublication.E) (.parts anywhere m.rule) ground
      (state () k s) (state () (k++m.reads) t) can :=
  publish m.allowed m.left m.right m.distinct k valid can written

def LocatedMove.retain {s t : Store O} (m : LocatedMove s) {writes : List (Write O)} {can : Write O → Bool}
    (published : Batch can s writes t)
    (apart : ∀ w ∈ writes, ∀ e ∈ m.edits, separated w.address e.address = true) : LocatedMove t :=
  ⟨m.carry,m.grant,m.selector,m.placement,m.source,m.target,m.result,m.allowed,
    retainSite m.left published (fun w h => apart w h _ (List.mem_cons_self ..)),
    retainSite m.right published (fun w h => apart w h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
    m.distinct⟩

private theorem flip_separated (a b : Address O) (ab : separated a b = true) : separated b a = true := by
  simpa only [separated,bne_comm,Bool.and_comm] using ab

/-- Two actual mixed moves can be issued in either order. The
storage result agrees exactly. Their contributed read equations may
come in different order, so the comparison of knowledge is a
permutation, not equality of all chronological observations. -/
theorem either_order {s u v : Store O} (left right : LocatedMove s) (k : EquationStore _)
    (valid : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (apart : ∀ a ∈ left.edits, ∀ b ∈ right.edits, separated a.address b.address = true)
    (firstL : Batch can s left.edits u) (firstR : Batch can s right.edits v) :
    ∃ t,
      Fires (E:=PairPublication.E) (.parts anywhere left.rule) ground
        (state () k s) (state () (k++left.reads) u) can ∧
      Fires (E:=PairPublication.E) (.parts anywhere right.rule) ground
        (state () (k++left.reads) u) (state () ((k++left.reads)++right.reads) t) can ∧
      Fires (E:=PairPublication.E) (.parts anywhere right.rule) ground
        (state () k s) (state () (k++right.reads) v) can ∧
      Fires (E:=PairPublication.E) (.parts anywhere left.rule) ground
        (state () (k++right.reads) v) (state () ((k++right.reads)++left.reads) t) can ∧
      ((k++left.reads)++right.reads).Perm ((k++right.reads)++left.reads) := by
  obtain ⟨t,thenR,thenL⟩ := batch_diamond apart firstL firstR
  let atU := right.retain firstL apart
  let atV := left.retain firstR (fun w hw e he => flip_separated e.address w.address (apart e he w hw))
  have validU := (Interface.Frames.models_append (X:=ground) () _ _).mpr ⟨valid,left.consistent⟩
  have validV := (Interface.Frames.models_append (X:=ground) () _ _).mpr ⟨valid,right.consistent⟩
  refine ⟨t,left.fire k valid can firstL,atU.fire _ validU can thenR,right.fire k valid can firstR,
    atV.fire _ validV can thenL,?_⟩
  simpa only [List.append_assoc] using List.Perm.append_left k
    (List.perm_append_comm : (left.reads++right.reads).Perm (right.reads++left.reads))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement.Addressing.Interchange
