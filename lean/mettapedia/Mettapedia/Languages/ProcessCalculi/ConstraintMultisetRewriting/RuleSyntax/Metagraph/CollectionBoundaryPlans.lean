module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralTakePlan
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCollectionMovement

/-!
# Crossing between the outer space and a collection port

Inward movement erases the selected root and replaces the reached
collection. Outward movement replaces the collection and inserts a
new root. The selected root and the owner of the collection cannot
alias. The output root is allocated against the entry space.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryPlans

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)
open LiteralTakePlan (Plan)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open CollectionMovement.Addressing (Site)

def inward {O : Type} (src : O) (dst : Address O) (value before after : Tree) : Plan O :=
  ⟨[((src,[]),value),(dst,before)],[(.atTake 1,.output dst,after)]⟩

def outward {O : Type} (src : Address O) (dst : O) (before after value : Tree) : Plan O :=
  ⟨[(src,before)],[(.atTake 0,.output src,after),(.fresh,.site (dst,[]),value)]⟩

variable {O : Type} [DecidableEq O] {ds : Rules Unit}

theorem inward_writes (src : O) (dst : Address O) (value before after : Tree) (apart : src ≠ dst.1) :
    writes? (inward src dst value before after).selection (inward src dst value before after).values =
      some [.erase src,.put dst after] := by
  rcases dst with ⟨root,path⟩
  have ne : ((src,[]) : Address O) ≠ (root,path) := fun same => apart (congrArg Prod.fst same)
  simp [inward,Plan.selection,Plan.values,writes?,takeWrite,makeWrite,Write.address,separated,ne,apart]

theorem outward_writes (src : Address O) (dst : O) (before after value : Tree) (apart : src.1 ≠ dst) :
    writes? (outward src dst before after value).selection (outward src dst before after value).values =
      some [.put src after,.insert dst value] := by
  rcases src with ⟨root,path⟩
  simp [outward,Plan.selection,Plan.values,writes?,takeWrite,makeWrite,Write.address,separated,apart]

theorem fire_inward (m : Policy) (s t : Store O) (k : EquationStore Tree)
    (known : ground.Models (a:=()) (b:=()) () k)
    (src : O) {inside : Pattern} (dst : Site m s inside) (a c : Tree)
    (hit : src ∈ s.live) (read : s.label src = a) (apart : src ≠ dst.address.1)
    (listed : (inward src dst.address a (wire inside) c).clause ∈ ds.clauses)
    (can : Write O → Bool) (out : Batch can s [.erase src,.put dst.address c] t) :
    Fires (E:=LiteralTakePlan.E) (.parts m ds) ground (state () k s)
      (state () (k++[(a,a),(wire inside,wire inside)]) t) can := by
  let p := inward src dst.address a (wire inside) c
  have diff : ((src,[]) : Address O) ≠ dst.address := fun eq => apart (congrArg Prod.fst eq)
  have visibleSrc : Slot.site (src,[]) ∈ (expose m (state () k s)).present :=
    (site_iff m (state () k s) ..).mpr ⟨hit,rfl⟩
  have visibleDst : Slot.site dst.address ∈ (expose m (state () k s)).present := by
    rcases dst with ⟨⟨root,path⟩,live,found⟩
    exact (site_iff m (state () k s) ..).mpr ⟨live,by simp [state,found]⟩
  exact LiteralTakePlan.publish m p listed s t _
    (by simp [p,inward,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
    (inward_writes _ _ _ _ _ apart) k known
    (by simp [p,inward,Plan.selection,diff]) (by simp [p,inward,Plan.selection])
    (by simp [p,inward,Plan.selection,RootCommit.validate,visibleSrc,visibleDst,output_not_present])
    (by
      intro entry selected
      simp only [p,inward,List.mem_cons,List.mem_nil_iff,or_false] at selected
      rcases selected with rfl | rfl
      · exact congrArg some read
      · exact dst.read) can out

theorem fire_outward (m : Policy) (s t : Store O) (k : EquationStore Tree)
    (known : ground.Models (a:=()) (b:=()) () k)
    {inside : Pattern} (src : Site m s inside) (dst : O) (b c : Tree) (fresh : dst ∉ s.live)
    (listed : (outward src.address dst (wire inside) b c).clause ∈ ds.clauses)
    (can : Write O → Bool) (out : Batch can s [.put src.address b,.insert dst c] t) :
    Fires (E:=LiteralTakePlan.E) (.parts m ds) ground (state () k s)
      (state () (k++[(wire inside,wire inside)]) t) can := by
  let p := outward src.address dst (wire inside) b c
  have apart : src.address.1 ≠ dst := fun eq => fresh (eq ▸ src.live)
  have visibleSrc : Slot.site src.address ∈ (expose m (state () k s)).present := by
    rcases src with ⟨⟨root,path⟩,live,found⟩
    exact (site_iff m (state () k s) ..).mpr ⟨live,by simp [state,found]⟩
  have absent : Slot.site (dst,[]) ∉ (expose m (state () k s)).present :=
    fun mem => fresh ((site_iff m (state () k s) ..).mp mem).1
  exact LiteralTakePlan.publish m p listed s t _
    (by simp [p,outward,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
    (outward_writes _ _ _ _ _ apart) k known
    (by simp [p,outward,Plan.selection]) (by simp [p,outward,Plan.selection])
    (by simp [p,outward,Plan.selection,RootCommit.validate,visibleSrc,absent,output_not_present])
    (by
      intro entry selected
      have same := List.mem_singleton.mp selected
      cases same
      exact src.read) can out

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryPlans
