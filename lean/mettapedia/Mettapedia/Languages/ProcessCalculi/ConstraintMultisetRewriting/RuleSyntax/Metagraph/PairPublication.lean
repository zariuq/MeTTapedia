module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralTakePlan

/-!
# An addressed pair of replacements in one selected firing

The two takes read their original values at entry. Each make replaces
its corresponding address. The existing separation check rejects an
ancestor/descendant pair, and the existing staging operation checks
both writes before returning a successor.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PairPublication

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)

abbrev E := Extensions.identity.{0,0,0,0} ground

def clause (a b u v : Tree) : Clause Unit :=
  { core := ⟨(),⟨[a,b],[],[],[],[u,v]⟩,[]⟩, outputs := [.atTake 0,.atTake 1] }

def code (a b u v : Tree) : Rules Unit := {clauses := {clause a b u v}}

variable {O : Type} [DecidableEq O] {ds : Rules Unit}

def receipt (left right : Address O) (a b u v : Tree) (listed : clause a b u v ∈ ds.clauses) :
    Firing (Slot O) E (rulesOf ds) () :=
  ⟨(clause a b u v).core,⟨⟨(clause a b u v, []), listed⟩, rfl⟩,PUnit.unit,(),
    ⟨[.site left,.site right],[],[.output left,.output right]⟩,[]⟩

theorem writes_exact (left right : Address O) (a b u v : Tree) (listed : clause a b u v ∈ ds.clauses) :
    writes? (receipt left right a b u v listed).selection ((receipt left right a b u v listed).opened ground).produce =
      if separated left right = true then some [.put left u,.put right v] else none := by
  simp [receipt,clause,Firing.opened,RuleInstance.map,ground,writes?,takeWrite,makeWrite,Write.address]

def prepared (left right : Address O) (a b u v : Tree)
    (apart : separated left right = true) (listed : clause a b u v ∈ ds.clauses) : Prepared ground ds O () where
  event := receipt left right a b u v listed
  clause := clause a b u v
  captures := []
  edits := [.put left u,.put right v]
  member := listed
  specialized := rfl
  literals := by simp
  placement := by simp [receipt,clause,placed]
  plan := by rw [writes_exact,ite_eq_left apart]

private theorem self_prefix (p : Path) : p.isPrefixOf p = true := by
  induction p with
  | nil => rfl
  | cons i tail ih => simp [List.isPrefixOf,ih]

private def pair (left right : Address O) (a b u v : Tree) : LiteralTakePlan.Plan O :=
  ⟨[(left,a),(right,b)],[(.atTake 0,.output left,u),(.atTake 1,.output right,v)]⟩

omit [DecidableEq O] in
private theorem pair_reads (m : Policy) (s : Store O) (left right : Address O) (a b u v : Tree)
    (oldL : probe m (s.label left.1) left.2 = some a)
    (oldR : probe m (s.label right.1) right.2 = some b) :
    ∀ x ∈ (pair left right a b u v).takes, probe m (s.label x.1.1) x.1.2 = some x.2 := by
  intro x mem
  simp only [pair,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact oldL
  · exact oldR

theorem ready (m : Policy) (k : EquationStore Tree) (s : Store O) (left right : Address O)
    (a b u v : Tree) (apart : separated left right = true) (listed : clause a b u v ∈ ds.clauses)
    (valid : ground.Models (a:=()) (b:=()) () k)
    (l : left.1 ∈ s.live) (r : right.1 ∈ s.live)
    (oldL : probe m (s.label left.1) left.2 = some a)
    (oldR : probe m (s.label right.1) right.2 = some b) :
    Ready ground m k s (prepared left right a b u v apart listed) := by
  let st := state () k s
  let sh := expose m st
  let p := pair left right a b u v
  let built := prepared left right a b u v apart listed
  have diff : left ≠ right := fun same => by subst right; simp [separated,self_prefix] at apart
  have takeL : Slot.site left ∈ sh.present := (site_iff m st ..).mpr ⟨l,by simp [st,state,oldL]⟩
  have takeR : Slot.site right ∈ sh.present := (site_iff m st ..).mpr ⟨r,by simp [st,state,oldR]⟩
  have freshL : Slot.output left ∉ sh.present := output_not_present m st left
  have freshR : Slot.output right ∉ sh.present := output_not_present m st right
  have good : RootCommit.validate sh.present p.selection = true := by
    simp [RootCommit.validate,p,pair,LiteralTakePlan.Plan.selection,takeL,takeR,freshL,freshR]
  exact LiteralTakePlan.ready m p listed s built.edits built.placement built.plan k valid
    (by simp [p,pair,LiteralTakePlan.Plan.selection,diff]) (by simp [p,pair,LiteralTakePlan.Plan.selection,diff])
    good (pair_reads m s left right a b u v oldL oldR)

/-- Record exactly the two observed entry equations. No knowledge
from the caller is reset between the two collection operations. -/
theorem contribution_exact (m : Policy) (s : Store O) (left right : Address O) (a b u v : Tree)
    (listed : clause a b u v ∈ ds.clauses)
    (oldL : probe m (s.label left.1) left.2 = some a)
    (oldR : probe m (s.label right.1) right.2 = some b) :
    contribution ground m s (receipt left right a b u v listed) = [(a,a),(b,b)] :=
  LiteralTakePlan.contribution_exact m (pair left right a b u v) listed s
    (pair_reads m s left right a b u v oldL oldR)

theorem issue (m : Policy) (k : EquationStore Tree) (s t : Store O) (left right : Address O)
    (a b u v : Tree) (apart : separated left right = true) (listed : clause a b u v ∈ ds.clauses)
    (valid : ground.Models (a:=()) (b:=()) () k)
    (l : left.1 ∈ s.live) (r : right.1 ∈ s.live)
    (oldL : probe m (s.label left.1) left.2 = some a)
    (oldR : probe m (s.label right.1) right.2 = some b)
    (can : Write O → Bool) (published : Batch can s [.put left u,.put right v] t) :
    Fires (E:=E) (.parts m ds) ground (state () k s) (state () (k++[(a,a),(b,b)]) t) can := by
  have fired := fires_of_ready ground m k s t (prepared left right a b u v apart listed) can
    (ready m k s left right a b u v apart listed valid l r oldL oldR) published
  simpa only [prepared,contribution_exact m s left right a b u v listed oldL oldR] using fired

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PairPublication
