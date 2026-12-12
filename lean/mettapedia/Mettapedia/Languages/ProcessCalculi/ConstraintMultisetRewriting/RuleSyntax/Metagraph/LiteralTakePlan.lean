module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundDomain
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringInterchange

/-!
# Literal take plans for the addressed firing

Lower a list of selected parts and authored output placements to
the existing firing. Reading, placement, and authorized publication
are separate checks. This includes paired replacements and plans
mixing replacement with an outer erase or insert.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralTakePlan

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)

abbrev E := Extensions.identity.{0,0,0,0} ground

structure Plan (O : Type) where
  takes : List (Address O × Tree)
  makes : List (Placement × Slot O × Tree)

def Plan.values {O : Type} (p : Plan O) : List Tree := p.makes.map (fun m => m.2.2)

def clause (take make : List Tree) (outputs : List Placement) : Clause Unit :=
  { core := ⟨(),⟨take,[],[],[],make⟩,[]⟩, outputs }

def Plan.clause {O : Type} (p : Plan O) : Clause Unit :=
  LiteralTakePlan.clause (p.takes.map Prod.snd) p.values (p.makes.map Prod.fst)

def Plan.selection {O : Type} (p : Plan O) : Selection (Slot O) :=
  ⟨p.takes.map (fun x => .site x.1),[],p.makes.map (fun m => m.2.1)⟩

def Plan.equations {O : Type} (p : Plan O) : EquationStore Tree :=
  p.takes.map (fun x => (x.2,x.2))

variable {O : Type} [DecidableEq O] {ds : Rules Unit}

def Plan.receipt (p : Plan O) (listed : p.clause ∈ ds.clauses) :
    Firing (Slot O) E (rulesOf ds) () :=
  ⟨p.clause.core,⟨⟨(p.clause,[]),listed⟩,rfl⟩,PUnit.unit,(),p.selection,[]⟩

def Plan.prepare (p : Plan O) (listed : p.clause ∈ ds.clauses) (edits : List (Write O))
    (ports : placed p.selection.taken p.clause.outputs p.selection.made = true)
    (plan : writes? p.selection p.values = some edits) : Prepared ground ds O () where
  event := p.receipt listed
  clause := p.clause
  captures := []
  edits := edits
  member := listed
  specialized := rfl
  literals := by simp
  placement := ports
  plan := by simpa [Plan.receipt,Plan.clause,LiteralTakePlan.clause,Firing.opened,RuleInstance.map,ground] using plan

omit [DecidableEq O] in
private theorem matching (slotLabel : Slot O → Tree) (xs : List (Address O × Tree))
    (read : ∀ a ∈ xs, slotLabel (.site a.1) = a.2) :
    List.zipWith (fun value a => (value,slotLabel a)) (xs.map Prod.snd)
      (xs.map (fun a => Slot.site a.1)) = xs.map (fun x => (x.2,x.2)) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,read h (.head _)]
    rw [ih (fun a mem => read a (.tail _ mem))]

theorem contribution_exact (m : Policy) (p : Plan O) (listed : p.clause ∈ ds.clauses) (s : Store O)
    (read : ∀ a ∈ p.takes, probe m (s.label a.1.1) a.1.2 = some a.2) :
    contribution ground m s (p.receipt listed) = p.equations := by
  have reads : ∀ a ∈ p.takes, (expose m (state () [] s)).label (.site a.1) = a.2 := by
    intro a mem
    change (probe m (s.label a.1.1) a.1.2).getD _ = _
    simp [read a mem]
  simpa [contribution,Firing.matching,Firing.opened,Firing.row,RuleInstance.map,
    Plan.receipt,Plan.clause,clause,Plan.selection,Plan.equations,ground,entered,state] using
    (matching (expose m (state () [] s)).label p.takes reads)

theorem ready (m : Policy) (p : Plan O) (listed : p.clause ∈ ds.clauses) (s : Store O)
    (edits : List (Write O))
    (ports : placed p.selection.taken p.clause.outputs p.selection.made = true)
    (plan : writes? p.selection p.values = some edits) (k : EquationStore Tree)
    (known : ground.Models (a:=()) (b:=()) () k)
    (takes : p.selection.taken.Nodup) (makes : p.selection.made.Nodup)
    (enabled : RootCommit.validate (expose m (state () k s)).present p.selection = true)
    (read : ∀ a ∈ p.takes, probe m (s.label a.1.1) a.1.2 = some a.2) :
    Ready ground m k s (p.prepare listed edits ports plan) := by
  refine ⟨⟨by simp [Plan.prepare,Plan.clause,clause],.nil⟩,?_⟩
  let f := p.receipt listed
  apply (admits_iff (X:=ground) (s:=expose m (state () k s)) f).mpr
  refine ⟨fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩,?_,(RootCommit.validate_iff ..).mp enabled,?_,?_,?_⟩
  · exact ⟨takes,makes,by simp [f,Plan.receipt,Plan.clause,clause,Plan.selection],
      rfl,by simp [f,Plan.receipt,Plan.clause,clause,Plan.selection,Plan.values],rfl⟩
  · change ground.Solvable (f.information ground (entered m () k s))
    rw [information_eq,contribution_exact m p listed s read]
    refine ⟨(),(),(Interface.Frames.models_append (X:=ground) () _ _).mpr ⟨known,?_⟩⟩
    intro eq mem
    obtain ⟨⟨_,t⟩,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · intro test member
    cases member
  · intro query member
    cases member

theorem publish (m : Policy) (p : Plan O) (listed : p.clause ∈ ds.clauses) (s t : Store O)
    (edits : List (Write O))
    (ports : placed p.selection.taken p.clause.outputs p.selection.made = true)
    (plan : writes? p.selection p.values = some edits) (k : EquationStore Tree)
    (known : ground.Models (a:=()) (b:=()) () k)
    (takes : p.selection.taken.Nodup) (makes : p.selection.made.Nodup)
    (enabled : RootCommit.validate (expose m (state () k s)).present p.selection = true)
    (read : ∀ a ∈ p.takes, probe m (s.label a.1.1) a.1.2 = some a.2)
    (can : Write O → Bool) (out : Batch can s edits t) :
    Fires (E:=E) (.parts m ds) ground (state () k s) (state () (k++p.equations) t) can := by
  have fire := fires_of_ready ground m k s t (p.prepare listed edits ports plan) can
    (ready m p listed s edits ports plan k known takes makes enabled read) out
  simpa only [Plan.prepare,contribution_exact m p listed s read] using fire

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralTakePlan
