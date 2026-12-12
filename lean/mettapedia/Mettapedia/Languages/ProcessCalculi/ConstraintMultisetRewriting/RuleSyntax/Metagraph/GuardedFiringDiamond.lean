module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringInterchange

/-! # Interchange with guarded reads and accumulated knowledge
A residual retains the rule, opening, addresses, capture witnesses and
placements of the original firing. The diamond is for unordered equation
knowledge, not its insertion history or an observable sequence of effects. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange
open Interface Publication RulePositions
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type}
    (X : Frames (@Values Obj) H) {a : Obj} {ds : Rules Obj}

def anchors (c : Clause Obj) := c.routes.map Prod.fst ++ c.captures.map Capture.input

theorem checked_transport {m : Policy} {k k' : EquationStore Tree} {s t : Store O} {p : Prepared X ds O a}
    (old : p.clause.Checked m ds.symbols (state a k s) p.event.selection p.captures)
    (keep : ∀ input ∈ anchors p.clause, ∀ o path, input.slot p.event.selection = some (.site (o,path)) →
      o ∈ s.live → o ∈ t.live ∧ t.label o = s.label o) :
    p.clause.Checked m ds.symbols (state a k' t) p.event.selection p.captures := by
  constructor
  · intro test member
    obtain ⟨o,path,slot,live,found⟩ := old.1 test member
    obtain ⟨present,eq⟩ := keep _ (List.mem_append_left _ (List.mem_map.mpr ⟨test,member,rfl⟩)) o path slot live
    exact ⟨o,path,slot,present,by change path ∈ RegularParts.find m _ (t.label o); rw [eq]; exact found⟩
  · apply List.forall₂_iff_zip.mpr
    refine ⟨old.2.length_eq,?_⟩
    intro field witness atPair
    obtain ⟨codec,o,path,bytes,word,code,slot,live,read,spell,span,value⟩ := List.forall₂_zip old.2 atPair
    obtain ⟨present,eq⟩ := keep _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨field,(List.of_mem_zip atPair).1,rfl⟩)) o path slot live
    exact ⟨codec,o,path,bytes,word,code,slot,present,by change probe m (t.label o) path = _; rw [eq]; exact read,
      spell,span,value⟩

/-- Sufficient read-side checks. An implementation can use a coarser guard
than the changed address set, but a set of formerly successful probes is
not in general a cover. Only models consistent with the incoming tell and
this firing's own constraints need be checked. -/
structure Retains (m : Policy) (k incoming : EquationStore Tree) (s t : Store O)
    (p : Prepared X ds O a) (touch : Set (Slot O)) : Prop where
  freshKnowledge : p.event.Fresh X (entered m a (k++incoming) s)
  freshTarget : p.event.Fresh X (entered m a (k++incoming) t)
  enabled : RootCommit.validate (visible m (state a k t)) p.event.selection = true
  selected : ∀ i ∈ p.event.selection.taken ++ p.event.selection.read,
    (entered m a [] s).label i = (entered m a [] t).label i
  anchorsKept : ∀ input ∈ anchors p.clause, ∀ o path, input.slot p.event.selection = some (.site (o,path)) →
    o ∈ s.live → o ∈ t.live ∧ t.label o = s.label o
  outside : ∀ i ∉ touch, (i ∈ (entered m a [] s).present ↔ i ∈ (entered m a [] t).present) ∧
    (i ∈ (entered m a [] s).present → (entered m a [] s).label i = (entered m a [] t).label i)
  queries : ∀ b (σ : H a b), X.Models σ ((k++incoming) ++ contribution X m s p.event) →
    ∀ pat ∈ p.event.queryPatterns X, ∀ i ∈ touch,
      (i ∈ (entered m a [] s).present → ¬ X.E (X.act σ pat) (X.act σ ((entered m a [] s).label i))) ∧
      (i ∈ (entered m a [] t).present → ¬ X.E (X.act σ pat) (X.act σ ((entered m a [] t).label i)))

set_option backward.isDefEq.respectTransparency false in
theorem residual {m : Policy} {k incoming : EquationStore Tree} {s t : Store O} {p : Prepared X ds O a}
    {touch : Set (Slot O)} (ready : Ready X m k s p) (keep : Retains X m k incoming s t p touch)
    (joint : X.Solvable (a := a) ((k++incoming) ++ contribution X m s p.event)) :
    Ready X m (k++incoming) t p ∧ contribution X m t p.event = contribution X m s p.event := by
  refine ⟨⟨checked_transport X ready.1 keep.anchorsKept,?_⟩,(contribution_congr X m s t p.event keep.selected).symm⟩
  apply replay_core X m a (k++incoming) s t p.event touch
    (strengthen X m s k incoming p.event ready.2 keep.freshKnowledge joint) keep.freshTarget keep.enabled
  · simpa only [Firing.row,Extensions.identity,Frames.act_id,entered,expose] using keep.selected
  · simpa only [Firing.row,Extensions.identity,Frames.act_id,entered,expose,visible] using keep.outside
  · intro b σ model pat tested i hi
    rw [information_eq] at model
    simpa only [Firing.row,Extensions.identity,Frames.act_id,entered,expose,visible] using keep.queries b σ model pat tested i hi

/-- The order on the physical writes and the order on the new equations are
two different obligations. Keep both labelled runs, including their common
data store and the actual permutation, rather than quotienting the runs. -/
theorem diamond {m : Policy} {k : EquationStore Tree} {s l r : Store O} (u v : Prepared X ds O a)
    (can : Write O → Bool) (uReady : Ready X m k s u) (vReady : Ready X m k s v)
    (uRun : Batch can s u.edits l) (vRun : Batch can s v.edits r)
    (apart : ∀ e ∈ u.edits, ∀ g ∈ v.edits, separated e.address g.address = true)
    {ut vt : Set (Slot O)}
    (uv : Retains X m k (contribution X m s u.event) s l v ut)
    (vu : Retains X m k (contribution X m s v.event) s r u vt)
    (joint : X.Solvable (a := a) ((k ++ contribution X m s u.event) ++ contribution X m s v.event)) :
    let U := contribution X m s u.event
    let V := contribution X m s v.event
    let step := Fires (E := Extensions.identity.{0,0,0,0} X) (.parts m ds) X
    ∃ t : Store O,
      (Ready X m (k++U) l v ∧ Batch can l v.edits t) ∧
      (Ready X m (k++V) r u ∧ Batch can r u.edits t) ∧
      step (state a k s) (state a (k++U) l) can ∧
      step (state a (k++U) l) (state a ((k++U)++V) t) can ∧
      step (state a k s) (state a (k++V) r) can ∧
      step (state a (k++V) r) (state a ((k++V)++U) t) can ∧
      ((k++U)++V).Perm ((k++V)++U) ∧ X.Equivalent (a := a) ((k++U)++V) ((k++V)++U) := by
  intro U V step
  have perm : ((k++U)++V).Perm ((k++V)++U) := by
    simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
  have eqv : X.Equivalent (a := a) ((k++U)++V) ((k++V)++U) := by
    intro b σ
    exact ⟨fun h e mem => h e (perm.mem_iff.mpr mem),fun h e mem => h e (perm.mem_iff.mp mem)⟩
  have joint' : X.Solvable (a := a) ((k++V)++U) := by
    obtain ⟨b,σ,ok⟩ := joint
    exact ⟨b,σ,(eqv b σ).mp ok⟩
  obtain ⟨rv,sameV⟩ := residual X vReady uv joint
  obtain ⟨ru,sameU⟩ := residual X uReady vu joint'
  obtain ⟨t,vl,ur⟩ := batch_diamond apart uRun vRun
  refine ⟨t,⟨rv,vl⟩,⟨ru,ur⟩,fires_of_ready X m k s l u can uReady uRun,?_,fires_of_ready X m k s r v can vReady vRun,?_,perm,eqv⟩
  · simpa only [sameV] using fires_of_ready X m (k++U) l t v can rv vl
  · simpa only [sameU] using fires_of_ready X m (k++V) r t u can ru ur

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange
