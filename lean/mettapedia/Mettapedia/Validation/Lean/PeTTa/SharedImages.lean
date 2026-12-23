module

public import Mettapedia.Validation.Lean.PeTTa.ImageValues

/-!
# A single proof of descent, sharing and rebuilding

The operation decides what to do at the root. Either it returns an
answer directly or it hands the term to the shared traversal. The
latter case needs two laws, one for leaves and one for the combination
of rewritten children. Hits and misses establish the same relation,
with the binder depth incremented only on the indicated edge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Intern (Encodes Operation Table)


section

variable {p : Program} {s t : State} {h : Heap} {i : Nat} {f key value : Atom} {v : Marks}

/-- The lookup step is independent of which traversal caused it. -/
theorem Memory.cached {op depth : Atom} {sem : ImageLaw}
    (mem : Memory p sem s h) (typed : Operation op) (enc : Encodes h.pairs op key)
    (arg : Located h.nodes i f v)
    (run : Cached p s op key depth (number i) f v.row t value)
    (rebuild : ∀ u, Invokes p s "kernel:rebuilt" [op,key,depth,number i,f] u [value] →
      ∃ j, Growth p sem s h u j ∧ sem.fact j.nodes op depth (number i) value) :
    ∃ j, Growth p sem s h t j ∧ sem.fact j.nodes op depth (number i) value := by
  obtain ⟨n,here,rfl,rfl,rfl⟩ := arg
  cases run with
  | hit found => exact ⟨_,.refl mem,mem.hit typed enc here found⟩
  | put _ call write =>
    obtain ⟨j,grow,proved⟩ := rebuild _ call
    have next := grow.memory.recorded (grow.nodes.subset here) typed
      (enc.more grow.pairs) call proved write
    exact ⟨_,grow.trans next,proved⟩

end

/-- The semantics of one instruction of the image walker. The tree
condition may restrict a traversal to covered universe parameters. -/
structure Traversal where
  command : Atom
  sorted : Operation command
  accepts : List Node → Tree → Prop
  children : ∀ {ns k a b}, accepts ns (.fork k a b) → accepts ns a ∧ accepts ns b
  more : ∀ {ns ms x}, List.IsPrefix ns ms → accepts ns x → accepts ms x
  relation : Nat → Tree → Tree → Prop
  certify : ∀ {ns d i j x y}, accepts ns x → Read ns i x → relation d x y → Read ns j y →
    Computed ns command (number d) (number i) (number j)
  recover : ∀ {p s m ns d i x value}, Store p s m ns → accepts ns x → Read ns i x →
    Computed ns command (number d) (number i) value →
    ∃ (j : Nat) (y : Tree), value = number j ∧ relation d x y ∧ Read ns j y

namespace Traversal

/-- Only required on the path on which the operation requests descent. -/
def Rebuilds (op : Traversal) (d : Nat) (x : Tree) : Prop :=
  match x with
  | .leaf l => op.relation d (.leaf l) (.leaf l)
  | .fork k a b => ∀ y z, op.relation d a y → op.relation (d+k.under) b z →
      op.relation d (.fork k a b) (.fork k y z)

def Answer (op : Traversal) (p : Program) (s : State) (h : Heap) (d : Nat) (x : Tree)
    (t : State) (result : Atom) : Prop :=
  ∃ (j : Heap) (index : Nat) (y : Tree), Growth p substitution s h t j ∧
    result = number index ∧ op.relation d x y ∧ Read j.nodes index y

inductive Decision (op : Traversal) (p : Program) (s : State) (h : Heap) (d : Nat) (x : Tree) :
    State → Atom → Prop
  | direct {t r} : op.Answer p s h d x t r → Decision op p s h d x t r
  | inside : op.Rebuilds d x → Decision op p s h d x s (.symbol "Inside")

structure Correct (op : Traversal) (p : Program) : Prop where
  visit : CacheCode p
  build : Builds p
  change : ∀ {s h i x f v d t r}, Memory p substitution s h → op.accepts h.nodes x →
    Read h.nodes i x → Located h.nodes i f v →
    Invokes p s "kernel:change" [op.command,number d,number i,f,v.row] t [r] →
    op.Decision p s h d x t r

variable {p : Program} {s t : State} {h : Heap} {op : Traversal}
  {key value f : Atom} {v : Marks} {d i : Nat} {x : Tree}

theorem Decision.reuse (mem : Memory p substitution s h) (input : Read h.nodes i x)
    (eq : op.relation d x x) : Decision op p s h d x s (number i) :=
  .direct ⟨_,i,x,.refl mem,rfl,eq,input⟩

private theorem Correct.step (code : op.Correct p) (memory : Memory p substitution s h)
    (allowed : op.accepts h.nodes x) (input : Read h.nodes i x) (row : Located h.nodes i f v)
    (enc : Encodes h.pairs op.command key)
    (run : Image p s op.command key (number d) (number i) f v.row t value)
    (walk : op.Rebuilds d x → ∀ u,
      Invokes p s "kernel:rebuilt" [op.command,key,number d,number i,f] u [value] →
      ∃ j, Growth p substitution s h u j ∧
        Computed j.nodes op.command (number d) (number i) value) :
    op.Answer p s h d x t value := by
  cases run with
  | direct call stop =>
    cases code.change memory allowed input row call with
    | direct good => exact good
    | inside => exact (stop rfl).elim
  | inside call cache =>
    cases code.change memory allowed input row call with
    | direct good =>
      obtain ⟨_,_,_,_,eq,_⟩ := good
      contradiction
    | inside rebuild =>
      suffices written : ∃ j, Growth p substitution s h t j ∧
          Computed j.nodes op.command (number d) (number i) value by
        obtain ⟨j,grow,cert⟩ := written
        obtain ⟨index,y,rfl,meaning,read⟩ := op.recover grow.memory.toStore
          (op.more grow.nodes allowed) (input.more grow.nodes) cert
        exact ⟨_,_,_,grow,rfl,meaning,read⟩
      exact memory.cached op.sorted enc row cache (walk rebuild)

theorem Correct.traverse (code : op.Correct p) (memory : Memory p substitution s h)
    (allowed : op.accepts h.nodes x) (input : Read h.nodes i x) (row : Located h.nodes i f v)
    (enc : Encodes h.pairs op.command key)
    (run : Image p s op.command key (number d) (number i) f v.row t value) :
    op.Answer p s h d x t value := by
  induction x generalizing s h t i f v d value
  all_goals
    refine code.step memory allowed input row enc run ?_
    intro rebuild u call
  case leaf l =>
    cases input with
    | leaf found =>
      obtain ⟨rfl,rfl⟩ := row.unique found memory.toStore
      obtain ⟨rfl,rfl⟩ := code.visit.shape.leaf call
      exact ⟨_,.refl memory,op.certify allowed (.leaf found) rebuild (.leaf found)⟩
  case fork k a b left right =>
    obtain ⟨okA,okB⟩ := op.children allowed
    obtain ⟨l,r,_,here,lhs,rhs,_⟩ := input.branch memory.toCoherent
    obtain ⟨rfl,rfl⟩ := row.unique here memory.toStore
    obtain ⟨_,_,_,_,first,second,assemble⟩ := code.visit.shape.branch call
    obtain ⟨_,_,one⟩ := lhs.located
    obtain ⟨_,_,two⟩ := rhs.located
    obtain ⟨mid,_,y,g1,rfl,yA,vy⟩ := left memory okA lhs one enc
      (code.visit.descend_on (one.lookup memory.toStore) first)
    have shifted := two.more g1.nodes
    obtain ⟨last,_,z,g2,rfl,zB,vz⟩ := right g1.memory (op.more g1.nodes okB)
      (rhs.more g1.nodes) shifted (enc.more g1.pairs)
      (code.visit.descend_on (shifted.lookup g1.memory.toStore) second)
    obtain ⟨j,id,g3,rfl,result⟩ := code.build.fork g2.memory (vy.more g2.nodes) vz assemble
    have grow := (g1.trans g2).trans g3
    exact ⟨_,grow,op.certify (op.more grow.nodes allowed) (input.more grow.nodes)
      (rebuild y z yA zB) result⟩

theorem Correct.below (code : op.Correct p) (memory : Memory p substitution s h)
    (allowed : op.accepts h.nodes x) (input : Read h.nodes i x)
    (enc : Encodes h.pairs op.command key)
    (run : Invokes p s "kernel:below" [op.command,key,number d,number i] t [value]) :
    op.Answer p s h d x t value := by
  obtain ⟨_,_,row⟩ := input.located
  exact code.traverse memory allowed input row enc
    (code.visit.descend_on (row.lookup memory.toStore) run)

theorem Correct.image (code : op.Correct p) (memory : Memory p substitution s h)
    (allowed : op.accepts h.nodes x) (input : Read h.nodes i x)
    (run : Invokes p s "kernel:image" [op.command,number i] t [value]) :
    op.Answer p s h 0 x t value := by
  obtain ⟨_,_,row⟩ := input.located
  obtain ⟨_,_,_,ext,enc,act⟩ := code.visit.start memory.pairs (row.lookup memory.toStore) run
  have move := memory.numbered ext
  obtain ⟨out,id,y,next,rfl,rel,read⟩ := code.traverse move.memory (op.more move.nodes allowed)
    (input.more move.nodes) (row.more move.nodes) enc act
  exact ⟨out,id,y,move.trans next,rfl,rel,read⟩

end Traversal

end Terms

end Mettapedia.Validation.Lean.PeTTa
