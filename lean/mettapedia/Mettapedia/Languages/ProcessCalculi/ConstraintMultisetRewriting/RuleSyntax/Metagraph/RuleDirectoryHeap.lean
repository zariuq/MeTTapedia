module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHeapDispatch
public import Mettapedia.GSLT.Compilation.EvaluationWireHeapInterning

import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHeapDispatch
import all Mettapedia.GSLT.Compilation.EvaluationWireHeapInterning
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # The whole program can be nested inside one ordinary atom
A directory is an example layout, not a required form of a space. The
surrounding ordered arguments may contain arbitrary other data. Code
addresses select just the declared members; the executable forest loader
and actual port walk implement the lookup without a separate code store. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDirectoryHeap
open Publication RulePositions RuleDomains RuleData LiveRuleDispatch FixedRuleReflection
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type} {E : Extensions H}
abbrev Shell := List (List Bool × List Tree × List Tree)
def nest : Shell → Tree → Tree
  | [],body => body
  | (tag,l,r)::rest,body => .node tag (l++nest rest body :: r)
def through (shell : Shell) : Path := shell.map (fun (_,l,_) => l.length)

theorem follow_shell (shell : Shell) (body : Tree) (p : Path) :
    part? (nest shell body) (through shell ++ p) = part? body p := by
  induction shell with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨tag,l,r⟩ := item
    simp [nest,through,part?,ih] at *

def directory (frames : Codec Obj) (cs : List (Clause Obj)) (shell : Shell) :=
  nest shell (.node [] (cs.map (clause frames).write))

def bank (frames : Codec Obj) (cs : List (Clause Obj)) (shell : Shell) : Store Nat :=
  ⟨{0},fun _ => directory frames cs shell⟩
def site (shell : Shell) (i : Nat) : Address Nat := (0,through shell++[i])
def indices (shell : Shell) (cs : List (Clause Obj)) := (List.range cs.length).map (site shell)

theorem decoded (frames : Codec Obj) (cs : List (Clause Obj)) (shell : Shell) (i : Nat) :
    read? frames (bank frames cs shell) (fun _ => true) (site shell i) = cs[i]? := by
  simp only [read?,ite_true,Store.read,bank,site,Finset.mem_singleton_self,directory,follow_shell,part?,List.getElem?_map]
  cases h : cs[i]? <;> simp [(clause frames).read_write]

theorem fixed_at_depth (X : Interface.Frames (@Values Obj) H) (frames : Codec Obj) (cs : List (Clause Obj)) (shell : Shell)
    (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State (@Values Obj) O) :
    (∃ a ∈ indices shell cs, At (E := E) X frames (bank frames cs shell) (fun _ => true) a m sym can s t) ↔
      Fires (E := E) (.parts m (program cs sym)) X s t can := by
  unfold indices
  rw [live_step,directory_exact frames cs sym (bank frames cs shell) (fun _ => true) (site shell) (decoded frames cs shell)]

theorem loaded (frames : Codec Obj) (cs : List (Clause Obj)) (shell : Shell) :
    Represents (ForestAllocation.load [directory frames cs shell]) (bank frames cs shell) := by
  refine ⟨by change Finset.range 1 = {0}; decide,?_⟩
  intro i hi
  obtain rfl : i = 0 := Finset.mem_singleton.mp hi
  exact ForestAllocation.sees_load _ 0

theorem cached_directory (frames : Codec Obj) (cs : List (Clause Obj)) (shell : Shell)
    (cache : Nat → Option (Clause Obj)) (valid : RuleHeapDispatch.ValidCache frames (ForestAllocation.load [directory frames cs shell]) cache) (i : Nat) :
    RuleHeapDispatch.lookup? frames (ForestAllocation.load [directory frames cs shell]) cache (fun _ => true) (site shell i) = cs[i]? := by
  rw [RuleHeapDispatch.lookup_exact frames (Publication.Staged.nil (can := fun _ => true)) (loaded frames cs shell) cache valid]
  exact decoded frames cs shell i

theorem shared_code_separate_read_grants (frames : Codec Obj) (c : Clause Obj) :
    let trees := [(clause frames).write c,(clause frames).write c]
    let w := ForestAllocation.load trees
    let store := FixedRuleReflection.bank frames [c,c]
    w.roots.target 0 = w.roots.target 1 ∧
      read? frames store (fun a => a.1 == 0) (root 0) = some c ∧
      read? frames store (fun a => a.1 == 0) (root 1) = none := by
  intro trees w store
  refine ⟨(ForestAllocation.handles_iff (rows := trees) ⟨0,by change 0 < 2; decide⟩ ⟨1,by change 1 < 2; decide⟩).mpr rfl,?_,rfl⟩
  exact (read_exact ..).mpr ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDirectoryHeap

end
