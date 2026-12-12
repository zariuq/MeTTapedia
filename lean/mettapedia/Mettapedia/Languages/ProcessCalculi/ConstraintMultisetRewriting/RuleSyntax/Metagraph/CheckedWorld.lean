module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
public meta import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
public import Mettapedia.Algorithms.Compression.CompactDag
public meta import Mettapedia.Algorithms.Compression.CompactDag

/-! # Reading a chronological heap and committing a previously stored value

The reader validates the child indices of every record and the targets of
all live roots. The reference editor uses the actual heap path-copy operation.
A dangling root or an absent replacement handle produces no world.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedWorld
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
variable {O : Type}

private theorem decoded {h : Heap} {vs : List Tree} (layout : Layout h vs) (more : Heap) {out : List Tree}
    (read : unfoldRecords more vs = some out) : Layout (h ++ more) out := by
  induction more generalizing h vs with
  | nil => simpa [unfoldRecords] using Option.some.inj read ▸ layout
  | cons r rs ih =>
    obtain ⟨v,at_,next⟩ := Option.bind_eq_some_iff.mp read
    simpa [List.append_assoc] using ih (layout.push at_) next

def read? (h : Heap) (roots : Roots O Nat) : Option (World O) :=
  match found : unfoldRecords h [] with
  | none => none
  | some vs =>
    if valid : ∀ q ∈ roots.live, roots.target q < vs.length then
      some ⟨h,vs,by simpa using decoded Layout.empty h found,roots,valid⟩
    else none

theorem read_self (w : World O) : read? w.heap w.roots = some w := by
  unfold read?
  split
  · rename_i h; simp [w.layout.unfolds] at h
  · rename_i vs found
    obtain rfl : w.values = vs := Option.some.inj (w.layout.unfolds.symm.trans found)
    exact dite_eq_left w.valid

theorem read_exact (h : Heap) (roots : Roots O Nat) (w : World O) :
    read? h roots = some w ↔ w.heap = h ∧ w.roots = roots := by
  constructor
  · intro ok
    unfold read? at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok; exact ⟨rfl,rfl⟩
      · contradiction
  · rintro ⟨rfl,rfl⟩; exact read_self w

variable [DecidableEq O]

def replaceHandle? (w : World O) (o : O) (p : Path) (dst : Nat) : Option (World O) := do
  let _ ← w.values[dst]?
  let (h,roots) ← replaceRoot? w.heap w.roots o p dst
  read? h roots

theorem replace_changes {w out : World O} {o : O} {p : Path} {dst : Nat}
    (ok : replaceHandle? w o p dst = some out) :
    ∃ value, w.values[dst]? = some value ∧ Changes w o p value out := by
  obtain ⟨v,rep,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨h,roots⟩,edit,read⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,rfl⟩ := (read_exact h roots out).mp read
  exact ⟨v,rep,[],[],dst,by simpa using w.layout,by simpa using rep,by simpa using edit⟩

/-- Every legal edit with an available replacement handle succeeds, realizes
the corresponding value transition and preserves the other live occurrences. -/
theorem replace_complete {w : World O} {o : O} {p : Path} {dst : Nat} {t v updated : Tree}
    (src : w.sees o = some t) (rep : w.values[dst]? = some v) (edit : Edit t p v updated) :
    ∃ out, replaceHandle? w o p dst = some out ∧ Changes w o p v out ∧
      ∀ q, out.sees q = if q = o then some updated else w.sees q := by
  have live : o ∈ w.roots.live := by by_contra absent; simp [World.sees,Roots.read,absent] at src
  have read : w.values[w.roots.target o]? = some t := by simpa [World.sees,Roots.read,live] using src
  obtain ⟨h,roots,vs,run,lay,all⟩ := edit_observation w.layout w.roots live read rep edit w.valid
  have same := no_auxiliary_occurrences _ _ _ _ _ run
  have valid (q : O) (mem : q ∈ roots.live) : roots.target q < vs.length := by
    have before : q ∈ w.roots.live := same ▸ mem
    have atQ := all q
    simp only [Roots.read,mem,before,ite_true,List.getElem?_eq_getElem (w.valid q before)] at atQ
    by_cases hit : q = o
    · rw [ite_eq_left hit] at atQ; exact (List.getElem?_eq_some_iff.mp atQ).choose
    · rw [ite_eq_right hit] at atQ; exact (List.getElem?_eq_some_iff.mp atQ).choose
  let out : World O := ⟨h,vs,lay,roots,valid⟩
  have ok : replaceHandle? w o p dst = some out := by
    simp only [replaceHandle?,rep,run]
    exact read_self out
  obtain ⟨u,stored,change⟩ := replace_changes ok
  exact ⟨out,ok,Option.some.inj (stored.symm.trans rep) ▸ change,all⟩

private def twoRoots (a b : Nat) : Roots Bool Nat := ⟨Finset.univ,fun q => if q then b else a⟩
private def sample : Heap := [.leaf [false],.leaf [true],.node [] [0,0]]

#guard (read? [.node [] [0]] (twoRoots 0 0)).isNone
#guard (read? sample (twoRoots 2 3)).isNone
#guard ((read? sample (twoRoots 2 2)).bind (fun w => replaceHandle? w false [1] 3)).isNone
#guard ((read? sample (twoRoots 2 2)).bind (fun w => replaceHandle? w false [2] 1)).isNone

private def views := do
  let w ← read? sample (twoRoots 2 2)
  let out ← replaceHandle? w false [1] 1
  let edited ← out.sees false
  let other ← out.sees true
  return (edited,other,out.heap.length)

example : views = some (.node [] [.leaf [false],.leaf [true]],.node [] [.leaf [false],.leaf [false]],4) := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedWorld
