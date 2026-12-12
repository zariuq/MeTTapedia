module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus

/-! # A retained redex search that can stop before walking its parents

Parents are nearest first. A local hit returns the old tail by reference;
only an observer asking for a root-relative path has to spell it out.
On a miss, pop one frame, search the unvisited right siblings, then test
the parent. Publication to an immutable root and validation of a dynamic
placement map have separate costs. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusCursor
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open RulePositions (Policy)
open EquationRefocus

structure Layer where
  tag : BinString
  left : List Tree
  right : List Tree
def Layer.wrap (l : Layer) (t : Tree) : Tree := .node l.tag (l.left++t::l.right)
def assemble : List Layer → Shell → Shell
  | [],c => c
  | l::rest,c => assemble rest (.underLink l.tag l.left c l.right)
def address : List Layer → Path → Path
  | [],p => p
  | l::rest,p => address rest (l.left.length::p)

def remaining (m : Policy) (test : Tree → Bool) (l : Layer) (t : Tree) : Search :=
  let xs := l.left++t::l.right
  next (ports m test (m l.tag xs) (l.left.length+1) l.right)
    (fun _ => atRoot test (.node l.tag xs))

def fold (m : Policy) (test : Tree → Bool) : List Layer → Tree → Search → Search
  | [],_,a => a
  | l::rest,t,a => fold m test rest (l.wrap t)
      (next (down l.left.length a) (fun _ => remaining m test l t))

private theorem folded (m : Policy) (test : Tree → Bool) (stack : List Layer) (c : Shell) (t : Tree) :
    fold m test stack (c.fill t) (resume m test c t) = resume m test (assemble stack c) t := by
  induction stack generalizing c with
  | nil => rfl
  | cons l rest ih => exact ih (.underLink l.tag l.left c l.right)

structure Report where
  checks : Nat
  pops : Nat
  hit : Option (List Layer × Tree × Path)

def decode (r : Report) : Search := ⟨r.checks,r.hit.map (fun x => address x.1 x.2.2)⟩

def continueAt (m : Policy) (test : Tree → Bool) : List Layer → Tree → Search → Report
  | stack,t,⟨n,some path⟩ => ⟨n,0,some (stack,t,path)⟩
  | [],_,⟨n,none⟩ => ⟨n,0,none⟩
  | l::stack,t,⟨n,none⟩ =>
    let tail := continueAt m test stack (l.wrap t) (remaining m test l t)
    ⟨n+tail.checks,1+tail.pops,tail.hit⟩
termination_by stack _ _ => stack.length

private theorem fold_hit (m : Policy) (test : Tree → Bool) (ls : List Layer) (t : Tree) (n : Nat) (p : Path) :
    fold m test ls t ⟨n,some p⟩ = ⟨n,some (address ls p)⟩ := by
  induction ls generalizing t p with
  | nil => rfl
  | cons l rest ih => exact ih (l.wrap t) (l.left.length::p)

private theorem fold_extra (m : Policy) (test : Tree → Bool) (ls : List Layer) (t : Tree) (n : Nat) (s : Search) :
    fold m test ls t (extra n s) = extra n (fold m test ls t s) := by
  induction ls generalizing t s with
  | nil => rfl
  | cons l rest ih =>
    cases s with | mk c v =>
      cases v with
      | some p => simp [extra,fold_hit]
      | none =>
        simp only [fold,down,next,extra,Option.map_none]
        simpa [extra,Nat.add_assoc] using ih (l.wrap t) (extra c (remaining m test l t))

/-- In particular, if the replacement already contains a hit no old frame
is popped or rebuilt. This is stronger than comparing root-relative paths
produced by two algorithms that both walk all the parents. -/
theorem decode_exact (m : Policy) (test : Tree → Bool) (ls : List Layer) (t : Tree) (s : Search) :
    decode (continueAt m test ls t s) = fold m test ls t s := by
  induction ls generalizing t s with
  | nil => cases s with | mk _ v => cases v <;> simp [continueAt,decode,address,fold]
  | cons l rest ih =>
    cases s with | mk c v =>
      cases v with
      | some p => simp [continueAt,decode,fold_hit]
      | none =>
        rw [continueAt]
        change extra c (decode (continueAt m test rest (l.wrap t) (remaining m test l t))) = _
        rw [ih]
        exact (fold_extra m test rest (l.wrap t) c (remaining m test l t)).symm

theorem after_edit (m : Policy) (test : Tree → Bool) (ls : List Layer) (before after : Tree)
    (chosen : (seek m test ((assemble ls .hole).fill before)).found=some (assemble ls .hole).path)
    (allowed : PrefixStable m (assemble ls .hole) before after) :
    seek m test ((assemble ls .hole).fill after) = extra (skipped m test (assemble ls .hole) after)
      (decode (continueAt m test ls after (seek m test after))) := by
  have f := folded m test ls Shell.hole after
  rw [decode_exact]
  exact (EquationRefocus.after_edit m test _ before after chosen allowed).trans
    (congrArg (extra _) f.symm)

theorem stop_local (m : Policy) (test : Tree → Bool) (ls : List Layer) (t : Tree) (n : Nat) (p : Path) :
    (continueAt m test ls t ⟨n,some p⟩).pops = 0 ∧
      (continueAt m test ls t ⟨n,some p⟩).hit = some (ls,t,p) := by simp [continueAt]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusCursor
