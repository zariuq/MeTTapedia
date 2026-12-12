module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainmentUpdates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch
public import Mathlib.Data.Nat.Factorial.Basic
/-! # What one implementation actually pays
The ledger distinguishes concrete candidate selections, copied constructor
records, and reverse-index insert attempts. Comparisons, allocator behaviour,
arbitrary-precision arithmetic and machine latency are not unit-cost claims. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionCost
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.RedexPosition (childAt)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire itemPort)
open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open CollectionMembers

theorem candidates (k : Nat) (xs : List A) : (search k xs).length = xs.length.descFactorial k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp [search,CollectionMembers.split]
    | cons a xs =>
      rw [search,List.length_flatMap]
      have uniform (c : List A × A × List A) (hit : c ∈ split (a::xs)) : (c.1 ++ c.2.2).length = xs.length := by
        obtain ⟨l,v,r⟩ := c
        have eq := congrArg List.length ((split_exact ..).mp hit)
        simp at eq ⊢; omega
      trans (((split (a::xs)).map fun _ => xs.length.descFactorial k)).sum
      · congr 1; apply List.map_congr_left; rintro ⟨l,v,r⟩ h
        simp [ih,uniform (l,v,r) h]
      · rw [List.length_cons,Nat.succ_descFactorial_succ]; simp [split_length]

theorem item_length (i : Nat) : (itemPort i).length = i+1 := by
  induction i <;> simp_all [itemPort]

theorem collection_stride (kind : CollType) (xs : List Pattern) (i : Nat) (hit : i < xs.length) :
    ∃ path, CollectionWire.resolve (.collection kind xs none) [i] = some path ∧ path.length = i+2 := by
  refine ⟨1 :: itemPort i,?_,by simp [item_length]⟩
  simp [CollectionWire.resolve,CollectionWire.port,childAt,Mettapedia.OSLF.Framework.RedexPosition.children,hit]

/-- On success use the actual delta of copy?, with the reverse index equal
to rebuilding on the result. Unchanged old heap records are not visited by
the abstract index update fold. -/
theorem copy_ledger {h vs} (layout : Layout h vs) {root dst : Nat} {t u v : Tree}
    (read : vs[root]? = some t) (write : vs[dst]? = some u) (path : Path)
    (legal : replace? t path u = some v) :
    ∃ extra j, copy? h root path dst = some (h ++ extra,j) ∧ extra.length = path.length ∧
      Containment.appendAll (Containment.build h) extra =
        (Containment.build (h++extra),(extra.map (fun r => (Containment.ports r).length)).sum) := by
  have sim := copy_exact layout read write path
  rw [legal] at sim
  cases run : copy? h root path dst with
  | none => simp [run] at sim
  | some z =>
    rcases z with ⟨h',j⟩
    rw [run] at sim
    obtain ⟨extra,vals,rfl,length,ok,_⟩ := sim
    exact ⟨extra,j,rfl,length,Prod.ext (Containment.rebuild_exact _ _ ((layout_exists_iff _).mp ⟨_,ok⟩))
      (Containment.charge ..)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionCost
