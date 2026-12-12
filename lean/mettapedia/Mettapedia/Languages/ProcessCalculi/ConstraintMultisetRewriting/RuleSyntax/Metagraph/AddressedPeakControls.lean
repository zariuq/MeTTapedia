module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralRunConfluence
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralRunConfluence
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
/-! # A nested critical peak, a held child and an observable firing order -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedPeakControls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open AddressedConfluenceCheck RuleDomains Publication LiteralRunConfluence Relation
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq
abbrev R := AddressedCriticalPairs.Rule
def a : Tree := .leaf []
def b : Tree := .leaf [true]
def wrap (x : Tree) : Tree := .node [] [x]
def root_ : R := (wrap (wrap a),b)
def child_ : R := (wrap a,a)
def rs := [root_,child_]
def weights : Weights := ⟨fun _ => 1,fun _ => 1⟩
def free : AddressedCriticalPairs.Map := fun _ _ => true
def held : AddressedCriticalPairs.Map := fun _ _ => false
def isInner : Verdict → Bool
  | .conflict h => h.path == [0] && decide (h.afterInner = wrap a)
  | _ => false

theorem proper_conflict : isInner (diagnose free weights rs) = true := by decide_cbv
theorem held_child : diagnose held weights rs = .confluent := by decide_cbv
theorem real_disagreement :
    ¬DataConfluent ({false,true} : Finset Bool) free rs := by
  intro agree
  have ranked_ : ranked weights rs = true := by decide_cbv
  have yes := (check_exact _ (show ({false,true} : Finset Bool).Nonempty from ⟨true,by simp⟩) free weights rs).mpr ⟨ranked_,agree⟩
  have no := proper_conflict; rw [yes] at no; cases no

theorem held_rejoins : DataConfluent ({false,true} : Finset Bool) held rs :=
  ((check_exact _ (show ({false,true} : Finset Bool).Nonempty from ⟨true,by simp⟩) held weights rs).mp held_child).2

/-- On one root the right-hand side is already irreducible. On two
different roots these contractions commute on data but add distinct
equations in opposite orders. -/
def independent : List R := [(wrap a,a),(wrap b,b)]
def before (i : Bool) : Tree := if i then wrap a else wrap b
def after (i : Bool) : Tree := if i then a else b

private theorem contract (start to_ : Tree) (r : R) (member : r ∈ independent)
    (source : r.1 = start) (target : r.2 = to_) :
    ([],r,to_) ∈ AddressedCriticalPairs.choices free independent start := by
  apply (AddressedCriticalPairs.choices_exact ..).mpr
  exact ⟨member,by simp [source,RulePositions.probe],target ▸ .root ..⟩

private theorem order (i : Bool) :
    let first := before i
    let second := before (!i)
    ReflTransGen (FiresHere ({false,true} : Finset Bool) free independent)
      (before,[]) (after,[(first,first),(second,second)]) := by
  intro first second
  let k := [(first,first)]
  let d : Finset Bool := {false,true}
  have ok : Good [] := by intro pair h; cases h
  have valid : Good k := by intro pair h; obtain rfl := List.mem_singleton.mp h; rfl
  have inD (j : Bool) : j ∈ d := by cases j <;> simp [d]
  have hits (j : Bool) := contract (before j) (after j) (before j,after j)
    (by cases j <;> simp [independent,before,after]) rfl rfl
  let mid := Function.update before i (after i)
  have f : FiresHere d free independent (before,[]) (mid,k) :=
    (one ok).mpr ⟨i,inD i,[],_,_,hits i,rfl,rfl⟩
  have side : mid (!i) = before (!i) := by cases i <;> simp [mid]
  have last : after = Function.update mid (!i) (after (!i)) := by
    funext j; cases i <;> cases j <;> simp [mid]
  have g : FiresHere d free independent (mid,k) (after,[(first,first),(second,second)]) :=
    (one valid).mpr ⟨!i,inD _,[],(before (!i),after (!i)),_,by rw [side]; exact hits (!i),last,rfl⟩
  exact (ReflTransGen.single f).tail g

theorem equal_atoms_different_logs :
    ∃ k j, k ≠ j ∧ ReflTransGen (FiresHere ({false,true} : Finset Bool) free independent) (before,[]) (after,k) ∧
      ReflTransGen (FiresHere ({false,true} : Finset Bool) free independent) (before,[]) (after,j) :=
  ⟨_,_,by decide_cbv,order true,order false⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedPeakControls
