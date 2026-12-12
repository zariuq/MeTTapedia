module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootedValues

/-! # One-hole contextual rewriting without administrative space occurrences
A source match rewrites one redex in an ordered constructor context. The
addressed semantics finds that value through child ports and copies its
ancestors. A restricted evaluation strategy must also restrict the allowed
contexts. This rule does not descend into a hypothetical instantiation of a
leaf. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)

inductive Shell where
  | hole
  | underLink (tag : BinString) (left : List Tree) (inner : Shell) (right : List Tree)

def Shell.fill : Shell → Tree → Tree
  | .hole,t => t
  | .underLink tag l inner r,t => .node tag (l ++ inner.fill t :: r)

def Shell.path : Shell → Path
  | .hole => []
  | .underLink _ l inner _ => l.length :: inner.path

theorem Shell.focus (c : Shell) (t : Tree) : part? (c.fill t) c.path = some t := by
  induction c with
  | hole => rfl
  | underLink _ _ _ _ ih => simp [Shell.fill,Shell.path,part?,ih]

theorem Shell.put (c : Shell) (t u : Tree) : Edit (c.fill t) c.path u (c.fill u) := by
  induction c with
  | hole => exact .root _ _
  | underLink tag l inner r ih =>
    have step := Edit.child (tag := tag) (ts := l ++ inner.fill t :: r) (k := l.length)
      (by simp) ih
    simpa [Shell.fill,Shell.path,List.set_append] using step

theorem context_of_edit {t u v : Tree} {p : Path} (edit : Edit t p u v) :
    ∃ (c : Shell) (a : Tree), c.fill a = t ∧ c.fill u = v ∧ c.path = p := by
  induction edit with
  | root t u => exact ⟨.hole,t,rfl,rfl,rfl⟩
  | @child tag ts k ks t u v get _ ih =>
    obtain ⟨c,a,ra,rb,rfl⟩ := ih
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    refine ⟨.underLink tag (ts.take k) c (ts.drop (k+1)),a,?_,?_,?_⟩
    · have h := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans get)
      simp [Shell.fill,ra,← h,List.getElem_cons_drop]
    · simp [Shell.fill,rb,List.set_eq_take_append_cons_drop,lt]
    · simp [Shell.path,Nat.min_eq_left lt.le]

def InContext (rule : Tree → Tree → Prop) (source target : Tree) : Prop :=
  ∃ (c : Shell) (redex value : Tree), rule redex value ∧ c.fill redex = source ∧ c.fill value = target

def AtPosition (rule : Tree → Tree → Prop) (source target : Tree) : Prop :=
  ∃ p redex value, part? source p = some redex ∧ rule redex value ∧ Edit source p value target

theorem context_iff_position (rule : Tree → Tree → Prop) (source target : Tree) :
    InContext rule source target ↔ AtPosition rule source target := by
  constructor
  · rintro ⟨c,a,b,ruleAB,rfl,rfl⟩
    exact ⟨c.path,a,b,c.focus a,ruleAB,c.put a b⟩
  · rintro ⟨p,a,b,atA,ruleAB,edit⟩
    obtain ⟨c,a',rfl,rfl,rfl⟩ := context_of_edit edit
    rw [c.focus] at atA
    cases atA
    exact ⟨_,_,_,ruleAB,rfl,rfl⟩

theorem no_auxiliary_occurrences {O : Type*} [DecidableEq O] (h : Heap) (roots : Roots O Nat) (dst : Nat)
    (selected : O) (p : Path) {h' : Heap} {r' : Roots O Nat}
    (ok : replaceRoot? h roots selected p dst = some (h',r')) :
    r'.live = roots.live := by
  unfold replaceRoot? at ok
  split at ok
  · contradiction
  · cases moved : copy? h (roots.target selected) p dst with
    | none => simp [moved] at ok
    | some pair => cases pair; simp [moved] at ok; obtain ⟨_,rfl⟩ := ok; rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
