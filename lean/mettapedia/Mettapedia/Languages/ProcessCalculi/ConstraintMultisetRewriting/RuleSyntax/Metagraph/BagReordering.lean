module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceRetention
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedMemberPublication
public import Mettapedia.GSLT.Control.AuthoredFocusTransport
public import Mathlib.Data.List.FinRange

/-!
# A witnessed permutation inside a stored bag

The supplied finite permutation determines both the printed contents
and the movement of each child. It does not choose a pairing by
comparing values. A descendant keeps the suffix of its path and its
value; an observer of an enclosing value must check it again.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (BagStep)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites (contextAddress)
open Mettapedia.OSLF.Framework.RedexPosition (Position subtermAt childAt children)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Focus (extendFields)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Publication

def reordered (xs : List Pattern) (e : Equiv.Perm (Fin xs.length)) : List Pattern :=
  let entries := xs.toArray
  List.ofFn fun i => entries[(e.symm i).val]'(by simp [entries])

private theorem reordered_spec (xs : List Pattern) (e : Equiv.Perm (Fin xs.length)) :
    reordered xs e = List.ofFn (fun i => xs[(e.symm i).val]) := by
  simp [reordered]

theorem permuted (xs : List Pattern) (e : Equiv.Perm (Fin xs.length)) :
    (reordered xs e).Perm xs := by
  have perm := Equiv.Perm.ofFn_comp_perm e.symm (fun i : Fin xs.length => xs[i.val])
  simpa only [reordered_spec,Function.comp_def,List.ofFn_getElem] using perm

theorem reorders_in_context (ctx : OneHoleContext) (xs : List Pattern) (rest : Option String)
    (e : Equiv.Perm (Fin xs.length)) :
    BagStep (ctx.fill (Pattern.mkBag xs rest)) (ctx.fill (Pattern.mkBag (reordered xs e) rest)) :=
  BagStep.fill ctx (BagStep.permute (kind := .hashBag) rfl (permuted xs e).symm)

theorem read_child (xs : List Pattern) (rest : Option String) (e : Equiv.Perm (Fin xs.length))
    (i : Nat) (tail : Position) :
    subtermAt (Pattern.mkBag (reordered xs e) rest) (extendFields e i :: tail) =
      subtermAt (Pattern.mkBag xs rest) (i::tail) := by
  simp only [subtermAt,childAt,children,Pattern.mkBag,reordered_spec,List.getElem?_ofFn]
  by_cases hit : i < xs.length
  · simp [extendFields,hit]
  · simp [extendFields,hit]

def moveChild (e : Equiv.Perm Nat) : Position → Position
  | [] => []
  | i::tail => e i :: tail

theorem move_child_inverse (e : Equiv.Perm Nat) (path : Position) :
    moveChild e.symm (moveChild e path) = path := by
  cases path <;> simp [moveChild]

private theorem range_occurrences (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem range_moved {n : Nat} (e : Equiv.Perm (Fin n)) :
    ((List.range n).map (extendFields e)).Perm (List.range n) := by
  have action : Fin.val ∘ e = extendFields e ∘ Fin.val := by
    funext i
    simp [extendFields,i.isLt]
  rw [← range_occurrences n,List.map_map]
  simpa only [List.map_map,action] using e.map_finRange_perm.map Fin.val

/-- Every branch of a bag query, including repeated equal members, moves
with its coordinate. A fresh scan may visit those branches in a different
order. This is a bag of paths, not an ordered answer word. -/
theorem scan_reordered (xs : List Pattern) (rest : Option String) (e : Equiv.Perm (Fin xs.length))
    (selector : CollectionRoutes.Selector) (more : List CollectionRoutes.Selector) :
    ((CollectionRoutes.scan (Pattern.mkBag xs rest) (selector::more)).map
      (moveChild (extendFields e))).Perm
      (CollectionRoutes.scan (Pattern.mkBag (reordered xs e) rest) (selector::more)) := by
  let branch (p : Pattern) (i : Nat) : List Position :=
    match childAt p i with
    | none => []
    | some v => if CollectionRoutes.permitted p selector i v
        then (CollectionRoutes.scan v more).map (i::·) else []
  let old := Pattern.mkBag xs rest
  let new_ := Pattern.mkBag (reordered xs e) rest
  let moved := extendFields e
  have one (i : Nat) : (branch old i).map (moveChild moved) = branch new_ (moved i) := by
    have same : childAt new_ (moved i) = childAt old i := by
      simpa only [new_,old,moved,subtermAt,Option.bind_fun_some] using
        read_child xs rest e i []
    unfold branch
    rw [same]
    cases childAt old i with
    | none => rfl
    | some v =>
      have allow : CollectionRoutes.permitted old selector i v =
          CollectionRoutes.permitted new_ selector (moved i) v := by
        cases rest <;> cases selector <;> rfl
      simp only [allow]
      split
      · simp only [List.map_map,Function.comp_def,moveChild]
      · rfl
  change (((List.range xs.length).flatMap (branch old)).map (moveChild moved)).Perm
    ((List.range (reordered xs e).length).flatMap (branch new_))
  rw [List.map_flatMap, show (reordered xs e).length = xs.length by simp [reordered_spec]]
  have each : (List.range xs.length).flatMap (fun i => (branch old i).map (moveChild moved)) =
      ((List.range xs.length).map moved).flatMap (branch new_) := by
    rw [List.flatMap_map]
    exact List.flatMap_congr (fun i _ => one i)
  rw [each]
  exact (range_moved e).flatMap_right (branch new_)

variable {O : Type} [DecidableEq O]

def edit (location : Address O) (xs : List Pattern) (rest : Option String)
    (e : Equiv.Perm (Fin xs.length)) : Write O :=
  .put location (wire (Pattern.mkBag (reordered xs e) rest))

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

/-- A published reorder reads the reached literal bag and asks the reached
writer. A private layout change with stable logical names need not publish
such a write. -/
def publish? (s : Store O) (location : Address O) (xs : List Pattern) (rest : Option String)
    (e : Equiv.Perm (Fin xs.length)) (writer : Write O → Bool) : Option (Store O) :=
  if s.read location = some (wire (Pattern.mkBag xs rest)) then stage writer s [edit location xs rest e]
  else none

theorem publish_exact {s t : Store O} {at_ : Address O} {xs : List Pattern} {rest : Option String}
    {e : Equiv.Perm (Fin xs.length)} {writer : Write O → Bool} :
    publish? s at_ xs rest e writer = some t ↔
      s.read at_ = some (wire (Pattern.mkBag xs rest)) ∧ Batch writer s [edit at_ xs rest e] t := by
  by_cases old : s.read at_ = some (wire (Pattern.mkBag xs rest))
  · simp only [publish?,old,ite_true,true_and,batch_exact]
  · simp [publish?,old]

theorem publish_in_context (s : Store O) (o : O) (ctx : OneHoleContext)
    (xs : List Pattern) (rest : Option String) (e : Equiv.Perm (Fin xs.length))
    (writer : Write O → Bool) (start : s.read (o,[]) = some (wire (ctx.fill (Pattern.mkBag xs rest)))) :
    ∃ path, CollectionWire.resolve (ctx.fill (Pattern.mkBag xs rest)) (contextAddress ctx) = some path ∧
      (writer (edit (o,path) xs rest e) = true →
        ∃ t, publish? s (o,path) xs rest e writer = some t ∧
          t.read (o,[]) = some (wire (ctx.fill (Pattern.mkBag (reordered xs e) rest)))) := by
  obtain ⟨path,route,found⟩ := CollectionWire.read_exact
    (TypedMemberPublication.zipper_reads ctx (Pattern.mkBag xs rest))
  refine ⟨path,route,fun grant => ?_⟩
  let newRoot := wire (ctx.fill (Pattern.mkBag (reordered xs e) rest))
  have live : o ∈ s.live := by
    by_contra no
    simp [Store.read,no] at start
  have label : s.label o = wire (ctx.fill (Pattern.mkBag xs rest)) :=
    Option.some.inj (by simpa [Store.read,live,part?] using start)
  have changeAt : Edit (s.label o) path (wire (Pattern.mkBag (reordered xs e) rest)) newRoot := by
    rw [label]
    exact CollectionWire.put_exact _ _ route (TypedMemberPublication.zipper_writes ctx _ _)
  let t : Store O := {s with label := Function.update s.label o newRoot}
  have ran : Batch writer s [edit (o,path) xs rest e] t := .cons grant (.put live changeAt) .nil
  have readAt : s.read (o,path) = some (wire (Pattern.mkBag xs rest)) :=
    (by simpa using (StrategyReads.local_read start path).trans found)
  exact ⟨t,(publish_exact ..).mpr ⟨readAt,ran⟩,by simp [t,newRoot,Store.read,live,part?]⟩

private theorem edited_part {s t v : Tree} {p : Path} (moved : Edit s p v t) :
    part? t p = some v := by
  induction moved with
  | root => rfl
  | child seen _ ih =>
    have live := (List.getElem?_eq_some_iff.mp seen).choose
    simp only [part?,List.getElem?_set_self live,Option.bind_some,ih]

theorem published_bag {s t : Store O} {at_ : Address O} {xs : List Pattern} {rest : Option String}
    {e : Equiv.Perm (Fin xs.length)} {writer : Write O → Bool}
    (committed : publish? s at_ xs rest e writer = some t) :
    t.read at_ = some (wire (Pattern.mkBag (reordered xs e) rest)) := by
  have step := ((publish_exact ..).mp committed).2
  rcases at_ with ⟨o,p⟩
  cases step with
  | cons _ first tail =>
    cases tail
    change Publication.One s (.put (o,p) (wire (Pattern.mkBag (reordered xs e) rest))) t at first
    cases first with
    | put live moved =>
      simp [Store.read,live,edited_part moved]

/-- The two wire addresses derive from the chosen logical child and its
image, even when either address could have matched an equal sibling. -/
theorem published_child {s t : Store O} {at_ : Address O} {xs : List Pattern} {rest : Option String}
    {e : Equiv.Perm (Fin xs.length)} {writer : Write O → Bool}
    (committed : publish? s at_ xs rest e writer = some t)
    {i : Nat} {tail : Position} {value : Pattern}
    (seen : subtermAt (Pattern.mkBag xs rest) (i::tail) = some value) :
    ∃ src dst,
      CollectionWire.resolve (Pattern.mkBag xs rest) (i::tail) = some src ∧
      CollectionWire.resolve (Pattern.mkBag (reordered xs e) rest) (extendFields e i :: tail) = some dst ∧
      s.read (at_.1,at_.2++src) = some (wire value) ∧
      t.read (at_.1,at_.2++dst) = some (wire value) := by
  have readAfter := (read_child xs rest e i tail).trans seen
  obtain ⟨src,first,got⟩ := CollectionWire.read_exact seen
  obtain ⟨dst,second,kept⟩ := CollectionWire.read_exact readAfter
  exact ⟨src,dst,first,second,
    (StrategyReads.local_read ((publish_exact ..).mp committed).1 src).trans got,
    (StrategyReads.local_read (published_bag committed) dst).trans kept⟩

/-- After a witnessed move, ordinary edit-history checks protect the
reached address, not the old slot. -/
theorem published_child_then_retained {s t u : Store O} {at_ : Address O}
    {xs : List Pattern} {rest : Option String} {e : Equiv.Perm (Fin xs.length)}
    {writer later : Write O → Bool} {done rest_ : List (Write O)}
    (committed : publish? s at_ xs rest e writer = some t)
    {i : Nat} {tail : Position} {value : Pattern}
    (seen : subtermAt (Pattern.mkBag xs rest) (i::tail) = some value)
    {dst : Path}
    (moved : CollectionWire.resolve (Pattern.mkBag (reordered xs e) rest) (extendFields e i :: tail) = some dst)
    (edits : Batch later t done u)
    (retained : OccurrenceRetention.retained (at_.1,at_.2++dst) (done++rest_) = true) :
    (u.read (at_.1,at_.2++dst)).isSome := by
  obtain ⟨_,dst',_,route,_,hit⟩ := published_child committed seen
  rw [moved] at route
  obtain rfl := Option.some.inj route
  rw [OccurrenceRetention.retained_prefix edits _ retained,hit]
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering
