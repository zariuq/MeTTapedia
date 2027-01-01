module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedImageDomain

/-!
# Query evidence at a conditional declaration

A native base witness records the resulting bindings. Its index in a
provider table is not among those bindings. At a fixed request we can
recover the list of all tuple and extension pairs compatible with that
result, with multiplicity and in provider order. Forgetting the list
recovers precisely the native test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

structure Reply where
  tuple : List Pattern
  extension : Bindings
  deriving DecidableEq

def replies (env : RelationEnv) (L : LanguageDef.Source) (s : Frame) (bs : Bindings)
    (label : String) (args : List Pattern) (result : Bindings) : List Reply :=
  (Guard.provided (some s) env L bs label args).flatMap fun t =>
    ((Guard.accept (some s) bs args t).filter fun δ => decide (mergeBindings bs δ = some result)).map
      (Reply.mk t)

variable {E F : RelationEnv} {L K : LanguageDef.Source} {s : Frame} {bs result : Bindings}
  {label : String} {args : List Pattern}

theorem mem_replies (r : Reply) :
    r ∈ replies E L s bs label args result ↔
      r.tuple ∈ Guard.provided (some s) E L bs label args ∧
      r.extension ∈ Guard.accept (some s) bs args r.tuple ∧
      mergeBindings bs r.extension = some result := by
  obtain ⟨t,δ⟩ := r
  simp [replies]

theorem replies_iff :
    replies E L s bs label args result ≠ [] ↔
      result ∈ Guard.observe (some s) E L bs (.relationQuery label args) := by
  rw [Guard.read_query,Guard.query,List.mem_flatMap]
  constructor
  · intro nonempty
    obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨provided,accept,merged⟩ := (mem_replies r).mp h
    exact ⟨_,provided,List.mem_filterMap.mpr ⟨_,accept,merged⟩⟩
  · rintro ⟨t,provided,h⟩
    obtain ⟨δ,accept,merged⟩ := List.mem_filterMap.mp h
    exact List.ne_nil_of_mem ((mem_replies ⟨t,δ⟩).mpr ⟨provided,accept,merged⟩)

theorem has_request (ok : replies E L s bs label args result ≠ []) :
    ∃ request, Guard.offer (some s) bs args = some request := by
  obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ ok
  have found := ((mem_replies r).mp h).1
  unfold Guard.provided at found
  split at found
  · contradiction
  · exact ⟨_,by assumption⟩

theorem replies_mono
    (extendsEnv : ∀ rel input, E.tuples rel input ⊆ F.tuples rel input) :
    replies E L s bs label args result ⊆ replies F K s bs label args result := by
  intro r h
  obtain ⟨found,accept,merged⟩ := (mem_replies r).mp h
  exact (mem_replies r).mpr ⟨Guard.provided_mono extendsEnv _ _ _ found,accept,merged⟩

/-- Two observations of exactly the same computation. The richer
one includes all compatible provider rows, even repeated equal ones. -/
inductive View where
  | native
  | rows
  deriving DecidableEq

def View.keep : View → List Reply → List Reply
  | .native,_ => []
  | .rows,rs => rs

inductive Mark where
  | step (child : Call)
  | query (depth : Nat) (relation : String) (request : List Pattern) (result : Bindings)
      (compatible : List Reply)
  | fresh (depth : Nat) (term atom : Pattern) (result : Bindings)
  | group (depth : Nat) (kind : CollType) (collection parameter : String) (elements : List Pattern)
  | member (position : Nat) (value : Pattern)
  deriving DecidableEq

def Mark.step? : Mark → Option Call
  | .step c => some c
  | _ => none

def calls (xs : List Mark) := xs.filterMap Mark.step?

@[simp] theorem calls_append (xs ys : List Mark) : calls (xs ++ ys) = calls xs ++ calls ys :=
  List.filterMap_append

/-- An operation interpretation may also rename relation symbols.
The field names of the selected rule and its scopes are retained. -/
structure Image where
  plan : Plan
  relation : String → String := id

namespace Image

def identity : Image := ⟨.identity,id⟩
def comp (f g : Image) : Image := ⟨f.plan.comp g.plan,g.relation ∘ f.relation⟩

def reply (f : Image) (r : Reply) : Reply :=
  ⟨r.tuple.map f.plan.term,Expansion.values f.plan.term r.extension⟩

def mark (f : Image) : Mark → Mark
  | .step c => .step (f.plan.send c)
  | .query d r args z rs =>
    .query d (f.relation r) (args.map f.plan.term) (Expansion.values f.plan.term z) (rs.map f.reply)
  | .fresh d t x z => .fresh d (f.plan.term t) (f.plan.term x) (Expansion.values f.plan.term z)
  | .group d k col x es => .group d k col x (es.map f.plan.term)
  | .member i x => .member i (f.plan.term x)

variable (f g : Image)

theorem reply_id (r : Reply) : identity.reply r = r := by
  simp [reply,show identity.plan.term = id from rfl,Expansion.values_id]

theorem reply_comp (r : Reply) : (f.comp g).reply r = g.reply (f.reply r) := by
  simp only [reply,comp,List.map_map,Plan.values_comp]
  rfl

theorem mark_id (m : Mark) : identity.mark m = m := by
  cases m <;> simp [mark,show identity.plan = Plan.identity from rfl,
    show identity.relation = id from rfl,show identity.reply = id from funext reply_id,
    Plan.send_id,Expansion.values_id,show Plan.identity.term = id from rfl]

theorem mark_comp (m : Mark) : (f.comp g).mark m = g.mark (f.mark m) := by
  have eq : (f.comp g).reply = g.reply ∘ f.reply := funext (reply_comp f g)
  cases m <;> simp only [mark,eq,show (f.comp g).plan = f.plan.comp g.plan from rfl,
    Plan.send_comp,Plan.values_comp,List.map_map] <;> rfl

theorem call_map (xs : List Mark) :
    calls (xs.map f.mark) = (calls xs).map f.plan.send := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    unfold calls at *
    cases m <;> simp [mark,Mark.step?,ih,List.filterMap_cons]

end Image
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
