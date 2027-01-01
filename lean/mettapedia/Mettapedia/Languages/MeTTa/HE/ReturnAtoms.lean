module

public import Mettapedia.Languages.MeTTa.HE.ReturnDeep
public import Mettapedia.Languages.MeTTa.HE.ReturnTransfers

/-!
# One publication action on a frontier of HE results

The input is a frontier with an origin for each answer. This is the
ordinary, non-error result fragment. Completion produces precisely the
marks of these origins, for arbitrary order and multiplicity. A producer
of collected tuples remains distinguishable even if a particular tuple
happens to have no fields that need marking.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open EvaluatedValues (MAtom)
open LiteralList (Literals)
open TupleProjection (tuple)

/-- Empty tuples do not acquire a mark. -/
def packet (held : Bool) (xs : List GroundedValue) : MAtom :=
  .expr (held && !xs.isEmpty) (xs.map MAtom.grounded)

theorem erase_packet (b : Bool) (xs : List GroundedValue) :
    (packet b xs).erase = tuple xs := by
  simp [packet,tuple,List.map_map,Function.comp_def]

theorem complete_packet (b : Bool) (xs : List GroundedValue) :
    complete true (packet b xs) = packet true xs := by
  cases b <;> cases xs <;> simp [packet,complete_expr,List.map_map,Function.comp_def,complete]

/-- Every nonempty suffix of a literal tuple is complete on putting
just its own mark back. No inherited mark on its parent is needed. -/
theorem one_mark (b : Bool) (xs : List GroundedValue) :
    root (packet b xs) = packet true xs := by cases b <;> cases xs <;> rfl

theorem retains (P : EvaluatedValues.Program) (x : GroundedValue)
    (xs : List GroundedValue) :
    EvaluatedValues.eval .evaluatedValues P (packet true (x :: xs)) =
      some [packet true (x :: xs)] :=
  EvaluatedValues.eval_value rfl P rfl

def Post.apply : Post → MAtom → MAtom
  | .keep => id
  | .root => Returns.root
  | .complete => Returns.complete true

/-- Each constructor specifies a local production discipline, the
returned carrier, and the answer with its source markings. -/
inductive Emission (d : GroundedDispatch) : Info → MAtom → MAtom → Prop where
  | scalar (x : GroundedValue) : Emission d (.flag .scalar) (.grounded x) (.grounded x)
  | symbol (s : String) : Emission d (.flag .scalar) (.symbol s) (.symbol s)
  | variableValue (s : String) : Emission d (.flag .variableValue) (.var s) (.var s)
  | unit : Emission d (.flag .emptyTuple) (.expr false []) (.expr false [])
  | literal {xs} (ok : Literals d xs) :
      Emission d (.marked .literal) (packet false xs) (packet false xs)
  | exact {xs} (ok : Literals d xs) :
      Emission d (.marked .exact) (packet true xs) (packet true xs)
  | raw (cs : List MAtom) : Emission d (.marked .raw) (.expr false cs) (.expr false cs)
  | stuck (cs : List MAtom) :
      Emission d (.marked .stuck) (.expr false cs) (root (.expr false cs))
  | completed {b cs} (inside : Sealed (.expr b cs)) :
      Emission d (.marked .completed) (.expr b cs) (complete false (.expr b cs))
  | collected (cs : List MAtom) :
      Emission d (.marked .collected) (.expr false cs) (.expr false (cs.map (complete false)))

variable {d : GroundedDispatch} {src q : Info} {value answer : MAtom}
  {compat : Bool} {post : Post}

theorem Emission.origin (h : Emission d src value answer) :
    Origin d value.erase src := by
  cases h with
  | scalar x => exact .scalar x
  | symbol s => exact .symbol s
  | variableValue s => exact .variableValue s
  | unit => exact .unit
  | literal ok => rw [erase_packet]; exact .literal ok
  | exact ok => rw [erase_packet]; exact .exact ok
  | raw | stuck | completed | collected => rw [MAtom.erase_expr]; exact .other (by decide) _

theorem Emission.publish (h : Emission d src value answer)
    (covered : src ≤ q) (ok : deliver compat q = some post) : post.apply value = answer := by
  cases h with
  | scalar | symbol | variableValue | unit => cases post <;> rfl
  | literal _ =>
    have fit := meets_each compat ok covered (by decide)
    cases post <;> first | rfl | contradiction
  | exact _ =>
    have fit := meets_each compat ok covered (by decide)
    cases post with
    | keep => rfl
    | complete => exact complete_packet _ _
    | root => contradiction
  | raw | stuck =>
    have fit := meets_each compat ok covered (by decide)
    cases post <;> first | rfl | contradiction
  | completed inside =>
    have fit := meets_each compat ok covered (by decide)
    cases post with
    | complete => exact (stop_iff _).mpr inside
    | keep | root => contradiction
  | collected =>
    have fit := meets_each compat ok covered (by decide)
    cases post <;> contradiction

theorem frontier {paths : List Info} {carriers results : List MAtom}
    (perItem : List.Forall₂ (fun v r => ∃ p ∈ paths, Emission d p v r) carriers results)
    (ok : deliver compat (Info.summarize paths) = some post) :
    carriers.map post.apply = results := by
  induction perItem with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨p,member,source⟩ := h
    rw [List.map_cons,ih,source.publish ((Info.least paths _).mp le_rfl _ member) ok]

end Mettapedia.Languages.MeTTa.HE.Returns
