module

public import Mettapedia.GSLT.Compilation.Correctness.Families.IncomingSlots
public import Mettapedia.GSLT.Compilation.Correctness.Families.TransportPrograms

/-!
# Changing families before joining the caller contexts

An open question and its assumptions can be written at different
origins. Postcompose the original offers, retaining the written names
and links. All the new legs can be made to agree with the old answer
at once. The receiver can then solve the whole batch with new proofs.

For explicit caller slots, no injectivity of the action on sorts and
no retraction of a leg is required.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Change

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open PresentedRoutes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open QuestionContexts (Label Statement Combined assemble_iff)

variable {J K : Type} [SmallCategory J] [SmallCategory K] [DecidableEq J] [DecidableEq K]
    {P : Presentation J} {Q : Presentation K}
    {F : Family P} {T : Family Q} (c : F.Change T)
    (source : P.Free) (provided : P.Supported) (target : Q.Free) (supported : Q.Supported)
    (b : F.Support) (names : Fin b.size → Vertex) (raw : Atom)
    (extra : List K) (edges : List Nat) (inside : Q.Inside extra.toFinset edges)

include source provided target supported in
/-- Transport is uniform in the additional obligations of the target.
Neither the new interpretation nor the program depends on the proof
found by the first search. -/
theorem carry_caller (slots : Origins.slots names b.stage raw)
    (found : ∃ n, (b.compiled names raw).search .start n) :
    ∃ n, ((c.push b extra edges inside).compiled names raw).search .start n := by
  obtain ⟨v,ws,read,done⟩ := (b.compile_at_stage names raw).mp found
  obtain ⟨k,h,r,squares,claims⟩ := c.align_origins source provided target supported v
  let t := c.push b extra edges inside
  let a : t.Choice := fun i => c.send (v.images i)
  let E := b.entrance names v.images
  let D := t.entrance names a
  have read' : D.batch raw = .ok ws := read
  have stable : t.Stable names raw := Support.stable_of_slots slots
  apply (t.compile_iff names raw target supported stable).mpr
  have offered : ∀ i, ∃ n, a i ∈ t.offered i n := by
    intro i
    obtain ⟨n,here⟩ := v.offered i
    exact ⟨n,List.mem_map_of_mem here⟩
  refine ⟨a,offered,fun l mem => ⟨k,r,squares l mem⟩,ws,read',?_⟩
  intro w mem
  apply (D.satisfies_facts target supported w (stable _ offered _ read' _ mem)).mpr
  obtain ⟨q,issued,answer⟩ := done w mem
  have labels := E.checked_parts slots read w mem
  let f := c.leg v.stage
  let g := T.action h
  refine ⟨k,r,g.claim (f.claim q),?_,T.carry target h _ ((c.justified v.stage).send _ answer)⟩
  cases w with
  | whole i ask =>
    cases Option.some.inj issued
    exact congrArg some (claims i ask).symm
  | parts ps =>
    have aligned : D.received r ps =
        ((E.received v.maps ps).map (Statement.image f)).map (Statement.image g) := by
      unfold Entrance.received
      erw [List.map_map,List.map_map]
      exact List.map_congr_left fun x _ => Statement.ext (claims x.1 x.2.claim).symm rfl
    have formed : Combined (E.received v.maps ps) q.val := assemble_iff.mp issued
    have explicit : ∀ p ∈ E.received v.maps ps, p.tags.all Label.isSlot := by
      intro p here
      obtain ⟨x,seen,rfl⟩ := List.mem_map.mp here
      exact labels _ rfl x seen
    change QuestionContexts.assemble (D.received r ps) = _
    erw [aligned]
    refine assemble_iff.mpr ?_
    apply (formed.caller_image (f := f) explicit).caller_image (f := g)
    intro p here
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp here
    exact explicit x seen

#print axioms carry_caller

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Change

namespace Mettapedia.GSLT.FamilyInterpretation.Receiver

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open PresentedRoutes

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  (R : Receiver r lookup) (request : Request)
  {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K}
  {T : Positive.Family Q} (c : R.family.Change T)
  (extra : List K) (edges : List Nat) (inside : Q.Inside extra.toFinset edges)

/-- Change the receiving family for all readings of one file question. -/
def reindex := (R.readings request fun s =>
  (c.push s.support extra edges inside).compiled s.address request.question).compile

instance : Finite (R.reindex request c extra edges inside).Site :=
  inferInstanceAs (Finite (R.readings request fun s =>
    (c.push s.support extra edges inside).compiled s.address request.question).compile.Site)

theorem carry_caller (cones : R.shape.Supported) (target : Q.Free) (supported : Q.Supported)
    (slots : R.callerSlots request) (found : ∃ n, (R.program request).search .start n) :
    ∃ n, (R.reindex request c extra edges inside).search .start n := by
  obtain ⟨k,s,read,done⟩ := (R.read_iff request).mp found
  apply (R.readings_iff request fun s =>
    (c.push s.support extra edges inside).compiled s.address request.question).mpr
  exact ⟨k,s,read,c.carry_caller R.free cones target supported s.support s.address
    request.question extra edges inside (R.slots_of_sources slots read) done⟩

#print axioms carry_caller

end Mettapedia.GSLT.FamilyInterpretation.Receiver
