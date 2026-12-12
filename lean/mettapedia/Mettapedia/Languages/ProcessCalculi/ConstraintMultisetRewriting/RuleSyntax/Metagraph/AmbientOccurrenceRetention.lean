module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientLivePublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceRetention

@[expose] public section

/-!
# Historical reuse of a selected ambient move

Guard replay checks present values. A client observing the selected
occurrences also retains the boundary, mover, and capability paths
through the authorized edit word. Reordering itself is handled by
the separate explicit transport witness, not guessed from equal
values after an opaque replacement.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.LivePublication

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.RedexPosition (Position subtermAt childAt children)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Publication LiveAddressed StrategyReads OccurrenceRetention
open Search (Grant Key roles_in roles_out offered_exact)

def participants : Direction → Key → List Position
  | .inward, (i,j,k) => [[i],[j],[i,1,k]]
  | .outward, (i,j,k) => [[i],[i,1,j],[i,1,j,1,k]]

private theorem bag_slot (xs : List Pattern) (i : Nat) :
    subtermAt (bag xs) [i] = xs[i]? := by
  simp [subtermAt,bag,childAt,children]

private theorem ambient_slot (name : Pattern) (xs : List Pattern) (i : Nat) :
    subtermAt (ambient name (bag xs)) [1,i] = xs[i]? := by
  simp [subtermAt,ambient,bag,childAt,children]

private theorem capability_read {d : Direction} {n w v : Pattern} {k : Nat}
    (taken : advance d n k w = some v) : ∃ c, subtermAt w [1,k] = some c := by
  unfold advance at taken
  obtain ⟨⟨name,xs⟩,atWorld,sent⟩ := Option.bind_eq_some_iff.mp taken
  obtain ⟨_,cap,_⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨c,atCap,_⟩ := Option.bind_eq_some_iff.mp cap
  rw [(parts_exact ..).mp atWorld,ambient_slot]
  exact ⟨c,atCap⟩

private theorem subterm_append (p : Pattern) (l r : Position) :
    subtermAt p (l++r) = (subtermAt p l).bind (subtermAt · r) := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,subtermAt,Option.bind_assoc,ih]

theorem Selected.participants_live {xs : List Pattern} {d : Direction} {choice : Key}
    (p : Selected xs d choice) (pos : Position) (hit : pos ∈ participants d choice) :
    ∃ node, subtermAt (bag xs) pos = some node := by
  obtain ⟨read,advanced,_⟩ := (offered_exact ..).mp p.seen
  obtain ⟨cap,atCap⟩ := capability_read advanced
  rcases choice with ⟨i,j,k⟩
  cases d
  · obtain ⟨_,atMover,box,atBox,_⟩ := roles_in.mp read
    have mover : subtermAt (bag xs) [i] = some p.payload.mover := (bag_slot ..).trans atMover
    have holder : subtermAt (bag xs) [j] = some box := (bag_slot ..).trans atBox
    simp only [participants,List.mem_cons,List.mem_nil_iff,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact ⟨_,mover⟩
    · exact ⟨_,holder⟩
    · change ∃ v, subtermAt (bag xs) ([i]++[1,k]) = some v
      rw [subterm_append,mover]
      exact ⟨cap,atCap⟩
  · obtain ⟨atMover,box,atBox,shape⟩ := roles_out.mp read
    have holder : subtermAt (bag xs) [i] = some box := (bag_slot ..).trans atBox
    have moved : subtermAt (bag xs) [i,1,j] = some p.payload.mover := by
      change subtermAt (bag xs) ([i]++[1,j]) = _
      rw [subterm_append,holder,(parts_exact ..).mp shape,Option.bind_some,ambient_slot]
      exact atMover
    simp only [participants,List.mem_cons,List.mem_nil_iff,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact ⟨_,holder⟩
    · exact ⟨_,moved⟩
    · change ∃ v, subtermAt (bag xs) ([i,1,j]++[1,k]) = some v
      rw [subterm_append,moved]
      exact ⟨cap,atCap⟩

def addresses (before : Pattern) (dst : Address Nat) : List Position → Option (List (Address Nat))
  | [] => some []
  | pos::more => (CollectionWire.resolve before pos).bind fun path =>
    (addresses before dst more).map ((dst.1,dst.2++path)::·)

private theorem resolves_all (before : Pattern) (dst : Address Nat) (ps : List Position)
    (live : ∀ p ∈ ps, ∃ node, subtermAt before p = some node) :
    ∃ as_, addresses before dst ps = some as_ ∧
      ∀ s : Store Nat, s.read dst = some (wire before) →
        ∀ a ∈ as_, ∃ node, s.read a = some (wire node) := by
  induction ps with
  | nil => exact ⟨[],rfl,fun _ _ _ h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨v,read⟩ := live p (.head _)
    obtain ⟨path,layout,part⟩ := CollectionWire.read_exact read
    obtain ⟨tail,rest,defined⟩ := ih (fun q h => live q (.tail _ h))
    refine ⟨(dst.1,dst.2++path)::tail,by simp [addresses,layout,rest],?_⟩
    intro s root a ha
    rcases List.mem_cons.mp ha with rfl | other
    · exact ⟨v,(local_read root path).trans part⟩
    · exact defined s root a other

variable {xs : List Pattern} {d : Direction} {choice : Key} {C I : Type}

def protectedPaths (xs : List Pattern) (d : Direction) (choice : Key) (dst : Address Nat) :=
  addresses (bag xs) dst (participants d choice)

theorem Selected.protected_read (p : Selected xs d choice) (dst : Address Nat) :
    ∃ as_, protectedPaths xs d choice dst = some as_ ∧
      ∀ s : Store Nat, s.read dst = some (wire (bag xs)) →
        ∀ a ∈ as_, ∃ node, s.read a = some (wire node) :=
  resolves_all (bag xs) dst (participants d choice) p.participants_live

/-- This is a stronger observer than ordinary value replay, not an
extra condition imposed on a fresh ambient move. -/
def Selected.resumeHistorical (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) (i : I) (s : Checked.World I) (origin : Store Nat)
    (saved : Checked.Saved (p.item dst policy crossing writer) origin)
    {can : Write Nat → Bool} {edits : List (Write Nat)} (batch : Batch can origin edits s.storage) :
    Option (Checked.World I) :=
  (protectedPaths xs d choice dst).bind fun as_ =>
    if allRetained as_ edits then
      Checked.resumeAt (p.item dst policy crossing writer) i s saved batch (wire (bag xs))
    else none

theorem Selected.resumeHistorical_exact (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) (i : I) (s : Checked.World I) (origin : Store Nat)
    (saved : Checked.Saved (p.item dst policy crossing writer) origin)
    {can : Write Nat → Bool} {edits : List (Write Nat)} (batch : Batch can origin edits s.storage)
    (as_ : List (Address Nat)) (chosen : protectedPaths xs d choice dst = some as_)
    (reached : s.storage.read dst = some (wire (bag xs))) :
    p.resumeHistorical dst policy crossing writer i s origin saved batch =
      if allRetained as_ edits then Checked.fire (p.item dst policy crossing writer) i s else none := by
  simp only [Selected.resumeHistorical,chosen,Option.bind_some,p.resume_fresh dst policy crossing writer i s origin saved batch reached]

/-- A successful historical replay starts with actual occurrences.
Each retained path is therefore live through every prefix of the
authorized edit word, and the final commit is the fresh one. -/
theorem Selected.historical_commit (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) (i : I) (s t : Checked.World I) (origin : Store Nat)
    (saved : Checked.Saved (p.item dst policy crossing writer) origin)
    {can : Write Nat → Bool} {edits : List (Write Nat)} (batch : Batch can origin edits s.storage)
    (issued : origin.read dst = some (wire (bag xs)))
    (success : p.resumeHistorical dst policy crossing writer i s origin saved batch = some t) :
    ∃ as_, protectedPaths xs d choice dst = some as_ ∧
      (∀ a ∈ as_, ∀ (done rest : List (Write Nat)) (u : Store Nat),
        edits = done++rest → Batch can origin done u → (u.read a).isSome) ∧
      Checked.fire (p.item dst policy crossing writer) i s = some t := by
  obtain ⟨as_,paths,defined⟩ := p.protected_read dst
  rw [Selected.resumeHistorical,paths,Option.bind_some] at success
  split at success
  · rename_i keep
    refine ⟨as_,paths,?_,?_⟩
    · intro a ha done rest u cut ran
      have kept := List.all_eq_true.mp keep a ha
      rw [cut] at kept
      obtain ⟨_,atOrigin⟩ := defined origin issued a ha
      rw [retained_prefix ran a kept,atOrigin]
      rfl
    · rw [Checked.resumeAt_exact] at success
      split at success
      · exact success
      · cases success
  · cases success

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.LivePublication

end
