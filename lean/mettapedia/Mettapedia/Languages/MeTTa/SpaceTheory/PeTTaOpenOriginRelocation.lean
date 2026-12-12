module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins

/-!
# Inert public edits preserve selection, not backing positions

A factual block can be inserted anywhere in a public inventory. It
does not change the order of the equations, the attempted scopes or
the successful frames. It changes the raw public slots at and after
that position. Selection readback must say which of these it observes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenOriginRelocation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation)
open PeTTaStoredApplication (declarations Slot)
open PeTTaOpenEquationOrigins (View Location Opening Occurrence attempt select)
open Unifying (rename unifyArguments)

def occurrence (move : Location → Location) (o : Occurrence) : Occurrence :=
  {o with location := move o.location}

def opening (move : Location → Location) (o : Opening) : Opening :=
  {o with occurrence := occurrence move o.occurrence}

/-- Affect only raw public slots at or beyond the insertion point.
Neither private code ordinals nor attempted-use numbers are locations
in this inventory. -/
def pad (start length : Nat) : Location → Location
  | .installed i => .installed i
  | .stored i => .stored (if start ≤ i then i+length else i)

private theorem shifted_zip {A : Type} (xs : List A) (offset length : Nat) :
    xs.zipIdx (offset+length) = (xs.zipIdx offset).map (fun (x,i) => (x,i+length)) := by
  induction length with
  | zero => simp
  | succ n ih =>
    rw [show offset+(n+1)=offset+n+1 by omega,List.zipIdx_succ,ih,List.map_map]
    apply List.map_congr_left
    rintro ⟨a,i⟩ _
    simp [Nat.add_assoc]

private theorem declaration_append (xs ys : List Atom) (offset : Nat) :
    declarations (xs++ys) offset = declarations xs offset ++ declarations ys (offset+xs.length) := by
  simp [declarations,List.zipIdx_append,List.filterMap_append]

private theorem empty_block (xs : List Atom) (offset : Nat)
    (inert : ∀ a ∈ xs, PeTTaPresentation.readEquation a = none) :
    declarations xs offset = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨a,i⟩ seen
  obtain ⟨_,_,at_⟩ := List.mem_zipIdx seen
  have membership : a ∈ xs := at_.symm ▸ List.getElem_mem ..
  simp [inert a membership]

private theorem declaration_shift (xs : List Atom) (offset length : Nat) :
    declarations xs (offset+length) = (declarations xs offset).map (fun (i,e) => (i+length,e)) := by
  simp only [declarations, shifted_zip xs offset length, List.filterMap_map,List.map_filterMap]
  apply congrArg (fun f => (xs.zipIdx offset).filterMap f)
  funext x
  rcases x with ⟨a,i⟩
  change (PeTTaPresentation.readEquation a).map (fun e => (i+length,e)) =
    ((PeTTaPresentation.readEquation a).map (fun e => (i,e))).map (fun p => (p.1+length,p.2))
  cases PeTTaPresentation.readEquation a <;> rfl

private theorem slot_bounds {xs : List Atom} {offset : Nat} {s : Slot}
    (m : s ∈ declarations xs offset) : offset ≤ s.1 ∧ s.1 < offset+xs.length := by
  obtain ⟨⟨a,i⟩,at_,made⟩ := List.mem_filterMap.mp m
  have here := List.mem_zipIdx at_
  cases h : PeTTaPresentation.readEquation a <;> simp [h] at made
  subst s
  exact ⟨here.1,here.2.1⟩

private def publicOccurrence (s : Slot) : Occurrence := ⟨.stored s.1,s.2⟩

/-- Raw public indices need an exact relocation even when the new atoms
are never executed as equations. This is a law of the visible view,
not a constraint on pointer or index implementation. -/
theorem insertion_entries (front inserted suffix : List Atom) (installed : List Equation)
    (inert : ∀ a ∈ inserted, PeTTaPresentation.readEquation a = none) :
    (⟨front++inserted++suffix,installed⟩ : View).entries =
      (⟨front++suffix,installed⟩ : View).entries.map (occurrence (pad front.length inserted.length)) := by
  have early :
      (declarations front 0).map (occurrence (pad front.length inserted.length) ∘ publicOccurrence) =
        (declarations front 0).map publicOccurrence := by
    apply List.map_congr_left
    intro s mem
    have lt := (slot_bounds mem).2
    simp [occurrence,pad,publicOccurrence,Nat.not_le_of_lt (by simpa using lt)]
  have late :
      (declarations suffix front.length).map (occurrence (pad front.length inserted.length) ∘ publicOccurrence) =
        (declarations suffix (front.length+inserted.length)).map publicOccurrence := by
    rw [declaration_shift,List.map_map]
    apply List.map_congr_left
    intro s mem
    simp [occurrence,pad,publicOccurrence,(slot_bounds mem).1]
  simp only [View.entries,List.map_append,List.map_map]
  change _ ++ (declarations (front++inserted++suffix) 0).map publicOccurrence =
    _ ++ (declarations (front++suffix) 0).map (occurrence (pad front.length inserted.length) ∘ publicOccurrence)
  rw [declaration_append (front++inserted),declaration_append front inserted,
    declaration_append front suffix,empty_block inserted _ inert]
  simp only [List.append_nil,List.length_append,Nat.zero_add,List.map_append,early,late]
  congr 1

theorem insertion_candidates (front inserted suffix : List Atom) (installed : List Equation)
    (inert : ∀ a ∈ inserted, PeTTaPresentation.readEquation a = none) (head : String) (arity : Nat) :
    (⟨front++inserted++suffix,installed⟩ : View).candidates head arity =
      ((⟨front++suffix,installed⟩ : View).candidates head arity).map
        (occurrence (pad front.length inserted.length)) := by
  simp only [View.candidates,insertion_entries front inserted suffix installed inert,List.filter_map]
  rfl

private theorem attempts_move (move : Location → Location) (env : Subst) (values : List Atom)
    (ss : List (Occurrence × Nat)) :
    ss.mapM (attempt env values ∘ Prod.map (occurrence move) id) =
      (ss.mapM (attempt env values)).map (List.map (Option.map (opening move))) := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨o,k⟩
    simp only [List.mapM_cons,ih,Function.comp_apply,Prod.map,id_eq,attempt,occurrence]
    cases unifyArguments env (o.schema.arguments.map (rename k)) values <;>
      cases (rest.mapM (attempt env values)) <;> rfl

/-- Relocation changes only the provenance component of an opening,
including when many distinct openings have equal control readback.
This holds for solver exhaustion as well as a completed word. -/
theorem select_relocation (move : Location → Location) (env : Subst) (values : List Atom)
    (use : Nat) (slots : List Occurrence) :
    select env values use (slots.map (occurrence move)) =
      (select env values use slots).map (List.map (opening move)) := by
  unfold select
  rw [List.zipIdx_map,List.mapM_map,attempts_move]
  cases (slots.zipIdx use).mapM (attempt env values) <;>
    simp [List.filterMap_map,List.map_filterMap]

theorem insertion_opens (front inserted suffix : List Atom) (installed : List Equation)
    (inert : ∀ a ∈ inserted, PeTTaPresentation.readEquation a = none)
    (env : Subst) (head : String) (values : List Atom) (use : Nat) :
    select env values use ((⟨front++inserted++suffix,installed⟩ : View).candidates head values.length) =
      (select env values use ((⟨front++suffix,installed⟩ : View).candidates head values.length)).map
        (List.map (opening (pad front.length inserted.length))) := by
  rw [insertion_candidates front inserted suffix installed inert,select_relocation]

theorem insertion_keeps_controls (front inserted suffix : List Atom) (installed : List Equation)
    (inert : ∀ a ∈ inserted, PeTTaPresentation.readEquation a = none)
    (env : Subst) (head : String) (values : List Atom) (use : Nat) :
    (select env values use ((⟨front++inserted++suffix,installed⟩ : View).candidates head values.length)).map
      (List.map Opening.control) =
    (select env values use ((⟨front++suffix,installed⟩ : View).candidates head values.length)).map
      (List.map Opening.control) := by
  rw [insertion_opens front inserted suffix installed inert]
  simp [Option.map_map,List.map_map,Function.comp_def,opening,Opening.control,occurrence]; rfl

/-- Arbitrarily many legal inert insertions give the same control word,
not merely the same finite set of return values. This needs no assumption
that the solver reaches a successful alternative. -/
theorem repeated_fact_controls (atoms : List Atom) (installed : List Equation) (fact : Atom)
    (inert : PeTTaPresentation.readEquation fact = none) (count : Nat)
    (env : Subst) (head : String) (values : List Atom) (use : Nat) :
    (select env values use ((⟨List.replicate count fact++atoms,installed⟩ : View).candidates head values.length)).map
      (List.map Opening.control) =
    (select env values use ((⟨atoms,installed⟩ : View).candidates head values.length)).map
      (List.map Opening.control) := by
  have every (a : Atom) (member : a ∈ List.replicate count fact) : PeTTaPresentation.readEquation a = none :=
    List.eq_of_mem_replicate member |>.symm ▸ inert
  simpa only [List.nil_append] using
    insertion_keeps_controls [] (List.replicate count fact) atoms installed every env head values use

/-- Appending an inert block leaves the original public slots intact. -/
theorem append_entries (atoms appended : List Atom) (installed : List Equation)
    (inert : ∀ a ∈ appended, PeTTaPresentation.readEquation a = none) :
    (⟨atoms++appended,installed⟩ : View).entries = (⟨atoms,installed⟩ : View).entries := by
  simp [View.entries,declaration_append,empty_block appended _ inert]

def fixedPadding (atoms : List Atom) (fact : Atom) (total moved : Nat) : List Atom :=
  List.replicate moved fact ++ atoms ++ List.replicate (total-moved) fact

theorem fixed_padding_length (atoms : List Atom) (fact : Atom) (total moved : Nat) (fits : moved ≤ total) :
    (fixedPadding atoms fact total moved).length = atoms.length+total := by
  simp only [fixedPadding,List.length_append,List.length_replicate]
  omega

/-- Move a fixed number of facts across a declaration list. Each split
has the same inventory size and opens the same schemas in order. Only
the raw public locations move by the number placed in front. -/
theorem fixed_padding_opens (atoms : List Atom) (installed : List Equation) (fact : Atom)
    (inert : PeTTaPresentation.readEquation fact = none) (total moved : Nat)
    (env : Subst) (head : String) (values : List Atom) (use : Nat) :
    select env values use ((⟨fixedPadding atoms fact total moved,installed⟩ : View).candidates head values.length) =
      (select env values use ((⟨atoms,installed⟩ : View).candidates head values.length)).map
        (List.map (opening (pad 0 moved))) := by
  have every {count : Nat} (a : Atom) (mem : a ∈ List.replicate count fact) :
      PeTTaPresentation.readEquation a = none := List.eq_of_mem_replicate mem |>.symm ▸ inert
  have tail := append_entries (List.replicate moved fact ++ atoms) (List.replicate (total-moved) fact)
    installed every
  have unchanged := congrArg (List.filter (fun o : Occurrence =>
      o.schema.head == head && o.schema.arguments.length == values.length)) tail
  change (⟨fixedPadding atoms fact total moved,installed⟩ : View).candidates head values.length =
    (⟨List.replicate moved fact++atoms,installed⟩ : View).candidates head values.length at unchanged
  rw [unchanged]
  simpa only [List.nil_append,List.length_nil,List.length_replicate] using
    insertion_opens [] (List.replicate moved fact) atoms installed every env head values use

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenOriginRelocation
