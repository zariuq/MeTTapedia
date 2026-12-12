module

public import Mettapedia.GSLT.Compilation.EvaluationRelayoutQueries
public import Mettapedia.GSLT.Control.StructuralTermImage
public import Mettapedia.OSLF.Framework.PredFiniteSufficient
public import Mettapedia.OSLF.Framework.GeneralCanonicalQueryOccurrences

/-! # Reconstructing first-order captures after a field permutation

Schema variables stand for whole objects, including opaque binder terms.
Each variable has a destination value wherever the matched source object
has an image. The destination matcher reconstructs its own ordered list
of bindings; repeated variables enforce the same equality on both sides.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep GeneralFirstOrderProjection
open Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar matchPattern_applyBindings_complete
  applyBindings_injective_isMatchCorrect applyBindings_eq_of_agree_isMatchCorrect)
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (matchPattern_length_le_one)
open Control.StructuralValues
abbrev Slots := Control.StructuralValues.Layout.Slots Control.TermView.ofPattern
abbrev Rel (p : Slots) := Control.StructuralValues.Layout.Related (V := Control.TermView.ofPattern) p

def rebindEnv (p : Slots) (b : Bindings) : Bindings :=
  b.map fun (x,t) => (x,(Control.StructuralValues.Layout.image (V := Control.TermView.ofPattern) p t).getD t)

private theorem lookup_rebind (p : Slots) (b : Bindings) (x : String) :
    lookupOrFvar (rebindEnv p b) x =
      (Control.StructuralValues.Layout.image (V := Control.TermView.ofPattern) p (lookupOrFvar b x)).getD (lookupOrFvar b x) := by
  simp only [rebindEnv,lookupOrFvar,applyBindings,List.find?_map,Function.comp_def]
  cases found : b.find? (fun v => v.1 == x) with
  | none =>
    have img := (Control.StructuralValues.Layout.image_iff (V := Control.TermView.ofPattern) p (.fvar x) _).mpr
      (Control.StructuralValues.Layout.Related.leaf (V := Control.TermView.ofPattern) (p := p) (t := Pattern.fvar x) rfl)
    simp [img]
  | some v => cases v; rfl

theorem substitute {p : Slots} {s s' : Pattern} {a b : Bindings} (shape : FirstOrder s)
    (schema : Rel p s s') (agree : ∀ x ∈ freeVars s, Rel p (lookupOrFvar a x) (lookupOrFvar b x)) :
    Rel p (applyBindings a s) (applyBindings b s') := by
  induction shape generalizing s' with
  | metavariable x =>
    have same := (Control.StructuralValues.Layout.Related.leaf (p := p) (V := Control.TermView.ofPattern)
      (t := Pattern.fvar x) rfl).functional schema
    subst s'
    exact agree x (by simp [freeVars])
  | @constructor c xs _ ih =>
    obtain ⟨ys,rfl,args⟩ := Control.StructuralValues.Layout.atNode schema
    simp only [applyBindings]
    apply Control.StructuralValues.Layout.Related.node
    intro i
    have pair := args i
    rw [List.getElem?_map,List.getElem?_map]
    cases h : xs[i]? <;> cases k : ys[p c i]? <;> simp [h,k] at pair ⊢
    have member := List.mem_of_getElem? h
    exact ih _ member pair (fun x mem => agree x (by simpa only [freeVars,List.mem_flatMap] using ⟨_,member,mem⟩))

private theorem available {p : Slots} {s y : Pattern} {b : Bindings} (shape : FirstOrder s)
    (input : Rel p (applyBindings b s) y) {x : String} (used : x ∈ freeVars s) :
    ∃ z, Rel p (lookupOrFvar b x) z := by
  induction shape generalizing y with
  | metavariable v =>
    obtain rfl : x = v := by simpa [freeVars] using used
    exact ⟨_,input⟩
  | @constructor c xs _ ih =>
    simp only [freeVars,List.mem_flatMap] at used
    obtain ⟨child,inside,nameUsed⟩ := used
    obtain ⟨ys,rfl,args⟩ := Control.StructuralValues.Layout.atNode (by simpa only [applyBindings] using input)
    obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp inside
    have read : (xs.map (applyBindings b))[i]? = some (applyBindings b child) := by simp [atSlot]
    obtain ⟨z,_,rel⟩ := args.child read
    exact ih child inside rel nameUsed

/-- Left and right matches may list bindings in different orders. Agreement
is tested on the variables actually read by the source schema. -/
def EnvAt (p : Slots) (s : Pattern) (a b : Bindings) :=
  ∀ x ∈ freeVars s, Rel p (lookupOrFvar a x) (lookupOrFvar b x)

theorem corresponding_match {p : Slots} {s s' t u : Pattern} {b : Bindings}
    (shape : FirstOrder s) (shape' : FirstOrder s') (schema : Rel p s s') (input : Rel p t u)
    (found : b ∈ matchPattern s t) :
    ∃ d, matchPattern s' u = [d] ∧ EnvAt p s b d := by
  have rep := matchPattern_correct found shape.isMatchCorrect
  let moved := rebindEnv p b
  have vars : EnvAt p s b moved := by
    intro x used
    obtain ⟨z,rel⟩ := available shape (rep.symm ▸ input) used
    change Rel p _ (lookupOrFvar (rebindEnv p b) x)
    rw [lookup_rebind,(Control.StructuralValues.Layout.image_iff ..).mpr rel]
    exact rel
  have target : applyBindings moved s' = u := (substitute shape schema vars).functional (rep.symm ▸ input)
  obtain ⟨d,mem,_⟩ := matchPattern_applyBindings_complete (bs := moved) shape'.isMatchCorrect
  rw [target] at mem
  have length := matchPattern_length_le_one shape' u
  have only : matchPattern s' u = [d] := by
    cases word : matchPattern s' u with
    | nil => simp [word] at mem
    | cons hd tail =>
      cases tail with
      | nil => simpa [word,eq_comm] using mem
      | cons => simp [word] at length
  refine ⟨d,only,fun x used => ?_⟩
  have right := matchPattern_correct mem shape'.isMatchCorrect
  have same := applyBindings_injective_isMatchCorrect shape'.isMatchCorrect (right.trans target.symm)
  have occurs : x ∈ freeVars s' := by
    clear same right target only mem length vars rep input found
    induction shape generalizing s' with
    | metavariable v =>
      have eq := (Control.StructuralValues.Layout.Related.leaf (p := p) (V := Control.TermView.ofPattern)
        (t := Pattern.fvar v) rfl).functional schema
      simpa [←eq] using used
    | @constructor c xs _ ih =>
      obtain ⟨ys,rfl,args⟩ := Control.StructuralValues.Layout.atNode schema
      simp only [freeVars,List.mem_flatMap] at used ⊢
      obtain ⟨child,hx,atName⟩ := used
      obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨y,atJ,pair⟩ := args.child atI
      have childShape : FirstOrder y := by
        cases shape' with | constructor _ _ children => exact children y (List.mem_of_getElem? atJ)
      exact ⟨_,List.mem_of_getElem? atJ,ih child hx childShape pair atName⟩
  rw [same _ occurs]
  exact vars x used

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures
