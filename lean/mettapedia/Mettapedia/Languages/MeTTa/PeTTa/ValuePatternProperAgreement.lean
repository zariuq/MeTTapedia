module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternCells

/-! # The cell criterion restricts to the original proper-value matcher
On a supplied list of source values each has a fixed cell spelling. No
two-way instantiation of the caller is allowed in this comparison. The
original one-way matcher succeeds exactly when its pattern variables
can denote that very cell word, not just some common word. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ListView (spell Valuation)
open SpaceSemantics
mutual
theorem spelled_value (v : Bool × String → Atom) (a : Atom) : interp v (value a)=spell a := by
  cases a with
  | var _ | symbol _ | grounded _ => simp only [value,interp,spell]
  | expression xs => exact spelled_values v xs
  termination_by sizeOf a
theorem spelled_values (v : Bool × String → Atom) (xs : List Atom) : interp v (values xs)=spell.spellItems xs := by
  cases xs with
  | nil => rfl
  | cons a xs => rw [values,interp_cell,spelled_value v a,spelled_values v xs,ListView.spellItems_cons]; rfl
  termination_by sizeOf xs
end

private theorem packed (xs : List Atom) : pack (xs.map spell)=spell.spellItems xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,pack,ih,ListView.spellItems_cons]; rfl

mutual
theorem project_spelling (a : Atom) : project (spell a)=value a := by
  cases a with
  | var _ | symbol _ | grounded _ => simp only [spell,project,value]
  | expression xs => exact project_items xs
  termination_by sizeOf a
theorem project_items (xs : List Atom) : project (spell.spellItems xs)=values xs := by
  cases xs with
  | nil => simp only [ListView.spellItems_nil,project,values]
  | cons a xs =>
    rw [ListView.spellItems_cons,values]
    exact (project_pair ..).trans (congrArg₂ cell (project_spelling a) (project_items xs))
  termination_by sizeOf xs
end

theorem fixed_word_iff (ps vs : List Atom) :
    (matchValue.matchValues [] ps vs).isSome=true ↔ ∃ v : Valuation, ps.map (eval_ v)=vs.map spell := by
  constructor
  · intro yes
    obtain ⟨env,done_⟩ := Option.isSome_iff_exists.mp yes
    let d : Env := fun (_,n) => value ((env.lookup n).getD (.expression []))
    have fit : Quotes d false env := fun n a h => by simp [d,h]
    have same := matched_images (matchValues_sound done_) false d fit
    let v := fun n => closed (d (false,n))
    refine ⟨v,pack_inj ?_⟩
    have read_ := congrArg closed same
    unfold closed at read_; rw [interp_apply,interpret_args,spelled_values] at read_
    exact read_.trans (packed vs).symm
  · rintro ⟨v,word⟩
    let env : Bool × String → Atom := fun k => v k.2
    let d : Env := fun k => project (env k)
    have projected := congrArg project ((interpret_args env false ps).trans ((congrArg pack word).trans (packed vs)))
    rw [project_interp,project_items] at projected
    have returns : read (d.applyTerm (patterns false ps))=some (.expression vs) :=
      (congrArg read projected).trans (read_values vs)
    obtain ⟨_,out,eq,matched,_⟩ := images_matched [] ps (.expression vs) false d (fun _ _ h => by cases h) returns
    cases eq; exact Option.isSome_iff_exists.mpr ⟨out,matchValues_complete matched⟩

theorem same_proper_word (ps qs vs : List Atom) : Both ps qs vs ↔ BothCells ps qs (vs.map spell) := by
  unfold Both BothCells
  simp only [← fixed_word_iff,Option.isSome_iff_exists]

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells

