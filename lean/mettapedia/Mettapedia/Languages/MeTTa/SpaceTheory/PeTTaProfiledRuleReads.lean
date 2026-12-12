module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ProfiledRuleReads
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaExecution

/-!
# Plain PeTTa dispatch reads the same occurrences

The profiled reader agrees with the existing PeTTa program index and
ordinary clause selection. Filtering does not deduplicate clauses.
Argument demand and type guards use their own declaration reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaProfiledRuleReads

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Equation Program Indexes)
open ProfiledRuleReads

def plainForms : RuleForms := ⟨false, true⟩

theorem plain_selects {head : String} {atom : Atom} :
    selects plainForms (· == ·) head id atom = true ↔
      ∃ (arguments : List Atom) (body : Atom),
        atom = .expression [.symbol "=", .expression (.symbol head :: arguments), body] := by
  constructor
  · intro selected
    obtain ⟨mode, read⟩ := Option.isSome_iff_exists.mp selected
    cases bindingAt_exact.mp read with
    | ordinary lhs body ready =>
      cases lhs with
      | expression args =>
        cases args with
        | nil => simp [headMatches] at ready
        | cons op arguments =>
          cases op with
          | symbol name =>
            have same : name = head := by simpa [headMatches] using ready
            subst name
            exact ⟨arguments, body, rfl⟩
          | _ => simp [headMatches, plainForms] at ready
      | _ => simp [headMatches, plainForms] at ready
    | directional lhs body active ready =>
      simp [plainForms] at active
  · rintro ⟨arguments, body, rfl⟩
    simp [selects, bindingAt, Atoms.content, headMatches]

/-- Every occurrence stays in the same position in the selected list as in
the ordinary dispatch index. Equal rule payloads remain separate. -/
theorem plain_reads_indexed_equations (head : String) {atoms : List Atom}
    {program : Program} (indexed : Indexes atoms program) :
    atoms.filter (selects plainForms (· == ·) head id) =
      (program.equations.filter (·.head == head)).map Equation.toAtom := by
  induction indexed with
  | nil => rfl
  | equation name arguments body tail ih =>
    have eligible :
        selects plainForms (· == ·) head id
          (.expression [.symbol "=", .expression (.symbol name :: arguments), body]) =
          (name == head) := by
      by_cases same : name = head <;>
        simp [selects, bindingAt, Atoms.content, headMatches, same]
    rw [List.filter_cons, eligible]
    by_cases same : name = head <;> simp [same, ih, Equation.toAtom]
  | declaration subject type tail ih =>
    simp [selects, bindingAt, Atoms.content, ih]
  | fact form notEquation notDeclaration tail ih =>
    have ignored : selects plainForms (· == ·) head id form = false := by
      cases read : selects plainForms (· == ·) head id form with
      | false => rfl
      | true =>
        obtain ⟨arguments, body, written⟩ := plain_selects.mp read
        exact (notEquation head arguments body written).elim
    simp [ignored, ih]

theorem plain_reads_equations (head : String) (atoms : List Atom) :
    atoms.filter (selects plainForms (· == ·) head id) =
      ((PeTTaExecution.programAt atoms).equations.filter (·.head == head)).map Equation.toAtom := by
  rw [PeTTaExecution.programAt_exact]
  exact plain_reads_indexed_equations head (SpaceSemantics.index_exact atoms)

private theorem equation_atom_injective : Function.Injective Equation.toAtom := by
  intro first second same
  cases first
  cases second
  simp [Equation.toAtom] at same
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
  rfl

theorem plain_clause_selection (head : String) (values atoms : List Atom) :
    Eval.clauses
      (PeTTaExecution.programAt (atoms.filter (selects plainForms (· == ·) head id))) head values =
      Eval.clauses (PeTTaExecution.programAt atoms) head values := by
  rw [Eval.clauses_use_only_the_named_equations, Eval.clauses_use_only_the_named_equations]
  congr 1
  apply List.map_injective_iff.mpr equation_atom_injective
  rw [← plain_reads_equations, ← plain_reads_equations, List.filter_filter]
  simp

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaProfiledRuleReads
