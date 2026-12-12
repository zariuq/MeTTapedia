module

public import Mettapedia.GSLT.Compilation.Uniform.CollectionMatching

/-! # Fresh variable names for generated, rereadable syntax

Keep a variable's original spelling when available. Otherwise append one
common suffix longer than every constructor to avoid and every variable in
the template. The selected variables remain distinct throughout the template.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.GeneratedVariableNames
open Uniform.CollectionMatching (widest length_le_widest)

def choose (labels preferred : List String) (x : String) : String :=
  if x ∈ labels then x ++ String.ofList (List.replicate (widest (labels ++ preferred) + 1) '_') else x

theorem fresh (labels preferred : List String) (x : String) : choose labels preferred x ∉ labels := by
  unfold choose
  split
  · intro h
    have bound := length_le_widest (List.mem_append_left preferred h)
    simp at bound
  · assumption

theorem injective_on {labels vars : List String} {x y : String} (hx : x ∈ vars) (hy : y ∈ vars) :
    choose labels vars x = choose labels vars y ↔ x = y := by
  constructor
  · intro eq
    have xb := length_le_widest (List.mem_append_right labels hx)
    have yb := length_le_widest (List.mem_append_right labels hy)
    by_cases xl : x ∈ labels <;> by_cases yl : y ∈ labels <;> simp only [choose,xl,yl,↓reduceIte] at eq
    · exact (String.append_left_inj _).mp eq
    · have h := congrArg String.length eq
      simp at h
      omega
    · have h := congrArg String.length eq
      simp at h
      omega
    · exact eq
  · rintro rfl; rfl

end Mettapedia.GSLT.Compilation.GeneratedVariableNames
