module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # A recorded substring constrains a rule formal
Matched text enters the ordinary firing information as an opened tell. This
is a consequence for *every* solution, not an assignment returned separately
from rule matching or a first-match policy. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
open Interface (Frames)
variable {Obj O : Type} {H : Obj → Obj → Type} {E : Extensions H} {P : Program (@Values Obj)}
    (X : Frames (@Values Obj) H)

theorem capture_solved (s : State (@Values Obj) O) (f : Firing O E P s.frame)
    (c : Clause Obj) (cs : List Captured) (chosen : f.rule = c.specialize cs)
    {k : Capture} {v : Captured} (occ : (k,v) ∈ c.captures.zip cs)
    (fixed : X.act f.opening v.value = v.value)
    {b : Obj} {σ : H (E.target f.ext) b} (literal : X.act σ v.value = v.value)
    (model : X.Models σ (f.information X s)) :
    X.E (X.act σ (X.act f.opening k.formal)) v.value := by
  have bound : (k.formal,v.value) ∈ f.rule.body.tell := by
    rw [chosen]
    apply List.mem_append_right
    rw [← List.map_uncurry_zip_eq_zipWith]
    exact List.mem_map.mpr ⟨(k,v),occ,rfl⟩
  have lifted : (X.act f.opening k.formal,X.act f.opening v.value) ∈ (f.opened X).tell :=
    List.mem_map.mpr ⟨(k.formal,v.value),bound,rfl⟩
  have eq := f.tell_solved (X := X) model lifted
  change X.E (X.act σ (X.act f.opening k.formal)) (X.act σ (X.act f.opening v.value)) at eq
  rwa [fixed,literal] at eq
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
