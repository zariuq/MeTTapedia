module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Inspection

/-!
# Inspecting a single case in an authored lookup table

An equation whose body selects on its argument is a common way of
declaring data. This inspection computes the selected branch and
its bindings from the source, including the effect of earlier
overlapping rows. Evaluating that branch remains a separate step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program Cases selectCase)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

def caseAt? (p : Program) (head name : String) (v : Atom) : Option (Subst × Atom) :=
  match equation? p head [.var name] with
  | some (.expression [.symbol "case",.var x,.expression rows]) =>
    if x == name then
      (Eval.readCases rows).bind (selectCase [(name,v)] v)
    else none
  | _ => none

theorem caseAt_sound {p : Program} {head name : String} {v body result : Atom}
    {env : Subst} {s t : State}
    (found : caseAt? p head name v = some (env,body))
    (call : Invokes p s head [v] t [result]) : Gives p s env body t result := by
  unfold caseAt? at found
  split at found
  · rename_i x rows entry
    split at found
    · rename_i same
      cases beq_iff_eq.mp same
      obtain ⟨cases,parsed,choice⟩ := Option.bind_eq_some_iff.mp found
      have step := (equation_found entry).unary_var call
      obtain ⟨_,_,_,_,input,selected,out⟩ := Gives.select step parsed
      obtain ⟨rfl,rfl⟩ := input.lookup (v := v) (by simp [Subst.lookup])
      cases Option.some.inj (selected.symm.trans choice)
      exact out
    · contradiction
  · contradiction

end Mettapedia.Languages.MeTTa.PeTTa.Serial
