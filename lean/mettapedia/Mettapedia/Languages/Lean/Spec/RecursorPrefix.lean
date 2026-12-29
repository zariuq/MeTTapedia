module

public import Mettapedia.Languages.Lean.Spec.RecursorQuestions

/-!
# The remaining binder domains after a recursor prefix

Each parameter can refer to earlier parameters. Motives are
independent of each other and use those parameters at a displacement
equal to the number of earlier motives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorPrefix

open Expr InductDecl ConstructorEquation RecursorQuestions

def motives (d : InductDecl) (i : Nat) :=
  indepTel i (((List.range d.ntypes).drop i).map d.motiveType)

def parameters (d : InductDecl) (i : Nat) := (d.params.drop i).map d.toRec

theorem motives_start (d : InductDecl) : motives d 0 = d.motives := rfl
theorem parameters_start (d : InductDecl) : parameters d 0 = d.params.map d.toRec := rfl

theorem motives_end (d : InductDecl) : motives d d.ntypes = [] := by
  rw [motives,List.drop_eq_nil_of_le (by simp)]
  rfl

theorem parameters_end (d : InductDecl) : parameters d d.nparams = [] := by
  simp [parameters,nparams]

theorem motive_at {d : InductDecl} {i : Nat} (present : i < d.ntypes) :
    motives d i = (d.motiveType i).liftN i :: motives d (i+1) := by
  have inside : i < (List.range d.ntypes).length := by simpa
  rw [motives,List.drop_eq_getElem_cons inside,List.getElem_range,List.map_cons,indepTel_cons]
  rfl

theorem parameter_at {d : InductDecl} {i : Nat} {t : Expr} (hit : d.params[i]? = some t) :
    parameters d i = d.toRec t :: parameters d (i+1) := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [parameters,List.drop_eq_getElem_cons inside,List.map_cons]
  rfl

def afterParameters (d : InductDecl) (i : Nat) (r : Request) :=
  close (motives d i) (close d.minors (result d r))

def fromParameter (d : InductDecl) (i : Nat) (r : Request) :=
  close (parameters d i) (afterParameters d 0 r)

theorem bind_motive {d : InductDecl} {i : Nat} (present : i < d.ntypes) (r : Request) :
    afterParameters d i r = close [((d.motiveType i).liftN i)] (afterParameters d (i+1) r) := by
  rw [afterParameters,motive_at present,prepend,afterParameters]

theorem bind_parameter {d : InductDecl} {i : Nat} {t : Expr} (hit : d.params[i]? = some t) (r : Request) :
    fromParameter d i r = close [d.toRec t] (fromParameter d (i+1) r) := by
  rw [fromParameter,parameter_at hit,prepend,fromParameter]

theorem begin_methods (d : InductDecl) (r : Request) :
    afterParameters d d.ntypes r = close d.minors (result d r) := by
  rw [afterParameters,motives_end]
  rfl

theorem begin_motives (d : InductDecl) (r : Request) :
    fromParameter d d.nparams r = afterParameters d 0 r := by
  rw [fromParameter,parameters_end]
  rfl

theorem complete (d : InductDecl) (r : Request) :
    fromParameter d 0 r = answered d r := by
  rw [fromParameter,afterParameters,join,join,motives_start,parameters_start,
    answered,outer,List.append_assoc]

theorem telescope {d : InductDecl} (ok : d.Scoped) : TelClosed 0 (d.params.map d.toRec) :=
  ok.params.map InductDecl.closedN_toRec

theorem known_parameter {d : InductDecl} (ok : d.Scoped) {i : Nat} {t : Expr}
    (read : d.params[i]? = some t) : (d.toRec t).ClosedN i := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp read
  have parametersOk := ok.params
  rw [← List.take_append_drop i d.params] at parametersOk
  have tail := (TelClosed.of_append parametersOk).2
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt inside),Nat.zero_add,List.drop_eq_getElem_cons inside] at tail
  exact InductDecl.closedN_toRec tail.1

end Mettapedia.Languages.Lean.Spec.RecursorPrefix
