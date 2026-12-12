module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies

/-! # What admitting an inert equation body consults
The check depends on whether each literal constructor is defined as a
function, not on all declarations and not on function names hidden in
values substituted for variables. This theorem concerns the *body
classifier*: the enclosing call still needs its own live candidates,
current bindings, demand and effects. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program patternHeads)
open PeTTaStoredApplication (Hit)
open PeTTaQuotedEquationSelection (literal)

def defines (p : Program) (h : String) := p.equations.any (·.head == h)
def footprint (body : Atom) : List String := if (literal body).isSome then [] else patternHeads body

private theorem atomic_head (p q : Program) (h : String) (eq : defines p h=defines q h) :
    BridgeKit.inertHead p h=BridgeKit.inertHead q h := by
  unfold BridgeKit.inertHead; rw [show p.equations.any (·.head == h)=q.equations.any (·.head == h) from eq]

mutual
  private theorem checked (p q : Program) : (term : Atom) →
      (∀ h ∈ patternHeads term, defines p h=defines q h) →
      BridgeKit.templateCheck p term=BridgeKit.templateCheck q term
    | .symbol _,_ | .var _,_ | .grounded _,_ => rfl
    | .expression [],_ => rfl
    | .expression (.var _ :: _),_ | .expression (.grounded _ :: _),_ | .expression (.expression _ :: _),_ => rfl
    | .expression (.symbol name :: args),agrees => by
      have head := agrees name (by simp [patternHeads])
      have tail : ∀ h ∈ patternHeads.nested args, defines p h=defines q h := by
        intro h mem; apply agrees; simp [patternHeads,patternHeads.nested,mem]
      change (BridgeKit.inertHead p name && BridgeKit.argumentsCheck p args) =
        (BridgeKit.inertHead q name && BridgeKit.argumentsCheck q args)
      rw [atomic_head p q name head,checkedArgs p q args tail]
  termination_by structural term => term

  private theorem checkedArgs (p q : Program) : (args : List Atom) →
      (∀ h ∈ patternHeads.nested args, defines p h=defines q h) →
      BridgeKit.argumentsCheck p args=BridgeKit.argumentsCheck q args
    | [],_ => rfl
    | a::as_,eq => by
      have first : ∀ h ∈ patternHeads a, defines p h=defines q h := by
        intro h mem; apply eq; simp [patternHeads.nested,mem]
      have rest : ∀ h ∈ patternHeads.nested as_, defines p h=defines q h := by
        intro h mem; apply eq; simp [patternHeads.nested,mem]
      change (BridgeKit.templateCheck p a && BridgeKit.argumentsCheck p as_) =
        (BridgeKit.templateCheck q a && BridgeKit.argumentsCheck q as_)
      rw [checked p q a first,checkedArgs p q as_ rest]
  termination_by structural args => args
end

theorem same_payload (p q : Program) (h : Hit)
    (keep : ∀ name ∈ footprint h.equation.body, defines p name=defines q name) :
    payload p h=payload q h := by
  cases b : literal h.equation.body with
  | none =>
    have same := checked p q h.equation.body (by simpa [footprint,b] using keep)
    simp [payload,dataValue,b,same]
  | some _ => simp [payload,dataValue,b]

/-- Retaining a classification is not retaining its earlier bindings.
These are the current hits of an independent call, admitted under either
program's classifier. Equal or repeated declarations remain distinct. -/
theorem reuse_classifier (p q : Program) (hs : List Hit)
    (keep : ∀ h ∈ hs, ∀ name ∈ footprint h.equation.body, defines p name=defines q name) :
    hs.mapM (payload p)=hs.mapM (payload q) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.mapM_cons,same_payload p q h (keep h (List.mem_cons_self ..)),
      ih (fun x mem => keep x (List.mem_cons_of_mem _ mem))]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataBodies
