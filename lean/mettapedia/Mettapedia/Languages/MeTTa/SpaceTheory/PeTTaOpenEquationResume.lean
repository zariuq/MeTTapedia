module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins

/-!
# An original open equation survives resumption without reopening

The fixed word comes from an actual saturated named or dynamic call.
Entering the next alternative uses only the saved word and its frame.
It preserves the reached world and its allocation supply. A dynamic
call made by that body may consult the current catalogue; named call
classification continues to use the source's translation registry.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Unifying (Answer Configuration Control Transition rename resolve freshName)
open Mettapedia.ScopedString (Before)

def View.current (c : Configuration) : View := .at c.state c.privateCode

/-- Turn the origin-qualified word into the actual application control.
Clashing candidates still contribute to the allocated scope interval. -/
theorem application_exact (registry : Program) (c : Configuration)
    (head : String) (env : Subst) (values : List Atom)
    (admitted : values.length ∈ Eval.arities registry head) :
    let slots := (View.current c).candidates head values.length
    (select env values c.uses slots).map (fun xs => (.sequence (xs.map Opening.control) [], slots.length)) =
      Unifying.application registry (Unifying.codeEquations c.state c.privateCode) head values env c.uses := by
  intro slots
  have projected : slots.map Occurrence.schema =
      Unifying.candidates (Unifying.codeEquations c.state c.privateCode) head values.length :=
    candidates_exact c.state c.privateCode head values.length
  have ran := (select_exact env values c.uses slots)
  rw [projected] at ran
  rw [Unifying.application, ite_eq_left admitted]
  dsimp only
  rw [← ran, ← projected, List.length_map]
  cases select env values c.uses slots <;> simp

/-- The selected word really is entered by the source named-call rule. -/
theorem named_capture (registry : Program) (c : Configuration)
    (head : String) (env : Subst) (held : List Atom) (i : Nat)
    (site : c.control = .arguments env (.function head) [] held i)
    (io : Eval.ioHead head = false) (notRemove : head ≠ "remove-atom")
    (lib : StdLib.known head = false)
    (admitted : held.length ∈ Eval.arities (Unifying.codeRegistry registry c.privateCode) head)
    (xs : List Opening)
    (got : select env (held.map (resolve env)) c.uses ((View.current c).candidates head held.length) = some xs) :
    Transition registry c {c with
      control := .sequence (xs.map Opening.control) []
      uses := c.uses + ((View.current c).candidates head held.length).length} := by
  apply Transition.equations site io notRemove lib
  have exact_ := application_exact (Unifying.codeRegistry registry c.privateCode) c head env
    (held.map (resolve env)) (by simpa using admitted)
  simp only [List.length_map] at exact_
  rw [← exact_, got]
  rfl

/-- After a late-bound head is resolved, both candidate selection and
arity admission read the reached equations. Saturated dynamic calls
also retain their exception boundary. -/
theorem dynamic_capture (registry : Program) (c : Configuration)
    (head : String) (env : Subst) (callee : Atom) (supplied : List Atom)
    (site : c.control = .dynamic env callee supplied)
    (resolved : resolve env callee = .symbol head)
    (notNative : (Eval.ioHead head || StdLib.known head) = false)
    (registered : (Unifying.codeEquations c.state c.privateCode).any (·.head == head) = true)
    (admitted : supplied.length ∈ Eval.arities (Unifying.runtimeRegistry registry c.state c.privateCode) head)
    (xs : List Opening)
    (got : select env (supplied.map (resolve env)) c.uses ((View.current c).candidates head supplied.length) = some xs) :
    Transition registry c {c with
      control := .sequence (xs.map Opening.control) []
      uses := c.uses + ((View.current c).candidates head supplied.length).length
      frames := .dynamicCall :: c.frames} := by
  apply Transition.dynamic_equations site resolved notNative registered
  have exact_ := application_exact (Unifying.runtimeRegistry registry c.state c.privateCode) c head env
    (supplied.map (resolve env)) (by simpa using admitted)
  simp only [List.length_map] at exact_
  rw [← exact_, got]
  rfl

def queued (c : Configuration) (xs : List Opening) (earned : List Answer) : Configuration :=
  {c with control := .sequence (xs.map Opening.control) earned}

def enter (c : Configuration) (x : Opening) (xs : List Opening) (earned : List Answer) : Configuration :=
  {c with
    control := x.control
    frames := .sequence (xs.map Opening.control) earned :: c.frames}

/-- Starting a later pending body does not install a different
substitution by using the most recently returned answer's bindings.
The reached use counter is not rewound to this older opening. -/
theorem resume_exact (registry : Program) (c : Configuration) (x : Opening) (xs : List Opening)
    (earned : List Answer) (out : Configuration) :
    Transition registry (queued c (x::xs) earned) out ↔ out = enter c x xs earned := by
  rw [← Unifying.step_iff_transition]
  simp [Unifying.step,queued,enter,eq_comm]

theorem empty_exact (registry : Program) (c : Configuration) (earned : List Answer)
    (out : Configuration) :
    Transition registry (queued c [] earned) out ↔ out = {c with control := .returned earned} := by
  rw [← Unifying.step_iff_transition]
  simp [Unifying.step,queued,eq_comm]

theorem return_exact (registry : Program) (c : Configuration) (xs : List Opening)
    (earned result : List Answer) (out : Configuration) :
    Transition registry {c with
      control := .returned result
      frames := .sequence (xs.map Opening.control) earned :: c.frames} out ↔
      out = queued c xs (earned ++ result) := by
  rw [← Unifying.step_iff_transition]
  simp [Unifying.step,queued,eq_comm]

/-- Every variable in the saved body and branch frame was allocated
before the end of the original attempt interval. The bound is derived
from the actual selector (also when some attempts clash). -/
theorem scoped_opening {env values use slots xs} {x : Opening}
    (got : select env values use slots = some xs) (present : x ∈ xs)
    (bound : Unifying.SupportedBindings (Before use) env)
    (args : ∀ a ∈ values, Unifying.Supported (Before use) a) :
    Unifying.ControlSupported (Before (use + slots.length)) x.control := by
  have selected := select_exact env values use slots
  rw [got] at selected
  have mono : ∀ name, Before use name → Before (use+slots.length) name :=
    fun _ older => Mettapedia.ScopedString.before_mono (Nat.le_add_right ..) older
  exact Unifying.selections_supported (use+slots.length) env values
    (Unifying.SupportedBindings.mono mono bound) (fun a mem => Unifying.Supported.mono mono (args a mem))
    use (slots.map Occurrence.schema) _ (by simp) selected.symm _ (List.mem_map_of_mem present)

/-- A later call's fresh private name cannot capture a saved branch's
body or overwrite a key in its saved binding frame, even when the
intervening computation used the same spelling. -/
theorem later_name_apart {env values use slots xs} {x : Opening} {later : Nat}
    (got : select env values use slots = some xs) (present : x ∈ xs)
    (bound : Unifying.SupportedBindings (Before use) env)
    (args : ∀ a ∈ values, Unifying.Supported (Before use) a)
    (after : use+slots.length ≤ later) (name : String) :
    (freshName later name ∉ atomFreeVars (rename x.use x.occurrence.schema.body)) ∧
      x.bindings.lookup (freshName later name) = none := by
  obtain ⟨env_,body⟩ : Unifying.SupportedBindings (Before (use+slots.length)) x.bindings ∧
      Unifying.Supported (Before (use+slots.length)) (rename x.use x.occurrence.schema.body) :=
    by simpa only [Opening.control, Unifying.ControlSupported] using scoped_opening got present bound args
  exact ⟨ScopedSource.later_scope_is_apart after body name,
    Unifying.allocated_bindings_have_no_future_key later x.bindings
      (Unifying.SupportedBindings.mono (fun _ q => Mettapedia.ScopedString.before_mono after q) env_) name⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationOrigins
