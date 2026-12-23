module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Clause

/-!
# State operations in serial expressions

The second argument of each write is raw. In particular, adding a row
performs substitution on that row without evaluating its head or fields.
The read and write laws below expose the exact state changes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

variable {p : Program} {s t : State} {b : Subst} {head name : String}
  {e x y a : Atom} {es vs : List Atom} {i : Nat}

theorem Finishes.raw {target : Eval.Target}
    (run : Finishes p s (.arguments b target (e :: es) vs i) t [a])
    (raw : EagerDFS.rawArgument p target i = true) :
    Finishes p s (.arguments b target es (vs ++ [applySubst b e]) (i+1)) t [a] := by
  have move : Push p s (.arguments b target (e :: es) vs i) (.returned (applySubst b e))
      (.argument b target es vs i) :=
    ⟨by cases target <;> exact .raw_argument rfl raw, fun _ => .raw_argument raw⟩
  have shape : plan p s (.arguments b target (e :: es) vs i) =
      .push (.returned (applySubst b e)) (.argument b target es vs i) move := by
    rw [plan, nextArgument, dite_eq_left raw]
  obtain ⟨u, v, _, value, reply, n, m, next⟩ := Finishes.push move shape run
  have ready : Agrees p .argument s (.returned (applySubst b e)) s [applySubst b e] :=
    ⟨.refl _, fun _ _ => .refl _⟩
  obtain ⟨same, eq⟩ := value.identify ready
  subst u
  cases eq
  cases reply
  exact ⟨n, m, next⟩

theorem Gives.unary_builtin (run : Gives p s b (form head [e]) t a)
    (ordinary : DeclarativeSpec.controlForm (form head [e]) = false)
    (nonIO : Eval.ioHead head = false)
    (builtin : StdLib.known head = true) (demanded : Eval.argumentIsRaw p head 0 = false) :
    ∃ u v, Gives p s b e u v ∧ StdLib.apply u head [v] = .ok (t, [a]) := by
  have dispatch : callable p head = true := by simp [callable, builtin]
  obtain ⟨u, v, first, call⟩ := (Computes.function ordinary dispatch run).arg demanded
  exact ⟨u, v, first, Invokes.primitive (p := p) nonIO builtin ⟨_, _, call⟩⟩

theorem Gives.write (run : Gives p s b (form head [.symbol name, e]) t a)
    (ordinary : DeclarativeSpec.controlForm (form head [.symbol name, e]) = false)
    (nonIO : Eval.ioHead head = false)
    (builtin : StdLib.known head = true) (demanded : Eval.argumentIsRaw p head 0 = false)
    (raw : Eval.argumentIsRaw p head 1 = true) :
    StdLib.apply s head [.symbol name, applySubst b e] = .ok (t, [a]) := by
  have dispatch : callable p head = true := by simp [callable, builtin]
  obtain ⟨u, v, first, more⟩ := (Computes.function ordinary dispatch run).arg demanded
  obtain ⟨same, eq⟩ := first.symbol
  subst u v
  exact Invokes.primitive (p := p) nonIO builtin ⟨_, _, more.raw raw⟩

theorem Gives.get (run : Gives p s b (form "get-state" [.symbol name]) t a) :
    s.cells name = some a ∧ t = s := by
  obtain ⟨u, v, first, call⟩ := run.unary_builtin rfl rfl rfl rfl
  obtain ⟨same, eq⟩ := first.symbol
  subst u v
  change (match s.cells name with
    | some v => Except.ok (s, [v])
    | none => Except.error (Effects.Fault.missingCell name)) = .ok (t, [a]) at call
  split at call
  · cases call
    exact ⟨by assumption, rfl⟩
  · contradiction

theorem Gives.put (run : Gives p s b (form "change-state!" [.symbol name, e]) t a) :
    t = s.putCell name (applySubst b e) ∧ a = Effects.boolean true := by
  have action := run.write rfl rfl rfl rfl rfl
  change Except.ok (ε := Effects.Fault) (s.putCell name (applySubst b e), [Effects.boolean true]) =
    .ok (t, [a]) at action
  cases action
  exact ⟨rfl, rfl⟩

theorem Gives.insert (slot : NamedSpaces.Name)
    (run : Gives p s b (form "add-atom" [.symbol slot.1, e]) t a) :
    Effects.insert s (.namedSpace slot) (applySubst b e) = some t ∧ a = Effects.boolean true := by
  have action := run.write rfl rfl rfl rfl rfl
  have valid := StdLib.successful_add_value action
  obtain ⟨after, inserted⟩ := Effects.insert_exists_of_read_some (state := s)
    (handle := .namedSpace slot) (rows := (s.namedSpaces.lookup slot.1).getD s.namedEmpty)
    rfl (applySubst b e)
  have same := (StdLib.add_atom_applies_of_inserted valid inserted).symm.trans action
  cases same
  exact ⟨inserted, rfl⟩

theorem Gives.erase (slot : NamedSpaces.Name)
    (run : Gives p s b (form "remove-atom" [.symbol slot.1, e]) t a)
    (specified : Effects.removalNeedsValue (applySubst b e) = false) :
    Effects.erase s (.namedSpace slot) (applySubst b e) = some t ∧
      a = Effects.boolean (Effects.erasureChanged s t (.namedSpace slot)) := by
  have action := run.write rfl rfl rfl rfl rfl
  obtain ⟨after, erased⟩ := Effects.erase_exists_of_read_some (state := s)
    (handle := .namedSpace slot) (rows := (s.namedSpaces.lookup slot.1).getD s.namedEmpty)
    rfl (applySubst b e)
  have same := (StdLib.remove_atom_applies_of_erased specified erased).symm.trans action
  cases same
  exact ⟨erased, rfl⟩

theorem Gives.metatype (run : Gives p s b (form "get-metatype" [e]) t a) :
    ∃ v, Gives p s b e t v ∧ a = StdLib.metatype t v := by
  obtain ⟨u, v, arg, call⟩ := run.unary_builtin rfl rfl rfl rfl
  change Except.ok (ε := Effects.Fault) (u, [StdLib.metatype u v]) = .ok (t, [a]) at call
  cases call
  exact ⟨_, arg, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
