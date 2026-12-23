module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose

/-!
# Recovering an invocation from its evaluated arguments

The accumulated arguments are ordered. Each argument must be eager and
produce exactly one result, but it may also change the state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s u t : State} {b : Subst} {head : String}
  {es vs : List Atom} {a : Atom}

theorem Outputs.resume {acc : List Atom} {i : Nat}
    (args : Outputs p b s es u vs)
    (strict : ∀ j, i ≤ j → j < i + es.length → Eval.argumentIsRaw p head j = false)
    (run : Finishes p s (.arguments b (.function head) es acc i) t [a]) :
    Invokes p u head (acc ++ vs) t [a] := by
  induction args generalizing acc i with
  | nil => rw [List.append_nil]; exact ⟨_,_,run⟩
  | cons act _ ih =>
    simp only [List.length_cons] at strict
    obtain ⟨_,_,value,more⟩ := Finishes.arg run (strict _ le_rfl (by omega))
    obtain ⟨rfl,same⟩ := value.identify act
    rw [(List.cons.inj same).1] at more
    have result := ih (fun j lo hi => strict j (by omega) (by omega)) more
    simpa only [List.append_assoc, List.singleton_append] using result

theorem FunctionAt.with_args {k : Nat} (fn : FunctionAt p head k)
    (arity : es.length = k) (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (args : Outputs p b s es u vs) (call : Gives p s b (form head es) t a) :
    Invokes p u head vs t [a] := by
  subst k
  exact args.resume (fun j _ hj => fn.eager _ (by simpa using hj)) (fn.enter ordinary call)

theorem Returns.lets {pairs : List Atom} {body compiled : Atom}
    (expansion : Eval.nestedLets pairs body = some compiled)
    (result : Returns p s b compiled t es) :
    Returns p s b (form "let*" [.expression pairs,body]) t es := by
  have move : Jump p s (.evaluate b (form "let*" [.expression pairs,body])) (.evaluate b compiled) :=
    ⟨.let_star rfl expansion, fun _ => .let_star expansion⟩
  exact move.agrees result

end Mettapedia.Languages.MeTTa.PeTTa.Serial
