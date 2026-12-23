module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.ArgumentValues

/-!
# A successful call with arbitrarily many strict arguments

Recover the ordered argument evaluations from a completed call. The
first and last states include all effects of evaluating arguments.
Syntactic arity and eagerness are checked independently.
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

theorem Finishes.arguments {acc : List Atom} {i : Nat}
    (run : Finishes p s (.arguments b (.function head) es acc i) t [a])
    (strict : ∀ j, i ≤ j → j < i + es.length → Eval.argumentIsRaw p head j = false) :
    ∃ u vs, Operands p b s es u vs ∧ Invokes p u head (acc ++ vs) t [a] := by
  induction es generalizing s acc i with
  | nil =>
    refine ⟨s,[],.nil _,?_⟩
    rw [List.append_nil]
    exact ⟨_,_,run⟩
  | cons e es ih =>
    simp only [List.length_cons] at strict
    obtain ⟨_,v,first,more⟩ := Finishes.arg run (strict _ le_rfl (by omega))
    obtain ⟨_,vs,rest,invoke⟩ := ih more (fun j lo hi => strict j (by omega) (by omega))
    exact ⟨_,v::vs,.cons first rest,by simpa only [List.append_assoc,List.singleton_append] using invoke⟩

theorem FunctionAt.operands {k : Nat} (fn : FunctionAt p head k)
    (arity : es.length = k) (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (call : Gives p s b (form head es) t a) :
    ∃ u vs, Operands p b s es u vs ∧ Invokes p u head vs t [a] := by
  subst k
  exact (fn.enter ordinary call).arguments (fun j _ hj => fn.eager _ (by simpa using hj))

theorem Operands.first {e : Atom} (args : Operands p b s (e::es) t vs) :
    ∃ u a xs, vs = a::xs ∧ Gives p s b e u a ∧ Operands p b u es t xs := by
  cases args with
  | cons next rest => exact ⟨_,_,_,rfl,next,rest⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial

