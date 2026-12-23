module

public import Mettapedia.Languages.Lean.Spec.NestedNameAdmission
import Mathlib.Data.List.Forall2

/-!
# No alternate source can bypass the first empty queue

A source traversal whose first allocation must fail cannot
generate a nonempty copy table by choosing different constructors
or a different list of licensed equations. The only inductive
family in the separating history exhausts its candidates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open _root_.Lean (Name)
variable {E : Env} {src : InductDecl} {fuel : Nat}

def Blocked (E : Env) (fuel : Nat) : Prop :=
  ∀ C n q, (register E fuel C).run {} ≠ .ok (n,q)

namespace Blocked

private def Idle {α : Type} (action : StateT Queue (Except Error) α) :=
  ∀ {a : α} {q : Queue}, action.run {} = .ok (a,q) → q = {}

private theorem idle {α : Type} (a : α) : Idle (pure a) := by
  intro b q ok
  rw [StateT.run_pure] at ok
  cases pure_ok.mp ok
  rfl

private theorem sequence {α β : Type} {x : StateT Queue (Except Error) α}
    {f : α → StateT Queue (Except Error) β}
    (initial : Idle x) (next : ∀ a, Idle (f a)) : Idle (x >>= f) := by
  intro b q ok
  rw [StateT.run_bind] at ok
  obtain ⟨⟨a,mid⟩,first,last⟩ := bind_ok.mp ok
  rw [initial first] at last
  exact next a last

private theorem visit (closed : Blocked E fuel) (src : InductDecl) (k : Nat) (e : Expr) :
    Idle (walk E src (register E fuel) k e) := by
  induction e generalizing k with
  | app f a ihf iha =>
    rw [walk]
    cases occurrence E src k (.app f a) with
    | error err => intro v q bad; cases bad
    | ok found =>
      cases found with
      | none => exact sequence (ihf k) (fun _ => sequence (iha k) (fun _ => idle _))
      | some o =>
        have impossible : Idle (register E fuel o.container) :=
          fun ok => (closed _ _ _ ok).elim
        simp only
        apply sequence impossible
        exact fun _ => idle _
  | lam _ _ a b | forallE _ _ a b =>
    rw [walk]
    exact sequence (a k) (fun _ => sequence (b (k+1)) (fun _ => idle _))
  | letE _ _ _ a v b =>
    rw [walk]
    exact sequence (a k) (fun _ => sequence (v k) (fun _ =>
      sequence (b (k+1)) (fun _ => idle _)))
  | proj _ _ _ a =>
    rw [walk]
    exact sequence (a k) (fun _ => idle _)
  | _ => rw [walk];exact idle _

theorem initial {ts : List Telescope} {q : Queue} (closed : Blocked E fuel)
    (ok : scan E src fuel ts {} = .ok q) : q = {} := by
  induction ts with
  | nil => cases ok;rfl
  | cons t ts ih =>
    rw [scan] at ok
    obtain ⟨⟨_,mid⟩,first,last⟩ := bind_ok.mp ok
    rw [visit closed src 0 t.body first] at last
    exact ih last

theorem empty {rs : List Request} (closed : Blocked E fuel)
    (ok : gather E src fuel = .ok rs) : rs = [] := by
  obtain ⟨q,front,tail⟩ := bind_ok.mp ok
  rw [closed.initial front] at tail
  cases fuel <;> cases tail <;> rfl

theorem no_nested {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy} {p : Expansion}
    (closed : Blocked E fuel) : ¬ Checked ext pg E eqs fuel src p := by
  intro success
  obtain ⟨_,_,computation⟩ := success.generated
  obtain ⟨_,_,trace⟩ := expand_trace computation
  have positive := success.nested
  rw [trace.copies,List.length_map,← trace.generated.length_eq,closed.empty trace.discovered] at positive
  cases positive

end Blocked

namespace NameControl

theorem no_initial (n : Nat) : Blocked (base n) n := by
  intro C name next success
  obtain ⟨_,_,_,_,_,_,all,_,_,_,_,lookup,sent,_⟩ :=
    register_group (err := .missingCopy) rfl success
  have only : all = [`Empty] := by
    rw [base,Check.extendN_eq] at lookup
    rcases Env.lookup_extend_cases lookup with wrong | before
    · cases wrong
    simp only [crowded,family] at before
    by_cases sameName : nameEqB C.name `Empty = true
    · rw [ite_eq_left sameName] at before
      cases before
      rfl
    rw [ite_eq_right sameName] at before
    by_cases occurs : (held n).any (nameEqB C.name) = true
    · rw [ite_eq_left occurs] at before
      cases before
    · rw [ite_eq_right occurs] at before
      cases before
  rw [only] at sent
  have stop := (real_boundary n).1
  have blocked : enqueue (base n) n C [`Empty] {} = .error .exhausted := by
    rw [enqueue]
    simp [stop]
    rfl
  rw [blocked] at sent
  cases sent

end NameControl

end Mettapedia.Languages.Lean.Spec.Nested
