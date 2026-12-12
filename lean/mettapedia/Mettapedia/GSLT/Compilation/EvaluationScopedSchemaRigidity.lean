module

public import Mettapedia.GSLT.Compilation.EvaluationScopedExtraction

/-! # Contextual instantiation around the sole schematic occurrence

A nonempty hole in a term with a single metavariable occurrence leaves no
metavariables among the enclosing heads or their off-path siblings.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedEncoding (Scope BindingContext BindingFrame fillContext argumentsAt assembleArguments)
open EvaluationScopedExtraction (Ext)
variable {S : Signature} {V : Type} {d : V → MetaArity S}

private theorem one_size : ∀ {Γ : Ctx S} {ts : List (List S.Srt × S.Srt)} (xs : Args (Ext S d) ts Γ)
    (i : Fin ts.length), (support (argumentsAt xs i)).length ≤ (supportArgs xs).length
  | _,_,.nil,i => Fin.elim0 i
  | _,_,.cons h t,i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (support h).length ≤ (support h ++ supportArgs t).length
      simp
    · change (support (argumentsAt t j)).length ≤ (support h ++ supportArgs t).length
      rw [List.length_append]; have := one_size t j; omega

private theorem two_size : ∀ {Γ : Ctx S} {ts : List (List S.Srt × S.Srt)} (xs : Args (Ext S d) ts Γ)
    (i j : Fin ts.length), i ≠ j →
      (support (argumentsAt xs i)).length + (support (argumentsAt xs j)).length ≤ (supportArgs xs).length
  | _,_,.nil,i,_,_ => Fin.elim0 i
  | _,_,.cons h t,i,j,ne => by
    revert ne j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (fun n => (n rfl).elim) (fun j _ => ?_) j
      change (support h).length + (support (argumentsAt t j)).length ≤ (support h ++ supportArgs t).length
      rw [List.length_append]; exact Nat.add_le_add_left (one_size t j) _
    · intro j
      refine Fin.cases (fun _ => ?_) (fun j ne => ?_) j
      · change (support (argumentsAt t i)).length + (support h).length ≤ (support h ++ supportArgs t).length
        rw [List.length_append]; have := one_size t i; omega
      · change (support (argumentsAt t i)).length + (support (argumentsAt t j)).length ≤ (support h ++ supportArgs t).length
        rw [List.length_append]; have := two_size t i j (fun eq => ne (congrArg Fin.succ eq)); omega

private theorem instantiate_at (a : Assignment d d) : ∀ {Γ : Ctx S} {ts : List (List S.Srt × S.Srt)} (xs : Args (Ext S d) ts Γ)
    (i : Fin ts.length), argumentsAt (instantiateArgs a xs) i = instantiate a (argumentsAt xs i)
  | _,_,.nil,i => Fin.elim0 i
  | _,_,.cons _ t,i => Fin.cases rfl (fun j => instantiate_at a t j) i

private theorem frame_size {s t : Scope (Ext S d)} (f : BindingFrame (Ext S d) s t) (v : Term (Ext S d) s.1 s.2) :
    (support v).length ≤ (support (f.fill v)).length := by
  cases f with
  | slot Γ k op i siblings =>
    let args := assembleArguments Γ ((Ext S d).arity op) (fun j => if e : j = i then e.symm ▸ v else siblings j e)
    have selected : argumentsAt args i = v := by simp [args,ScopedEncoding.argumentsAt_assemble]
    have bound := one_size args i
    rw [selected] at bound
    change (support v).length ≤ (support (.op op args)).length
    cases op with
    | inl op => exact bound
    | inr h => cases h using @Operator.casesOn S V d; exact Nat.le_trans bound (Nat.le_succ _)

theorem context_size {s t : Scope (Ext S d)} (c : BindingContext (Ext S d) s t) (v : Term (Ext S d) s.1 s.2) :
    (support v).length ≤ (support (fillContext c v)).length := by
  induction c with
  | nil => rfl
  | cons prev f ih => exact Nat.le_trans ih (frame_size f (fillContext prev v))

private theorem frame_commutes (a : Assignment d d) {s t : Scope (Ext S d)}
    (f : BindingFrame (Ext S d) s t) (v : Term (Ext S d) s.1 s.2)
    (small : (support (f.fill v)).length ≤ 1) (found : 0 < (support v).length) :
    instantiate a (f.fill v) = f.fill (instantiate a v) := by
  cases f with
  | slot Γ k op i siblings =>
    cases op with
    | inr h =>
      cases h using @Operator.casesOn S V d with
      | mk x =>
        let args := assembleArguments Γ ((Ext S d).arity (.inr (.mk x))) (fun j => if e : j = i then e.symm ▸ v else siblings j e)
        have le := one_size args i
        have selected : argumentsAt args i = v := by simp [args,ScopedEncoding.argumentsAt_assemble]
        rw [selected] at le
        change (x :: supportArgs args).length ≤ 1 at small
        simp only [List.length_cons] at small
        omega
    | inl op =>
      let args := assembleArguments Γ (S.arity op) (fun j => if e : j = i then e.symm ▸ v else siblings j e)
      have bound : (supportArgs args).length ≤ 1 := small
      have selected : argumentsAt args i = v := by simp [args,ScopedEncoding.argumentsAt_assemble]
      change Term.op (S := Ext S d) (.inl op) (instantiateArgs a args) = .op _ (assembleArguments Γ _ _)
      apply congrArg (Term.op (S := Ext S d) (.inl op))
      rw [←ScopedEncoding.assemble_argumentsAt (instantiateArgs a args)]
      apply congrArg (assembleArguments Γ (S.arity op))
      funext j
      rw [instantiate_at]
      by_cases eq : j = i
      · subst j; simp [selected]
      · have total := two_size args i j (Ne.symm eq)
        rw [selected] at total
        have empty : support (argumentsAt args j) = [] := List.length_eq_zero_iff.mp (by omega)
        have fixed := (instantiate_congr a (generator d) (argumentsAt args j)
          (fun x mem => by simp [empty] at mem)).trans (instantiate_identity (argumentsAt args j))
        rw [fixed]
        simp [args,ScopedEncoding.argumentsAt_assemble,eq]

theorem instantiate_rigid_context (a : Assignment d d) {s t : Scope (Ext S d)}
    (c : BindingContext (Ext S d) s t) (v : Term (Ext S d) s.1 s.2)
    (small : (support (fillContext c v)).length ≤ 1) (found : 0 < (support v).length) :
    instantiate a (fillContext c v) = fillContext c (instantiate a v) := by
  induction c with
  | nil => rfl
  | cons prev f ih =>
    let part := fillContext prev v
    have stays := context_size prev v
    have le := frame_size f part
    change (support (f.fill part)).length ≤ 1 at small
    change instantiate a (f.fill part) = f.fill (fillContext prev (instantiate a v))
    rw [frame_commutes a f part small (Nat.lt_of_lt_of_le found stays)]
    exact congrArg f.fill (ih (Nat.le_trans le small))

#print axioms instantiate_rigid_context
end Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation
