module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralHeads
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionTelescope
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.NeutralSubstitution

/-!
# Recovering arguments of blocked eliminations

Eta comparison may inspect a function at a fresh variable. Keep the
resulting context extension instead of assuming a closed argument
exists. Projection and application can then be removed from a spine
comparison while retaining the domains at which its inputs were seen.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NeutralArguments

open Mettapedia.TypeTheory.UniverseLevel (LevelOrder)

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n : Nat}
    {Γ : Ctx H n} {x y T : Tm H n}

def Seen (S : Setting H L) (Γ : Ctx H n) (x y : Tm H n) : Prop :=
  ∃ (m : Nat) (Δ : Ctx H m) (ρ : Ren n m) (U : Tm H m),
    CtxFormed S.R Δ ∧ CtxRen Γ Δ ρ ∧ Function.Injective ρ ∧
    Algorithmic S.R S.roles (.spines Δ (rename ρ x) (rename ρ y) U)

theorem here (formed : CtxFormed S.R Γ)
    (d : Algorithmic S.R S.roles (.spinesW Γ x y T)) : Seen S Γ x y := by
  cases d with
  | spinesW e _ _ =>
    exact ⟨_,Γ,idRen,_,formed,CtxRen.id _,fun _ _ h => h, by
      rw [rename_id,rename_id]
      exact e⟩

theorem unproject (h : Seen S Γ (.fst x) (.fst y)) : Seen S Γ x y := by
  obtain ⟨m,Δ,ρ,U,wf,e,inj,obs⟩ := h
  simp only [rename] at obs
  cases obs with
  | fst inner =>
    cases inner with
    | spinesW d _ _ => exact ⟨_,_,_,_,wf,e,inj,d⟩


theorem drop_fresh {A : Tm H n}
    (h : Seen S (.snoc Γ A) (.app (rename wk x) (.var 0))
        (.app (rename wk y) (.var 0))) : Seen S Γ x y := by
  obtain ⟨m,Δ,ρ,U,wf,e,inj,obs⟩ := h
  simp only [rename,rename_comp] at obs
  cases obs with
  | app inner _ =>
    cases inner with
    | spinesW d _ _ =>
      refine ⟨_,_,_,_,wf,CtxRen.comp (CtxRen.wk Γ A) e,?_,d⟩
      exact fun _ _ h => Fin.succ_injective _ (inj h)

def Readable (S : Setting H L) (Γ : Ctx H n) (x y : Tm H n) :=
  CtxFormed S.R Γ → Neutral S.roles x → Neutral S.roles y → Seen S Γ x y

def recovers (S : Setting H L) : AlgorithmicStatement H → Prop
  | .types Γ x y | .typesW Γ x y | .terms Γ x y _ | .termsW Γ x y _ => Readable S Γ x y
  | .spines Γ x y _ | .spinesW Γ x y _ => CtxFormed S.R Γ → Seen S Γ x y


theorem direct (d : Algorithmic S.R S.roles (.spines Γ x y T))
    (formed : CtxFormed S.R Γ) : Seen S Γ x y :=
  ⟨_,Γ,idRen,T,formed,CtxRen.id _,fun _ _ h => h, by
    rw [rename_id,rename_id]
    exact d⟩

theorem recover {st : AlgorithmicStatement H}
    (d : Algorithmic S.R S.roles st) : recovers S st := by
  induction d with
  | types l r _ _ _ ih =>
    intro wf nx ny
    have e := WhRed.eq_of_whnf (S := S) (nx.whnf S.shape) l.red
    have f := WhRed.eq_of_whnf (S := S) (ny.whnf S.shape) r.red
    subst e; subst f
    exact ih wf nx ny
  | heads => intro _ nx; exact absurd rfl (nx.not_former.1 _)
  | pi => intro _ nx; exact absurd rfl (nx.not_former.2.1 _ _)
  | sigma => intro _ nx; exact absurd rfl (nx.not_former.2.2.1 _ _)
  | id => intro _ nx; exact absurd rfl (nx.not_former.2.2.2 _ _ _)
  | inductiveType role _ => intro _ nx; exact nx.ne_inductive role rfl |>.elim
  | neutralTypes _ _ _ _ ih => exact fun wf _ _ => ih wf
  | terms _ _ l r _ ih =>
    intro wf nx ny
    have e := WhRed.eq_of_whnf (S := S) (nx.whnf S.shape) l.red
    have f := WhRed.eq_of_whnf (S := S) (ny.whnf S.shape) r.red
    subst e; subst f
    exact ih wf nx ny
  | univ _ _ _ _ ih => exact ih
  | eta ty _ _ _ _ _ ih =>
    intro wf nx ny
    exact drop_fresh (ih (.snoc wf ty) (.app (nx.rename wk)) (.app (ny.rename wk)))
  | sigmaEta _ _ _ _ _ _ ih _ =>
    intro wf nx ny
    exact unproject (ih wf nx.fst ny.fst)
  | refl => intro _ nx; exact absurd rfl nx.ne_refl
  | spine _ _ _ _ _ _ ih => exact fun wf _ _ => ih wf
  | var i => exact direct (.var i)
  | const tc ty => exact direct (.const tc ty)
  | app f arg _ _ => exact direct (.app f arg)
  | fst h _ => exact direct (.fst h)
  | snd h _ => exact direct (.snd h)
  | spinesW _ _ _ ih => exact ih


/-- The order matters: the right operand is checked at the left
domain and opening the result uses the actual left operand. -/
inductive Aligned (R : Rules H) (Γ : Ctx H n) (start : Tm H n) :
    List (Tm H n) → List (Tm H n) → Tm H n → Prop where
  | empty : Aligned R Γ start [] [] start
  | next {xs ys T A B x y} :
      Aligned R Γ start xs ys T → TypeEq R Γ T (.pi A B) →
      Equal R Γ x y A →
      Aligned R Γ start (xs ++ [x]) (ys ++ [y]) (inst0 x B)

variable {R : Rules H} {f g U : Tm H n} {xs ys : List (Tm H n)}

open QuestionTelescope

/-- Each pair is compared at the domain assigned by the left call.
Occurrences are kept even when their terms happen to coincide. -/
inductive Compared (R : Rules H) (roles : Roles H) (Γ : Ctx H n) :
    List (Tm H n) → List (Tm H n) → List (Tm H n) → Prop where
  | nil : Compared R roles Γ [] [] []
  | cons {x y A xs ys ds} : Algorithmic R roles (.terms Γ x y A) →
      Compared R roles Γ xs ys ds → Compared R roles Γ (x::xs) (y::ys) (A::ds)

private theorem variable_arity {roles : Roles H} {i j : Fin n}
    (d : Algorithmic R roles (.spines Γ (appSpine (.var i) xs) (appSpine (.var j) ys) U)) :
    xs.length = ys.length := by
  induction xs using List.reverseRecOn generalizing ys U with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys y =>
      rw [appSpine_nil, appSpine_concat] at d
      cases d
  | append_singleton xs x ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      rw [appSpine_concat, appSpine_nil] at d
      cases d
    | append_singleton ys y =>
      rw [appSpine_concat, appSpine_concat] at d
      cases d with
      | app step _ =>
        cases step with
        | spinesW old _ _ => simp [ih old]

section Calls

variable (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)
include facts roots heads algebra

private theorem next (wf : CtxFormed S.R Γ) {A : Tm H n} {B : Tm H (n+1)}
    (call : Algorithmic S.R S.roles (.spines Γ f g T))
    (red : WhRed S.R S.roles T (.pi A B)) :
    Algorithmic S.R S.roles (.spinesW Γ f g (.pi A B)) := by
  obtain ⟨tf, _, _⟩ := Algorithmic.sound facts roots heads algebra call wf
  obtain ⟨u, hu, formed⟩ := Typed.isType tf wf
  obtain ⟨target, eq⟩ := WhRed.preserve facts roots wf red formed
  exact .spinesW call ⟨red, u, hu, formed, target, eq⟩ (.inr (.inl ⟨_, _, rfl⟩))

private theorem paired (wf : CtxFormed S.R Γ) (length : xs.length = ys.length) :
    Algorithmic S.R S.roles (.spines Γ (appSpine f xs) (appSpine g ys) U) ↔
      ∃ T ds, Algorithmic S.R S.roles (.spines Γ f g T) ∧
        Questions (fun t A B => WhRed S.R S.roles t (.pi A B)) (Typed S.R Γ) T xs ds U ∧
        Compared S.R S.roles Γ xs ys ds := by
  induction xs generalizing f g ys with
  | nil =>
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero length.symm
    constructor
    · exact fun base => ⟨_, [], base, .done, .nil⟩
    · rintro ⟨T, ds, base, questions, _⟩
      cases questions
      exact base
  | cons x xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      rw [appSpine_cons, appSpine_cons, ih (Nat.succ.inj length)]
      constructor
      · rintro ⟨T, ds, initial, qs, pairs⟩
        cases initial with
        | app prior arg =>
          cases prior with
          | spinesW base opened _ =>
            exact ⟨_, _, base, .ask opened.red arg.terms_typed.1 qs, .cons arg pairs⟩
      · rintro ⟨T, ds, base, qs, pairs⟩
        cases qs with
        | ask step _ rest =>
          cases pairs with
          | cons arg tail =>
            exact ⟨_, _, .app (next facts roots heads algebra wf base step) arg, rest, tail⟩

/-- Cut equally many final applications, possibly after a shared
prefix. Comparing the complete calls is equivalent to comparing the
remaining heads and walking one delayed telescope for both lists. A
computed product may restart the substitution at any intermediate
step. The surrounding context and return type are unchanged. -/
theorem paired_iff (wf : CtxFormed S.R Γ) (length : xs.length = ys.length) :
    Algorithmic S.R S.roles (.spines Γ (appSpine f xs) (appSpine g ys) U) ↔
      ∃ T ds, Algorithmic S.R S.roles (.spines Γ f g T) ∧
        Delayed (fun t A B => WhRed S.R S.roles t (.pi A B)) (Typed S.R Γ) T ids xs ds U ∧
        Compared S.R S.roles Γ xs ys ds := by
  simp only [delayed_iff (weak_head_exact S.shape), subst_ids]
  exact paired facts roots heads algebra wf length

/-- For a variable call the head comparison has no freedom to choose
an initial type. Equal-looking arguments cannot conceal a different
binding of the function itself. -/
theorem variable_calls_iff (wf : CtxFormed S.R Γ) (i j : Fin n) :
    Algorithmic S.R S.roles (.spines Γ (appSpine (.var i) xs) (appSpine (.var j) ys) U) ↔
      i = j ∧ ∃ ds, Delayed (fun t A B => WhRed S.R S.roles t (.pi A B)) (Typed S.R Γ)
        (Ctx.lookup Γ i) ids xs ds U ∧ Compared S.R S.roles Γ xs ys ds := by
  constructor
  · intro d
    obtain ⟨T, ds, head, qs, pairs⟩ :=
      (paired_iff facts roots heads algebra wf (variable_arity d)).mp d
    cases head
    exact ⟨rfl, _, qs, pairs⟩
  · rintro ⟨rfl, ds, qs, pairs⟩
    have length : xs.length = ys.length := by
      clear qs
      induction pairs with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    exact (paired_iff facts roots heads algebra wf length).mpr ⟨_, _, .var _, qs, pairs⟩

end Calls

#print axioms paired_iff
#print axioms variable_calls_iff

theorem apply (d : Aligned R Γ T xs ys U) (same : Equal R Γ f g T) :
    Equal R Γ (appSpine f xs) (appSpine g ys) U := by
  induction d with
  | empty => exact same
  | next _ pi arg ih =>
    rw [appSpine_concat,appSpine_concat]
    exact .appCong (Equal.convType ih pi) arg

theorem arguments (d : Aligned R Γ T xs ys U) :
    List.Forall₂ (fun x y => ∃ A, Equal R Γ x y A) xs ys := by
  induction d with
  | empty => exact .nil
  | next _ _ arg ih => exact List.rel_append ih (.cons ⟨_,arg⟩ .nil)


variable {c e : DeclName} (facts : FormFacts S.R S.roles)
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)

include facts roots heads algebra

theorem invert (wf : CtxFormed S.R Γ)
    (d : Algorithmic S.R S.roles (.spines Γ
      (appSpine (.const c) xs) (appSpine (.const e) ys) U)) :
    c = e ∧ ∃ D, S.R.constantType c = some D ∧
      Typed S.R Γ (.const c) (liftClosed D) ∧ Aligned S.R Γ (liftClosed D) xs ys U := by
  induction xs using List.reverseRecOn generalizing ys U with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil =>
      simp only [appSpine_nil] at d
      cases d with
      | const decl ty => exact ⟨rfl,_,decl,ty,.empty⟩
    | append_singleton ys y =>
      rw [appSpine_nil,appSpine_concat] at d
      cases d
  | append_singleton xs x ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      rw [appSpine_concat,appSpine_nil] at d
      cases d
    | append_singleton ys y =>
      rw [appSpine_concat,appSpine_concat] at d
      cases d with
      | app initial arg =>
        cases initial with
        | spinesW old red _ =>
          obtain ⟨h,D,decl,ty,path⟩ := ih old
          exact ⟨h,D,decl,ty,.next path red.typeEq
            (Algorithmic.sound_terms facts roots heads algebra wf arg)⟩


/-- For neutral applications equality cannot hide the operator or any
input. The witnesses all use one extension, not a different set of
new variables for each argument. -/
theorem neutral_inputs (complete : AlgorithmicComplete S.R S.roles)
    (wf : CtxFormed S.R Γ)
    (left : Neutral S.roles (appSpine (.const c) xs))
    (right : Neutral S.roles (appSpine (.const e) ys))
    (eq : Equal S.R Γ (appSpine (.const c) xs) (appSpine (.const e) ys) T) :
    c = e ∧ ∃ (m : Nat) (Δ : Ctx H m) (ρ : Ren n m) (D : Tm H 0) (U : Tm H m),
      CtxFormed S.R Δ ∧ CtxRen Γ Δ ρ ∧ Function.Injective ρ ∧
      S.R.constantType c = some D ∧ Typed S.R Δ (.const c) (liftClosed D) ∧
      Aligned S.R Δ (liftClosed D) (xs.map (rename ρ)) (ys.map (rename ρ)) U := by
  obtain ⟨m,Δ,ρ,U,formed,ren,inj,obs⟩ :=
    recover (S := S) (complete wf eq) wf left right
  rw [rename_appSpine,rename_appSpine] at obs
  obtain ⟨same,D,decl,ty,path⟩ := invert facts roots heads algebra formed obs
  exact ⟨same,m,Δ,ρ,D,U,formed,ren,inj,decl,ty,path⟩

/-- An extensional equality can introduce fresh variables. Read both
calls in the same extension. If the heads are variables, equality forces
the original binder and the arity to agree, and supplies a single delayed
sequence of domains for all the original arguments. -/
theorem variable_inputs (complete : AlgorithmicComplete S.R S.roles)
    (wf : CtxFormed S.R Γ) {i j : Fin n}
    (eq : Equal S.R Γ (appSpine (.var i) xs) (appSpine (.var j) ys) T) :
    i = j ∧ xs.length = ys.length ∧
    ∃ (m : Nat) (Δ : Ctx H m) (ρ : Ren n m) (ds : List (Tm H m)) (U : Tm H m),
      CtxFormed S.R Δ ∧ CtxRen Γ Δ ρ ∧ Function.Injective ρ ∧
      Delayed (fun t A B => WhRed S.R S.roles t (.pi A B)) (Typed S.R Δ)
        (Ctx.lookup Δ (ρ i)) ids (xs.map (rename ρ)) ds U ∧
      Compared S.R S.roles Δ (xs.map (rename ρ)) (ys.map (rename ρ)) ds := by
  obtain ⟨m, Δ, ρ, U, formed, ren, inj, obs⟩ :=
    recover (S := S) (complete wf eq) wf ((Neutral.var i).appSpine xs) ((Neutral.var j).appSpine ys)
  rw [rename_appSpine, rename_appSpine, rename, rename] at obs
  have length := variable_arity obs
  obtain ⟨head, ds, qs, pairs⟩ :=
    (variable_calls_iff facts roots heads algebra formed _ _).mp obs
  exact ⟨inj head, by simpa using length, m, Δ, ρ, ds, U, formed, ren, inj, qs, pairs⟩

#print axioms variable_inputs

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NeutralArguments
