module

public import Mettapedia.OSLF.Syntax.DerivedSignatureAction

/-!
# Operations that are defined by other operations

`Definitions S` gives some operations of a signature as terms in their arguments. In such a term an argument may stand
below further binders, more than once, or not at all. `unfold` puts the definition in the place of every defined
operation of a term, once and from the inside to the outside. The definitions may use defined operations again, so
unfolding is repeated.

* `withArguments_own`: a term in the arguments of an operation gets given arguments. An operation with its own arguments
  becomes the operation with the given ones.
* `unfold_act`: unfolding commutes with the supply of unknowns. So if two schemes have the same unfolding, all their
  instances do (`iterate_unfold_act`).
* `iterate_unfold_op`: the unfolding of an operation with arguments depends only on the unfoldings of the arguments.

Nothing is assumed about the definitions, and the last two hold for every number of repetitions. Whether terms that are
equal by the definitions have the same unfolding after some repetitions is another question. For definitions that run in
a circle it is false (`Examples.circle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily

open ContextualAssignment (joinSub weakenSub)
open DerivedSigMor (relabel recover slots emptySub emptySub_unique fill bind_fill rename_fill slots_bindArgs_fun
  slots_renameArgs_fun tuple slots_tuple genericValues joinSub_injPrefix_weakenVar)
open DerivedSigMor.Positions (original original_term)
open OpenAssignment (act actArgs act_fill slot applySlots arguments)

variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}

/-! ## A term in the arguments of an operation -/

section Supplied
variable {as : List (MetaArity S)} {Γ Δ : Ctx S} {s : S.Srt}

/-- A term with the arguments `xs` in the place of its unknowns. -/
def withArguments (xs : Args (signature S d) as Γ) (t : Term (signature S as.get) [] s) : Term (signature S d) Γ s :=
  act (d := as.get) (slots xs) (fun _ v => .var v) emptySub t

theorem withArguments_eq_fill (xs : Args (signature S d) as Γ) (t : Term (signature S as.get) [] s) :
    withArguments xs t = fill (slots xs) (relabel d (recover t)) := by
  have read := (original as).read (slots xs) (fun _ v => .var v) emptySub t
  rw [original_term] at read
  exact read.symm

theorem rename_withArguments (r : Ren (signature S d) Γ Δ) (xs : Args (signature S d) as Γ)
    (t : Term (signature S as.get) [] s) : rename r (withArguments xs t) = withArguments (renameArgs r xs) t := by
  rw [withArguments_eq_fill, withArguments_eq_fill, rename_fill, slots_renameArgs_fun]

theorem bind_withArguments (σ : Sub (signature S d) Γ Δ) (xs : Args (signature S d) as Γ)
    (t : Term (signature S as.get) [] s) : bind σ (withArguments xs t) = withArguments (bindArgs σ xs) t := by
  rw [withArguments_eq_fill, withArguments_eq_fill, bind_fill, slots_bindArgs_fun]

theorem act_withArguments {Ξ : Ctx S} (a : OpenAssignment d e Γ) (ρ : Sub (signature S e) Γ Δ)
    (σ : Sub (signature S e) Ξ Δ) (xs : Args (signature S d) as Ξ) (t : Term (signature S as.get) [] s) :
    act a ρ σ (withArguments xs t) = withArguments (actArgs a ρ σ xs) t := by
  rw [withArguments_eq_fill, withArguments_eq_fill, act_fill]
  exact congrArg (fun v => fill v (relabel e (recover t))) (funext (slot a ρ σ xs))

/-- What is supplied for an unknown at its own variables is its value. -/
theorem applySlots_generic (v : OpenAssignment as.get d Γ) :
    applySlots v (fun _ i => .var i) emptySub (genericValues S as) = v := by
  funext i
  let bs := (as.get i).1
  have own : argsToSub (S := signature S d) (actArgs v (weakenSub (S := signature S d) bs fun _ i => .var i)
      (liftSub (S := signature S d) (emptySub (U := signature S d)) bs)
      (prefixArgs (T := signature S as.get) (Γ := []) bs)) =
        fun _ j => Term.var (S := signature S d) (injPrefix (S := signature S d) (Γ := Γ) bs j) := by
    funext s j
    rw [arguments, argsToSub_prefixArgs]
    exact (congrArg (liftSub (emptySub (U := signature S d) (Δ := Γ)) bs s)
      ((DerivedSigMor.injPrefix_signature (Γ := []) (U := S) as.get bs j).trans
        (DerivedSigMor.injPrefix_signature (Γ := []) (U := S) d bs j).symm)).trans
          (liftSub_injPrefix (emptySub (U := signature S d) (Δ := Γ)) bs j)
  change bind (joinSub (argsToSub _) _) (v i) = v i
  rw [own]
  exact (congrArg (fun κ => bind κ (v i))
    (joinSub_injPrefix_weakenVar (V := signature S d) (Δ := Γ) bs fun _ i => i)).trans (bind_id _)

/-- The arguments that are unknowns, each at its own variables. -/
abbrev ownArguments (S : Signature) (as : List (MetaArity S)) : Args (signature S as.get) as [] :=
  tuple (genericValues S as)

theorem slots_injective {T : Signature} {Γ : Ctx T} : ∀ {as : List (MetaArity T)} {xs ys : Args T as Γ},
    slots xs = slots ys → xs = ys
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons _ _, .cons _ _, same => congrArg₂ Args.cons (congrFun same ⟨0, Nat.succ_pos _⟩)
      (slots_injective (funext fun i => congrFun same i.succ))

/-- **An operation with its own arguments becomes the operation with the given arguments.** -/
theorem withArguments_own (o : S.Op s) (xs : Args (signature S d) (S.arity o) Γ) :
    withArguments xs (.op (.inl o) (ownArguments S (S.arity o))) = .op (.inl o) xs := by
  refine congrArg (Term.op (S := signature S d) (.inl o)) (slots_injective (funext fun i => ?_))
  refine (slot (slots xs) _ _ (ownArguments S (S.arity o)) i).symm.trans ?_
  rw [slots_tuple]
  exact congrFun (applySlots_generic (slots xs)) i
end Supplied

/-! ## Definitions and their unfolding -/

/-- **Definitions of operations**: for some operations a term whose unknowns are the arguments of the operation. -/
abbrev Definitions (S : Signature) :=
  ⦃s : S.Srt⦄ → (o : S.Op s) → Option (Term (signature S (S.arity o).get) [] s)

section Unfolding
variable (T : Definitions S)

/-- An operation with its arguments, or its definition for these arguments if it has one. -/
def unfoldAt {s : S.Srt} {Γ : Ctx S} (o : S.Op s) (xs : Args (signature S d) (S.arity o) Γ) :
    Term (signature S d) Γ s :=
  match T o with
  | some t => withArguments xs t
  | none => .op (.inl o) xs

mutual
/-- **Every defined operation of a term is replaced by its definition**, once and from the inside to the outside. -/
def unfold : {Γ : Ctx S} → {s : S.Srt} → Term (signature S d) Γ s → Term (signature S d) Γ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) xs => unfoldAt T o (unfoldArgs xs)
  | _, _, .op (.inr i) xs => .op (.inr i) (unfoldArgs xs)

def unfoldArgs : {as : List (MetaArity S)} → {Γ : Ctx S} → Args (signature S d) as Γ → Args (signature S d) as Γ
  | _, _, .nil => .nil
  | _, _, .cons x xs => .cons (unfold x) (unfoldArgs xs)
end

theorem slots_unfoldArgs {Γ : Ctx S} : ∀ {as : List (MetaArity S)} (xs : Args (signature S d) as Γ) (i : Fin as.length),
    slots (unfoldArgs T xs) i = unfold T (slots xs i)
  | [], .nil, i => i.elim0
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ xs, ⟨_ + 1, inside⟩ => slots_unfoldArgs xs ⟨_, Nat.lt_of_succ_lt_succ inside⟩

/-! ### With renaming and substitution -/

section Moving
variable {s : S.Srt} {Γ Δ : Ctx S} (o : S.Op s)

theorem rename_unfoldAt (r : Ren (signature S d) Γ Δ) (xs : Args (signature S d) (S.arity o) Γ) :
    rename r (unfoldAt T o xs) = unfoldAt T o (renameArgs r xs) := by
  unfold unfoldAt
  cases T o with
  | none => rfl
  | some t => exact rename_withArguments r xs t

theorem bind_unfoldAt (σ : Sub (signature S d) Γ Δ) (xs : Args (signature S d) (S.arity o) Γ) :
    bind σ (unfoldAt T o xs) = unfoldAt T o (bindArgs σ xs) := by
  unfold unfoldAt
  cases T o with
  | none => rfl
  | some t => exact bind_withArguments σ xs t

theorem act_unfoldAt {Ξ : Ctx S} (a : OpenAssignment d e Γ) (ρ : Sub (signature S e) Γ Δ)
    (σ : Sub (signature S e) Ξ Δ) (xs : Args (signature S d) (S.arity o) Ξ) :
    act a ρ σ (unfoldAt T o xs) = unfoldAt T o (actArgs a ρ σ xs) := by
  unfold unfoldAt
  cases T o with
  | none => rfl
  | some t => exact act_withArguments a ρ σ xs t
end Moving

mutual
theorem unfold_rename : ∀ {Γ Δ : Ctx S} {s : S.Srt} (r : Ren (signature S d) Γ Δ) (t : Term (signature S d) Γ s),
    unfold T (rename r t) = rename r (unfold T t)
  | _, _, _, _, .var _ => rfl
  | _, _, _, r, .op (.inl o) xs =>
      (congrArg (unfoldAt T o) (unfoldArgs_renameArgs r xs)).trans (rename_unfoldAt T o r _).symm
  | _, _, _, r, .op (.inr i) xs => congrArg (Term.op (S := signature S d) (.inr i)) (unfoldArgs_renameArgs r xs)

theorem unfoldArgs_renameArgs : ∀ {as : List (MetaArity S)} {Γ Δ : Ctx S} (r : Ren (signature S d) Γ Δ)
    (xs : Args (signature S d) as Γ), unfoldArgs T (renameArgs r xs) = renameArgs r (unfoldArgs T xs)
  | _, _, _, _, .nil => rfl
  | _, _, _, r, .cons (bs := bs) x xs => by
      simp only [renameArgs, unfoldArgs, unfold_rename (liftRen r bs) x, unfoldArgs_renameArgs r xs]
end

theorem unfold_liftSub {Γ Δ : Ctx S} (σ : Sub (signature S d) Γ Δ) : ∀ bs : Ctx S,
    (fun s v => unfold T (liftSub σ bs s v)) = liftSub (fun s v => unfold T (σ s v)) bs
  | [] => rfl
  | _ :: bs => by
      funext s v
      cases v with
      | zero => rfl
      | succ v =>
          exact (unfold_rename T _ (liftSub σ bs s v)).trans
            (congrArg weaken (congrFun (congrFun (unfold_liftSub σ bs) s) v))

mutual
theorem unfold_bind : ∀ {Γ Δ : Ctx S} {s : S.Srt} (σ : Sub (signature S d) Γ Δ) (t : Term (signature S d) Γ s),
    unfold T (bind σ t) = bind (fun s v => unfold T (σ s v)) (unfold T t)
  | _, _, _, _, .var _ => rfl
  | _, _, _, σ, .op (.inl o) xs =>
      (congrArg (unfoldAt T o) (unfoldArgs_bindArgs σ xs)).trans (bind_unfoldAt T o _ _).symm
  | _, _, _, σ, .op (.inr i) xs => congrArg (Term.op (S := signature S d) (.inr i)) (unfoldArgs_bindArgs σ xs)

theorem unfoldArgs_bindArgs : ∀ {as : List (MetaArity S)} {Γ Δ : Ctx S} (σ : Sub (signature S d) Γ Δ)
    (xs : Args (signature S d) as Γ),
      unfoldArgs T (bindArgs σ xs) = bindArgs (fun s v => unfold T (σ s v)) (unfoldArgs T xs)
  | _, _, _, _, .nil => rfl
  | _, _, _, σ, .cons (bs := bs) x xs => by
      simp only [bindArgs, unfoldArgs, unfold_bind (liftSub σ bs) x, unfoldArgs_bindArgs σ xs, unfold_liftSub]
end

/-! ### With the supply of unknowns -/

theorem unfold_joinSub {Γ Δ : Ctx S} : ∀ {bs : Ctx S} (p : Sub (signature S d) bs Δ) (q : Sub (signature S d) Γ Δ),
    (fun s v => unfold T (joinSub p q s v)) = joinSub (fun s v => unfold T (p s v)) (fun s v => unfold T (q s v))
  | [], _, _ => rfl
  | _ :: _, p, q => by
      funext s v
      cases v with
      | zero => rfl
      | succ v => exact congrFun (congrFun (unfold_joinSub (fun _ v => p _ (.succ v)) q) s) v

theorem unfold_argsToSub {Γ : Ctx S} : ∀ {bs : Ctx S} (xs : Args (signature S d) (bs.map fun b => ([], b)) Γ),
    (fun s v => unfold T (argsToSub xs s v)) = argsToSub (unfoldArgs T xs)
  | [], .nil => funext fun _ => funext fun v => nomatch v
  | _ :: _, .cons _ xs => by
      funext s v
      cases v with
      | zero => rfl
      | succ v => exact congrFun (congrFun (unfold_argsToSub xs) s) v

theorem unfold_weakenSub {Γ Δ : Ctx S} (ρ : Sub (signature S d) Γ Δ) (bs : Ctx S) :
    (fun s v => unfold T (weakenSub (S := signature S d) bs ρ s v)) =
      weakenSub (S := signature S d) bs fun s v => unfold T (ρ s v) :=
  funext fun s => funext fun v => unfold_rename T _ (ρ s v)

mutual
/-- **Unfolding commutes with the supply of unknowns.** -/
theorem unfold_act {Γ : Ctx S} (a : OpenAssignment d e Γ) : ∀ {Ξ Δ : Ctx S} {s : S.Srt}
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ) (t : Term (signature S d) Ξ s),
      unfold T (act a ρ σ t) =
        act (fun i => unfold T (a i)) (fun s v => unfold T (ρ s v)) (fun s v => unfold T (σ s v)) (unfold T t)
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, ρ, σ, .op (.inl o) xs =>
      (congrArg (unfoldAt T o) (unfoldArgs_actArgs a ρ σ xs)).trans (act_unfoldAt T o _ _ _ _).symm
  | _, _, _, ρ, σ, .op (.inr (.mk i)) xs => by
      simp only [act, unfold, unfold_bind]
      rw [unfold_joinSub, unfold_argsToSub, unfoldArgs_actArgs a ρ σ xs]

theorem unfoldArgs_actArgs {Γ : Ctx S} (a : OpenAssignment d e Γ) : ∀ {as : List (MetaArity S)} {Ξ Δ : Ctx S}
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ) (xs : Args (signature S d) as Ξ),
      unfoldArgs T (actArgs a ρ σ xs) =
        actArgs (fun i => unfold T (a i)) (fun s v => unfold T (ρ s v)) (fun s v => unfold T (σ s v)) (unfoldArgs T xs)
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ρ, σ, .cons (bs := bs) x xs => by
      simp only [actArgs, unfoldArgs, unfold_act a (weakenSub (S := signature S e) bs ρ) (liftSub σ bs) x,
        unfoldArgs_actArgs a ρ σ xs, unfold_weakenSub, unfold_liftSub]
end

theorem unfold_withArguments {as : List (MetaArity S)} {Γ : Ctx S} {s : S.Srt} (xs : Args (signature S d) as Γ)
    (t : Term (signature S as.get) [] s) :
    unfold T (withArguments xs t) = withArguments (unfoldArgs T xs) (unfold T t) := by
  refine (unfold_act T (slots xs) _ _ t).trans ?_
  rw [emptySub_unique (U := signature S d) fun s v => unfold T (emptySub s v)]
  exact congrArg (fun a : OpenAssignment as.get d Γ => act a (fun _ v => .var v) emptySub (unfold T t))
    (funext (slots_unfoldArgs T xs)).symm

/-! ### Repeated unfolding -/

theorem iterate_unfoldArgs_nil {Γ : Ctx S} (n : Nat) :
    (unfoldArgs T)^[n] (.nil : Args (signature S d) [] Γ) = .nil := Function.iterate_fixed rfl n

theorem iterate_unfoldArgs_cons {as : List (MetaArity S)} {Γ bs : Ctx S} {s : S.Srt} (n : Nat)
    (x : Term (signature S d) (bs ++ Γ) s) (xs : Args (signature S d) as Γ) :
    (unfoldArgs T)^[n] (.cons x xs) = .cons ((unfold T)^[n] x) ((unfoldArgs T)^[n] xs) := by
  induction n generalizing x xs with
  | zero => rfl
  | succ n repeated => exact repeated (unfold T x) (unfoldArgs T xs)

/-- **If two schemes have the same unfolding, all their instances have**: the unfolding of an instance is computed from
that of the scheme and of the values. -/
theorem iterate_unfold_act (n : Nat) {Γ Ξ Δ : Ctx S} {s : S.Srt} (a : OpenAssignment d e Γ)
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ) (t : Term (signature S d) Ξ s) :
    (unfold T)^[n] (act a ρ σ t) = act (fun i => (unfold T)^[n] (a i)) (fun s v => (unfold T)^[n] (ρ s v))
      (fun s v => (unfold T)^[n] (σ s v)) ((unfold T)^[n] t) := by
  induction n generalizing a ρ σ t with
  | zero => rfl
  | succ n repeated => simp only [Function.iterate_succ_apply, unfold_act, repeated]

theorem iterate_unfold_withArguments (n : Nat) {as : List (MetaArity S)} {Γ : Ctx S} {s : S.Srt}
    (xs : Args (signature S d) as Γ) (t : Term (signature S as.get) [] s) :
    (unfold T)^[n] (withArguments xs t) = withArguments ((unfoldArgs T)^[n] xs) ((unfold T)^[n] t) := by
  induction n generalizing xs t with
  | zero => rfl
  | succ n repeated => simp only [Function.iterate_succ_apply, unfold_withArguments, repeated]

/-- **The unfolding of an operation with arguments depends only on the unfoldings of the arguments.** -/
theorem iterate_unfold_op (n : Nat) {Γ : Ctx S} {s : S.Srt} (o : (signature S d).Op s)
    (xs ys : Args (signature S d) ((signature S d).arity o) Γ) (same : (unfoldArgs T)^[n] xs = (unfoldArgs T)^[n] ys) :
    (unfold T)^[n] (.op o xs) = (unfold T)^[n] (.op o ys) := by
  induction n generalizing xs ys with
  | zero => exact congrArg (Term.op o) same
  | succ n repeated =>
      simp only [Function.iterate_succ_apply] at same ⊢
      rcases o with o | i
      · simp only [unfold, unfoldAt]
        cases T o with
        | none => exact repeated _ _ same
        | some t => simp only [iterate_unfold_withArguments, same]
      · exact repeated _ _ same
end Unfolding

/-! ## Examples -/

namespace Examples

/-- Negation, two quantifiers, and two operations without arguments. -/
inductive Name
  | no | all | ex | this | that

abbrev language : Signature where
  Srt := Unit
  Op _ := Name
  arity := fun {_} o => match o with
    | .no => [([], ())]
    | .all | .ex => [([()], ())]
    | .this | .that => []

/-- The terms without unknowns. -/
abbrev Formula (Γ : Ctx language) := Term (signature language (Empty.elim : Empty → MetaArity language)) Γ ()

def no {W : Type} {e : W → MetaArity language} {Γ : Ctx language} (p : Term (signature language e) Γ ()) :
    Term (signature language e) Γ () := .op (.inl Name.no) (.cons (bs := []) p .nil)

def all {W : Type} {e : W → MetaArity language} {Γ : Ctx language} (p : Term (signature language e) (() :: Γ) ()) :
    Term (signature language e) Γ () :=
  .op (.inl Name.all) (.cons (S := signature language e) (bs := [()]) p .nil)

def ex {Γ : Ctx language} (p : Formula (() :: Γ)) : Formula Γ :=
  .op (.inl Name.ex) (.cons (S := signature language _) (bs := [()]) p .nil)

/-- `ex x. p x := no (all x. no (p x))`. -/
def quantifier : Definitions language := fun _ o => match o with
  | .ex => some (no (all (no (.op (.inr (.mk ⟨0, Nat.zero_lt_one⟩)) (.cons (bs := []) (.var .zero) .nil)))))
  | _ => none

/-- `ex x. ex y. x` is `no (all x. no (no (all y. no x)))`. The argument goes below the binder of the definition. -/
theorem nested : unfold quantifier (ex (ex (.var (.succ .zero))) : Formula []) =
    no (all (no (no (all (no (.var (.succ .zero))))))) := by
  rfl

/-- Two operations that are defined by each other. -/
def circular : Definitions language := fun _ o => match o with
  | .this => some (.op (.inl Name.that) .nil)
  | .that => some (.op (.inl Name.this) .nil)
  | _ => none

/-- **For definitions in a circle, unfolding does not decide equality**: `this` and `that` are equal by definition, and
no number of repetitions gives them the same unfolding. -/
theorem circle (n : Nat) : (unfold circular)^[n] (.op (.inl Name.this) .nil : Formula []) ≠
    (unfold circular)^[n] (.op (.inl Name.that) .nil) := by
  induction n with
  | zero => intro same; cases same
  | succ n apart => exact fun same => apart same.symm

end Examples

end Mettapedia.OSLF.Binding.ContextualFamily
