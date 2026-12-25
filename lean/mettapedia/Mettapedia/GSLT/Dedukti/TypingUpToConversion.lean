module

public import Mettapedia.GSLT.Dedukti.RuleTyping

/-!
# Typing up to conversion

In the λΠ-calculus modulo rewriting a term of type `A` has the type `B` if the two are convertible and `B` is a type.
`HasTypeUpTo` is the typing without the second condition: types are compared, and it is not asked whether they are
types. In the same way an abstraction has a product as its type, and it is not asked whether the product is a type.

* `HasType.upTo`: what has a type has it here.
* `HasTypeUpTo.rename`: variables can be renamed.
* `HasTypeUpTo.unique`: a term has one type, up to conversion.
* `HasTypeUpTo.strengthen`: a variable that does not occur in a term can be left out.
* `HasTypeUpTo.of_applied`: if the application of `f` to a new variable has a type, then `f` has a product as its type.

The last three ask that products are injective: two products are convertible only if their parts are. This is so if
reduction is confluent and no rule has a product as its left side (`Conv.pi_injective`).

The first sections have the assignments that put variables for variables. `Moved σ Δ Δ'` says that `σ` renames the
variables of `Δ` to variables of `Δ'` with the same types, `Inserted σ Δ Δ'` that nothing happens but an insertion of
one variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule)

variable {theory : Theory}

/-! ## Assignments under a binder -/

/-- **An assignment under one more binder**: the new variable stays, and the other terms do not mention it. -/
def underBinder (σ : Nat → Term) : Nat → Term := consAssignment (.var 0) fun i => lift 1 0 (σ i)

/-- The assignment that makes room for a new first variable. -/
def raised : Nat → Term := fun i => .var (i + 1)

theorem instantiate_underBinder (σ : Nat → Term) (t : Term) :
    ∀ depth : Nat, instantiate (underBinder σ) depth t = instantiate σ (depth + 1) t := by
  induction t with
  | var i =>
      intro depth
      rcases Nat.lt_trichotomy i depth with h | rfl | h
      · simp [instantiate, h, show i < depth + 1 by omega]
      · simp [instantiate, underBinder, consAssignment, lift]
      · obtain ⟨m, rfl⟩ : ∃ m, i = depth + 1 + m := ⟨i - (depth + 1), by omega⟩
        simp [instantiate, show ¬ depth + 1 + m < depth by omega, show depth + 1 + m - depth = m + 1 by omega,
          underBinder, consAssignment, lift_lift_same]
  | srt _ | con _ => intro _; rfl
  | pi _ _ iA iB | lam _ _ iA iB => intro depth; simp [instantiate, iA, iB]
  | app _ _ f a => intro depth; simp [instantiate, f, a]

@[simp] theorem inst_pi (σ : Nat → Term) (A B : Term) :
    inst σ (.pi A B) = .pi (inst σ A) (inst (underBinder σ) B) :=
  congrArg (Term.pi _) (instantiate_underBinder σ B 0).symm

@[simp] theorem inst_lam (σ : Nat → Term) (A t : Term) :
    inst σ (.lam A t) = .lam (inst σ A) (inst (underBinder σ) t) :=
  congrArg (Term.lam _) (instantiate_underBinder σ t 0).symm

theorem instantiate_raised (t : Term) : ∀ depth : Nat, instantiate raised depth t = lift 1 depth t := by
  induction t with
  | var i =>
      intro depth
      by_cases h : i < depth
      · simp [instantiate, lift, h]
      · simp [instantiate, lift, h, raised, show i - depth + 1 + depth = i + 1 by omega]
  | srt _ | con _ => intro _; rfl
  | pi _ _ iA iB | lam _ _ iA iB => intro depth; simp [instantiate, lift, iA, iB]
  | app _ _ f a => intro depth; simp [instantiate, lift, f, a]

/-- To lift a term is to rename its variables. -/
theorem inst_raised (t : Term) : inst raised t = lift 1 0 t := instantiate_raised t 0

theorem inst_underBinder_raised (t : Term) : inst (underBinder raised) t = lift 1 1 t :=
  (instantiate_underBinder raised t 0).trans (instantiate_raised t 1)

theorem inst_inst (σ τ : Nat → Term) (t : Term) : inst σ (inst τ t) = inst (fun i => inst σ (τ i)) t :=
  instantiate_instantiate σ τ t 0 0

theorem inst_underBinder_lift (σ : Nat → Term) (t : Term) : inst (underBinder σ) (lift 1 0 t) = lift 1 0 (inst σ t) :=
  (instantiate_underBinder σ _ 0).trans (instantiate_lift σ t 1 0 0 (Nat.le_refl 0))

theorem inst_subst0 (σ : Nat → Term) (a B : Term) :
    inst σ (subst0 a B) = subst0 (inst σ a) (inst (underBinder σ) B) :=
  (instantiate_subst0 σ 0 a B).trans (congrArg _ (instantiate_underBinder σ B 0).symm)

/-- To put a term for the first variable is an instantiation. -/
theorem subst0_eq_inst (a B : Term) : subst0 a B = inst (consAssignment a .var) B :=
  (congrArg (subst0 a) (instantiate_self B 1).symm).trans (subst0_instantiate a .var B)

theorem inst_consAssignment (σ : Nat → Term) (a B : Term) :
    inst (consAssignment a σ) B = subst0 a (inst (underBinder σ) B) :=
  (subst0_instantiate a σ B).symm.trans (congrArg _ (instantiate_underBinder σ B 0).symm)

theorem inst_self (t : Term) : inst .var t = t := instantiate_self t 0

/-- An assignment that undoes another one undoes it at every term. -/
theorem inst_undone {σ κ : Nat → Term} (undone : ∀ i, inst κ (σ i) = .var i) (t : Term) : inst κ (inst σ t) = t :=
  (inst_inst κ σ t).trans ((congrArg (inst · t) (funext undone)).trans (inst_self t))

theorem undone_underBinder {σ κ : Nat → Term} (undone : ∀ i, inst κ (σ i) = .var i) :
    ∀ i, inst (underBinder κ) (underBinder σ i) = .var i
  | 0 => inst_var _ 0
  | i + 1 => (inst_underBinder_lift κ (σ i)).trans (congrArg (lift 1 0) (undone i))

/-! ### Variables for variables -/

/-- Whether an assignment puts variables for variables. -/
def Renames (σ : Nat → Term) : Prop := ∀ i, ∃ j, σ i = .var j

theorem renames_raised : Renames raised := fun i => ⟨i + 1, rfl⟩

theorem Renames.underBinder {σ : Nat → Term} (renames : Renames σ) : Renames (underBinder σ)
  | 0 => ⟨0, rfl⟩
  | i + 1 => by
      obtain ⟨j, same⟩ := renames i
      exact ⟨j + 1, congrArg (lift 1 0) same⟩

namespace Renames
variable {σ : Nat → Term} (renames : Renames σ) {t : Term}
include renames

/-- What a renamed term is, the term was before. -/
theorem srt_of {s : Srt} (same : Term.srt s = inst σ t) : t = .srt s := by
  cases t with
  | var i =>
      obtain ⟨j, h⟩ := renames i
      rw [inst_var, h] at same
      cases same
  | srt _ => exact same.symm
  | con _ | pi _ _ | lam _ _ | app _ _ => cases same

theorem con_of {c : String} (same : Term.con c = inst σ t) : t = .con c := by
  cases t with
  | var i =>
      obtain ⟨j, h⟩ := renames i
      rw [inst_var, h] at same
      cases same
  | con _ => exact same.symm
  | srt _ | pi _ _ | lam _ _ | app _ _ => cases same

omit renames in
theorem var_of {j : Nat} (same : Term.var j = inst σ t) : ∃ i, t = .var i ∧ σ i = .var j := by
  cases t with
  | var i => exact ⟨i, rfl, ((inst_var σ i).symm.trans same.symm)⟩
  | srt _ | con _ | pi _ _ | lam _ _ | app _ _ => cases same

theorem pi_of {A B : Term} (same : Term.pi A B = inst σ t) :
    ∃ A' B', t = .pi A' B' ∧ inst σ A' = A ∧ inst (Dedukti.underBinder σ) B' = B := by
  cases t with
  | var i =>
      obtain ⟨j, h⟩ := renames i
      rw [inst_var, h] at same
      cases same
  | pi A' B' =>
      rw [inst_pi] at same
      cases same
      exact ⟨A', B', rfl, rfl, rfl⟩
  | srt _ | con _ | lam _ _ | app _ _ => cases same

theorem lam_of {A b : Term} (same : Term.lam A b = inst σ t) :
    ∃ A' b', t = .lam A' b' ∧ inst σ A' = A ∧ inst (Dedukti.underBinder σ) b' = b := by
  cases t with
  | var i =>
      obtain ⟨j, h⟩ := renames i
      rw [inst_var, h] at same
      cases same
  | lam A' b' =>
      rw [inst_lam] at same
      cases same
      exact ⟨A', b', rfl, rfl, rfl⟩
  | srt _ | con _ | pi _ _ | app _ _ => cases same

theorem app_of {f a : Term} (same : Term.app f a = inst σ t) :
    ∃ f' a', t = .app f' a' ∧ inst σ f' = f ∧ inst σ a' = a := by
  cases t with
  | var i =>
      obtain ⟨j, h⟩ := renames i
      rw [inst_var, h] at same
      cases same
  | app f' a' =>
      cases same
      exact ⟨f', a', rfl, rfl, rfl⟩
  | srt _ | con _ | pi _ _ | lam _ _ => cases same
end Renames

/-! ## Contexts -/

theorem ctxLookup_zero (A : Term) (Δ : Ctx) : ctxLookup (A :: Δ) 0 = some (lift 1 0 A) := rfl

theorem ctxLookup_succ (A : Term) (Δ : Ctx) (i : Nat) :
    ctxLookup (A :: Δ) (i + 1) = (ctxLookup Δ i).map (lift 1 0) := by
  rw [ctxLookup_eq_getElem?, ctxLookup_eq_getElem?, List.getElem?_cons_succ, Option.map_map]
  congr 1
  funext B
  rw [Function.comp_apply, lift_lift_same, Nat.add_comm 1]

/-- The assignment that exchanges the first two variables. -/
def exchanged : Nat → Term
  | 0 => .var 1
  | 1 => .var 0
  | i + 2 => .var (i + 2)

/-- **The variables of a context are renamed**: a new variable comes first, or the first two change places where the
type of the first one does not mention the second one, or this happens behind further variables. -/
inductive Moved : (Nat → Term) → Ctx → Ctx → Prop where
  | insert (D : Term) (Δ : Ctx) : Moved raised Δ (D :: Δ)
  | exchange (D E : Term) (Δ : Ctx) : Moved exchanged (lift 1 0 E :: D :: Δ) (lift 1 0 D :: E :: Δ)
  | under {σ : Nat → Term} {Δ Δ' : Ctx} (A : Term) :
      Moved σ Δ Δ' → Moved (underBinder σ) (A :: Δ) (inst σ A :: Δ')

/-- **A variable is inserted into a context**, behind some of the variables. -/
inductive Inserted : (Nat → Term) → Ctx → Ctx → Prop where
  | here (D : Term) (Δ : Ctx) : Inserted raised Δ (D :: Δ)
  | under {σ : Nat → Term} {Δ Δ' : Ctx} (A : Term) :
      Inserted σ Δ Δ' → Inserted (underBinder σ) (A :: Δ) (inst σ A :: Δ')

theorem Inserted.moved {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') : Moved σ Δ Δ' := by
  induction inserted with
  | here D Δ => exact .insert D Δ
  | under A _ ih => exact .under A ih

/-- Variables behind both contexts change nothing. -/
theorem Moved.append {σ : Nat → Term} {Δ Δ' : Ctx} (moved : Moved σ Δ Δ') (back : Ctx) :
    Moved σ (Δ ++ back) (Δ' ++ back) := by
  induction moved with
  | insert D Δ => exact .insert D (Δ ++ back)
  | exchange D E Δ => exact .exchange D E (Δ ++ back)
  | under A _ ih => exact .under A ih

theorem Inserted.append {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') (back : Ctx) :
    Inserted σ (Δ ++ back) (Δ' ++ back) := by
  induction inserted with
  | here D Δ => exact .here D (Δ ++ back)
  | under A _ ih => exact .under A ih

theorem inst_exchanged_lift (t : Term) : inst exchanged (lift 1 0 (lift 1 0 t)) = lift 1 0 (lift 1 0 t) := by
  rw [← inst_raised (lift 1 0 t), ← inst_raised t, inst_inst, inst_inst, inst_inst]
  rfl

/-- **A variable of the first context is a variable of the second one, with the same type.** -/
theorem Moved.lookup {σ : Nat → Term} {Δ Δ' : Ctx} (moved : Moved σ Δ Δ') :
    ∀ i, ∃ j, σ i = .var j ∧ ctxLookup Δ' j = (ctxLookup Δ i).map (inst σ) := by
  induction moved with
  | insert D Δ =>
      intro i
      refine ⟨i + 1, rfl, ?_⟩
      rw [ctxLookup_succ]
      exact congrArg (Option.map · _) (funext fun A => (inst_raised A).symm)
  | exchange D E Δ =>
      intro i
      match i with
      | 0 =>
          refine ⟨1, rfl, ?_⟩
          rw [ctxLookup_succ, ctxLookup_zero, ctxLookup_zero, Option.map_some, Option.map_some, inst_exchanged_lift]
      | 1 =>
          refine ⟨0, rfl, ?_⟩
          rw [ctxLookup_succ, ctxLookup_zero, ctxLookup_zero, Option.map_some, Option.map_some, inst_exchanged_lift]
      | i + 2 =>
          refine ⟨i + 2, rfl, ?_⟩
          rw [ctxLookup_succ, ctxLookup_succ, ctxLookup_succ, ctxLookup_succ, Option.map_map, Option.map_map]
          exact congrArg (Option.map · _) (funext fun A => (inst_exchanged_lift A).symm)
  | @under σ Δ Δ' A _ ih =>
      intro i
      match i with
      | 0 =>
          refine ⟨0, rfl, ?_⟩
          rw [ctxLookup_zero, ctxLookup_zero, Option.map_some, inst_underBinder_lift]
      | i + 1 =>
          obtain ⟨j, same, found⟩ := ih i
          refine ⟨j + 1, congrArg (lift 1 0) same, ?_⟩
          rw [ctxLookup_succ, ctxLookup_succ, found, Option.map_map, Option.map_map]
          exact congrArg (Option.map · _) (funext fun A => (inst_underBinder_lift σ A).symm)

theorem Inserted.renames {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') : Renames σ := fun i =>
  have ⟨j, same, _⟩ := inserted.moved.lookup i
  ⟨j, same⟩

/-- **An insertion can be undone.** -/
theorem Inserted.undone {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ') :
    ∃ κ : Nat → Term, ∀ i, inst κ (σ i) = .var i := by
  induction inserted with
  | here D Δ => exact ⟨consAssignment (.srt .type) .var, fun i => inst_var _ (i + 1)⟩
  | under A _ ih =>
      obtain ⟨κ, undone⟩ := ih
      exact ⟨underBinder κ, undone_underBinder undone⟩

/-- What is convertible after an insertion was convertible before. -/
theorem Conv.of_inserted (closed : theory.ClosedBodies) {σ : Nat → Term} {Δ Δ' : Ctx} (inserted : Inserted σ Δ Δ')
    {a b : Term} (same : Conv theory (inst σ a) (inst σ b)) : Conv theory a b := by
  obtain ⟨κ, undone⟩ := inserted.undone
  have back := same.instantiate closed κ 0
  rwa [← inst, ← inst, inst_undone undone, inst_undone undone] at back

/-! ## Typing up to conversion -/

/-- **Typing up to conversion**: the inferences of the λΠ-calculus modulo a theory, without the questions whether a new
type is a type. -/
inductive HasTypeUpTo (theory : Theory) : Ctx → Term → Term → Prop where
  | type {Δ : Ctx} : HasTypeUpTo theory Δ (.srt .type) (.srt .kind)
  | var {Δ : Ctx} {i : Nat} {A : Term} : ctxLookup Δ i = some A → HasTypeUpTo theory Δ (.var i) A
  | con {Δ : Ctx} {c : String} {A : Term} : theory.constType c = some A → HasTypeUpTo theory Δ (.con c) A
  | pi {Δ : Ctx} {A B : Term} {s : Srt} : HasTypeUpTo theory Δ A (.srt .type) →
      HasTypeUpTo theory (A :: Δ) B (.srt s) → HasTypeUpTo theory Δ (.pi A B) (.srt s)
  | lam {Δ : Ctx} {A t B : Term} : HasTypeUpTo theory Δ A (.srt .type) → HasTypeUpTo theory (A :: Δ) t B →
      HasTypeUpTo theory Δ (.lam A t) (.pi A B)
  | app {Δ : Ctx} {f a A B : Term} : HasTypeUpTo theory Δ f (.pi A B) → HasTypeUpTo theory Δ a A →
      HasTypeUpTo theory Δ (.app f a) (subst0 a B)
  | conv {Δ : Ctx} {t A B : Term} : HasTypeUpTo theory Δ t A → Conv theory A B → HasTypeUpTo theory Δ t B

/-- The two product rules of the λΠ-calculus: a product of a type and something of the sort `s` has the sort `s`. -/
theorem standardLF_product {domain codomain result : Srt}
    (rule : (⟨domain, codomain, result⟩ : ProductRule) ∈ LFProfile.standardLF.products) :
    domain = .type ∧ codomain = result := by
  rcases List.mem_cons.mp rule with same | mem
  · cases same
    exact ⟨rfl, rfl⟩
  · cases List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩

/-- **What has a type has it up to conversion.** -/
theorem HasType.upTo {Δ : Ctx} {t A : Term} (typed : HasType LFProfile.standardLF theory Δ t A) :
    HasTypeUpTo theory Δ t A := by
  induction typed with
  | @sort _ source target sorted =>
      cases source with
      | type =>
          cases sorted
          exact .type
      | kind => cases sorted
  | var found => exact .var found
  | con found => exact .con found
  | pi _ _ rule iA iB =>
      obtain ⟨rfl, rfl⟩ := standardLF_product rule
      exact .pi iA iB
  | lam _ _ rule _ iA _ ib =>
      obtain ⟨rfl, -⟩ := standardLF_product rule
      exact .lam iA ib
  | app _ _ iF ia => exact .app iF ia
  | conv _ same _ it _ => exact .conv it same

/-- Two products are convertible only if their parts are. -/
def Theory.InjectiveProducts (theory : Theory) : Prop :=
  ∀ {A A' B B' : Term}, Conv theory (.pi A B) (.pi A' B') → Conv theory A A' ∧ Conv theory B B'

theorem Theory.injectiveProducts (confluent : Mettapedia.Logic.Relation.Confluent (Step theory))
    (headed : theory.Headed) : theory.InjectiveProducts := fun same => same.pi_injective confluent headed

namespace HasTypeUpTo
variable {Δ : Ctx} {T : Term}

/-! ### Generation -/

theorem srt_inv {s : Srt} (typed : HasTypeUpTo theory Δ (.srt s) T) : s = .type ∧ Conv theory (.srt .kind) T := by
  generalize same : Term.srt s = t at typed
  induction typed with
  | type =>
      cases same
      exact ⟨rfl, .refl _⟩
  | conv _ next ih => exact ⟨(ih same).1, .trans _ _ _ (ih same).2 next⟩
  | _ => cases same

theorem var_inv {i : Nat} (typed : HasTypeUpTo theory Δ (.var i) T) :
    ∃ A, ctxLookup Δ i = some A ∧ Conv theory A T := by
  generalize same : Term.var i = t at typed
  induction typed with
  | var found =>
      cases same
      exact ⟨_, found, .refl _⟩
  | conv _ next ih =>
      obtain ⟨A, found, first⟩ := ih same
      exact ⟨A, found, .trans _ _ _ first next⟩
  | _ => cases same

theorem con_inv {c : String} (typed : HasTypeUpTo theory Δ (.con c) T) :
    ∃ A, theory.constType c = some A ∧ Conv theory A T := by
  generalize same : Term.con c = t at typed
  induction typed with
  | con found =>
      cases same
      exact ⟨_, found, .refl _⟩
  | conv _ next ih =>
      obtain ⟨A, found, first⟩ := ih same
      exact ⟨A, found, .trans _ _ _ first next⟩
  | _ => cases same

theorem pi_inv {A B : Term} (typed : HasTypeUpTo theory Δ (.pi A B) T) :
    ∃ s, HasTypeUpTo theory Δ A (.srt .type) ∧ HasTypeUpTo theory (A :: Δ) B (.srt s) ∧ Conv theory (.srt s) T := by
  generalize same : Term.pi A B = t at typed
  induction typed with
  | pi hA hB _ _ =>
      cases same
      exact ⟨_, hA, hB, .refl _⟩
  | conv _ next ih =>
      obtain ⟨s, hA, hB, first⟩ := ih same
      exact ⟨s, hA, hB, .trans _ _ _ first next⟩
  | _ => cases same

theorem lam_inv {A t : Term} (typed : HasTypeUpTo theory Δ (.lam A t) T) :
    ∃ B, HasTypeUpTo theory Δ A (.srt .type) ∧ HasTypeUpTo theory (A :: Δ) t B ∧ Conv theory (.pi A B) T := by
  generalize same : Term.lam A t = u at typed
  induction typed with
  | lam hA ht _ _ =>
      cases same
      exact ⟨_, hA, ht, .refl _⟩
  | conv _ next ih =>
      obtain ⟨B, hA, ht, first⟩ := ih same
      exact ⟨B, hA, ht, .trans _ _ _ first next⟩
  | _ => cases same

theorem app_inv {f a : Term} (typed : HasTypeUpTo theory Δ (.app f a) T) :
    ∃ A B, HasTypeUpTo theory Δ f (.pi A B) ∧ HasTypeUpTo theory Δ a A ∧ Conv theory (subst0 a B) T := by
  generalize same : Term.app f a = t at typed
  induction typed with
  | app hf ha _ _ =>
      cases same
      exact ⟨_, _, hf, ha, .refl _⟩
  | conv _ next ih =>
      obtain ⟨A, B, hf, ha, first⟩ := ih same
      exact ⟨A, B, hf, ha, .trans _ _ _ first next⟩
  | _ => cases same

/-! ### Renamed variables -/

variable (bodies : theory.ClosedBodies) (types : theory.ClosedTypes)

section
include bodies types

/-- **Variables can be renamed.** -/
theorem rename {t A : Term} (typed : HasTypeUpTo theory Δ t A) :
    ∀ {σ : Nat → Term} {Δ' : Ctx}, Moved σ Δ Δ' → HasTypeUpTo theory Δ' (inst σ t) (inst σ A) := by
  induction typed with
  | type => exact fun _ => .type
  | @var _ i _ found =>
      intro σ Δ' moved
      obtain ⟨j, same, there⟩ := moved.lookup i
      rw [inst_var, same]
      exact .var (there.trans (congrArg _ found))
  | con found =>
      intro σ Δ' _
      rw [(types _ _ found).inst]
      exact .con found
  | pi _ _ iA iB =>
      intro σ Δ' moved
      rw [inst_pi]
      exact .pi (iA moved) (iB (moved.under _))
  | lam _ _ iA it =>
      intro σ Δ' moved
      rw [inst_lam, inst_pi]
      exact .lam (iA moved) (it (moved.under _))
  | app _ _ iF ia =>
      intro σ Δ' moved
      rw [inst_subst0]
      have function := iF moved
      rw [inst_pi] at function
      exact .app function (ia moved)
  | conv _ same it =>
      intro σ Δ' moved
      exact .conv (it moved) (same.instantiate bodies σ 0)
end

/-! ### One type -/

variable (products : theory.InjectiveProducts)

section
include bodies products

/-- **A term has one type**, up to conversion. -/
theorem unique {t : Term} : ∀ {Δ : Ctx} {T T' : Term}, HasTypeUpTo theory Δ t T → HasTypeUpTo theory Δ t T' →
    Conv theory T T' := by
  induction t with
  | srt s => exact fun first second => .trans _ _ _ (.symm _ _ first.srt_inv.2) second.srt_inv.2
  | var i =>
      intro Δ T T' first second
      obtain ⟨A, found, one⟩ := first.var_inv
      obtain ⟨A', found', two⟩ := second.var_inv
      obtain rfl := Option.some.inj (found.symm.trans found')
      exact .trans _ _ _ (.symm _ _ one) two
  | con c =>
      intro Δ T T' first second
      obtain ⟨A, found, one⟩ := first.con_inv
      obtain ⟨A', found', two⟩ := second.con_inv
      obtain rfl := Option.some.inj (found.symm.trans found')
      exact .trans _ _ _ (.symm _ _ one) two
  | pi A B _ iB =>
      intro Δ T T' first second
      obtain ⟨_, _, hB, one⟩ := first.pi_inv
      obtain ⟨_, _, hB', two⟩ := second.pi_inv
      exact .trans _ _ _ (.symm _ _ one) (.trans _ _ _ (iB hB hB') two)
  | lam A t _ it =>
      intro Δ T T' first second
      obtain ⟨_, _, ht, one⟩ := first.lam_inv
      obtain ⟨_, _, ht', two⟩ := second.lam_inv
      exact .trans _ _ _ (.symm _ _ one) (.trans _ _ _ (Conv.pi (.refl _) (it ht ht')) two)
  | app f a iF _ =>
      intro Δ T T' first second
      obtain ⟨_, _, hf, _, one⟩ := first.app_inv
      obtain ⟨_, _, hf', _, two⟩ := second.app_inv
      exact .trans _ _ _ (.symm _ _ one) (.trans _ _ _ ((products (iF hf hf')).2.subst bodies 0 a) two)
end

/-! ### A variable that does not occur -/

section
include bodies types products

/-- **A variable that does not occur can be left out**: a term that has a type after the insertion had one before, and
the types agree. -/
theorem strengthen {Δ' : Ctx} {u T' : Term} (typed : HasTypeUpTo theory Δ' u T') :
    ∀ {σ : Nat → Term} {Δ : Ctx} {t : Term}, Inserted σ Δ Δ' → u = inst σ t →
      ∃ T, HasTypeUpTo theory Δ t T ∧ Conv theory (inst σ T) T' := by
  induction typed with
  | type =>
      intro σ Δ t inserted same
      obtain rfl := inserted.renames.srt_of same
      exact ⟨_, .type, .refl _⟩
  | @var _ j _ found =>
      intro σ Δ t inserted same
      obtain ⟨i, rfl, here⟩ := Renames.var_of same
      obtain ⟨j', there, looked⟩ := inserted.moved.lookup i
      obtain rfl : j' = j := Term.var.inj (there.symm.trans here)
      rw [found] at looked
      obtain ⟨T, before, rfl⟩ := Option.map_eq_some_iff.mp looked.symm
      exact ⟨T, .var before, .refl _⟩
  | con found =>
      intro σ Δ t inserted same
      obtain rfl := inserted.renames.con_of same
      exact ⟨_, .con found, .of_eq ((types _ _ found).inst σ)⟩
  | @pi _ A B s _ _ iA iB =>
      intro σ Δ t inserted same
      obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := inserted.renames.pi_of same
      obtain ⟨S, hA, sortA⟩ := iA inserted rfl
      obtain ⟨S', hB, sortB⟩ := iB (inserted.under A₀) rfl
      exact ⟨.srt s, .pi (hA.conv (Conv.of_inserted bodies (b := .srt .type) inserted sortA))
        (hB.conv (Conv.of_inserted bodies (b := .srt s) (inserted.under A₀) sortB)), .refl _⟩
  | @lam _ A t B _ _ iA it =>
      intro σ Δ u inserted same
      obtain ⟨A₀, t₀, rfl, rfl, rfl⟩ := inserted.renames.lam_of same
      obtain ⟨S, hA, sortA⟩ := iA inserted rfl
      obtain ⟨B₀, ht, typeB⟩ := it (inserted.under A₀) rfl
      refine ⟨.pi A₀ B₀, .lam (hA.conv (Conv.of_inserted bodies (b := .srt .type) inserted sortA)) ht, ?_⟩
      rw [inst_pi]
      exact Conv.pi (.refl _) typeB
  | @app _ f a A B _ _ iF ia =>
      intro σ Δ u inserted same
      obtain ⟨f₀, a₀, rfl, rfl, rfl⟩ := inserted.renames.app_of same
      obtain ⟨F, hf, typeF⟩ := iF inserted rfl
      obtain ⟨A₀, ha, typeA⟩ := ia inserted rfl
      obtain ⟨κ, undone⟩ := inserted.undone
      have back := typeF.instantiate bodies κ 0
      rw [← inst, ← inst, inst_undone undone, inst_pi] at back
      have forth := back.instantiate bodies σ 0
      rw [← inst, ← inst, inst_pi] at forth
      obtain ⟨domains, codomains⟩ := products (.trans _ _ _ (.symm _ _ forth) typeF)
      refine ⟨subst0 a₀ (inst (underBinder κ) B), .app (hf.conv back)
        (ha.conv (Conv.of_inserted bodies inserted (.trans _ _ _ typeA (.symm _ _ domains)))), ?_⟩
      rw [inst_subst0]
      exact codomains.subst bodies 0 _
  | conv _ next it =>
      intro σ Δ t inserted same
      obtain ⟨T, before, first⟩ := it inserted same
      exact ⟨T, before, .trans _ _ _ first next⟩

/-- So a variable that does not occur in a term and in its type can be left out. -/
theorem of_inserted {Δ' : Ctx} {σ : Nat → Term} {t A : Term} (inserted : Inserted σ Δ Δ')
    (typed : HasTypeUpTo theory Δ' (inst σ t) (inst σ A)) : HasTypeUpTo theory Δ t A := by
  obtain ⟨T, before, same⟩ := typed.strengthen bodies types products inserted rfl
  exact before.conv (same.of_inserted bodies inserted)

/-- **A term whose application to a new variable has a type has a product as its type.** -/
theorem of_applied {D f A : Term} (typed : HasTypeUpTo theory (D :: Δ) (.app (lift 1 0 f) (.var 0)) A) :
    HasTypeUpTo theory Δ f (.pi D A) := by
  obtain ⟨A₁, B₁, function, argument, result⟩ := typed.app_inv
  obtain ⟨T, before, same⟩ := function.strengthen bodies types products (.here D Δ) (inst_raised f).symm
  obtain ⟨_, found, domain⟩ := argument.var_inv
  cases found
  have undone : ∀ i, inst (consAssignment (.srt .type) .var) (raised i) = .var i := fun i => inst_var _ (i + 1)
  have back := same.instantiate bodies (consAssignment (.srt .type) .var) 0
  rw [← inst, ← inst, inst_undone undone, inst_pi] at back
  have forth := back.instantiate bodies raised 0
  rw [← inst, ← inst, inst_pi] at forth
  obtain ⟨domains, codomains⟩ := products (.trans _ _ _ (.symm _ _ forth) same)
  have first : Conv theory (inst (consAssignment (.srt .type) .var) A₁) D :=
    Conv.of_inserted bodies (.here D Δ) (.trans _ _ _ domains (.symm _ _ (inst_raised D ▸ domain)))
  have second := codomains.subst bodies 0 (.var 0)
  rw [inst_underBinder_raised] at second
  refine before.conv (.trans _ _ _ back (Conv.pi first (.trans _ _ _ (.trans _ _ _ ?_ second) result)))
  exact Conv.of_eq (subst0_var_lift _).symm
end
end HasTypeUpTo

end Mettapedia.GSLT.Dedukti
