module

public import Mettapedia.GSLT.Compilation.Correctness.EqualTerms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Inferences
public import Mettapedia.OSLF.Syntax.OpenAssignmentChange

/-!
# Unknowns as variables

A line of the page has unknowns, each with arguments of its own, and an operation has arguments, each below binders of
its own. Both are lists of pairs: the sorts of the binders and the sort below them. This file abstracts over such a
list. `LamP` binds one variable for each member, a function when the member has binders; `AppP` applies to the terms
that are supplied for the members, each abstracted over its binders (`LamB`).

In a set of sequents with the core's inferences and those of equality, applying what was abstracted is supplying the
terms (`beta_all`), and a term with supplied terms for its unknowns is an instance of the one with variables for them
(`supplied`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open FamilyFormation (Equality EqualIn equation below forall_one forall_two act_equal)

variable {ks : List (Scheme H Constructor)} {V : Type} {B : Frame (Constructor.signature (Terms ks) V)}
  {Γ Δ : List (Ty H V)} {a b : Ty H V}

/-! ## The core's operations under substitution and in equations -/

section
variable (σ : Sub (Ops B) Γ Δ)

theorem bind_Ap (f : T B Γ (fn a b)) (x : T B Γ a) : bind σ (Ap f x) = Ap (bind σ f) (bind σ x) := by kernel_rfl

theorem bind_Lam (t : T B (a :: Γ) b) :
    bind σ (Lam t) = Lam (bind (S := Ops B) (Δ := a :: Δ) (liftSub σ [a]) t) := by kernel_rfl

theorem bind_Imp (p q : T B Γ prop) : bind σ (Imp p q) = Imp (bind σ p) (bind σ q) := by kernel_rfl

theorem bind_All (p : T B (a :: Γ) prop) :
    bind σ (All p) = All (bind (S := Ops B) (Δ := a :: Δ) (liftSub σ [a]) p) := by kernel_rfl

theorem weaken_Lam (c : Ty H V) (t : T B (a :: Γ) b) : weaken (S := Ops B) (t := c) (Lam t) =
    Lam (rename (S := Ops B) (Δ := a :: c :: Γ) (liftRen (fun _ v => .succ v) [a]) t) := by kernel_rfl
end

/-- A term put for the first variable, and terms for the others. -/
def put (x : T B Δ a) (σ : Sub (Ops B) Γ Δ) : Sub (Ops B) (a :: Γ) Δ
  | _, .zero => x
  | _, .succ v => σ _ v

theorem inst_lift (σ : Sub (Ops B) Γ Δ) (t : T B (a :: Γ) b) (x : T B Δ a) :
    inst (S := Ops B) (bind (S := Ops B) (Δ := a :: Δ) (liftSub σ [a]) t) x = bind (put x σ) t := by
  refine (bind_comp (S := Ops B) _ _ t).trans (congrArg (fun σ => bind (S := Ops B) σ t) ?_)
  funext s v
  cases v with
  | zero => rfl
  | succ v => exact inst_weaken (S := Ops B) _ x

theorem bind_inst (σ : Sub (Ops B) Γ Δ) (t : T B (a :: Γ) b) (x : T B Γ a) : bind σ (inst (S := Ops B) t x) =
    inst (S := Ops B) (bind (S := Ops B) (Δ := a :: Δ) (liftSub σ [a]) t) (bind σ x) := by
  refine Eq.trans ?_ (inst_lift σ t (bind σ x)).symm
  refine (bind_comp (S := Ops B) _ _ t).trans (congrArg (fun σ => bind (S := Ops B) σ t) ?_)
  funext s v
  cases v <;> rfl

theorem bind_weaken (σ : Sub (Ops B) Γ Δ) (c : Ty H V) (t : T B Γ b) :
    bind (S := Ops B) (Δ := c :: Δ) (liftSub σ [c]) (weaken (S := Ops B) (t := c) t) = weaken (bind σ t) := by
  exact (bind_rename (S := Ops B) _ _ t).trans (rename_bind (S := Ops B) σ _ t).symm

section
variable {D : Query Judged B → Prop}

theorem unweakened {hs : Facts Judged B Γ} {j : J B Γ} (h : D ⟨Γ, hs, j⟩) : D ⟨Γ, hs.map (·.weaken []), j⟩ :=
  (congrArg (fun hs => D ⟨Γ, hs, j⟩) (FamilyFormation.writtenHyps_eq hs)).mpr h

variable (equality : Equality (js := judgments) D)
include equality

theorem Ap_equal {hs : Facts Judged B Γ} {f f' : T B Γ (fn a b)} {x x' : T B Γ a}
    (h : D ⟨Γ, hs, equation (js := judgments) f f'⟩) (k : D ⟨Γ, hs, equation (js := judgments) x x'⟩) :
    D ⟨Γ, hs, equation (js := judgments) (Ap f x) (Ap f' x')⟩ :=
  equality.congr (.inl ⟨.declared ⟨.inl ⟨0, core_lt (by decide)⟩, sortsAt ["A", "B"] [a, b] rfl⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, unweakened k⟩)

theorem Lam_equal {hs : Facts Judged B Γ} {t t' : T B (a :: Γ) b}
    (h : D ⟨a :: Γ, below a hs, equation (js := judgments) t t'⟩) :
    D ⟨Γ, hs, equation (js := judgments) (Lam t) (Lam t')⟩ :=
  equality.congr (.inl ⟨.declared ⟨.inl ⟨1, core_lt (by decide)⟩, sortsAt ["A", "B"] [a, b] rfl⟩, rfl⟩)
    (kernel! forall_one.mpr h)

theorem EqualIn.ap {f f' : T B Γ (fn a b)} {x x' : T B Γ a} (h : EqualIn (js := judgments) D f f')
    (k : EqualIn (js := judgments) D x x') : EqualIn (js := judgments) D (Ap f x) (Ap f' x') := by
  intro Θ κ hs
  rw [bind_Ap, bind_Ap]
  exact Ap_equal equality (h Θ κ hs) (k Θ κ hs)
end

/-! ## Binders of one place -/

/-- The sort of functions from sorts `as`, the last of them first, to `b`. -/
def fnB : List (Ty H V) → Ty H V → Ty H V
  | [], b => b
  | a :: as, b => fnB as (fn a b)

/-- A term below binders, abstracted over them. -/
def LamB : (as : List (Ty H V)) → {Γ : List (Ty H V)} → {b : Ty H V} → T B (as ++ Γ) b → T B Γ (fnB as b)
  | [], _, _, t => t
  | _ :: as, _, _, t => LamB as (Lam t)

/-- A function applied to the variables of the binders. -/
def AppB : (as : List (Ty H V)) → {Γ : List (Ty H V)} → {b : Ty H V} → T B Γ (fnB as b) → T B (as ++ Γ) b
  | [], _, _, g => g
  | _ :: as, _, _, g => Ap (weaken (S := Ops B) (AppB as g)) (.var .zero)

theorem lift_cons (σ : Sub (Ops B) Γ Δ) (a : Ty H V) (as : List (Ty H V)) :
    liftSub (S := Ops B) (Γ := as ++ Γ) (Δ := as ++ Δ) (liftSub σ as) [a] = liftSub σ (a :: as) := by
  funext s v
  cases v <;> rfl

theorem bind_AppB (σ : Sub (Ops B) Γ Δ) : ∀ (as : List (Ty H V)) {b : Ty H V} (g : T B Γ (fnB as b)),
    bind (S := Ops B) (liftSub σ as) (AppB as g) = AppB as (bind σ g)
  | [], _, _ => rfl
  | a :: as, _, g => (bind_Ap (liftSub σ (a :: as)) (weaken (S := Ops B) (AppB as g)) (.var .zero)).trans
      (congrArg (Ap · (.var .zero)) ((congrArg (fun σ => bind (S := Ops B) σ (weaken (S := Ops B) (AppB as g)))
        (lift_cons σ a as).symm).trans ((bind_weaken (liftSub σ as) a (AppB as g)).trans
          (congrArg (weaken (S := Ops B)) (bind_AppB σ as g)))))

/-! ## Lists of members with binders -/

section
variable {A : Type} (f : A → List (Ty H V) × Ty H V)

/-- The sort of the variable for a member. -/
abbrev own (x : A) : Ty H V := fnB (f x).1 (f x).2

/-- The sort of functions from the members to `b`. -/
def funs : List A → Ty H V → Ty H V
  | [], b => b
  | x :: xs, b => fn (own f x) (funs xs b)

/-- A context with a variable for each member, the first one outermost. -/
def telescope : List A → List (Ty H V) → List (Ty H V)
  | [], Γ => Γ
  | x :: xs, Γ => telescope xs (own f x :: Γ)

/-- Abstraction over a variable for each member. -/
def LamP : (xs : List A) → {Γ : List (Ty H V)} → {b : Ty H V} → T B (telescope f xs Γ) b → T B Γ (funs f xs b)
  | [], _, _, t => t
  | _ :: xs, _, _, t => Lam (LamP xs t)

/-- Quantification over a variable for each member. -/
def AllP : (xs : List A) → {Γ : List (Ty H V)} → T B (telescope f xs Γ) prop → T B Γ prop
  | [], _, p => p
  | _ :: xs, _, p => All (AllP xs p)

variable (B) in
/-- A term for each member, below its binders. -/
abbrev Members (xs : List A) (Γ : List (Ty H V)) :=
  (i : Fin xs.length) → T B ((f (xs.get i)).1 ++ Γ) (f (xs.get i)).2

variable {f}

/-- Application to a term for each member. -/
def AppP : {xs : List A} → {Γ : List (Ty H V)} → {b : Ty H V} → T B Γ (funs f xs b) → Members B f xs Γ → T B Γ b
  | [], _, _, g, _ => g
  | x :: xs, _, _, g, θ => AppP (xs := xs) (Ap g (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩))) fun i => θ i.succ

variable (f) in
/-- A variable of the context, below those of the members. -/
def older : (xs : List A) → {Γ : List (Ty H V)} → {s : Ty H V} → Var Γ s → Var (telescope f xs Γ) s
  | [], _, _, v => v
  | _ :: xs, _, _, v => older xs (.succ v)

variable (f) in
/-- The variable of a member. -/
def member : (xs : List A) → (Γ : List (Ty H V)) → (i : Fin xs.length) → Var (telescope f xs Γ) (own f (xs.get i))
  | _ :: xs, _, ⟨0, _⟩ => older f xs .zero
  | x :: xs, Γ, ⟨i + 1, h⟩ => member xs (own f x :: Γ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Terms for the variables of the members, each abstracted over its binders, and for the others. -/
def assign : {xs : List A} → {Γ Δ : List (Ty H V)} → Sub (Ops B) Γ Δ → Members B f xs Δ →
    Sub (Ops B) (telescope f xs Γ) Δ
  | [], _, _, ρ, _ => ρ
  | x :: xs, _, _, ρ, θ =>
    assign (xs := xs) (put (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩)) ρ) fun i => θ i.succ

variable (B f) in
/-- The variables of the members as terms, each applied to the variables of its binders. -/
def memberTerms (xs : List A) (Γ : List (Ty H V)) : Members B f xs (telescope f xs Γ) :=
  fun i => AppB (f (xs.get i)).1 (.var (member f xs Γ i))

theorem assign_older : ∀ {xs : List A} {Γ Δ : List (Ty H V)} (ρ : Sub (Ops B) Γ Δ) (θ : Members B f xs Δ)
    {s : Ty H V} (v : Var Γ s), assign ρ θ s (older f xs v) = ρ s v
  | [], _, _, _, _, _, _ => rfl
  | x :: _, _, _, ρ, θ, _, v =>
    assign_older (put (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩)) ρ) (fun i => θ i.succ) (.succ v)

theorem assign_member : ∀ {xs : List A} {Γ Δ : List (Ty H V)} (ρ : Sub (Ops B) Γ Δ) (θ : Members B f xs Δ)
    (i : Fin xs.length), assign ρ θ _ (member f xs Γ i) = LamB (f (xs.get i)).1 (θ i)
  | x :: _, _, _, ρ, θ, ⟨0, _⟩ =>
    assign_older (put (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩)) ρ) (fun i => θ i.succ) .zero
  | x :: _, _, _, ρ, θ, ⟨i + 1, h⟩ => assign_member (put (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩)) ρ)
      (fun i => θ i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- **What the variables of the members become when terms are assigned to them.** -/
theorem bind_members {xs : List A} (ρ : Sub (Ops B) Γ Δ) (θ : Members B f xs Δ) (i : Fin xs.length) :
    bind (S := Ops B) (liftSub (assign ρ θ) (f (xs.get i)).1) (memberTerms B f xs Γ i) =
      AppB (f (xs.get i)).1 (LamB (f (xs.get i)).1 (θ i)) :=
  (bind_AppB (assign ρ θ) _ _).trans (congrArg (AppB _) (assign_member ρ θ i))
end

/-! ## Equations -/

section
variable {D : Query Judged B → Prop} (closed : Closed D) (equality : Equality (js := judgments) D)

/-- A redex equals its contractum, after every substitution. -/
theorem Closed.redex (closed : Closed D) (t : T B (a :: Γ) b) (x : T B Γ a) :
    EqualIn (js := judgments) D (Ap (Lam t) x) (inst (S := Ops B) t x) := by
  intro Θ κ hs
  rw [bind_Ap, bind_Lam, bind_inst]
  exact closed.beta hs _ _

include closed equality

/-- **A term below binders is what its abstraction gives for their variables.** -/
theorem AppB_LamB : ∀ (as : List (Ty H V)) {b : Ty H V} (t : T B (as ++ Γ) b),
    EqualIn (js := judgments) D (AppB as (LamB as t)) t
  | [], _, t => .refl equality t
  | a :: as, b, t => by
    refine .trans equality (EqualIn.ap equality ((AppB_LamB as (Lam t)).weaken a) (.refl equality _)) ?_
    rw [weaken_Lam]
    refine .trans equality (closed.redex _ _) ?_
    have same : inst (S := Ops B) (rename (S := Ops B) (Δ := a :: a :: (as ++ Γ)) (liftRen (fun _ v => .succ v) [a]) t)
        (.var .zero) = t := by
      refine (bind_rename (S := Ops B) _ _ t).trans (Eq.trans ?_ (bind_id (S := Ops B) t))
      refine congrArg (fun σ => bind (S := Ops B) σ t) ?_
      funext s v
      cases v <;> rfl
    exact (iff_of_eq (congrArg (fun u => EqualIn (js := judgments) D u t) same)).mpr (.refl equality t)

variable {A : Type} {f : A → List (Ty H V) × Ty H V}

omit closed in
theorem AppP_equal : ∀ {xs : List A} {b : Ty H V} {g g' : T B Γ (funs f xs b)} (θ : Members B f xs Γ),
    EqualIn (js := judgments) D g g' → EqualIn (js := judgments) D (AppP g θ) (AppP g' θ)
  | [], _, _, _, _, h => h
  | _ :: xs, _, _, _, θ, h =>
    AppP_equal (xs := xs) (fun i => θ i.succ) (EqualIn.ap equality h (.refl equality _))

/-- **Applying what was abstracted is putting the terms for the variables of the members.** -/
theorem beta_all : ∀ {xs : List A} {Γ : List (Ty H V)} {b : Ty H V} (ρ : Sub (Ops B) Γ Δ) (θ : Members B f xs Δ)
    (t : T B (telescope f xs Γ) b),
      EqualIn (js := judgments) D (AppP (bind ρ (LamP f xs t)) θ) (bind (assign ρ θ) t)
  | [], _, _, _, _, _ => .refl equality _
  | x :: xs, Γ, b, ρ, θ, t => by
    refine .trans equality (AppP_equal equality (xs := xs) (fun i => θ i.succ) ?_)
      (beta_all (xs := xs) (put (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩)) ρ) (fun i => θ i.succ) t)
    have opened := closed.redex (bind (S := Ops B) (Δ := own f x :: Δ) (liftSub ρ [own f x]) (LamP f xs t))
      (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩))
    rw [inst_lift] at opened
    exact (bind_Lam ρ (LamP f xs t)).symm ▸ opened

section
variable {xs : List A} (θ : Members B f xs Γ) {a : Ty H V}
  (t : Term (ContextualFamily.signature (Constructor.signature (Terms ks) V) fun i : Fin xs.length => f (xs.get i))
    [] a)

/-- **A term in which terms are supplied for the unknowns** equals the one with variables for them, after the terms are
put for these variables. -/
theorem put_supplied : EqualIn (js := judgments) D
    (bind (assign (fun _ v => .var v) θ) (OpenAssignment.act (memberTerms B f xs Γ) (unit B) (empty B) t))
    (OpenAssignment.act θ (unit B) (empty B) t) := by
  have same : bind (assign (fun _ v => .var v) θ) (OpenAssignment.act (memberTerms B f xs Γ) (unit B) (empty B) t) =
      OpenAssignment.act (fun i => AppB (f (xs.get i)).1 (LamB (f (xs.get i)).1 (θ i))) (unit B) (empty B) t := by
    refine (OpenAssignment.bind_act _ _ _ _ t).trans ?_
    refine Eq.trans ?_ ((OpenAssignment.act_push (assign (fun _ v => .var v) θ) (memberTerms B f xs Γ)
      (unit B) (empty B) t).symm.trans ?_)
    · exact congrArg₂ (fun ρ σ => OpenAssignment.act (memberTerms B f xs Γ) ρ σ t)
        (funext fun _ => funext fun v => (bind_id (S := Ops B) _).symm) (funext fun _ => funext fun v => nomatch v)
    · exact congrArg (fun a : Members B f xs Γ => OpenAssignment.act a (unit B) (empty B) t)
        (funext fun i => bind_members _ θ i)
  rw [same]
  exact act_equal equality (fun i => AppB_LamB closed equality _ (θ i)) _ _ t

/-- The same with an abstraction that is applied to the terms. -/
theorem supplied : EqualIn (js := judgments) D
    (AppP (LamP f xs (OpenAssignment.act (memberTerms B f xs Γ) (unit B) (empty B) t)) θ)
    (OpenAssignment.act θ (unit B) (empty B) t) := by
  have opened := beta_all closed equality (fun _ v => .var v) θ
    (OpenAssignment.act (memberTerms B f xs Γ) (unit B) (empty B) t)
  rw [bind_id] at opened
  exact .trans equality opened (put_supplied closed equality θ t)
end
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
