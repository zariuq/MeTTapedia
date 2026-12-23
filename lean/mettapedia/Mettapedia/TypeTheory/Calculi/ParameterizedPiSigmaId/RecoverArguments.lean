module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TelescopeAbstraction

/-!
# Recover arguments from an instance of a scoped result

The goal fixes the arguments mentioned in the result. The remaining
arguments comprise the complement. This section concerns syntactic
instantiation, not reconstruction modulo conversion or proof search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.RecoverArguments

variable {H : Type} {n m : Nat}

/-- Descend past a binder only when its new name does not escape. -/
def strip (t : Tm H (m+1)) : Option (Tm H m) :=
  substPartial (Fin.cases none (fun i => some (.var i))) t

theorem unused (t : Tm H m) : (0 : Fin (m+1)) ∉ (rename wk t).support := by
  intro used
  have two : subst (subst0 (.const `left)) (rename wk t) =
      subst (subst0 (.lam (.var 0))) (rename wk t) :=
    (inst0_rename_wk (.const `left) t).trans (inst0_rename_wk (.lam (.var 0)) t).symm
  have clash : (Tm.const `left : Tm H m) = .lam (.var 0) :=
    (subst_eq_iff_agree_freeVariables _ _ _).mp two 0 ((Tm.mem_support _ _).mp used)
  contradiction

theorem strip_rename (t : Tm H m) : strip (rename wk t) = some t := by
  unfold strip
  rw [substPartial_eq _ (environment := subst0 (.const `erase))]
  · exact congrArg some (inst0_rename_wk _ t)
  intro i
  refine Fin.cases (fun bad => absurd bad (unused t)) (fun _ _ => ?_) i
  simp [subst0]

/-- Read one slot from its first usable occurrence. Agreement of
repeated occurrences is checked when we assemble the substitution. -/
def seek : {n m : Nat} → Fin n → Tm H n → Tm H m → Option (Tm H m)
  | _,_,i,.var j,t => if i = j then some t else none
  | _,_,i,.pi a b,.pi c d | _,_,i,.sigma a b,.sigma c d =>
    seek i a c <|> (seek i.succ b d).bind strip
  | _,_,i,.lam a,.lam c => (seek i.succ a c).bind strip
  | _,_,i,.app a b,.app c d | _,_,i,.pair a b,.pair c d =>
    seek i a c <|> seek i b d
  | _,_,i,.id a b c,.id x y z => seek i a x <|> seek i b y <|> seek i c z
  | _,_,i,.refl a,.refl x | _,_,i,.fst a,.fst x | _,_,i,.snd a,.snd x => seek i a x
  | _,_,_,_,_ => none

theorem seek_instance (p : Tm H n) (σ : Sub H n m) (i : Fin n) :
    seek i p (subst σ p) = if i ∈ p.support then some (σ i) else none := by
  induction p generalizing m with
  | var j =>
    by_cases h : i = j <;> simp [subst,seek,Tm.support,h]
  | const _ | head _ => simp [seek,Tm.support]
  | pi a b ha hb | sigma a b ha hb =>
    simp only [subst,seek,ha,hb,Tm.support,Finset.mem_union,mem_outerSupport]
    by_cases h : i ∈ a.support <;> by_cases k : i.succ ∈ b.support <;>
      simp [h,k,liftSub,strip_rename]
  | lam b hb =>
    simp only [subst,seek,hb,Tm.support,mem_outerSupport]
    by_cases k : i.succ ∈ b.support <;> simp [k,liftSub,strip_rename]
  | app a b ha hb | pair a b ha hb =>
    simp only [subst,seek,ha,hb,Tm.support,Finset.mem_union]
    by_cases h : i ∈ a.support <;> by_cases k : i ∈ b.support <;> simp [h,k]
  | id a b c ha hb hc =>
    simp only [subst,seek,ha,hb,hc,Tm.support,Finset.mem_union]
    by_cases h : i ∈ a.support <;> by_cases k : i ∈ b.support <;> by_cases l : i ∈ c.support <;> simp [h,k,l]
  | refl a h | fst a h | snd a h =>
    by_cases k : i ∈ a.support <;> simp [subst,seek,h,Tm.support,k]

abbrev Extras (p : Tm H n) (m : Nat) :=
  {i : Fin n // i ∉ p.support} → Tm H m

def complement (p : Tm H n) (σ : Sub H n m) : Extras p m := fun i => σ i.val

def supplied (p : Tm H n) (t : Tm H m) (xs : Extras p m) (i : Fin n) : Option (Tm H m) :=
  if h : i ∉ p.support then some (xs ⟨i,h⟩) else seek i p t

theorem supplied_instance (p : Tm H n) (σ : Sub H n m) (i : Fin n) :
    supplied p (subst σ p) (complement p σ) i = some (σ i) := by
  by_cases h : i ∈ p.support <;> simp [supplied,complement,seek_instance,h]

section Decidable
variable [DecidableEq H]

def restore (p : Tm H n) (t : Tm H m) (xs : Extras p m) : Option (Sub H n m) :=
  if found : ∀ i, (supplied p t xs i).isSome then
    let σ := fun i => (supplied p t xs i).get (found i)
    if subst σ p = t then some σ else none
  else none

theorem restore_iff (p : Tm H n) (t : Tm H m) (xs : Extras p m) (σ : Sub H n m) :
    restore p t xs = some σ ↔ subst σ p = t ∧ complement p σ = xs := by
  constructor
  · intro yes
    unfold restore at yes
    split at yes
    · dsimp only at yes
      split at yes
      · rename_i h
        cases Option.some.inj yes
        refine ⟨h,?_⟩
        funext i
        simp [complement,supplied,i.property]
      · contradiction
    · contradiction
  · rintro ⟨rfl,rfl⟩
    have ready (i : Fin n) : (supplied p (subst σ p) (complement p σ) i).isSome := by
      rw [supplied_instance]; rfl
    have all : (fun i => (supplied p (subst σ p) (complement p σ) i).get (ready i)) = σ := by
      funext i
      exact Option.get_of_eq_some (ready i) (supplied_instance p σ i)
    rw [restore,dite_eq_left ready]
    dsimp only
    rw [all]
    simp

end Decidable

abbrev Instance (p : Tm H n) (m : Nat) := {t : Tm H m // ∃ σ, subst σ p = t}

def changeExtras (p : Tm H n) (σ : Sub H n m) (xs : Extras p m) : Sub H n m :=
  fun i => if h : i ∉ p.support then xs ⟨i,h⟩ else σ i

theorem keeps_result (p : Tm H n) (σ : Sub H n m) (xs : Extras p m) :
    subst (changeExtras p σ xs) p = subst σ p := by
  refine (subst_eq_iff_agree_freeVariables p _ _).mpr ?_
  intro i hi
  simp [changeExtras,hi]

theorem keeps_extras (p : Tm H n) (σ : Sub H n m) (xs : Extras p m) :
    complement p (changeExtras p σ xs) = xs := by
  funext i
  simp [complement,changeExtras,i.property]

variable [DecidableEq H]

theorem restore_domain (p : Tm H n) (t : Tm H m) (xs : Extras p m) :
    (restore p t xs).isSome ↔ ∃ σ, subst σ p = t := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨σ,((restore_iff p t xs σ).mp h).1⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨changeExtras p σ xs,(restore_iff _ _ _ _).mpr
      ⟨keeps_result p σ xs,keeps_extras p σ xs⟩⟩

/-- This inverse runs the matcher; it never chooses a preimage. -/
def join (p : Tm H n) (e : Instance p m × Extras p m) : Sub H n m :=
  (restore p e.1.val e.2).get ((restore_domain p _ _).mpr e.1.property)

def split (p : Tm H n) (m : Nat) : Sub H n m ≃ Instance p m × Extras p m where
  toFun σ := (⟨subst σ p,σ,rfl⟩,complement p σ)
  invFun := join p
  left_inv σ := Option.get_of_eq_some _ ((restore_iff _ _ _ _).mpr ⟨rfl,rfl⟩)
  right_inv e := by
    have read : restore p e.1.val e.2 = some (join p e) := (Option.some_get _).symm
    obtain ⟨s,t⟩ := (restore_iff _ _ _ _).mp read
    exact Prod.ext (Subtype.ext s) t

theorem natural {k : Nat} {p : Tm H n} {t : Tm H m} {xs : Extras p m}
    {σ : Sub H n m} (ok : restore p t xs = some σ) (τ : Sub H m k) :
    restore p (subst τ t) (fun i => subst τ (xs i)) = some (fun i => subst τ (σ i)) := by
  obtain ⟨rfl,rfl⟩ := (restore_iff _ _ _ _).mp ok
  exact (restore_iff _ _ _ _).mpr ⟨(subst_comp τ σ p).symm,rfl⟩

theorem binder_cannot_escape (xs : Extras (Tm.lam (.var 1) : Tm H 1) 0) :
    restore (.lam (.var 1)) (.lam (.var 0)) xs = none := by
  by_contra clash
  obtain ⟨σ,h⟩ := (restore_domain _ _ _).mp (Option.isSome_iff_ne_none.mpr clash)
  have impossible : rename wk (σ 0) = .var 0 := Tm.lam.inj h
  have fresh := unused (σ 0)
  rw [impossible] at fresh
  simp [Tm.freeVariables] at fresh

/-- Two distinct free variables fail to match one repeated slot.
A later substitution can identify them, so a failed match is local. -/
theorem disagreement (H : Type) [DecidableEq H] :
    let p : Tm H 1 := .pair (.var 0) (.var 0)
    let t : Tm H 2 := .pair (.var 0) (.var 1)
    let τ : Sub H 2 0 := fun _ => .const `x
    let x : Sub H 1 0 := fun _ => .const `x
    restore p t (fun _ => .var 0) = none ∧
      restore p (subst τ t) (complement p x) = some x := by
  intro p t τ x
  constructor
  · by_contra clash
    obtain ⟨σ,h⟩ := (restore_domain _ _ _).mp (Option.isSome_iff_ne_none.mpr clash)
    have both : (Tm.pair (σ 0) (σ 0)) = .pair (.var 0) (.var 1) := h
    obtain ⟨l,r⟩ := Tm.pair.inj both
    exact (by decide : (0 : Fin 2) ≠ 1) (Tm.var.inj (l.symm.trans r))
  · exact (restore_iff _ _ _ _).mpr ⟨rfl,rfl⟩

open TelescopeAbstraction

/-- The declarations are closed over all their arguments. Recovering
one call must apply these arguments in telescope order. -/
structure Spine (H : Type) where
  length : Nat
  context : Ctx H length
  result : Tm H length

def openSpine : {n : Nat} → Ctx H n → Tm H n → Spine H
  | _,Γ,.pi A B => openSpine (.snoc Γ A) B
  | n,Γ,B => ⟨n,Γ,B⟩

omit [DecidableEq H] in
theorem close_open (Γ : Ctx H n) (B : Tm H n) :
    let s := openSpine Γ B
    closeType s.context s.result = closeType Γ B := by
  induction B with
  | pi A B _ ih => exact ih (.snoc Γ A)
  | _ => rfl

theorem restored_typed {R : Rules H} {Γ : Ctx H m} {fn target : Tm H m}
    {B : Tm H 0} (f : HasType R Γ fn (liftClosed B)) :
    let s := openSpine .nil B
    ∀ (more : Extras s.result m) (σ : Sub H s.length m),
      restore s.result target more = some σ → CtxMor R s.context Γ σ →
      HasType R Γ (applyClosed s.context σ fn) target := by
  intro s more σ read typed
  have written : closeType s.context s.result = B := close_open .nil B
  rw [← written] at f
  rw [← ((restore_iff _ _ _ _).mp read).1]
  exact applyClosed_typed typed f

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.RecoverArguments
