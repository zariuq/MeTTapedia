module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContainerExpressions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reconstructing binder occurrences in the arguments of a container

An exact family application is a reference to its surrounding binder.
Only the slots already in scope are candidates. A level change or a
change to a parameter forces a fresh reading of the expression.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace ContainerReader

open Mettapedia.Languages.Lean
open ContainerExpressions (Spells)
open AppliedFamily (field appAt)
open FieldIndices (Scope)
open ScopedConstructors (Owners liftOwners)
open MotiveTable (ArgsIn)
open RecursorViews (Views Related)
open FieldViews (OwnersAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {src : Scope B Γ} {base : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps : ArgsIn B Δ} {k j : Nat} {ns : Owners Γ}
    {e : Spec.Expr} {t : T B Γ expr} {θ : Views B Γ Δ}

def owner (d : InductDecl) (ns : Owners Γ) (k : Nat) (e : Spec.Expr) :=
  ns.zipIdx.find? fun p => e.eqB ((d.typeApp p.2 0 []).liftN k)

noncomputable section

def prefer (d : InductDecl) (ns : Owners Γ) (k : Nat) (e : Spec.Expr)
    (other : Option (T B Γ expr)) : Option (T B Γ expr) :=
  match owner d ns k e with
  | some (x,_) => some (.var x)
  | none => other

def read (d : InductDecl) (hidden : List Lean.Name) :
    {Γ : List (Ty H V)} → Scope B Γ → Owners Γ → Nat → Spec.Expr → Option (T B Γ expr)
  | _,src,ns,k,.app f a => prefer d ns k (.app f a) do
      return appAt noSorts (← read d hidden src ns k f) (← read d hidden src ns k a)
  | _,src,ns,k,.lam a b => do
      return Scope.lam (← read d hidden src ns k a)
        (← read d hidden src.push (liftOwners ns) (k+1) b)
  | _,src,ns,k,.forallE a b => do
      return field (← read d hidden src ns k a)
        (← read d hidden src.push (liftOwners ns) (k+1) b)
  | _,src,ns,k,.letE a u b => do
      return Scope.bind (← read d hidden src ns k a) (← read d hidden src ns k u)
        (← read d hidden src.push (liftOwners ns) (k+1) b)
  | _,src,ns,k,.proj c i a => do
      return Scope.project (src.recordAt c) i (← read d hidden src ns k a)
  | _,src,ns,k,e => prefer d ns k e (if e.mentions hidden then none else src.write e)

end

theorem selected {x : Var Γ expr} (hit : owner d ns k e = some (x,j)) :
    ns[j]? = some x ∧ e = (d.typeApp j 0 []).liftN k := by
  unfold owner at hit
  have same := List.find?_some hit
  exact ⟨List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit),
    Spec.Expr.eqB_iff.mp same⟩

theorem missing (noneHere : owner d ns k e = none) {x : Var Γ expr} (hit : ns[j]? = some x) :
    e ≠ (d.typeApp j 0 []).liftN k := by
  intro same
  exact List.find?_eq_none.mp noneHere (x,j)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hit) (Spec.Expr.eqB_iff.mpr same)

theorem picked {other : Option (T B Γ expr)} (ok : prefer d ns k e other = some t)
    (fallback : other = some t → Spells d hidden src ns k e t) :
    Spells d hidden src ns k e t := by
  rw [prefer] at ok
  split at ok
  · rename_i x j here
    cases ok
    obtain ⟨found,rfl⟩ := selected here
    exact .member found
  · exact fallback ok

theorem sound (ok : read d hidden src ns k e = some t) : Spells d hidden src ns k e t := by
  induction e generalizing Γ k with
  | bvar | const | sort | lit =>
    rw [read] at ok <;> try (intros; contradiction)
    apply picked ok
    split
    · intro same; contradiction
    · rename_i free
      exact fun got => .outside (Bool.eq_false_iff.mpr free) got
  | app f a ihf iha =>
    rw [read] at ok
    apply picked ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
    rintro ⟨_,one,_,two,rfl⟩
    exact .app (ihf one) (iha two)
  | lam a b iha ihb | forallE a b iha ihb =>
    rw [read] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,one,_,two,rfl⟩ := ok
    first | exact .lam (iha one) (ihb two) | exact .pi (iha one) (ihb two)
  | letE a u b iha ihu ihb =>
    rw [read] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,one,_,two,_,three,rfl⟩ := ok
    exact .letE (iha one) (ihu two) (ihb three)
  | proj c i a ih =>
    rw [read] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,one,rfl⟩ := ok
    exact .proj (ih one)


theorem picked_iff {other : Option (T B Γ expr)} :
    (prefer d ns k e other).isSome =
      ((owner d ns k e).isSome || other.isSome) := by
  rw [prefer]
  split <;> simp_all

theorem literal (free : e.mentions hidden = false) (seen : src.write e = some t) :
    (read d hidden src ns k e).isSome = true := by
  induction e generalizing Γ k with
  | bvar | const | sort | lit =>
    rw [read] <;> try (intros; contradiction)
    simp [picked_iff,free,seen]
  | app f a ihf iha =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at seen
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,one,_,two,_⟩ := seen
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp (ihf (ns := ns) (k := k) free.1 one)
    obtain ⟨w,right⟩ := Option.isSome_iff_exists.mp (iha (ns := ns) (k := k) free.2 two)
    rw [read,picked_iff,left,right]
    simp
  | lam a b iha ihb | forallE a b iha ihb =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at seen
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,one,_,two,_⟩ := seen
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp (iha (ns := ns) (k := k) free.1 one)
    obtain ⟨w,right⟩ := Option.isSome_iff_exists.mp
      (ihb (ns := liftOwners ns) (k := k+1) free.2 two)
    rw [read,left,right]
    rfl
  | letE a u b iha ihu ihb =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at seen
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,one,_,two,_,three,_⟩ := seen
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp (iha (ns := ns) (k := k) free.1.1 one)
    obtain ⟨w,value⟩ := Option.isSome_iff_exists.mp (ihu (ns := ns) (k := k) free.1.2 two)
    obtain ⟨y,right⟩ := Option.isSome_iff_exists.mp
      (ihb (ns := liftOwners ns) (k := k+1) free.2 three)
    rw [read,left,value,right]
    rfl
  | proj c i a ih =>
    rw [Scope.write] at seen
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,one,_⟩ := seen
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp (ih (ns := ns) (k := k) free one)
    rw [read,left]
    rfl

theorem headed (a : Spec.Expr) (args : List Spec.Expr)
    (start : (∃ n us, a = .const n us) ∨ ∃ f x, a = .app f x) :
    (∃ n us, Spec.Expr.appN a args = .const n us) ∨ ∃ f x, Spec.Expr.appN a args = .app f x := by
  induction args generalizing a with
  | nil => exact start
  | cons x xs ih => exact ih (.app a x) (.inr ⟨_,_,rfl⟩)

theorem form (d : InductDecl) (j k : Nat) :
    let a := (d.typeApp j 0 []).liftN k
    (∃ n us, a = .const n us) ∨ ∃ f x, a = .app f x := by
  dsimp only [InductDecl.typeApp]
  split <;> rw [Spec.Expr.liftN_appN] <;> exact headed _ _ (.inl ⟨_,_,rfl⟩)

theorem slot {x : Var Γ expr} (hit : ns[j]? = some x) :
    (read d hidden src ns k ((d.typeApp j 0 []).liftN k)).isSome = true := by
  have someOwner : (owner d ns k ((d.typeApp j 0 []).liftN k)).isSome = true := by
    cases h : owner d ns k ((d.typeApp j 0 []).liftN k) with
    | none => exact (missing h hit rfl).elim
    | some => rfl
  obtain (⟨n,us,eq⟩|⟨f,x,eq⟩) := form d j k
  · rw [eq] at someOwner ⊢
    rw [read] <;> try (intros; contradiction)
    rw [picked_iff,someOwner]; rfl
  · rw [eq] at someOwner ⊢
    rw [read,picked_iff,someOwner]; rfl

theorem exists_iff :
    (read d hidden src ns k e).isSome = true ↔ ∃ t, Spells d hidden src ns k e t := by
  constructor
  · intro ok
    obtain ⟨y,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,sound hit⟩
  rintro ⟨t,ok⟩
  induction ok with
  | outside free seen => exact literal free seen
  | member hit => exact slot hit
  | app _ _ ihf iha =>
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp ihf
    obtain ⟨w,right⟩ := Option.isSome_iff_exists.mp iha
    rw [read,picked_iff,left,right]
    simp
  | lam _ _ iha ihb | pi _ _ iha ihb =>
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp iha
    obtain ⟨w,right⟩ := Option.isSome_iff_exists.mp ihb
    rw [read,left,right]; rfl
  | letE _ _ _ iha ihu ihb =>
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp iha
    obtain ⟨w,value⟩ := Option.isSome_iff_exists.mp ihu
    obtain ⟨y,right⟩ := Option.isSome_iff_exists.mp ihb
    rw [read,left,value,right]; rfl
  | proj _ ih =>
    obtain ⟨v,left⟩ := Option.isSome_iff_exists.mp ih
    rw [read,left]; rfl


/-- Alternative spellings of a copied expression coincide after
opening, even when one occurrence was read using an earlier slot. -/
theorem agrees (rel : Related d hidden θ src base) (known : OwnersAt d θ base ps k ns)
    {other : T B Γ expr} (written : Spells d hidden src ns k e other)
    (chosen : read d hidden src ns k e = some t) : θ.read other = θ.read t :=
  Option.some.inj ((ContainerExpressions.image rel known written).symm.trans
    (ContainerExpressions.image rel known (sound chosen)))

noncomputable def many (d : InductDecl) (hidden : List Lean.Name) (src : Scope B Γ)
    (ns : Owners Γ) (k : Nat) : List Spec.Expr → Option (ArgsIn B Γ)
  | [] => some []
  | a::xs => do return (← read d hidden src ns k a) :: (← many d hidden src ns k xs)

theorem members {args : List Spec.Expr} {vs : ArgsIn B Γ}
    (found : many d hidden src ns k args = some vs) :
    List.Forall₂ (Spells d hidden src ns k) args vs := by
  induction args generalizing vs with
  | nil => cases found; exact .nil
  | cons a xs ih =>
    rw [many] at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
    obtain ⟨_,first,_,rest,rfl⟩ := found
    exact .cons (sound first) (ih rest)

theorem many_iff {args : List Spec.Expr} :
    (many d hidden src ns k args).isSome = true ↔
      ∀ e ∈ args, ∃ t, Spells d hidden src ns k e t := by
  induction args with
  | nil => simp [many]
  | cons e more ih =>
    rw [List.forall_mem_cons,← ih,← exists_iff,many]
    cases read d hidden src ns k e <;> cases many d hidden src ns k more <;> simp

theorem unbound (empty : ns = []) {n : Lean.Name} {us : List VLevel} (internal : n ∈ hidden) :
    read d hidden src ns k (.const n us) = none := by
  rw [read] <;> try (intros; contradiction)
  have mentioned : hidden.any (nameEqB · n) = true :=
    List.any_eq_true.mpr ⟨n,internal,nameEqB_iff.mpr rfl⟩
  simp [prefer,owner,empty,Spec.Expr.mentions,mentioned]

theorem other_level {n : Lean.Name} {us : List VLevel} (internal : n ∈ hidden)
    (wrong : ∀ i x, ns[i]? = some x → Spec.Expr.const n us ≠ (d.typeApp i 0 []).liftN k) :
    read d hidden src ns k (.const n us) = none := by
  have noneHere : owner d ns k (.const n us) = none := by
    cases found : owner d ns k (.const n us) with
    | none => rfl
    | some p =>
      obtain ⟨v,i⟩ := p
      have pick := selected found
      exact (wrong _ _ pick.1 pick.2).elim
  rw [read] <;> try (intros; contradiction)
  have mentioned : hidden.any (nameEqB · n) = true :=
    List.any_eq_true.mpr ⟨n,internal,nameEqB_iff.mpr rfl⟩
  simp [prefer,noneHere,Spec.Expr.mentions,mentioned]

end ContainerReader
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
