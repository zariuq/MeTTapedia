module

public import Mettapedia.Logic.LP.TermEquality
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FirstOrderEq

/-! # The substitution-stable domain of a structural stored comparison
A partial value class classifies a literal when comparison can succeed.
No class means definite incomparability, not an unknown answer, a
wildcard or failure to construct an index key. All atoms can still be
stored. Only the use of this comparison as logical equality is regional. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartialTermComparison
open Mettapedia.Logic.LP
variable {σ : LPSignature.{0,0,0,0}} {K : Type}

def imageSig (σ : LPSignature.{0,0,0,0}) (K : Type) : LPSignature where
  vars := σ.vars
  constants := Option K
  functionSymbols := σ.functionSymbols
  functionArity := σ.functionArity
  relationSymbols := σ.relationSymbols
  relationArity := σ.relationArity

def image (key : σ.constants → Option K) : Term σ → Term (imageSig σ K)
  | .var x => .var x
  | .const c => .const (key c)
  | .app f args => .app f (fun i => image key (args i))

def Good (key : σ.constants → Option K) : Term σ → Prop
  | .var _ => True
  | .const c => (key c).isSome
  | .app _ args => ∀ i, Good key (args i)

/-- The literal comparator checks every corresponding port; two missing
classes never compare equal, even on the very same stored value. -/
inductive Rel (key : σ.constants → Option K) : Term σ → Term σ → Prop where
  | var (v : σ.vars) : Rel key (.var v) (.var v)
  | const {c d : σ.constants} {v : K} : key c = some v → key d = some v → Rel key (.const c) (.const d)
  | app {f : σ.functionSymbols} {a b : Fin (σ.functionArity f) → Term σ} :
    (∀ i, Rel key (a i) (b i)) → Rel key (.app f a) (.app f b)

theorem comparison_exact {key : σ.constants → Option K} (a b : Term σ) :
    Rel key a b ↔ Good key a ∧ image key a = image key b := by
  constructor
  · intro rel; induction rel with
    | var => exact ⟨trivial,rfl⟩
    | const h j => exact ⟨by simp [Good,h],by simp [image,h,j]⟩
    | app _ ih => exact ⟨fun i => (ih i).1,congrArg (Term.app _) (funext fun i => (ih i).2)⟩
  · induction a generalizing b with
    | var x =>
      cases b with
      | var y => rintro ⟨_,h⟩; obtain rfl : x = y := Term.var.inj (σ := imageSig σ K) h; exact .var _
      | const | app => rintro ⟨_,h⟩; cases h
    | const c =>
      cases b with
      | var | app => rintro ⟨_,bad⟩; cases bad
      | const d =>
        rintro ⟨ok,same⟩
        obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp ok
        exact .const h ((Term.const.inj same).symm.trans h)
    | app f args ih =>
      cases b with
      | var | const => rintro ⟨_,bad⟩; cases bad
      | app g bs =>
        rintro ⟨ok,same⟩
        obtain rfl : f = g := (Term.app.inj same).1
        exact .app fun i => ih i _ ⟨ok i,congrFun (eq_of_heq (Term.app.inj same).2) i⟩

theorem self_iff {key : σ.constants → Option K} (t : Term σ) :
    Rel key t t ↔ Good key t := by simp [comparison_exact]

theorem symmetric {key : σ.constants → Option K} {a b : Term σ} (h : Rel key a b) : Rel key b a := by
  induction h with
  | var => exact .var _
  | const l r => exact .const r l
  | app _ ih => exact .app ih

theorem transitive {key : σ.constants → Option K} {a b c : Term σ} (h : Rel key a b) (j : Rel key b c) :
    Rel key a c :=
  (comparison_exact ..).mpr ⟨((comparison_exact ..).mp h).1,
    ((comparison_exact ..).mp h).2.trans ((comparison_exact ..).mp j).2⟩

theorem image_subst (key : σ.constants → Option K) (θ : Subst σ) (t : Term σ) :
    image key (θ.applyTerm t) =
      Subst.applyTerm (σ := imageSig σ K) (fun x => image key (θ x)) (image key t) := by
  induction t with
  | var | const => rfl
  | app f args ih => exact congrArg (Term.app (σ := imageSig σ K) f) (funext ih)

variable [DecidableEq σ.vars]

theorem good_subst (key : σ.constants → Option K) (θ : Subst σ) (t : Term σ) :
    Good key (θ.applyTerm t) ↔ Good key t ∧ ∀ x ∈ t.freeVars, Good key (θ x) := by
  induction t with
  | var x => simp [Good,Term.freeVars,Subst.applyTerm]
  | const c => simp [Good,Term.freeVars,Subst.applyTerm]
  | app f args ih =>
    change (∀ i, Good key (θ.applyTerm (args i))) ↔ (∀ i, Good key (args i)) ∧ _
    simp only [ih,Term.freeVars,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · intro h; exact ⟨fun i => (h i).1,fun x ⟨i,m⟩ => (h i).2 x m⟩
    · rintro ⟨h,j⟩ i; exact ⟨h i,fun x m => j x ⟨i,m⟩⟩

/-- Under unrestricted substitution even the self-comparison of a variable
can stop succeeding. With an incomparable literal available, groundness
and comparable leaves are the exact unconditional domain. -/
theorem arbitrary_subst_iff (key : σ.constants → Option K) {bad : σ.constants} (miss : key bad = none)
    (t : Term σ) : (∀ θ : Subst σ, Rel key (θ.applyTerm t) (θ.applyTerm t)) ↔
      Good key t ∧ t.freeVars = ∅ := by
  simp only [self_iff,good_subst]
  constructor
  · intro h
    refine ⟨(h (Subst.id σ)).1,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x m
    have wrong := (h (fun _ => Term.const bad)).2 x m
    simp [Good,miss] at wrong
  · rintro ⟨h,closed⟩ θ
    simpa [closed] using h

/-- For a previously successful comparison the only way substitution can
invalidate it is to import an incomparable literal through a used variable. -/
theorem related_subst_iff {key : σ.constants → Option K} {a b : Term σ} (h : Rel key a b) (θ : Subst σ) :
    Rel key (θ.applyTerm a) (θ.applyTerm b) ↔ ∀ x ∈ a.freeVars, Good key (θ x) := by
  obtain ⟨ok,same⟩ := (comparison_exact ..).mp h
  rw [comparison_exact,good_subst,image_subst,image_subst,same]
  simp [ok]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartialTermComparison
