module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveTelescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeShift
public import Mettapedia.Languages.Lean.Spec.RecursorProducts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The products of the motive and the major premise

The higher-order judgment is read at the two different return families
used by recursion. No position from the source expression is used as
an identity of a local variable.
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

namespace EveryProduct

open Elimination (under)
open AppliedFamily (field)
open FieldIndices (Scope)
open UnseenValues (sortAt)
open Mettapedia.Languages.Lean
open Spec.Expr (forallTel)
open Spec.RecursorProducts
open MotiveTelescope (ask Clear applied)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ}

noncomputable def answer (env : Scope B Γ) : Target → T B (expr :: Γ) expr
  | .universeOf u => under (sortAt noSorts (env.universeAt u))
  | .result => .var .zero

theorem after_index (endAt : Target) :
    reopenUnder expr (answer env endAt) = answer env.push endAt := by
  cases endAt with
  | result => rfl
  | universeOf u =>
    let t := sortAt noSorts (env.universeAt u)
    change reopenUnder expr (under t) = under (under t)
    simp only [reopenUnder,under,weaken,rename_comp]
    rfl

theorem body {p : Spec.Expr} {q : T B Γ expr} (written : env.write p = some q) (endAt : Target) :
    env.push.write (endAt.body p) = some (writtenUnderAt (applied q) (answer env endAt)) := by
  cases endAt with
  | result => exact ScopeShift.apply_fresh written
  | universeOf u =>
    rw [answer,under,writtenUnderAt_outer]
    rfl

theorem written_field {a t : Spec.Expr} {y : T B Γ expr} :
    env.write (.forallE a t) = some y ↔
      ∃ s r, env.write a = some s ∧ env.push.write t = some r ∧ y = field s r := by
  rw [Scope.write]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s,written,r,tail,e⟩
    cases e
    exact ⟨s,r,written,tail,rfl⟩
  · rintro ⟨s,r,written,tail,rfl⟩
    exact ⟨s,written,r,tail,rfl⟩

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

/-- Both directions use the actual two introductions of the source
judgment. Each new index is shared by the type and the motive. -/
theorem agrees (is : List Spec.Expr) {u : VLevel} (endAt : Target)
    {s q : Spec.Expr} {t a f : T B Γ expr}
    (telescope : env.write (forallTel is (.sort u)) = some t)
    (subject : env.write s = some a) (motive : env.write q = some f) (y : T B Γ expr) :
    From A ⟨Γ,hs,ask t a f (answer env endAt) y⟩ ↔
      env.write (build endAt is s q) = some y := by
  induction is generalizing Γ s q with
  | nil =>
    change some (sortAt noSorts (env.universeAt u)) = some t at telescope
    cases telescope
    rw [MotiveTelescope.terminal_iff clean quiet,build,written_field,subject,body motive]
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨_,_,rfl,rfl,rfl⟩
    · rintro ⟨_,_,rfl,rfl,rfl⟩
      rfl
  | cons i is ih =>
    rw [forallTel,written_field] at telescope
    obtain ⟨x,rest,domain,tail,rfl⟩ := telescope
    rw [MotiveTelescope.index_iff clean quiet,after_index,build,written_field,domain]
    have linked := ih (MotiveTelescope.below_clear quiet) tail (ScopeShift.apply_fresh subject)
      (ScopeShift.apply_fresh motive)
    simp only [linked,Option.some.injEq]
    constructor
    · rintro ⟨z,eq,rest⟩
      exact ⟨x,z,rfl,rest,eq⟩
    · rintro ⟨_,z,rfl,rest,eq⟩
      exact ⟨z,eq,rest⟩


omit clean quiet [DecidableEq V] in
theorem writable (is : List Spec.Expr) {u : VLevel} (endAt : Target)
    {s q : Spec.Expr} {t a f : T B Γ expr}
    (telescope : env.write (forallTel is (.sort u)) = some t)
    (subject : env.write s = some a) (motive : env.write q = some f) :
    ∃ y, env.write (build endAt is s q) = some y := by
  induction is generalizing Γ s q with
  | nil =>
    rw [build]
    exact ⟨_,written_field.mpr ⟨_,_,subject,body motive endAt,rfl⟩⟩
  | cons i is ih =>
    rw [forallTel,written_field] at telescope
    obtain ⟨_,_,domain,tail,rfl⟩ := telescope
    obtain ⟨_,sub⟩ := ih tail (ScopeShift.apply_fresh subject) (ScopeShift.apply_fresh motive)
    rw [build]
    exact ⟨_,written_field.mpr ⟨_,_,domain,sub,rfl⟩⟩

omit clean quiet in
def Builds (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (env : Scope B Γ) (is : List Spec.Expr) (u : VLevel) (endAt : Target)
    (s q : Spec.Expr) (y : T B Γ expr) : Prop :=
  ∃ t a f, env.write (forallTel is (.sort u)) = some t ∧
    env.write s = some a ∧ env.write q = some f ∧
    From A ⟨Γ,hs,ask t a f (answer env endAt) y⟩

open ScopedConstructors (Width write_iff)

theorem determined {n : Nat} {is : List Spec.Expr} {s q : Spec.Expr}
    (width : Width env n) (indices : TelClosed n is)
    (subject : s.ClosedN n) (motive : q.ClosedN n) (u : VLevel) (endAt : Target) :
    (∃! y, Builds A hs env is u endAt s q y) ∧
    (∀ y, Builds A hs env is u endAt s q y ↔ env.write (build endAt is s q) = some y) := by
  obtain ⟨t,tel⟩ := Option.isSome_iff_exists.mp
    ((write_iff width (forallTel is (.sort u))).mpr (indices.forallTel closedN_sort))
  obtain ⟨a,arg⟩ := Option.isSome_iff_exists.mp ((write_iff width s).mpr subject)
  obtain ⟨f,funct⟩ := Option.isSome_iff_exists.mp ((write_iff width q).mpr motive)
  have both (y : T B Γ expr) : Builds A hs env is u endAt s q y ↔
      env.write (build endAt is s q) = some y := by
    refine Iff.trans ?_ (agrees clean quiet is endAt tel arg funct y)
    constructor
    · rintro ⟨t',a',f',x,z,w,h⟩
      cases Option.some.inj (tel.symm.trans x)
      cases Option.some.inj (arg.symm.trans z)
      cases Option.some.inj (funct.symm.trans w)
      exact h
    · exact fun h => ⟨t,a,f,tel,arg,funct,h⟩
  obtain ⟨y,existsY⟩ := writable is endAt tel arg funct
  exact ⟨⟨y,(both y).mpr existsY,fun _ h => Option.some.inj (((both _).mp h).symm.trans existsY)⟩,
    both⟩

variable {d : InductDecl}

omit clean quiet [DecidableEq V] in
theorem base_scoped (valid : d.Scoped) (j : Nat) : (base d j).ClosedN d.nparams :=
  InductDecl.closedN_toRec (valid.typeApp j (k := 0) (is := []) (fun _ none => by cases none))

/-- The selected motive type exists, and the sole result is the one
computed in the independent indexed inductive declaration. -/
theorem motive (width : Width env d.nparams) (valid : d.Scoped) (j : Nat) (u : VLevel) :
    let query := Builds A hs env (indices d j) u (.universeOf (destination d)) (base d j) (base d j)
    (∃! y, query y) ∧ ∀ y, query y ↔ env.write (d.motiveType j) = some y := by
  have bound := base_scoped valid j
  have ready : TelClosed d.nparams (indices d j) := (valid.indicesOf j).map InductDecl.closedN_toRec
  have same := determined clean quiet width ready bound bound u (.universeOf (destination d))
  rw [RecursorProducts.motive] at same
  exact same


/-- The other return family produces the major argument telescope.
The motive is exactly the variable that precedes the methods. -/
theorem major (width : Width env (d.nparams + d.ntypes + d.nminors)) (valid : d.Scoped)
    {j : Nat} (present : j < d.ntypes) (u : VLevel) :
    let query := Builds A hs env (movedIndices d j) u .result
      ((base d j).liftN (d.ntypes + d.nminors)) (.bvar (d.nminors + (d.ntypes - 1 - j)))
    (∃! y, query y) ∧ ∀ y, query y ↔ env.write (RecursorProducts.major d j) = some y := by
  have space : TelClosed (d.nparams + d.ntypes + d.nminors) (movedIndices d j) :=
    (((valid.indicesOf j).map InductDecl.closedN_toRec).liftTel).mono (by omega)
  have bound := (base_scoped valid j).liftN (d.ntypes + d.nminors) 0
  rw [← Nat.add_assoc] at bound
  exact determined clean quiet width space bound (closedN_bvar (i := d.nminors + (d.ntypes - 1 - j)) (by omega)) u .result

/-- An empty index list already distinguishes computing a motive
from applying that motive. Merely producing a dependent product is
insufficient. -/
theorem wrong_answer (u v : VLevel) (s q : T B Γ expr) :
    ¬ From A ⟨Γ,hs,ask (sortAt noSorts (env.universeAt u)) s q
      (answer env .result) (field s (under (sortAt noSorts (env.universeAt v))))⟩ := by
  rw [MotiveTelescope.terminal_iff clean quiet,answer,MotiveTelescope.returns_value]
  nofun

theorem wrong_domain {u : VLevel} {s t : T B Γ expr} (different : s ≠ t)
    (q : T B Γ expr) (y : T B (expr :: Γ) expr) :
    ¬ From A ⟨Γ,hs,ask (sortAt noSorts (env.universeAt u)) s q (answer env .result)
      (field t y)⟩ := by
  rw [MotiveTelescope.terminal_iff clean quiet]
  intro eq
  cases eq
  exact different rfl

end EveryProduct
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
