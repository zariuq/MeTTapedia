module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldFormation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructor formation beneath local families

Each return belongs to a locally introduced type former. Recover it
even through many field binders and indices. The type and size of each
field must be justified at the same universe.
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

namespace ConstructorFields
open Elimination (inside under)
open AppliedFamily (field appAt)
open UnseenValues (convert sortAt)
open FieldFormation (Head familyFree fieldFree among fields)
open Determined (Telescope)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- The local hypotheses may name several families. Arbitrary terms,
including a product, cannot be installed as a family. -/
structure Local (j : J B Γ) : Prop where
  noField : fieldFree j
  family : familyFree j ∨ ∃ x : Var Γ expr, j = among (.var x)

theorem under_field (visible : ∀ j ∈ hs, Local j) (a : T B Γ expr) :
    ∀ j ∈ inside hs a, Local j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨by nofun,.inl (by nofun)⟩
  obtain ⟨prior,live,rfl⟩ := List.mem_map.mp rest
  refine ⟨(visible prior live).noField,?_⟩
  rcases (visible prior live).family with quiet | ⟨x,eq⟩
  · exact .inl quiet
  · subst prior
    exact .inr ⟨.succ x,rfl⟩

theorem member_var (x : Var Γ expr) :
    Head hs (.var x) ↔ among (.var x) ∈ hs := by
  constructor
  · intro h
    generalize eq : (Term.var x : T B Γ expr) = t at h
    cases h with
    | start mem => exact eq.symm ▸ mem
    | index => cases eq
  · exact .start

theorem no_product (visible : ∀ j ∈ hs, Local j) (a : T B Γ expr) (b : T B (expr :: Γ) expr) :
    ¬Head hs (field a b) := by
  intro h
  generalize eq : field a b = t at h
  cases h with
  | start mem =>
    rcases (visible _ mem).family with clean | ⟨x,same⟩
    · exact clean rfl
    · subst t
      cases same
  | index => cases eq

theorem applied (visible : ∀ j ∈ hs, Local j) (f i : T B Γ expr) :
    Head hs (appAt noSorts f i) ↔ Head hs f := by
  refine ⟨?_,fun h => .index i h⟩
  intro h
  generalize eq : appAt noSorts f i = t at h
  cases h with
  | start mem =>
    rcases (visible _ mem).family with clean | ⟨x,same⟩
    · exact False.elim (clean rfl)
    · subst t
      cases same
  | index x prev =>
    cases eq
    exact prev

theorem head_iff (visible : ∀ j ∈ hs, Local j) (f : T B Γ expr) (is : List (T B Γ expr)) :
    Head hs (Returned.indices f is) ↔ Head hs f := by
  induction is generalizing f with
  | nil => exact Iff.rfl
  | cons i is ih =>
    change Head hs (Returned.indices (appAt noSorts f i) is) ↔ _
    rw [ih,applied visible]

/-- Independently of which family was returned, its application
can never start with a field binder. -/
theorem indices_ne_product (x : Var Γ expr) (is : List (T B Γ expr))
    (a : T B Γ expr) (b : T B (expr :: Γ) expr) :
    Returned.indices (.var x) is ≠ field a b := by
  have work (f : T B Γ expr) (js : List (T B Γ expr)) :
      f ≠ field a b → Returned.indices f js ≠ field a b := by
    induction js generalizing f with
    | nil => exact id
    | cons i js ih =>
      intro _
      exact ih (appAt noSorts f i) (by nofun)
  exact work (.var x) is (by nofun)

variable [DecidableEq V]
  (issued : ∀ j, A j → familyFree j ∧ fieldFree j)
  (visible : ∀ j ∈ hs, Local j)

include issued visible

theorem result_iff (x : Var Γ expr) (is : List (T B Γ expr)) (l : T B Γ level)
    (e : T B Γ elimination) :
    let t := Returned.indices (.var x) is
    From A ⟨Γ,hs,fields t l e⟩ ↔ among (.var x) ∈ hs ∧
      From A ⟨Γ,hs,convert t t (sortAt noSorts l)⟩ := by
  intro t
  rw [FieldFormation.fields_iff (fun j h => (issued j h).2) (fun j h => (visible j h).noField)]
  have live : From A ⟨Γ,hs,among t⟩ ↔ among (.var x) ∈ hs :=
    (FieldFormation.member_iff (fun j h => (issued j h).1) t).trans
      ((head_iff visible _ is).trans (member_var x))
  constructor
  · intro h
    generalize eq : t = u at h
    cases h with
    | done member typed =>
      subst u
      exact ⟨live.mp member,typed⟩
    | add => exact False.elim (indices_ne_product x is _ _ eq)
  · rintro ⟨member,typed⟩
    exact .done (live.mpr member) typed

theorem add_iff (a : T B Γ expr) (b : T B (expr :: Γ) expr)
    (l : T B Γ level) (e : T B Γ elimination) :
    From A ⟨Γ,hs,fields (field a b) l e⟩ ↔
      (∃ u, From A ⟨Γ,hs,convert a a (sortAt noSorts u)⟩ ∧ From A ⟨Γ,hs,FieldLevels.ask u l e⟩) ∧
      From A ⟨expr :: Γ,inside hs a,fields b (under l) (under e)⟩ := by
  rw [FieldFormation.fields_iff (fun j h => (issued j h).2) (fun j h => (visible j h).noField)]
  constructor
  · intro h
    generalize eq : field a b = t at h
    cases h with
    | done member _ =>
      subst t
      exact False.elim (no_product visible a b
        ((FieldFormation.member_iff (fun j h => (issued j h).1) _).mp member))
    | add domain bound tail =>
      cases eq
      exact ⟨⟨_,domain,bound⟩,tail⟩
  · rintro ⟨⟨_,domain,bound⟩,tail⟩
    exact .add domain bound tail

omit issued [DecidableEq V] in
theorem earlier_family (x : Var Γ expr) (a : T B Γ expr) :
    among (.var (.succ x)) ∈ inside hs a ↔ among (.var x) ∈ hs := by
  constructor
  · intro mem
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
    obtain ⟨prior,live,eq⟩ := List.mem_map.mp rest
    rcases (visible prior live).family with away | ⟨y,rfl⟩
    · exact False.elim (away (congrArg (fun u => u.head.index) eq))
    · change among (B := B) (.var (.succ y) : T B (expr :: Γ) expr) = _ at eq
      cases eq
      exact live
  · intro mem
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

/-- The type checked at the bottom contains the indices as written.
Only the field types are examined higher up. In particular a field
does not contribute a new family, even when it has a universe type. -/
noncomputable def Obligations (A : ClosedJudgment Judged B → Prop) :
    {Ω : List (Ty H V)} → Facts Judged B Ω → Var Ω expr → T B Ω level →
      T B Ω elimination → Telescope B Ω → Prop
  | Ω, facts, x, l, _, .result is =>
      let c := Returned.indices (.var x) is
      From A ⟨Ω,facts,convert c c (sortAt noSorts l)⟩
  | Ω, facts, x, l, e, .add a ts =>
      (∃ u, From A ⟨Ω,facts,convert a a (sortAt noSorts u)⟩ ∧
        From A ⟨Ω,facts,FieldLevels.ask u l e⟩) ∧
        Obligations A (inside facts a) (.succ x) (under l) (under e) ts

/-- A constructor type is checked against precisely its original
family and the chain of successively opened field obligations. -/
theorem telescope_iff (x : Var Γ expr) (l : T B Γ level) (e : T B Γ elimination)
    (ts : Telescope B Γ) :
    From A ⟨Γ,hs,fields (ts.expression x) l e⟩ ↔
      among (.var x) ∈ hs ∧ Obligations A hs x l e ts := by
  induction ts with
  | result is => exact result_iff issued visible x is l e
  | add a rest ih =>
    rw [Telescope.expression,Obligations,add_iff issued visible,
      ih (under_field visible a),earlier_family visible]
    exact and_left_comm

theorem ordinary_variable (x : Var Γ expr) (unlisted : among (.var x) ∉ hs)
    (l : T B Γ level) (e : T B Γ elimination) (ts : Telescope B Γ) :
    ¬ From A ⟨Γ,hs,fields (ts.expression x) l e⟩ := by
  intro valid
  exact unlisted ((telescope_iff issued visible x l e ts).mp valid).1

omit visible in
/-- A field variable is fresh and has a type. That typing fact alone
cannot introduce it as the head of another inductive family. -/
theorem field_not_family (a : T B Γ expr)
    (visible : ∀ j ∈ hs, Local j) (l : T B (expr :: Γ) level) (e : T B (expr :: Γ) elimination)
    (ts : Telescope B (expr :: Γ)) :
    ¬ From A ⟨expr :: Γ,inside hs a,fields (ts.expression .zero) l e⟩ := by
  apply ordinary_variable issued (under_field visible a)
  intro mem
  rcases List.mem_cons.mp mem with eq | rest
  · cases eq
  obtain ⟨prior,live,eq⟩ := List.mem_map.mp rest
  rcases (visible prior live).family with away | ⟨x,rfl⟩
  · exact away (congrArg (fun u => u.head.index) eq)
  · change among (B := B) (.var (.succ x) : T B (expr :: Γ) expr) = _ at eq
    cases eq

section Supplied
omit issued visible

open Mettapedia.Languages.Lean
open LevelAgreement (context hypotheses)
open FieldLevels (origin)
open EarlierFields (Sorted)

variable (X : Places V) (M : Places B.Names) (Δ : List (Ty H V)) {U : Nat}
  {locals : Facts Judged B (context Δ U)}

omit [DecidableEq V] in
/-- Lifting a universe through an expression binder agrees with
rendering it after extending the surrounding context. -/
theorem push_level (U : Nat) (u : VLevel) :
    under (origin (B := B) X M Δ U u) = origin X M (expr :: Δ) U u := by
  induction u with
  | zero => rfl
  | param n => exact FieldSorting.push_parameter X M Δ U n
  | succ a ih =>
    change under (FieldSorting.riseAt noSorts (origin X M Δ U a)) =
      FieldSorting.riseAt noSorts (origin X M (expr :: Δ) U a)
    exact congrArg (FieldSorting.riseAt noSorts) ih
  | max a b ih ik => exact congrArg₂ FieldLevels.sup ih ik
  | imax a b ih ik =>
    let im (l m : T B (context (expr :: Δ) U) level) : T B (context (expr :: Δ) U) level :=
      .op (.inl ⟨.declared ⟨.inl (3 : Fin LevelAgreement.count), noSorts⟩, rfl⟩)
        (.cons l (.cons m .nil))
    exact congrArg₂ im ih ik

/-- Only the level and the outer tags enter a size test. -/
def Allowed (u v : VLevel) (e : T B Γ elimination) :=
  u ≤ v ∨ e = unbounded ∨ (∃ h, e = inferred h) ∧ v ≈ .zero

omit [DecidableEq V] in
theorem under_allowed {u v : VLevel} {e : T B Γ elimination}
    (ok : Allowed u v e) : Allowed u v (under e) := by
  rcases ok with le | rfl | ⟨⟨h,rfl⟩,zero⟩
  · exact .inl le
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨⟨under h,rfl⟩,zero⟩)

theorem bound (u v : VLevel) (e : T B (context Δ U) elimination)
    (support : hypotheses X M Δ U ⊆ locals) (wu : u.WF U) (wv : v.WF U)
    (ok : Allowed u v e) :
    From A ⟨context Δ U,locals,FieldLevels.ask (origin X M Δ U u) (origin X M Δ U v) e⟩ := by
  have closed : (pageOf logicText).Closed B (From A) := (pageOf logicText).derivesBy_closed
  have same := fun {a b} h => FieldSorting.same_level X M Δ closed support (u := a) (v := b)
    (LevelInferences.equal_iff.mpr h)
  apply FieldLevels.introduces closed
  rcases ok with le | rfl | ⟨⟨h,rfl⟩,zero⟩
  · exact .lower (same (a := .max u v) (b := v) ⟨⟨wu,wv⟩,wv,FieldLevels.max_iff.mpr le⟩)
  · exact .free (same (a := u) (b := u) ⟨wu,wu,rfl⟩)
  · exact .historical (same (a := v) (b := .zero) ⟨wv,trivial,zero⟩)
      (same (a := u) (b := u) ⟨wu,wu,rfl⟩)

/-- Check only the final application in its actual context. Field
sorts and sizes are separate obligations, checked at each prefix. -/
noncomputable def Ends (A : ClosedJudgment Judged B → Prop) :
    {Ω : List (Ty H V)} → Facts Judged B Ω → Var Ω expr → T B Ω level → Telescope B Ω → Prop
  | Ω, facts, x, l, .result is =>
      let c := Returned.indices (.var x) is
      From A ⟨Ω,facts,convert c c (sortAt noSorts l)⟩
  | _, facts, x, l, .add a ts => Ends A (inside facts a) (.succ x) (under l) ts

omit [DecidableEq V] in
theorem earlier_allowed {d : InductDecl} {ty : InductiveType} {c : Spec.Constructor}
    (member : ty ∈ d.types) (ctor : c ∈ ty.ctors)
    (bounds : Features.Fields d ty (Features.inferred d ty)) :
    ∀ f ∈ c.fields, Allowed f.level d.resultLevel (EarlierFeatures.tag (B := B) (Γ := Γ) d ty) := by
  intro f fld
  have nonK : (Recursors.inferred d).k = false := FieldLevels.field_excludes_k member ctor fld
  rcases bounds c ctor f fld with free | le
  · rw [EarlierFeatures.describe]
    simp only [Features.inferred, decide_eq_true_eq] at free
    exact .inr (.inr ⟨(FieldLevels.earlier_tag _ _).2.mpr nonK,free⟩)
  · exact .inl le

omit [DecidableEq V] in
theorem declared_allowed {d : InductDecl} {ty : InductiveType} {c : Spec.Constructor}
    {flags : Features} (member : ty ∈ d.types) (ctor : c ∈ ty.ctors)
    (permission : Features.Permitted d ty flags) :
    ∀ f ∈ c.fields, Allowed f.level d.resultLevel (EquationPermission.policy (B := B) (Γ := Γ)
      .v438 flags) := by
  intro f fld
  rcases permission.fields c ctor f fld with free | le
  · have nonK : flags.k = false := Bool.eq_false_iff.mpr fun k =>
      Bool.false_ne_true ((FieldLevels.field_excludes_k member ctor fld).symm.trans (permission.singleton k))
    exact .inr (.inl ((FieldLevels.declared_tag flags).1.mpr ⟨nonK,free⟩))
  · exact .inl le

/-- At each step take the level of the field's supplied typing
derivation. The fact about the result is checked under exactly those
field variables. No uniqueness of their levels is used. -/
theorem supply {fs : List Spec.Field} {ts : Telescope B (context Δ U)}
    (sorted : Sorted X M A U Δ locals fs ts)
    (x : Var (context Δ U) expr) (v : VLevel) (e : T B (context Δ U) elimination)
    (support : hypotheses X M Δ U ⊆ locals) (wv : v.WF U)
    (bounds : ∀ f ∈ fs, Allowed f.level v e)
    (last : Ends A locals x (origin X M Δ U v) ts) :
    Obligations A locals x (origin X M Δ U v) e ts := by
  induction sorted with
  | result => exact last
  | @add Δ₀ hs₀ f fs₀ a rest wu typed more ih =>
    rw [Obligations.eq_def]
    refine ⟨⟨_,typed,bound X M Δ₀ _ _ _ support wu wv (bounds f List.mem_cons_self)⟩,?_⟩
    change Ends A (inside hs₀ a) (.succ x) (under (origin X M Δ₀ U v)) rest at last
    rw [push_level] at last
    rw [push_level]
    exact ih (.succ x) (under e) (FieldSorting.push_support X M Δ₀ support a)
      (fun g mem => under_allowed (bounds g (List.mem_cons_of_mem _ mem))) last

theorem form {fs : List Spec.Field} {ts : Telescope B (context Δ U)}
    (sorted : Sorted X M A U Δ locals fs ts)
    (x : Var (context Δ U) expr) (v : VLevel) (e : T B (context Δ U) elimination)
    (support : hypotheses X M Δ U ⊆ locals) (wv : v.WF U)
    (bounds : ∀ f ∈ fs, Allowed f.level v e)
    (last : Ends A locals x (origin X M Δ U v) ts)
    (member : among (.var x) ∈ locals) :
    From A ⟨context Δ U,locals,fields (ts.expression x) (origin X M Δ U v) e⟩ := by
  have ok := supply X M Δ sorted x v e support wv bounds last
  clear sorted support wv bounds last
  generalize origin X M Δ U v = l at *
  have intro := FieldFormation.introduces (D := From A) (pageOf logicText).derivesBy_closed
  suffices ∀ {Ω} (facts : Facts Judged B Ω) (tel : Telescope B Ω)
      (y : Var Ω expr) (u : T B Ω level) (tag : T B Ω elimination),
      among (.var y) ∈ facts → Obligations A facts y u tag tel →
      From A ⟨Ω,facts,fields (tel.expression y) u tag⟩ by exact this locals ts x l e member ok
  intro Ω facts tel
  induction tel with
  | result is =>
    intro y u tag live typed
    exact intro.done tag (FieldFormation.indices live is) typed
  | add a rest ih =>
    intro y u tag live ready
    rw [Obligations] at ready
    obtain ⟨⟨_,domain,bound⟩,tail⟩ := ready
    exact intro.bindField domain bound (ih (inside facts a) (.succ y) _ _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,live,rfl⟩)) tail)

end Supplied

end ConstructorFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
