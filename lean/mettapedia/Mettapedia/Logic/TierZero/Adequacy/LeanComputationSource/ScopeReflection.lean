module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedAnswers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralSyntax
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionTrace
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedConstructors
public import Mettapedia.Languages.Lean.Spec.NameSupport
import all Init.Data.Repr
import all Lean.Level

/-!
# When an expression can be recovered from its higher-order representation

Two independently constructed directories may disagree on unused names. The observations needed for reflection concern only the active slots and the names, universe parameters, projections and literals that can occur in the two terms.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ScopeReflection

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open ParametricSource (ParameterTerms)
open Spec (Expr)
open Lean4Lean (VLevel)
open UnseenValues (head const sortAt)
open FieldIndices (lit)
open FieldIndices.Scope (bind lam literal position)
open AppliedFamily (appAt field)
open ProjectionInputs (projectAt)
open ScopedConstructors (Width)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Ω : List (Ty H V)} {src dst : Scope B Ω} {U n : Nat} {P Q : Lean.Name → Prop}

/-- Local variables are transmitted by their binding slot. An arbitrary
substitution for free variables is a different kind of map. -/
def Slots (src : Scope B Ω) :=
  ∀ i w, src.localAt i = some w → ∃ x, w = .var x

theorem Slots.bind (ok : Slots src) : Slots src.push := by
  intro i w seen
  cases i with
  | zero => exact ⟨.zero,(Option.some.inj seen).symm⟩
  | succ i =>
    obtain ⟨a,yes,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨x,rfl⟩ := ok i _ yes
    exact ⟨.succ x,rfl⟩

/-- Only names used by the two expressions need distinct encodings.
Neither directory has to represent all the names of the other. -/
structure Separates (U : Nat) (P Q : Lean.Name → Prop) (src dst : Scope B Ω) : Prop where
  left : Slots src
  right : Slots dst
  slot : ∀ i j x, src.localAt i = some (.var x) → dst.localAt j = some (.var x) → i = j
  level : ∀ l m, l.WF U → m.WF U → src.universeAt l = dst.universeAt m → l = m
  name : ∀ c d ls ms, P c → Q d → (∀ l ∈ ls, l.WF U) → (∀ m ∈ ms, m.WF U) →
    src.constantAt c ls = dst.constantAt d ms → c = d ∧ ls = ms
  record : ∀ c d, P c → Q d → src.recordAt c = dst.recordAt d → c = d
  data : ∀ l k, src.literalAt l = dst.literalAt k → l = k

theorem cancel {s : Ty H V} {a b : T B Ω s} (eq : under a = under b) : a = b :=
  rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) expr) eq

theorem shifted {i : Nat} {x : Var (expr :: Ω) expr} (slots : Slots src)
    (read : src.push.localAt (i+1) = some (.var x)) :
    ∃ y, x = .succ y ∧ src.localAt i = some (.var y) := by
  obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨y,rfl⟩ := slots _ _ h
  exact ⟨y,(Term.var.inj eq).symm,h⟩

theorem Separates.bind (ok : Separates U P Q src dst) :
    Separates U P Q src.push dst.push where
  left := ok.left.bind
  right := ok.right.bind
  slot i j x l r := by
    cases i <;> cases j
    · rfl
    · cases l
      obtain ⟨_,bad,_⟩ := shifted ok.right r
      cases bad
    · cases r
      obtain ⟨_,bad,_⟩ := shifted ok.left l
      cases bad
    · obtain ⟨v,rfl,a⟩ := shifted ok.left l
      obtain ⟨w,eq,b⟩ := shifted ok.right r
      cases eq
      exact congrArg Nat.succ (ok.slot _ _ _ a b)
  level l m wl wm same := ok.level l m wl wm (cancel same)
  name c d ls ms pc qd wl wm same := ok.name c d ls ms pc qd wl wm (cancel same)
  record c d pc qd same := ok.record c d pc qd
    (Prod.ext (cancel (congrArg Prod.fst same)) (cancel (congrArg Prod.snd same)))
  data l k same := ok.data l k (cancel same)


/-- Invert a successful write without forgetting the body's binder.
The observations of external data are explicit premises. -/
inductive Rendered (U : Nat) (P : Lean.Name → Prop) :
    {Δ : List (Ty H V)} → Scope B Δ → Expr → T B Δ expr → Prop where
  | localAt {Δ} {e : Scope B Δ} {i x} :
      e.localAt i = some (.var x) → Rendered U P e (.bvar i) (.var x)
  | sortLevel {Δ} {e : Scope B Δ} {l : VLevel} {a} :
      l.WF U → e.universeAt l = a → Rendered U P e (.sort l) (sortAt noSorts a)
  | name {Δ} {e : Scope B Δ} {c h} {ls : List VLevel} :
      P c → (∀ l ∈ ls, l.WF U) → e.constantAt c ls = h → Rendered U P e (.const c ls) (const h)
  | value {Δ} {e : Scope B Δ} {l a} :
      e.literalAt l = a → Rendered U P e (.lit l) (literal a)
  | app {Δ} {e : Scope B Δ} {f x a b} :
      Rendered U P e f a → Rendered U P e x b → Rendered U P e (.app f x) (appAt noSorts a b)
  | lam {Δ} {e : Scope B Δ} {A x a b} :
      Rendered U P e A a → Rendered U P e.push x b → Rendered U P e (.lam A x) (Scope.lam a b)
  | product {Δ} {e : Scope B Δ} {A x a b} :
      Rendered U P e A a → Rendered U P e.push x b → Rendered U P e (.forallE A x) (field a b)
  | shared {Δ} {e : Scope B Δ} {A v x a b g} :
      Rendered U P e A a → Rendered U P e v b → Rendered U P e.push x g →
      Rendered U P e (.letE A v x) (bind a b g)
  | project {Δ} {e : Scope B Δ} {c i x a j k b} :
      P c → e.recordAt c = (a,j) → position i = k → Rendered U P e x b →
      Rendered U P e (.proj c i x) (projectAt noSorts a j k b)

variable {e f : Expr} {w : T B Ω expr}

theorem render (slots : Slots src) (wf : e.LevelWF U) (active : e.NamesIn P)
    (wrote : src.write e = some w) : Rendered U P src e w := by
  induction e generalizing Ω with
  | bvar i =>
    obtain ⟨x,rfl⟩ := slots i w wrote
    exact .localAt wrote
  | sort l =>
    rw [Scope.write] at wrote
    cases wrote
    exact .sortLevel wf rfl
  | const c ls =>
    rw [Scope.write] at wrote
    cases wrote
    exact .name active wf rfl
  | lit l =>
    rw [Scope.write] at wrote
    cases wrote
    exact .value rfl
  | app _ _ a b | lam _ _ a b | forallE _ _ a b =>
    rw [Scope.write] at wrote
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at wrote
    obtain ⟨_,u,_,v,rfl⟩ := wrote
    have left := a slots wf.1 active.1 u
    first
    | exact .app left (b slots wf.2 active.2 v)
    | exact .lam left (b slots.bind wf.2 active.2 v)
    | exact .product left (b slots.bind wf.2 active.2 v)
  | letE _ _ _ a b c =>
    rw [Scope.write] at wrote
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at wrote
    obtain ⟨_,u,_,v,_,x,rfl⟩ := wrote
    exact .shared (a slots wf.1 active.1 u) (b slots wf.2.1 active.2.1 v) (c slots.bind wf.2.2 active.2.2 x)
  | proj c i _ a =>
    rw [Scope.write] at wrote
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at wrote
    obtain ⟨_,u,rfl⟩ := wrote
    exact .project active.1 rfl rfl (a slots wf active.2 u)

theorem unique (ok : Separates U P Q src dst) (a : Rendered U P src e w)
    (b : Rendered U Q dst f w) : e = f := by
  induction a generalizing f with
  | localAt left =>
    cases b with
    | localAt right => exact congrArg Expr.bvar (ok.slot _ _ _ left right)
  | sortLevel l a =>
    cases b with
    | sortLevel k b => exact congrArg Expr.sort (ok.level _ _ l k (a.trans b.symm))
  | name pc wl a =>
    cases b with
    | name qd wm b =>
      obtain ⟨eq,es⟩ := ok.name _ _ _ _ pc qd wl wm (a.trans b.symm)
      exact congrArg₂ Expr.const eq es
  | value a =>
    cases b with
    | value b => exact congrArg Expr.lit (ok.data _ _ (a.trans b.symm))
  | app _ _ l r =>
    cases b with
    | app a b => exact congrArg₂ Expr.app (l ok a) (r ok b)
  | lam _ _ l r =>
    cases b with
    | lam a b => exact congrArg₂ Expr.lam (l ok a) (r ok.bind b)
  | product _ _ l r =>
    cases b with
    | product a b => exact congrArg₂ Expr.forallE (l ok a) (r ok.bind b)
  | shared _ _ _ dom val body =>
    cases b with
    | shared a b c => rw [dom ok a,val ok b,body ok.bind c]
  | project pc recd ord _ ih =>
    cases b with
    | project qd owner place a =>
      rw [ok.record _ _ pc qd (recd.trans owner.symm),ProjectionTrace.positions (ord.trans place.symm),ih ok a]

theorem reflect (ok : Separates U P Q src dst)
    (left : e.LevelWF U) (right : f.LevelWF U) (uses : e.NamesIn P) (also : f.NamesIn Q)
    (first : src.write e = some w) (second : dst.write f = some w) : e = f :=
  unique ok (render ok.left left uses first) (render ok.right right also second)


/-- Closedness is exactly the side condition that turns partial
reading into an injection. Two failures are not equal spellings. -/
theorem faithful (ok : Separates U P P src src) (width : Width src n)
    (left : e.LevelWF U) (right : f.LevelWF U) (uses : e.NamesIn P) (also : f.NamesIn P)
    (live : e.ClosedN n) : src.write e = src.write f ↔ e = f := by
  constructor
  · intro same
    have here := (ScopedConstructors.write_iff width e).mpr live
    obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp here
    exact reflect ok left right uses also h (same.symm.trans h)
  · exact congrArg src.write

theorem unbound (width : Width src 0) :
    src.write (.bvar 0) = src.write (.bvar 1) ∧ (Expr.bvar 0) ≠ .bvar 1 := by
  have none (i : Nat) : src.localAt i = none :=
    by
      cases eq : src.localAt i with
      | none => rfl
      | some w => exact (Nat.not_lt_zero i ((width i).mp (by rw [eq]; rfl))).elim
  exact ⟨(none 0).trans (none 1).symm,by nofun⟩

/-- Two names sharing a head supply a genuine collision already
without arguments, literals or binders. -/
theorem collision {c d : Lean.Name} (different : c ≠ d)
    (same : src.constantAt c [] = src.constantAt d []) :
    (∃ h, src.write (.const c []) = some h ∧ src.write (.const d []) = some h) ∧
    (Expr.const c []) ≠ .const d [] := by
  rw [Scope.write,Scope.write,same]
  exact ⟨⟨_,rfl,rfl⟩,fun h => different (Expr.const.inj h).1⟩

end ScopeReflection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
