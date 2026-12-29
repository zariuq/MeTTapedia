module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackAgreement
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading issued names and recursor equations back into the theory

The reference library supplies the declaration behind a source head.
Its displayed type can differ from the stored signature by a witnessed
conversion. A transparent body must be the value exposed by that same
entry. Each computation must resolve to an enabled equation at the
actual universes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Spec (ConstInfo)
open UnseenValues (headSays saying sameHead const defined)
open IndependentWitnesses (Entry)
open EquationPermission (elimination)
open Elimination (block)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open InductiveAdmission (declaration)
open RecursorConclusions (demand)
open MethodSources (ruleOfAt)
open CopiedConstructors (nameAt)
open CoreReadback (constants)

namespace ReadbackEntries

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {x y A : Expr} {a b w : TermAt N Ω} {h k : T (Names N) Ω head}
    {v : T (Names N) Ω UnseenValues.value} {n : Name} {ls ms : List VLevel} {ci : ConstInfo}

inductive Display (R : Book N U) (env : Scope (Names N) Ω) (Γ : List LocalDecl)
    (w : TermAt N Ω) (A : Expr) : Prop where
  | exact : Reads U R.names env w A → Display R env Γ w A
  | converted {B : Expr} {u : VLevel} :
      Reads U R.names env w B → Revision.Derives R.theory U R.safety Γ A B (.sort u) →
      Display R env Γ w A

variable {R : Book N U}

theorem Display.pair (ty : Display R env Γ w A) (left : Reads U R.names env a x)
    (right : Reads U R.names env b y) (d : Revision.Derives R.theory U R.safety Γ x y A) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w := by
  cases ty with
  | exact t => exact ⟨_,_,_,left,right,t,d⟩
  | converted t eq => exact ⟨_,_,_,left,right,t,.defeqDF eq d⟩

/-- A resolution of the name before comparing universe arguments or
requesting a body. The latter is optional for a signature. -/
structure Opening (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (w : TermAt N Ω) (v : T (Names N) Ω UnseenValues.value)
    (n : Name) (ls : List VLevel) (ci : ConstInfo) : Prop where
  entry : Entry R.theory U R.safety n ls ls ci
  active : R.names n
  identity : env.constantAt n ls = h
  display : Display R env Γ w (ci.type.instL ls)
  levels : ∀ ⦃k⦄, From (Issued R.old) ⟨Ω,hs,sameHead h k⟩ →
    ∃ ms, (∀ l ∈ ms, l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms ∧ env.constantAt n ms = k
  body : ∀ ⦃b⦄, v = defined b →
    ∃ x, ci.deltaValue? = some x ∧ x.LevelWF ci.uvars ∧ Reads U R.names env b (x.instL ls)

theorem spelled (valid : ∀ l ∈ ls, l.WF U) (name : P n) (eq : env.constantAt n ls = h) :
    Reads U P env (const h) (.const n ls) :=
  ⟨valid,name,by rw [Scope.write,eq]⟩

theorem Opening.constant (ok : Opening R env hs Γ h w v n ls ci)
    (same : From (Issued R.old) ⟨Ω,hs,sameHead h k⟩) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ (const h) (const k) w := by
  obtain ⟨ms,valid,equal,other⟩ := ok.levels same
  exact ok.display.pair (spelled ok.entry.left ok.active ok.identity) (spelled valid ok.active other)
    (.constDF ok.entry.seen ok.entry.safe ok.entry.levels ok.entry.left valid ok.entry.arity equal)

theorem Opening.delta (ok : Opening R env hs Γ h w (defined b) n ls ci) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ (const h) b w := by
  obtain ⟨x,seen,valid,body⟩ := ok.body rfl
  exact ok.display.pair (spelled ok.entry.left ok.active ok.identity) body
    (.delta ok.entry.seen ok.entry.safe seen ok.entry.levels valid ok.entry.left ok.entry.arity)

variable {D : ReadbackScope.Reader N U R.names}

def Directory (R : Book N U) (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h w v⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D →
    From (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩ →
    ∃ n ls ci, Opening R env hs Γ h w v n ls ci

theorem names_read : readings (withRules logicText (part logicText.rules constants)) =
    .ok [UnseenValues.constantReading.within _,UnseenValues.unfoldReading.within _] :=
  by kernel_reflexivity

/-- A printed declaration has a left endpoint. Its comparison partner
may have additional spellings accepted by the term reader. -/
def Interpret (R : Book N U) (D : ReadbackScope.Reader N U R.names) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h w v⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D →
    From (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩ →
    (∀ ⦃k⦄, From (Issued R.old) ⟨Ω,hs,sameHead h k⟩ →
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ (const h) (const k) w D) ∧
    (∀ ⦃b⦄, v = defined b →
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ (const h) b w D)

theorem Interpret.steps (directory : Interpret R D) (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C constants D := by
  unfold Book.Steps
  rw [Introductions.selected names_read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (UnseenValues.constant_use hs σ θ).mpr fun ⟨line,same⟩ =>
      R.keep (HeadInstantiation.constant_step line.1 same.1) ?_
    intro env Γ path ctx
    exact (directory path ctx line.1).1 same.1
  · intro Ω σ θ hs
    refine (UnseenValues.unfold_use hs σ θ).mpr fun line => R.keep ?_ ?_
    · have stands := LocalBinding.included (by exact UnseenValues.unfold_read)
        (by kernel_reflexivity) R.closed C UnseenValues.unfoldReading List.mem_cons_self
      exact (UnseenValues.unfold_use hs σ θ).mp (stands _ _ _ hs) line.1
    · intro env Γ path ctx
      exact (directory path ctx line.1).2 rfl

theorem Directory.interpret (directory : Directory R D) : Interpret R D := by
  intro Ω env hs Γ h w v path ctx seen
  obtain ⟨_,_,_,read⟩ := directory path ctx seen
  refine ⟨fun _ same => (read.constant same).adapt path ctx.distinct.left,?_⟩
  rintro b rfl
  exact read.delta.adapt path ctx.distinct.left

theorem names (directory : Directory R D) (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C constants D := directory.interpret.steps C

structure Registered (R : Book N U) (env : Scope (Names N) Ω) (Γ : List LocalDecl)
    (a b w : TermAt N Ω) (df : Spec.Equation) (ls : List VLevel) : Prop where
  enabled : R.theory.equations df
  safe : Spec.eqAllowed R.safety df
  levels : df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars
  actual : ∀ l ∈ ls, l.WF U
  arity : ls.length = df.uvars
  left : Reads U R.names env a (df.lhs.instL ls)
  right : Reads U R.names env b (df.rhs.instL ls)
  ty : Display R env Γ w (df.type.instL ls)

theorem Registered.pair {df : Spec.Equation} (row : Registered R env Γ a b w df ls) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w :=
  row.ty.pair row.left row.right
    (.extra row.enabled row.safe row.levels.1 row.levels.2.1 row.levels.2.2 row.actual row.arity)

/-- The input includes both the block-level permission and the
permission for the particular major argument. -/
def Rows (R : Book N U) (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h k i l m e r block x y A⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D →
    From (Issued R.old) ⟨Ω,hs,headSays h (declaration l e r block)⟩ →
    From (Issued R.old) ⟨Ω,hs,RecursorTarget.ask e m⟩ →
    From (Issued R.old) ⟨Ω,hs,demand h m r block (ruleOfAt noSorts (nameAt noSorts h k i)) x y A⟩ →
    From (Issued R.old) ⟨Ω,hs,EquationPermission.ask e⟩ →
    From (Issued R.old) ⟨Ω,hs,MajorInputs.ask block k⟩ →
    ∃ df ls, Registered R env Γ x y A df ls

theorem rows_read : readings (withRules logicText (part logicText.rules CoreReadback.equations)) =
    .ok [RecursorConclusions.computation.within _] := by kernel_reflexivity

theorem computations (rows : Rows R D) (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C CoreReadback.equations D := by
  unfold Book.Steps
  rw [Introductions.selected rows_read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (RecursorUse.computation_use hs σ θ).mpr fun ⟨line,mode,request,allowed,major⟩ =>
    R.keep (RecursorUse.computation R.closed line.1 mode.1 request.1 allowed.1 major.1) ?_
  intro env Γ path ctx
  obtain ⟨_,_,reg⟩ := rows path ctx line.1 mode.1 request.1 allowed.1 major.1
  exact reg.pair.adapt path ctx.distinct.left

end
end ReadbackEntries
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
