module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodTransport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A recursor under a prefix of constructor methods

Each binder extends the local facts. The same constructor can be
read before and after the binder, while its proof variable is new.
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

namespace MethodContext

open Elimination (under)
open ContainerInstance (substitute)
open UnseenValues (head)
open InductiveAdmission (goal)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ScopeShift (Gap)
open FamilyIndices (outside)
open ScopedConstructors (Width write_iff)
open MethodSteps (State Advances question)
open MethodInstances (bindMethod)
open MethodInput (inputs)
open EquationSteps (Equation)
open EquationRendering (Writes)
open MotiveTable (Table ArgsIn Positions later member)
open RecursorFacts (method motive fresh)
open Introductions (Clear)
open FieldIndices.Scope (position)
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- These questions are resolved by the presentation alone. -/
structure Internal (j : J B Γ) : Prop where
  methods : MethodDerivations.Clear j
  recursion : Clear (judgment% "recursion") j
  minor : MinorInputs.Clear j
  rule : EquationInputs.Clear j
  every : MotiveTelescope.Clear j
  extensional : DeclaredFeatures.Clear j

structure Library (A : ClosedJudgment Judged B → Prop) : Prop where
  separate : ∀ a, A a → Internal a
  families : FamilyDependence.External A
  methods : ∀ a, A a → Clear (judgment% "method") a
  named : ∀ a, A a → Clear (judgment% "new") a

structure Local (hs : Facts Judged B Γ) : Prop where
  separate : ∀ a ∈ hs, Internal a
  families : FamilyDependence.Local hs

theorem issued {N : Type} (old : DeclarationOrder.Library N) : Library (Files.Issued old) where
  separate := by
    rintro _ ⟨_,_,rfl⟩
    constructor <;> nofun
  families := by rintro _ ⟨_,_,rfl⟩; exact ⟨by nofun,by nofun,by nofun⟩
  methods := by rintro _ ⟨_,_,rfl⟩; nofun
  named := by rintro _ ⟨_,_,rfl⟩; nofun

theorem Internal.weaken (j : J B Γ) (good : Internal j) (s : Ty H V) :
    Internal (j.weaken [s]) :=
  ⟨good.methods,good.recursion,good.minor,good.rule,good.every,good.extensional⟩

theorem Local.weaken (ok : Local hs) : Local (FamilyFormation.below expr hs) where
  separate := by
    intro _ present
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp present
    exact (ok.separate _ prior).weaken _ _
  families := ok.families.weaken

theorem Local.add (ok : Local hs) (c : T B Γ head) (f : T B (head :: Γ) expr)
    (w a : T B Γ expr) : Local (bindMethod hs c f w a) where
  separate := by
    intro _ found
    rcases List.mem_cons.mp found with rfl | old
    · constructor <;> nofun
    · exact ok.weaken.separate _ old
  families := by
    intro _ found
    rcases List.mem_cons.mp found with rfl | old
    · exact ⟨by nofun,by nofun,.other (by nofun)⟩
    · exact ok.weaken.families _ old

variable {ctx : MethodSteps.State B Γ} {base live : FieldIndices.Scope B Γ} {params values : ArgsIn B Γ}
    {decl : InductDecl} {m j i : Nat} {c : Spec.Constructor} {f : T B (head :: Γ) expr}
    {w a : T B Γ expr}

/-- Two views of one context. The source of a minor sees parameters and motives.
The recursor equation sees the additional methods in their binding order. -/
structure Layout (hs : Facts Judged B Γ) (ctx : MethodSteps.State B Γ) (base live : FieldIndices.Scope B Γ)
    (params values : ArgsIn B Γ) (decl : InductDecl) (m : Nat) : Prop where
  valid : decl.Scoped
  locals : Local hs
  table : Table hs ctx.owner params values
  length : values.length = decl.ntypes
  slots : Positions base 0 values
  width : Width base (decl.nparams + decl.ntypes)
  current : Width live (decl.nparams + decl.ntypes + m)
  gap : Gap base live m 0

theorem Layout.start (valid : decl.Scoped) (active : Local hs)
    (table : Table hs ctx.owner params values) (length : values.length = decl.ntypes)
    (positions : Positions base 0 values) (width : Width base (decl.nparams + decl.ntypes)) :
    Layout hs ctx base base params values decl 0 :=
  ⟨valid,active,table,length,positions,width,width,MethodTransport.initial base⟩

theorem Layout.enter (layout : Layout hs ctx base live params values decl m)
    (name : T B Γ head) (f : T B (head :: Γ) expr) (w a : T B Γ expr) :
    Layout (bindMethod hs name f w a) ctx.enter (outside base) live.push
      (later params) (later values) decl (m+1) :=
  ⟨layout.valid,layout.locals.add _ _ _ _,layout.table.method _ _ _ _,
    by simpa only [later,List.length_map] using layout.length,
    MethodTransport.positions layout.slots,layout.width.outside,layout.current.push,
    MethodTransport.enter layout.gap⟩

theorem Layout.minor (layout : Layout hs ctx base live params values decl m) (lib : Library A) :
    MinorSteps.Scope A hs :=
  ⟨lib.families,layout.locals.families,fun _ h => (lib.separate _ h).minor,
    fun _ h => (layout.locals.separate _ h).minor⟩

theorem Layout.rule (layout : Layout hs ctx base live params values decl m) (lib : Library A) :
    EquationSteps.Scope A hs :=
  ⟨lib.families,layout.locals.families,fun _ h => (lib.separate _ h).rule,
    fun _ h => (layout.locals.separate _ h).rule⟩

/-- Only the constructor data, with no derivability premise. -/
structure Entry (base : FieldIndices.Scope B Γ) (params : ArgsIn B Γ)
    (decl : InductDecl) (j : Nat) (c : Spec.Constructor)
    (f : T B (head :: Γ) expr) (w a : T B Γ expr) : Prop where
  member : (j,c) ∈ decl.ctors
  pair : inputs decl decl.ntypes j c base params 0 c.fields = some (f,w)
  instanceOf : base.write (FieldPrefix.constructor decl j c decl.ntypes 0) = some a

theorem Entry.further (e : Entry base params decl j c f w a) :
    Entry (outside base) (later params) decl j c (reopenUnder expr f) (under w) (under a) where
  member := e.member
  pair := MethodTransport.further e.pair
  instanceOf := by rw [FamilyIndices.outside_write,e.instanceOf]; rfl

theorem Entry.present (valid : decl.Scoped) (ctor : (j,c) ∈ decl.ctors) (params : ArgsIn B Γ)
    (width : Width base (decl.nparams + decl.ntypes)) :
    ∃ f w a, Entry base params decl j c f w a := by
  obtain ⟨⟨f,w⟩,pair⟩ := MethodInput.available (fs := []) params valid ctor (List.nil_append _) width
  obtain ⟨a,subject⟩ := MinorType.writable valid j c width
  exact ⟨_,_,_,ctor,pair,subject⟩


theorem Entry.unique {a' f' w'} (e : Entry base params decl j c f w a)
    (other : Entry base params decl j c f' w' a') : f = f' ∧ w = w' ∧ a = a' := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.pair.symm.trans other.pair))
  exact ⟨rfl,rfl,Option.some.inj (e.instanceOf.symm.trans other.instanceOf)⟩

theorem Entry.expose (e : Entry base params decl j c f w a) (gap : Gap base live m 0) :
    inputs decl (decl.ntypes+m) j c live params 0 c.fields = some (f,w) ∧
    live.write (FieldPrefix.constructor decl j c (decl.ntypes+m) 0) = some a := by
  rw [MethodTransport.input_gap gap (by rw [Nat.zero_add]),MethodTransport.constructor_gap gap]
  exact ⟨e.pair,e.instanceOf⟩

theorem under_position (i : Nat) :
    under (position (B := B) (Ω := Γ) i) = position i := by
  unfold under weaken
  exact FamilyIndices.position _ _

theorem under_name (j i : Nat) :
    under (ctx.constructorHead (position j) (position i)) =
      ctx.enter.constructorHead (position j) (position i) := by
  change CopiedConstructors.nameAt noSorts (under ctx.owner) (under (position j)) (under (position i)) = _
  rw [under_position,under_position]
  rfl

theorem under_original (j i : Nat) :
    under (ctx.original (position j) (position i)) =
      ctx.enter.original (position j) (position i) := by
  rw [MethodSteps.State.original,MethodSteps.State.original,← under_name]
  exact (fill_shifted expr (ctx.constructorHead (position j) (position i)) ctx.params).symm

variable [DecidableEq V] (lib : Library A) (layout : Layout hs ctx base live params values decl m)
include lib layout

/-- All previously chosen method variables lie in the gap.
The exported minor is lifted over them in introduction order. -/
theorem minor_at (e : Entry base params decl j c f w a) (n : T B Γ expr) :
    From A ⟨Γ,hs,MinorInputs.ask ctx.flag (member ctx.owner j) f w a (.var .zero) n⟩ ↔
      MinorType.Permits ctx.flag c.fields ∧ live.write ((decl.minorType j c).liftN m) = some n := by
  rw [layout.gap.write]
  rw [← MinorType.agrees (layout.minor lib) layout.table layout.length layout.slots
    layout.width layout.valid e.member]
  refine ⟨fun answer => ⟨_,_,_,e.pair,e.instanceOf,answer⟩,?_⟩
  rintro ⟨b,t,x,shown,subject,hit⟩
  obtain ⟨rfl,rfl,rfl⟩ := e.unique ⟨e.member,shown,subject⟩
  exact hit

/-- One step introduces exactly the indexed method type and a
single new proof variable. All three outputs use that binder. -/
theorem advance (e : Entry base params decl j c f w a) (i : Nat)
    (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy) (g : T B Γ goal)
    (out : EquationSteps.Equation B Γ) (answer : Spec.Equation) {condition : Prop}
    (next : ∀ inner, From A ⟨expr :: Γ,bindMethod hs (ctx.constructorHead (position j) (position i)) f w a,
      question ctx.enter (position j) (position (i+1)) (reopenUnder expr b) (under d) (under g) inner⟩ ↔
        condition ∧ Writes live.push answer inner) :
    Advances A hs ctx (position j) (position i) f w a b d g out ↔
      (MinorType.Permits ctx.flag c.fields ∧ condition) ∧
      Writes live (ConstructorEquation.close [((decl.minorType j c).liftN m)] answer) out := by
  obtain ⟨n,domain⟩ := Option.isSome_iff_exists.mp
    ((write_iff layout.width _).mpr (layout.valid.minorType e.member))
  have written : live.write ((decl.minorType j c).liftN m) = some n := (layout.gap.write _).trans domain
  rw [EquationRendering.abstract_iff written]
  unfold Advances
  simp only [under_position]
  constructor
  · rintro ⟨n',inner,hit,minor,more⟩
    obtain ⟨allowed,domain'⟩ := (minor_at lib layout e n').mp minor
    cases Option.some.inj (written.symm.trans domain')
    obtain ⟨rest,writtenRest⟩ := (next _).mp more
    exact ⟨⟨allowed,rest⟩,inner,hit,writtenRest⟩
  · rintro ⟨⟨allowed,rest⟩,inner,hit,more⟩
    exact ⟨n,inner,hit,(minor_at lib layout e n).mpr ⟨allowed,written⟩,(next _).mpr ⟨rest,more⟩⟩

end MethodContext
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
