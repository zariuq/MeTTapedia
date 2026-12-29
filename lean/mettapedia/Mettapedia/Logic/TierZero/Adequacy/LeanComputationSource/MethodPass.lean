module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodRows
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The whole method telescope

A complete paired constructor table introduces exactly the ordered
minor types in the indexed declaration. Both terminal questions
use this telescope. The proof descends on the syntax of the table.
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

namespace MethodPass

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head sortAt)
open InductiveAdmission (goal)
open ConstructorLookup (pos first following ctor done stop marker flag)
open ConstructorFormation (repeats)
open RepeatedRows (row)
open RecursorFacts (fresh motive)
open FamilyIndices (outside)
open FieldIndices.Scope (position)
open MotiveTable (ArgsIn member later)
open MethodContext (Entry Layout)
open MethodSteps (question)
open MethodInstances (bindMethod)
open MethodRows (Aligned Permits)
open MethodTargets (code HasMotive)
open EquationRendering (Writes)
open Mettapedia.Languages.Lean
open Spec.ConstructorOrder (Slot domains)
open Spec.ConstructorEquation (close above)
open Spec.RecursorQuestions (Request result)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {base live : FieldIndices.Scope B Γ}
    {params values : ArgsIn B Γ} {decl : InductDecl}
    {xs ys : List Slot} {j i : Nat} {s : Slot} {r : Request}
    {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy}

/-- The two lists have complementary roles. Only the prefix can
provide local method facts. Only the suffix still binds variables. -/
structure Prefix (hs : Facts Judged B Γ) (ctx : MethodSteps.State B Γ)
    (base live : FieldIndices.Scope B Γ) (params values : ArgsIn B Γ)
    (decl : InductDecl) (xs ys : List Slot) : Prop where
  split : xs ++ ys = ConstructorOrder.table decl
  layout : Layout hs ctx base live params values decl xs.length
  methods : MethodSlots.Table hs ctx base live params decl xs
  operators : MethodTargets.Applied live ctx.owner ctx.recursors decl (decl.nparams + decl.ntypes + xs.length)
  types : ∀ j, j < decl.ntypes → HasMotive hs live ctx.owner decl (decl.ntypes + xs.length) j

theorem Prefix.enter (pre : Prefix hs ctx base live params values decl xs (s :: ys))
    {f : T B (head :: Γ) expr} {w a : T B Γ expr}
    (entry : Entry base params decl s.family s.ctor f w a) :
    Prefix (bindMethod hs (MethodSlots.name ctx s) f w a) ctx.enter
      (outside base) live.push (later params) (later values) decl (xs ++ [s]) ys := by
  refine ⟨?_,?_,pre.methods.enter entry,?_,?_⟩
  · rw [List.append_assoc,List.singleton_append,pre.split]
  · rw [List.length_append,List.length_singleton]
    exact pre.layout.enter _ _ _ _
  · rw [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact pre.operators.enter
  · intro j known
    rw [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact (pre.types j known).enter _

theorem Prefix.finish (pre : Prefix hs ctx base live params values decl xs []) :
    Layout hs ctx base live params values decl decl.nminors ∧
    MethodSlots.Table hs ctx base live params decl (ConstructorOrder.table decl) ∧
    MethodTargets.Applied live ctx.owner ctx.recursors decl (decl.nparams + decl.ntypes + decl.nminors) ∧
    ∀ j, j < decl.ntypes → HasMotive hs live ctx.owner decl (above decl) j := by
  have eq := pre.split
  rw [List.append_nil] at eq
  subst xs
  have layout := pre.layout
  have ops := pre.operators
  have types := pre.types
  rw [ConstructorOrder.length] at layout ops types
  exact ⟨layout,pre.methods,ops,types⟩

def answer (d : InductDecl) (n : Nat) (ys : List Slot) (r : Request) :=
  close (domains d n ys) (result d r)

theorem answer_next (d : InductDecl) (n : Nat) (ys : List Slot) (s : Slot) (r : Request) :
    answer d n (s :: ys) r =
      close [((d.minorType s.family s.ctor).liftN n)] (answer d (n+1) ys r) := by
  rw [answer,ConstructorOrder.domains_next,ConstructorEquation.prepend,answer]

theorem answer_end (d : InductDecl) (n : Nat) (r : Request) :
    answer d n [] r = result d r := by
  rfl

variable [DecidableEq V] (lib : MethodContext.Library A)
include lib

theorem at_end (pre : Prefix hs ctx base live params values decl xs []) (valid : r.valid decl)
    (j i : Nat) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx (position j) (position i) done done (code ctx r) out⟩ ↔
      Permits ctx [] ∧ Writes live (answer decl xs.length [] r) out := by
  obtain ⟨layout,methods,ops,types⟩ := pre.finish
  rw [MethodTargets.terminal lib layout methods ops types _ _ valid,answer_end]
  exact (and_iff_right (MethodRows.permits_empty ctx)).symm

theorem ordinary_marker (layout : Layout hs ctx base live params values decl xs.length)
    {expand : Bool} (allow : expand = true → ctx.flag = DeclaredFeatures.simpleAt noSorts)
    (known : ∃ n a x q, motive (member ctx.owner j) (sortAt noSorts n) a x q ∈ hs)
    (f : T B (head :: Γ) expr) (w : T B Γ expr) (b : T B (head :: Γ) seqTy)
    (d : T B Γ seqTy) (g : T B Γ goal) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx (position j) first
      (marker (shift head (flag expand)) (ctor f (stop b))) (marker (flag expand) (ctor w (stop d))) g out⟩ ↔
      From A ⟨Γ,hs,question ctx (position j) first (ctor f (stop b)) (ctor w (stop d)) g out⟩ := by
  obtain ⟨n,a,x,q,hit⟩ := known
  rw [MethodSteps.record (fun j h => (lib.separate j h).methods)
    (fun j h => (layout.locals.separate j h).methods)]
  refine ⟨fun h => h.2.2,fun tail => ⟨?_,⟨n,a,x,q,?_⟩,tail⟩⟩
  · have rules := DeclaredFeatures.introduces (D := From A) (pageOf logicText).derivesBy_closed
    cases expand with
    | false => exact rules.off _
    | true => rw [allow rfl]; exact rules.on
  · exact (RecursorFacts.motive_iff (fun j h => (lib.families j h).2.2) _ _ _ _ _).mpr hit


theorem bind_one {c : Spec.Constructor} {f : T B (head :: Γ) expr} {w a : T B Γ expr}
    (pre : Prefix hs ctx base live params values decl xs (⟨j,i,c⟩ :: ys))
    (entry : Entry base params decl j c f w a)
    (out : EquationSteps.Equation B Γ)
    (rest : ∀ inner, From A ⟨expr :: Γ,bindMethod hs (ctx.constructorHead (position j) (position i)) f w a,
      question ctx.enter (position j) (position (i+1)) (reopenUnder expr b) (under d)
        (code ctx.enter r) inner⟩ ↔
          Permits ctx.enter ys ∧ Writes live.push (answer decl (xs.length+1) ys r) inner) :
    MethodSteps.Advances A hs ctx (position j) (position i) f w a b d (code ctx r) out ↔
      Permits ctx (⟨j,i,c⟩ :: ys) ∧ Writes live (answer decl xs.length (⟨j,i,c⟩ :: ys) r) out := by
  rw [MethodRows.permits_next,answer_next]
  refine MethodContext.advance lib pre.layout entry i b d (code ctx r) out _ ?_
  rw [MethodTargets.code_enter]
  exact rest


/-- Reading the actual methods judgment over the two constructor
views is equivalent to closing the indexed answer over every
remaining minor, in order. All stored hypotheses stay local. -/
theorem agrees (valid : r.valid decl)
    (pre : Prefix hs ctx base live params values decl xs ys)
    (rows : Aligned hs ctx base params decl j i ys b d)
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx (position j) (position i) b d (code ctx r) out⟩ ↔
      Permits ctx ys ∧ Writes live (answer decl xs.length ys r) out := by
  generalize size : d.size = n
  induction n using Nat.strongRecOn generalizing Γ j i xs ys with
  | ind n ih =>
    subst n
    have clean := fun j h => (lib.separate j h).methods
    have quiet := fun j h => (pre.layout.locals.separate j h).methods
    cases rows with
    | finish j i => exact at_end lib pre valid j i out
    | @boundary j ys b d i tail =>
      rw [MethodSteps.boundary clean quiet]
      exact ih _ (MethodRows.smaller_boundary d) pre tail out rfl
    | @group j i ys b d tail =>
      rw [MethodSteps.restored_group clean quiet]
      exact ih _ (MethodRows.smaller_group d) pre tail out rfl
    | @record j ys f w b d expand allow known tail =>
      rw [position,ordinary_marker lib pre.layout allow known]
      exact ih _ (MethodRows.smaller_record (flag expand) (ctor w (stop d))) pre tail out rfl
    | @ordinary j i c f w ys b d named entry tail =>
      rw [MethodSteps.ordinary clean quiet]
      have present := (RecursorFacts.fresh_iff (hs := hs) lib.named _).mpr named
      unfold member at present
      rw [and_iff_right present]
      refine bind_one lib pre entry out ?_
      intro inner
      have sub := ih _ (MethodRows.smaller w d) (pre.enter entry) (tail.enter _) inner rfl
      rw [List.length_append,List.length_singleton] at sub
      exact sub
    | @restored j i c f w ys b d a x entry tail =>
      rw [MethodSteps.restored clean quiet]
      refine bind_one lib pre entry out ?_
      intro inner
      have sub := ih _ (MethodRows.smaller_restored x w d) (pre.enter entry) (tail.enter _) inner rfl
      rw [List.length_append,List.length_singleton] at sub
      exact sub


omit lib [DecidableEq V] in
theorem writable {n : Nat} {e : Spec.Equation} (scope : RecursorQuestions.ScopedAt n e)
    (width : ScopedConstructors.Width live n) :
    ∃! out, Writes live e out := by
  obtain ⟨l,left⟩ := Option.isSome_iff_exists.mp ((ScopedConstructors.write_iff width _).mpr scope.1)
  obtain ⟨v,right⟩ := Option.isSome_iff_exists.mp ((ScopedConstructors.write_iff width _).mpr scope.2.1)
  obtain ⟨y,type⟩ := Option.isSome_iff_exists.mp ((ScopedConstructors.write_iff width _).mpr scope.2.2)
  have ready : Writes live e ⟨l,v,y⟩ := ⟨left,right,type⟩
  exact ⟨_,ready,fun other => (ready.iff other).mp⟩

theorem whole (valid : r.valid decl)
    (pre : Prefix hs ctx base live params values decl [] (ConstructorOrder.table decl))
    (rows : Aligned hs ctx base params decl 0 0 (ConstructorOrder.table decl) b d)
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx first first b d (code ctx r) out⟩ ↔
      Permits ctx (ConstructorOrder.table decl) ∧ Writes live (close decl.minors (result decl r)) out := by
  have reached := agrees lib valid pre rows out
  rw [answer,List.length_nil,ConstructorOrder.domains_table] at reached
  exact reached

/-- Neither a free method in the library nor a different choice of
method at the end can supply a second answer. Every field requiring
recursion must be allowed, and that condition suffices. -/
theorem determined (valid : r.valid decl)
    (pre : Prefix hs ctx base live params values decl [] (ConstructorOrder.table decl))
    (rows : Aligned hs ctx base params decl 0 0 (ConstructorOrder.table decl) b d) :
    (∃! out, From A ⟨Γ,hs,question ctx first first b d (code ctx r) out⟩) ↔
      Permits ctx (ConstructorOrder.table decl) := by
  obtain ⟨out,ready,unique⟩ := writable (RecursorQuestions.after_motives pre.layout.valid valid)
    (live := live) pre.layout.current
  constructor
  · rintro ⟨other,hit,_⟩
    exact ((whole lib valid pre rows other).mp hit).1
  · intro authorized
    exact ⟨out,(whole lib valid pre rows out).mpr ⟨authorized,ready⟩,
      fun other hit => unique other ((whole lib valid pre rows other).mp hit).2⟩

theorem changed (valid : r.valid decl)
    (pre : Prefix hs ctx base live params values decl [] (ConstructorOrder.table decl))
    (rows : Aligned hs ctx base params decl 0 0 (ConstructorOrder.table decl) b d)
    {out other : EquationSteps.Equation B Γ}
    (hit : From A ⟨Γ,hs,question ctx first first b d (code ctx r) out⟩)
    (different : other ≠ out) :
    ¬ From A ⟨Γ,hs,question ctx first first b d (code ctx r) other⟩ := by
  intro altered
  have both := whole lib valid pre rows
  exact different ((((both _).mp hit).2.iff other).mp ((both _).mp altered).2)

end MethodPass
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
