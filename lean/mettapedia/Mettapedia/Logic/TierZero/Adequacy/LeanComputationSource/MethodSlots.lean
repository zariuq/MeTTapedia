module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodContext
public import Mettapedia.Languages.Lean.Spec.ConstructorOrder
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Identifying the bound method of an equation

Local constructor ordinals restart for each family. Method variables
are instead bound in one continuous telescope. Its reverse indices
select exactly the facts available in the local context.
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

namespace MethodSlots

open Elimination (under)
open ContainerInstance (substitute)
open UnseenValues (head)
open InductiveAdmission (goal)
open ConstructorLookup (pos)
open ScopeShift (Gap)
open FamilyIndices (outside)
open MethodContext (Entry Layout Library)
open MethodSteps (question)
open MethodInstances (bindMethod)
open EquationRendering (Writes)
open MotiveTable (ArgsIn Positions later member)
open RecursorFacts (method raiseFact)
open Introductions (Clear)
open FieldIndices.Scope (position)
open Mettapedia.Languages.Lean
open Spec.ConstructorOrder (Slot Separated)
open Spec.ConstructorEquation (above remaining)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {base live : FieldIndices.Scope B Γ}
    {params values : ArgsIn B Γ} {decl : InductDecl}
    {xs : List Slot} {s t : Slot} {n : Nat}
    {f : T B (head :: Γ) expr} {w a z : T B Γ expr}

noncomputable def name (ctx : MethodSteps.State B Γ) (s : Slot) : T B Γ head :=
  ctx.constructorHead (position s.family) (position s.ordinal)

theorem name_injective (eq : name ctx s = name ctx t) : s.address = t.address := by
  have separate {k i j l : T B Γ pos}
      (same : ctx.constructorHead k i = ctx.constructorHead j l) : k = j ∧ i = l := by
    cases same
    exact ⟨rfl,rfl⟩
  have distinct {i j : Nat} (same : position (B := B) (Ω := Γ) i = position j) : i = j :=
    (MotiveTable.member_unique (x := ctx.owner) (y := ctx.owner) (i := i) (j := j)
      (by unfold member; rw [same])).2
  obtain ⟨family,ordinal⟩ := separate eq
  exact Prod.ext (distinct family) (distinct ordinal)

theorem after_name (ctx : MethodSteps.State B Γ) (s : Slot) :
    under (name ctx s) = name ctx.enter s :=
  MethodContext.under_name _ _

/-- All recorded method facts come from positions already visited. -/
inductive Accounts (ctx : MethodSteps.State B Γ) (base live : FieldIndices.Scope B Γ)
    (params : ArgsIn B Γ) (decl : InductDecl) (xs : List Slot) : J B Γ → Prop
  | other {j} : Clear (judgment% "method") j → Accounts ctx base live params decl xs j
  | bound {n : Nat} {s : Slot} {f w a z} :
      xs[n]? = some s →
      Entry base params decl s.family s.ctor f w a →
      live.localAt (xs.length - 1 - n) = some z →
      Accounts ctx base live params decl xs (method (name ctx s) f w a z)

structure Table (hs : Facts Judged B Γ) (ctx : MethodSteps.State B Γ)
    (base live : FieldIndices.Scope B Γ) (params : ArgsIn B Γ)
    (decl : InductDecl) (xs : List Slot) : Prop where
  sound : ∀ j ∈ hs, Accounts ctx base live params decl xs j
  total : ∀ n s, xs[n]? = some s →
    ∃ f w a z, Entry base params decl s.family s.ctor f w a ∧
      live.localAt (xs.length - 1 - n) = some z ∧ method (name ctx s) f w a z ∈ hs

theorem Table.empty (visible : ∀ j ∈ hs, Clear (judgment% "method") j) :
    Table hs ctx base live params decl [] :=
  ⟨fun _ h => .other (visible _ h),fun _ _ h => by simp at h⟩

theorem after_method (ctx : MethodSteps.State B Γ) (s : Slot)
    (f : T B (head :: Γ) expr) (w a z : T B Γ expr) :
    raiseFact (method (name ctx s) f w a z) =
      method (name ctx.enter s) (reopenUnder expr f) (under w) (under a) (under z) := by
  rw [← after_name]
  rfl

theorem prior (found : xs[n]? = some s) (here : live.localAt (xs.length - 1 - n) = some z)
    (t : Slot) :
    (xs ++ [t])[n]? = some s ∧ live.push.localAt ((xs ++ [t]).length - 1 - n) = some (under z) := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  constructor
  · rw [List.getElem?_append_left inside,found]
  · have size : (xs ++ [t]).length - 1 - n = (xs.length - 1 - n) + 1 := by
      rw [List.length_append,List.length_singleton]
      omega
    rw [size]
    change (live.localAt _).map (fun x => under x) = _
    rw [here]
    rfl

theorem Accounts.weaken {j : J B Γ} (known : Accounts ctx base live params decl xs j) (t : Slot) :
    Accounts ctx.enter (outside base) live.push (later params) decl (xs ++ [t]) (raiseFact j) := by
  cases known with
  | other no => exact .other no
  | bound found entry here =>
    rw [after_method]
    obtain ⟨still,moved⟩ := prior found here t
    exact .bound still entry.further moved

theorem Table.enter (tab : Table hs ctx base live params decl xs)
    (entry : Entry base params decl t.family t.ctor f w a) :
    Table (bindMethod hs (name ctx t) f w a) ctx.enter (outside base)
      live.push (later params) decl (xs ++ [t]) := by
  have last : (xs ++ [t])[xs.length]? = some t := by simp
  have zero : live.push.localAt ((xs ++ [t]).length - 1 - xs.length) = some (.var .zero) := by
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,Nat.sub_self]
    rfl
  constructor
  · intro j hit
    rcases List.mem_cons.mp hit with rfl | earlier
    · rw [after_name]
      exact .bound last entry.further zero
    obtain ⟨k,old,rfl⟩ := List.mem_map.mp earlier
    exact (tab.sound _ old).weaken t
  · intro n s found
    by_cases inside : n < xs.length
    · rw [List.getElem?_append_left inside] at found
      obtain ⟨f,w,a,z,recorded,here,known⟩ := tab.total n s found
      exact ⟨_,_,_,_,recorded.further,(prior found here t).2,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,known,after_method _ _ _ _ _ _⟩)⟩
    have before := (List.getElem?_eq_some_iff.mp found).1
    rw [List.length_append,List.length_singleton] at before
    have eq : n = xs.length := by omega
    subst n
    cases found.symm.trans last
    refine ⟨_,_,_,_,entry.further,zero,?_⟩
    rw [← after_name]
    exact List.mem_cons_self


theorem Accounts.locate {c : T B Γ head}
    (stored : Accounts ctx base live params decl xs (method c f w a z)) :
    ∃ n s, xs[n]? = some s ∧ c = name ctx s ∧
      Entry base params decl s.family s.ctor f w a ∧ live.localAt (xs.length - 1 - n) = some z := by
  cases stored with
  | other no => exact (no rfl).elim
  | bound found entry value => exact ⟨_,_,found,rfl,entry,value⟩

theorem Table.none_here (tab : Table hs ctx base live params decl xs)
    (absent : ∀ t ∈ xs, s.address ≠ t.address) :
    method (name ctx s) f w a z ∉ hs := by
  intro hit
  obtain ⟨_,t,found,same,_⟩ := (tab.sound _ hit).locate
  exact absent t (List.mem_of_getElem? found) (name_injective same)

theorem Table.lookup (tab : Table hs ctx base live params decl xs)
    (separate : Separated xs) (found : xs[n]? = some s) :
    method (name ctx s) f w a z ∈ hs ↔
      Entry base params decl s.family s.ctor f w a ∧ live.localAt (xs.length - 1 - n) = some z := by
  constructor
  · intro hit
    obtain ⟨m,t,there,same,entry,value⟩ := (tab.sound _ hit).locate
    obtain ⟨rfl,rfl⟩ := separate.unique found there (name_injective same)
    exact ⟨entry,value⟩
  · rintro ⟨entry,value⟩
    obtain ⟨_,_,_,_,e,known,hit⟩ := tab.total n s found
    obtain ⟨rfl,rfl,rfl⟩ := entry.unique e
    cases Option.some.inj (value.symm.trans known)
    exact hit

/-- Switching the selected position changes the bound variable.
No comparison of field types is used for this distinction. -/
theorem not_another
    (roles : RecursorFacts.Scoped hs) (different : s.address ≠ t.address)
    (hit : method (name ctx s) f w a z ∈ hs) (f' w' a') :
    method (name ctx t) f' w' a' z ∉ hs := by
  intro other
  exact different (name_injective (roles.unique_method hit other).1)

theorem slot_zero (decl : InductDecl) (n : Nat) :
    live.write (ConstructorEquation.method decl n 0) = live.localAt (decl.nminors - 1 - n) := by
  simp only [ConstructorEquation.method,RecursorProducts.applied,Spec.Expr.liftN_zero,
    Spec.Expr.bvarsFrom_zero,Spec.Expr.appN]
  rfl

variable [DecidableEq V] (lib : MethodContext.Library A)
include lib

theorem no_future (clear : ∀ a ∈ hs, MethodDerivations.Clear a)
    (tab : Table hs ctx base live params decl xs)
    (absent : ∀ t ∈ xs, s.address ≠ t.address)
    (k i : T B Γ pos) (out : EquationSteps.Equation B Γ) :
    ¬ From A ⟨Γ,hs,question ctx k i ConstructorLookup.done ConstructorLookup.done
      (MethodSources.ruleOfAt noSorts (name ctx s)) out⟩ := by
  rw [MethodSteps.rule_goal (fun a h => (lib.separate a h).methods) clear]
  rintro ⟨_,_,_,_,used,_⟩
  exact tab.none_here absent ((RecursorFacts.method_iff lib.methods _ _ _ _ _).mp used)

variable (layout : Layout hs ctx base live params values decl decl.nminors)
    (tab : Table hs ctx base live params decl (ConstructorOrder.table decl))
include layout tab

omit layout in
theorem issued_iff (found : (ConstructorOrder.table decl)[n]? = some s) :
    From A ⟨Γ,hs,method (name ctx s) f w a z⟩ ↔
      Entry base params decl s.family s.ctor f w a ∧
      live.write (ConstructorEquation.method decl n 0) = some z := by
  rw [RecursorFacts.method_iff lib.methods,tab.lookup (ConstructorOrder.distinct decl) found,
    ConstructorOrder.length,slot_zero]

/-- At the end of the actual constructor table a requested equation
has exactly the three indexed results. The rule cannot draw its
constructor, its fields, and its method from separate declarations. -/
theorem equation (found : (ConstructorOrder.table decl)[n]? = some s)
    (heads : EquationRendering.Heads live ctx.owner ctx.recursors decl 0)
    (k i : T B Γ pos) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i ConstructorLookup.done ConstructorLookup.done
      (MethodSources.ruleOfAt noSorts (name ctx s)) out⟩ ↔
      Writes live (remaining decl n s.family s.ctor 0 s.ctor.fields) out := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [ConstructorOrder.length] at inside
  have ctor := List.mem_of_getElem? (ConstructorOrder.located found)
  have size := layout.current
  rw [Nat.add_assoc] at size
  have eq := EquationRendering.agrees (layout.rule lib) layout.table layout.length
    (MethodTransport.exposed layout.gap layout.slots) size layout.valid ctor inside heads out
  rw [← eq,MethodSteps.rule_goal (fun a h => (lib.separate a h).methods)
    (fun a h => (layout.locals.separate a h).methods)]
  constructor
  · rintro ⟨f,w,a,z,used,proof⟩
    obtain ⟨entry,methodSlot⟩ := (issued_iff lib tab found).mp used
    obtain ⟨terms,subject⟩ := entry.expose layout.gap
    exact ⟨_,_,_,_,terms,subject,methodSlot,proof⟩
  · rintro ⟨f,w,a,z,terms,subject,methodSlot,proof⟩
    obtain ⟨f',w',a',entry⟩ := Entry.present layout.valid ctor params layout.width
    obtain ⟨terms',subject'⟩ := entry.expose layout.gap
    cases Option.some.inj (terms'.symm.trans terms)
    cases Option.some.inj (subject'.symm.trans subject)
    exact ⟨_,_,_,_,(issued_iff lib tab found).mpr ⟨entry,methodSlot⟩,proof⟩

end MethodSlots
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
