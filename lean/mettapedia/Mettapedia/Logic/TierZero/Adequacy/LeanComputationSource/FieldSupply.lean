module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopeMove
public import Mettapedia.Languages.Lean.Spec.FieldPrefix
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Supplying the recursor at the field that introduced an obligation

The recursive judgment returns a name, a motive, a hypothesis family
and a value family. Their first two outputs are reconstructed from
the table before the last two are used in a method or equation.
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

namespace FieldSupply

open Elimination (under)
open ContainerInstance (shift substitute)
open AppliedFamily (field appAt)
open UnseenValues (head)
open ParametricSource (ParameterTerms)
open Determined (Telescope)
open RecursiveArguments (family plug Supplied)
open ScopedConstructors (Width product)
open FieldIndices (Scope)
open MotiveTable (Table Positions ArgsIn former member later)
open RecursiveOccurrences (ask)
open Mettapedia.Languages.Lean
open Spec.RecursiveApplication
open Spec.InductDecl (FieldsScoped)
open Spec.Expr (liftTel)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ} {A : ClosedJudgment Judged B → Prop}
  {hs : Facts Judged B Γ} {owner : T B Γ head} {params values : ArgsIn B Γ}
  {decl : InductDecl} {fs : List Spec.Field} {f : Spec.Field}
  {ws is : List Spec.Expr} {j : Nat} {ts : Telescope B Γ}

noncomputable def read (env : Scope B Γ) (decl : InductDecl)
    (block nf pos : Nat) (ws is : List Spec.Expr) :=
  product (arguments decl block nf pos ws.length is) env (domains decl block nf pos ws)

theorem at_field (block : Nat)
    (width : Width env (decl.nparams + block + fs.length))
    (fields : FieldsScoped decl decl.nparams (fs ++ [f]))
    (recursive : f.kind = .recursive ws j is) :
    ∃ t, read env decl block fs.length fs.length ws is = some t := by
  obtain ⟨_,last⟩ := Spec.FieldPrefix.fields_snoc.mp fields
  obtain ⟨_,bound,indices⟩ := last.2 ws j is recursive
  apply Option.isSome_iff_exists.mp
  apply (ScopedConstructors.product_iff width _ _).mpr
  refine ⟨((bound.map InductDecl.closedN_toRec).liftTel.liftTel).mono (by omega),?_⟩
  intro i occurs
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp occurs
  apply (((InductDecl.closedN_toRec (indices z mem)).liftN _ _).liftN _ _).mono
  rw [arity]
  omega

theorem under_field {block : Nat}
    (given : read env decl block fs.length fs.length ws is = some ts) :
    read env.push decl block (fs.length+1) fs.length ws is = some (TelescopeMove.raise ts) := by
  rw [read,
      ← FieldPrefix.more_domains _ _ _ _ _ (by omega),
      ← FieldPrefix.more_indices _ _ _ _ _ _ (by omega)]
  have moved := TelescopeMove.push env (domains decl block fs.length fs.length ws)
    (arguments decl block fs.length fs.length ws.length is)
  rw [arity] at moved
  exact moved.trans (congrArg (Option.map TelescopeMove.raise) given)

variable [DecidableEq V]

/-- At the premise of the method or equation the freshly introduced
field is the newest variable. The family and its motive are both
outputs of the lookup. Their values cannot be chosen by the caller. -/
def SuppliedAtField (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (side : Form) (op : T B Γ head → T B Γ expr → T B Γ expr)
    (b : T B (head :: Γ) expr) (y : T B (expr :: Γ) expr) : Prop :=
  ∃ z p e v, From A ⟨expr :: Γ,FamilyFormation.below expr hs,
      ask (reopenUnder expr b) (.var .zero) (under z) (under p) e v⟩ ∧
    plug side (e,v) (under (op z p)) = y

variable (external : FamilyDependence.External A) (active : FamilyDependence.Local hs)
    (table : Table hs owner params values)
include external active table

theorem inputs {z : T B Γ head} {p : T B Γ expr} {e v}
    (step : From A ⟨expr :: Γ,FamilyFormation.below expr hs,
      ask (reopenUnder expr (family ts (former j params))) (.var .zero) (under z) (under p) e v⟩) :
    z = member owner j ∧ values[j]? = some p := by
  rw [TelescopeMove.raise_family,MotiveTable.after_former] at step
  obtain ⟨which,slot⟩ := MotiveTable.selected external active.weaken table.weaken j _ step
  rw [← MotiveTable.after_member] at which
  rw [later,List.getElem?_map,Option.map_eq_some_iff] at slot
  obtain ⟨x,prior,same⟩ := slot
  have eq : x = p := AtMotive.shift_injective same
  rw [eq] at prior
  exact ⟨rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) expr) which,prior⟩

theorem specialize (side : Form) (op : T B Γ head → T B Γ expr → T B Γ expr)
    {block : Nat} (given : read env decl block fs.length fs.length ws is = some ts)
    {p : T B Γ expr} (memberSlot : values[j]? = some p) :
    SuppliedAtField A hs side op (family ts (former j params)) =
      Supplied A (FamilyFormation.below expr hs) env.push (former j (later params))
        (member (under owner) j) (under p) side
        (domains decl block (fs.length+1) fs.length ws)
        (arguments decl block (fs.length+1) fs.length ws.length is)
        (.bvar 0) (under (op (member owner j) p)) := by
  have moved : read env.push decl block (fs.length+1) fs.length ws is =
      some (TelescopeMove.raise ts) := under_field given
  unfold read at moved
  funext y
  apply propext
  constructor
  · rintro ⟨z,q,e,v,step,answer⟩
    obtain ⟨rfl,slot⟩ := inputs external active table step
    cases Option.some.inj (memberSlot.symm.trans slot)
    rw [TelescopeMove.raise_family,MotiveTable.after_former,MotiveTable.after_member] at step
    exact ⟨_,.var .zero,(e,v),moved,rfl,step,answer⟩
  · rintro ⟨t,a,⟨e,v⟩,written,arg,step,answer⟩
    cases Option.some.inj (moved.symm.trans written)
    have newest : a = .var .zero := Option.some.inj arg.symm
    subst a
    refine ⟨member owner j,p,e,v,?_,answer⟩
    rw [TelescopeMove.raise_family,MotiveTable.after_former,MotiveTable.after_member]
    exact step


theorem hypothesis
    (width : Width env (decl.nparams + decl.ntypes + fs.length))
    (length : values.length = decl.ntypes) (positions : Positions env fs.length values)
    (fields : FieldsScoped decl decl.nparams (fs ++ [f]))
    (recursive : f.kind = .recursive ws j is)
    (given : read env decl decl.ntypes fs.length fs.length ws is = some ts) :
    let query := SuppliedAtField A hs .hypothesis (fun _ p => p) (family ts (former j params))
    (∃! y, query y) ∧ ∀ y, query y ↔
      env.push.write (decl.ihType (fs.length+1) (fs.length,ws,j,is)) = some y := by
  have occurs := FieldPrefix.entered (fs := fs) recursive
  have inside := (InductDecl.Scoped.recField fields occurs).2.1
  obtain ⟨p,found,_⟩ := positions.fields (i := j) (by rw [length]; exact inside)
  have laterSlot : (later values)[j]? = some (under p) := by simp [later,found]
  have ctx := table.weaken.context external active.weaken laterSlot
  have position := positions.push laterSlot
  rw [later,List.length_map,length] at position
  have result := RecursiveArguments.ih_type ctx fields occurs (env := env.push)
    (by simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using width.push)
    (by simpa only [List.length_append,List.length_singleton] using position)
  simp only [List.length_append,List.length_singleton,show fs.length+1-1-fs.length = 0 by omega] at result
  rw [specialize external active table .hypothesis (fun _ p => p) given found]
  exact result

/-- At the computation equation the operator is the recursor at the
chosen member. A later field must not change its parameters. -/
theorem value (op : T B Γ head → T B Γ expr)
    (width : Width env (decl.nparams + decl.ntypes + decl.nminors + fs.length))
    (length : values.length = decl.ntypes)
    (fields : FieldsScoped decl decl.nparams (fs ++ [f]))
    (recursive : f.kind = .recursive ws j is)
    (given : read env decl (decl.ntypes + decl.nminors) fs.length fs.length ws is = some ts)
    (staged : env.write (decl.recHead fs.length 0 j) = some (op (member owner j))) :
    let query := SuppliedAtField A hs .call (fun z _ => op z) (family ts (former j params))
    (∃! y, query y) ∧ ∀ y, query y ↔
      env.push.write (decl.ihValue (fs.length+1) (fs.length,ws,j,is)) = some y := by
  have occurs := FieldPrefix.entered (fs := fs) recursive
  have inside : j < values.length := by
    rw [length]
    exact (InductDecl.Scoped.recField fields occurs).2.1
  let p := values[j]
  have found : values[j]? = some p := List.getElem?_eq_getElem inside
  have laterSlot : (later values)[j]? = some (under p) := by simp [later,found]
  have ctx := table.weaken.context external active.weaken laterSlot
  have position : env.push.write (decl.recHead (fs ++ [f]).length 0 j) =
      some (under (op (member owner j))) := by
    rw [List.length_append,List.length_singleton,← FieldPrefix.move_recursor,
      ScopeShift.push_write,staged]
    rfl
  have result := RecursiveArguments.ih_value ctx fields occurs
    (by simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using width.push)
    position
  simp only [List.length_append,List.length_singleton,show fs.length+1-1-fs.length = 0 by omega] at result
  rw [specialize external active table .call (fun z _ => op z) given found]
  exact result

end FieldSupply
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
