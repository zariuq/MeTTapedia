module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationSteps
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MinorType
public import Mettapedia.Languages.Lean.Spec.ConstructorEquation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Three simultaneous outputs at a constructor

The head of the constructor's result determines the recursor
on the left and the motive of the equation. The right side must
use the chosen method and every pending recursive call.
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

namespace EquationRendering

open Elimination (under)
open ContainerInstance (shift substitute applyArgs)
open UnseenValues (head)
open AppliedFamily (field appAt)
open ParametricSource (ParameterTerms)
open AtMotive (along)
open ScopedConstructors (arguments Width write_iff)
open FieldIndices.Scope (lam)
open MotiveTable (Table Positions ArgsIn former member later)
open EquationSteps (wrap question result)
open MethodContinuation (invoke)
open MethodInput (inputs)
open Mettapedia.Languages.Lean
open Spec.ConstructorEquation (above body remaining method)
open Spec.InductDecl (FieldsScoped)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : FieldIndices.Scope B Γ} {A : ClosedJudgment Judged B → Prop}
  {hs : Facts Judged B Γ} {owner : T B Γ head} {params values saved : ArgsIn B Γ}
  {decl : InductDecl} {fs rest : List Spec.Field} {f : Spec.Field}
  {j m n : Nat} {c : Spec.Constructor} {a z : T B Γ expr} {s : T B (head :: Γ) expr}

/-- The declaration fixes universe arity and safety. These three
components are the expression-valued outputs of the judgment. -/
def Writes (env : FieldIndices.Scope B Γ) (eq : Spec.Equation) (out : EquationSteps.Equation B Γ) :=
  env.write eq.lhs = some out.left ∧ env.write eq.rhs = some out.right ∧
  env.write eq.type = some out.type

theorem Writes.iff {eq : Spec.Equation} {e : EquationSteps.Equation B Γ} (ok : Writes env eq e)
    (out : EquationSteps.Equation B Γ) :
    Writes env eq out ↔ out = e := by
  constructor
  · intro shown
    have left := Option.some.inj (shown.1.symm.trans ok.1)
    have right := Option.some.inj (shown.2.1.symm.trans ok.2.1)
    have type := Option.some.inj (shown.2.2.symm.trans ok.2.2)
    cases out
    cases e
    congr
  · rintro rfl
    exact ok

theorem write_lambda {w y : T B Γ expr} {x q : Spec.Expr} (dom : env.write x = some w) :
    env.write (.lam x q) = some y ↔
      ∃ z, y = lam w z ∧ env.push.write q = some z := by
  rw [FieldIndices.Scope.write,dom]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨z,tail,eq⟩
    cases eq
    exact ⟨z,rfl,tail⟩
  · rintro ⟨z,rfl,tail⟩
    exact ⟨z,tail,rfl⟩

theorem abstract_iff {w : T B Γ expr} {x : Spec.Expr} (dom : env.write x = some w)
    (e : Spec.Equation) (out : EquationSteps.Equation B Γ) :
    Writes env (Spec.ConstructorEquation.close [x] e) out ↔
      ∃ inner, out = wrap w inner ∧ Writes env.push e inner := by
  obtain ⟨l,r,y⟩ := out
  change env.write (.lam x e.lhs) = some l ∧ env.write (.lam x e.rhs) = some r ∧
    env.write (.forallE x e.type) = some y ↔ _
  rw [write_lambda dom,write_lambda dom,MinorType.emits dom]
  constructor
  · rintro ⟨⟨a,rfl,one⟩,⟨b,rfl,two⟩,⟨t,rfl,three⟩⟩
    exact ⟨⟨a,b,t⟩,rfl,one,two,three⟩
  · rintro ⟨⟨a,b,t⟩,same,one,two,three⟩
    cases same
    exact ⟨⟨a,rfl,one⟩,⟨b,rfl,two⟩,⟨t,rfl,three⟩⟩

/-- At the start every recursor is supplied at the parameters,
motives and methods, in that order. No field has been consumed. -/
def Heads (env : FieldIndices.Scope B Γ) (owner : T B Γ head) (s : T B (head :: Γ) expr)
    (d : InductDecl) (n : Nat) :=
  ∀ i, i < d.ntypes → env.write (d.recHead n 0 i) = some (substitute s (member owner i))

theorem Heads.push (ready : Heads env owner s decl n) :
    Heads env.push (under owner) (reopenUnder expr s) decl (n+1) := by
  intro i known
  rw [← FieldPrefix.move_recursor,ScopeShift.push_write,ready i known,
    ← MotiveTable.after_member,substitute,substitute]
  exact congrArg some (fill_shifted expr (member owner i) s).symm

theorem constructor_next
    (ready : env.write (FieldPrefix.constructor decl j c (above decl) n) = some a) :
    env.push.write (FieldPrefix.constructor decl j c (above decl) (n+1)) =
      some (MotiveTelescope.applied a) := by
  rw [← FieldPrefix.next_constructor]
  exact ScopeShift.apply_fresh ready

theorem method_next (ready : env.write (method decl m n) = some z) :
    env.push.write (method decl m (n+1)) = some (MotiveTelescope.applied z) := by
  rw [← Spec.ConstructorEquation.method_step]
  exact ScopeShift.apply_fresh ready

theorem no_extra {env : FieldIndices.Scope B Γ} {saved : ArgsIn B Γ}
    (pending : arguments env (FieldPrefix.calls decl fs) = some saved)
    (simple : f.kind = .nonrecursive) :
    arguments env.push (FieldPrefix.calls decl (fs ++ [f])) = some (later saved) := by
  rw [FieldPrefix.calls_snoc,FieldPrefix.entry,simple]
  exact (by simpa using MethodContinuation.lift pending)

theorem one_more {env : FieldIndices.Scope B Γ} {saved : ArgsIn B Γ}
    (pending : arguments env (FieldPrefix.calls decl fs) = some saved)
    {i : Nat} {ws is : List Spec.Expr} {y : T B (expr :: Γ) expr}
    (acts : f.kind = .recursive ws i is)
    (extra : env.push.write (decl.ihValue (fs.length+1) (fs.length,ws,i,is)) = some y) :
    arguments env.push (FieldPrefix.calls decl (fs ++ [f])) = some (later saved ++ [y]) := by
  rw [FieldPrefix.calls_snoc,FieldPrefix.entry,acts]
  exact MethodContinuation.single (MethodContinuation.lift pending) extra

variable [DecidableEq V] (ok : EquationSteps.Scope A hs)
    (tab : Table hs owner params values)
include ok tab

theorem finish (length : values.length = decl.ntypes)
    (positions : Positions env (c.fields.length + decl.nminors) values)
    (inside : j < decl.ntypes)
    (recursors : Heads env owner s decl c.fields.length)
    (ctor : env.write (FieldPrefix.constructor decl j c (above decl) c.fields.length) = some a)
    (methodReady : env.write (method decl m c.fields.length) = some z)
    (pending : arguments env (FieldPrefix.calls decl c.fields) = some saved)
    {b w} (rendering : inputs decl (above decl) j c env params c.fields.length [] = some (b,w))
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question s b w a z (invoke saved) out⟩ ↔
      Writes env (body decl m j c) out := by
  obtain ⟨p,slot,read⟩ := positions.fields (i := j) (length.symm ▸ inside)
  rw [length] at read
  obtain ⟨xs,_,args,_,same⟩ := MethodInput.finish.mp rendering
  cases same
  have reached : Writes env (body decl m j c) (result s a z (invoke saved) (member owner j) p xs) := by
    refine ⟨?_,MethodContinuation.calls pending methodReady,?_⟩
    · simp only [body]
      rw [FieldIndices.Scope.write,RecursiveArguments.applies args (recursors _ inside),ctor]
      rfl
    · simp only [body]
      rw [FieldIndices.Scope.write,RecursiveArguments.applies args read,ctor]
      rfl
  rw [reached.iff,EquationSteps.terminal ok tab slot]


/-- The equation from any prefix of a constructor. The method is
partially applied to the fields already in scope. Its recursive calls
are still pending. No one of the three outputs can be chosen without
the other two. -/
theorem equation_iff
    (length : values.length = decl.ntypes)
    (positions : Positions env (fs.length + decl.nminors) values)
    (width : Width env (decl.nparams + above decl + fs.length))
    (inside : j < decl.ntypes) (fields : FieldsScoped decl decl.nparams c.fields)
    (split : fs ++ rest = c.fields)
    (recursors : Heads env owner s decl fs.length)
    (ctor : env.write (FieldPrefix.constructor decl j c (above decl) fs.length) = some a)
    (methodReady : env.write (method decl m fs.length) = some z)
    (pending : arguments env (FieldPrefix.calls decl fs) = some saved)
    {b w} (rendering : inputs decl (above decl) j c env params fs.length rest = some (b,w))
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question s b w a z (invoke saved) out⟩ ↔
      Writes env (remaining decl m j c fs.length rest) out := by
  induction rest generalizing Γ fs with
  | nil =>
    rw [List.append_nil] at split
    subst fs
    rw [Spec.ConstructorEquation.at_end]
    exact finish ok tab length positions inside recursors ctor methodReady pending rendering out
  | cons top rest ih =>
    obtain ⟨abstracted,w',tail,actual,domain,read,same⟩ := MethodInput.start.mp rendering
    cases same
    have progress : (fs ++ [top]) ++ rest = c.fields := by simpa using split
    have allFields : FieldsScoped decl decl.nparams ((fs ++ [top]) ++ rest) := by
      rw [progress]
      exact fields
    have prefixFields := (MethodInput.split_fields allFields).1
    have child (more : ArgsIn B (expr :: Γ))
        (held : arguments env.push (FieldPrefix.calls decl (fs ++ [top])) = some more)
        (inner : EquationSteps.Equation B (expr :: Γ)) :
        From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          question (reopenUnder expr s) tail actual (MotiveTelescope.applied a)
            (MotiveTelescope.applied z) (invoke more) inner⟩ ↔
        Writes env.push (remaining decl m j c (fs.length+1) rest) inner := by
      have result := ih ok.weaken tab.weaken (fs := fs ++ [top]) (env := env.push)
        (a := MotiveTelescope.applied a) (z := MotiveTelescope.applied z)
        (s := reopenUnder expr s) (b := tail) (w := actual)
        (by simpa [later] using length)
        (by rw [List.length_append,List.length_singleton,Nat.add_right_comm fs.length 1]; exact positions.push)
        (by simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using width.push)
        progress
        (by simpa only [List.length_append,List.length_singleton] using recursors.push)
        (by simpa only [List.length_append,List.length_singleton] using constructor_next ctor)
        (by simpa only [List.length_append,List.length_singleton] using method_next methodReady)
        held (by simpa only [List.length_append,List.length_singleton] using read)
        inner
      simpa only [List.length_append,List.length_singleton] using result
    rw [Spec.ConstructorEquation.next]
    cases how : top.kind with
    | nonrecursive =>
      obtain ⟨x,dom,equal⟩ := (MethodInput.plain how).mp domain
      cases equal
      rw [EquationSteps.plain ok,MethodContinuation.invoke_after,abstract_iff dom]
      apply exists_congr
      intro inner
      exact and_congr_right (fun _ => child _ (no_extra pending how) inner)
    | recursive ws i is =>
      obtain ⟨x,ts,dom,given,equal⟩ := (MethodInput.recursive how).mp domain
      cases equal
      have insideTarget := ((FieldPrefix.fields_snoc.mp prefixFields).2.2 _ _ _ how).1
      have call := FieldSupply.value ok.library ok.ctx tab (fun d => substitute s d)
        (env := env) (fs := fs) (decl := decl)
        (by rw [Nat.add_assoc decl.nparams decl.ntypes decl.nminors]; exact width)
        length prefixFields how given (recursors i insideTarget)
      rw [EquationSteps.recursive ok owner s (MinorSteps.dependent (MotiveTable.root i params) ts),
        MethodContinuation.invoke_after,abstract_iff dom]
      constructor
      · rintro ⟨x,inner,obtained,eq,step⟩
        rw [show EquationInputs.add (invoke (later saved)) x = invoke (later saved ++ [x]) from
          (MethodContinuation.invoke_last _ _).symm] at step
        have encoded := (call.2 x).mp obtained
        exact ⟨inner,eq,(child _ (one_more pending how encoded) inner).mp step⟩
      · rintro ⟨inner,eq,written⟩
        obtain ⟨x,obtained,_⟩ := call.1
        have encoded := (call.2 x).mp obtained
        refine ⟨x,inner,obtained,eq,?_⟩
        rw [show EquationInputs.add (invoke (later saved)) x = invoke (later saved ++ [x]) from
          (MethodContinuation.invoke_last _ _).symm]
        exact (child _ (one_more pending how encoded) inner).mpr written


/-- The starting question at method number m. The head context
contains the entire mutual block. The ordinary constructor carries
no variable for the block name. -/
def Forms (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (env : FieldIndices.Scope B Γ) (params : ArgsIn B Γ) (s : T B (head :: Γ) expr)
    (decl : InductDecl) (m j : Nat) (c : Spec.Constructor) (out : EquationSteps.Equation B Γ) : Prop :=
  ∃ b w a z, inputs decl (above decl) j c env params 0 c.fields = some (b,w) ∧
    env.write (FieldPrefix.constructor decl j c (above decl) 0) = some a ∧
    env.write (method decl m 0) = some z ∧
    From A ⟨Γ,hs,question s b w a z (.var .zero) out⟩

omit ok tab [DecidableEq V] in
theorem writable (valid : decl.Scoped) (j : Nat) (c : Spec.Constructor)
    (width : Width env (decl.nparams + above decl)) (known : m < decl.nminors) :
    (∃ a, env.write (FieldPrefix.constructor decl j c (above decl) 0) = some a) ∧
    (∃ z, env.write (method decl m 0) = some z) := by
  constructor <;> apply Option.isSome_iff_exists.mp <;> apply (write_iff width _).mpr
  · unfold FieldPrefix.constructor
    rw [Nat.zero_add]
    exact InductDecl.closedN_toRec (valid.ctorApp j c (fun _ h => by cases h))
  · simp only [method,RecursorProducts.applied,Spec.Expr.liftN_zero,
      Spec.Expr.bvarsFrom_zero,Spec.Expr.appN]
    apply Spec.closedN_bvar
    unfold above
    omega

/-- All three expression outputs are forced. Closing them over
the common outer binders gives the formula at this position of the
constructor equation table. -/
theorem agrees (length : values.length = decl.ntypes)
    (positions : Positions env decl.nminors values)
    (width : Width env (decl.nparams + above decl)) (valid : decl.Scoped)
    (ctor : (j,c) ∈ decl.ctors) (known : m < decl.nminors)
    (recursors : Heads env owner s decl 0) (out : EquationSteps.Equation B Γ) :
    Forms A hs env params s decl m j c out ↔
      Writes env (remaining decl m j c 0 c.fields) out := by
  obtain ⟨⟨b,w⟩,written⟩ := MethodInput.available (fs := []) params valid ctor (List.nil_append _) width
  obtain ⟨⟨a,arg⟩,⟨z,methodReady⟩⟩ := writable valid j c width known
  have result := equation_iff ok tab (fs := []) (saved := []) length
    (by simpa only [List.length_nil,Nat.zero_add] using positions) width
    (InductDecl.lt_ntypes_of_mem_ctors ctor) (valid.fields _ ctor)
    (List.nil_append _) recursors arg methodReady rfl written out
  constructor
  · rintro ⟨b',w',a',z',shown,subject,methodSlot,found⟩
    cases written.symm.trans shown
    cases arg.symm.trans subject
    cases methodReady.symm.trans methodSlot
    exact result.mp found
  · exact fun ready => ⟨b,w,a,z,written,arg,methodReady,result.mpr ready⟩

theorem determined (length : values.length = decl.ntypes)
    (positions : Positions env decl.nminors values)
    (width : Width env (decl.nparams + above decl)) (valid : decl.Scoped)
    (ctor : (j,c) ∈ decl.ctors) (known : m < decl.nminors)
    (recursors : Heads env owner s decl 0) :
    ∃! out, Forms A hs env params s decl m j c out := by
  obtain ⟨l,r,y⟩ := Spec.ConstructorEquation.in_scope valid ctor known
  obtain ⟨u,left⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr l)
  obtain ⟨v,right⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr r)
  obtain ⟨w,type⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr y)
  have encoded : Writes env (remaining decl m j c 0 c.fields) ⟨u,v,w⟩ := ⟨left,right,type⟩
  have result := agrees ok tab length positions width valid ctor known recursors
  exact ⟨_,(result _).mpr encoded,fun other q => (encoded.iff other).mp ((result _).mp q)⟩

theorem wrong_side (length : values.length = decl.ntypes)
    (positions : Positions env decl.nminors values)
    (width : Width env (decl.nparams + above decl)) (valid : decl.Scoped)
    (ctor : (j,c) ∈ decl.ctors) (known : m < decl.nminors)
    (recursors : Heads env owner s decl 0)
    {out : EquationSteps.Equation B Γ} (formed : Forms A hs env params s decl m j c out)
    {bad : T B Γ expr} (different : bad ≠ out.right) :
    ¬ Forms A hs env params s decl m j c {out with right := bad} := by
  intro changed
  have unique := determined ok tab length positions width valid ctor known recursors
  exact different (congrArg EquationSteps.Equation.right (unique.unique changed formed))

end EquationRendering
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
