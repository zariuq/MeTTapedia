module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodContinuation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Two presentations of a constructor inside a recursor

A traversal pairs the abstract family occurrences with their actual
field types. Both are part of the mathematical input and refer to
the same ordered telescope. No proof step is run by this traversal.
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

namespace MethodInput

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head)
open AppliedFamily (field)
open AtMotive (along)
open ScopedConstructors (arguments Width write_iff arguments_iff)
open FieldIndices (Scope)
open MotiveTable (ArgsIn former later)
open RecursiveArguments (family)
open Mettapedia.Languages.Lean
open Spec.InductDecl (FieldsScoped)
open Spec.FieldPrefix (returns)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ} {params : ArgsIn B Γ}
  {decl : InductDecl} {block j : Nat} {c : Spec.Constructor} {fs : List Spec.Field}
  {f : Spec.Field}

noncomputable section

abbrev Pair (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) :=
  T B (head :: Γ) expr × T B Γ expr

def original (d : InductDecl) (block j : Nat) (c : Spec.Constructor) :=
  (d.toRec (d.typeApp j c.fields.length c.ret)).liftN block c.fields.length

def domain (d : InductDecl) (block n : Nat) (env : Scope B Γ)
    (params : ArgsIn B Γ) (f : Spec.Field) : Option (Pair B Γ) := do
  let w ← env.write ((d.toRec f.type).liftN block n)
  match f.kind with
  | .nonrecursive => return (shift head w,w)
  | .recursive ws i is =>
    let ts ← FieldSupply.read env d block n n ws is
    return (family ts (former i params),w)

/-- Only the symbolic component depends on the fresh name of the
mutual block. The ordinary component uses the restored type in the
current signature, including an earlier container when applicable. -/
def inputs (d : InductDecl) (block j : Nat) (c : Spec.Constructor) :
    {Ω : List (Ty H V)} → Scope B Ω → ArgsIn B Ω → Nat → List Spec.Field → Option (Pair B Ω)
  | _,S,args,_,[] => do
    let endArgs ← arguments S (returns d c block)
    let result ← S.write (original d block j c)
    return (along (former j args) endArgs,result)
  | _,S,args,n,b :: bs => do
    let (a,t) ← domain d block n S args b
    let (body,next) ← inputs d block j c S.push (later args) (n+1) bs
    return (field a (swapFirst body),field t next)

end

theorem plain {n : Nat} (simple : f.kind = .nonrecursive) {z : Pair B Γ} :
    domain decl block n env params f = some z ↔
      ∃ w, env.write ((decl.toRec f.type).liftN block n) = some w ∧ z = (shift head w,w) := by
  rw [domain]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,simple]
  constructor
  · rintro ⟨w,ok,eq⟩
    cases eq
    exact ⟨w,ok,rfl⟩
  · rintro ⟨w,ok,rfl⟩
    exact ⟨w,ok,rfl⟩

theorem recursive {n i : Nat} {ws is : List Spec.Expr} (acts : f.kind = .recursive ws i is)
    {z : Pair B Γ} :
    domain decl block n env params f = some z ↔
      ∃ w ts, env.write ((decl.toRec f.type).liftN block n) = some w ∧
        FieldSupply.read env decl block n n ws is = some ts ∧ z = (family ts (former i params),w) := by
  rw [domain]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,acts]
  constructor
  · rintro ⟨x,one,y,two,eq⟩
    cases eq
    exact ⟨x,y,one,two,rfl⟩
  · rintro ⟨x,y,one,two,rfl⟩
    exact ⟨x,one,y,two,rfl⟩

theorem finish {n : Nat} {z : Pair B Γ} :
    inputs decl block j c env params n [] = some z ↔
      ∃ xs w, arguments env (returns decl c block) = some xs ∧
        env.write (original decl block j c) = some w ∧ z = (along (former j params) xs,w) := by
  rw [inputs]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,one,y,two,eq⟩
    cases eq
    exact ⟨x,y,one,two,rfl⟩
  · rintro ⟨x,y,one,two,rfl⟩
    exact ⟨x,one,y,two,rfl⟩

theorem start {n : Nat} {z : Pair B Γ} :
    inputs decl block j c env params n (f :: fs) = some z ↔
      ∃ a w b t, domain decl block n env params f = some (a,w) ∧
        inputs decl block j c env.push (later params) (n+1) fs = some (b,t) ∧
        z = (field a (swapFirst b),field w t) := by
  rw [inputs]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨a,w⟩,first,⟨b,t⟩,rest,eq⟩
    cases eq
    exact ⟨a,w,b,t,first,rest,rfl⟩
  · rintro ⟨a,w,b,t,first,rest,rfl⟩
    exact ⟨(a,w),first,(b,t),rest,rfl⟩

theorem split_fields {before rest : List Spec.Field} {k : Nat}
    (ok : FieldsScoped decl k (before ++ rest)) :
    FieldsScoped decl k before ∧ FieldsScoped decl (k + before.length) rest := by
  induction before generalizing k with
  | nil => exact ⟨trivial,ok⟩
  | cons field before ih =>
    rw [List.cons_append,FieldsScoped] at ok
    obtain ⟨prior,left⟩ := ih ok.2
    rw [FieldsScoped,List.length_cons,show k + (before.length + 1) = k+1+before.length by omega]
    exact ⟨⟨ok.1,prior⟩,left⟩

theorem present (params : ArgsIn B Γ)
    (width : Width env (decl.nparams + block + fs.length))
    (fields : FieldsScoped decl decl.nparams (fs ++ [f])) :
    ∃ z, domain decl block fs.length env params f = some z := by
  have scope := (Spec.FieldPrefix.fields_snoc.mp fields).2.1
  obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr
    (((InductDecl.closedN_toRec scope).liftN block fs.length).mono (by omega)))
  cases how : f.kind with
  | nonrecursive => exact ⟨_,(plain how).mpr ⟨w,ok,rfl⟩⟩
  | recursive ws j is =>
    obtain ⟨ts,tsOK⟩ := FieldSupply.at_field block width fields how
    exact ⟨_,(recursive how).mpr ⟨w,ts,ok,tsOK,rfl⟩⟩

theorem available (params : ArgsIn B Γ)
    (valid : decl.Scoped) (ctor : (j,c) ∈ decl.ctors) {rest : List Spec.Field}
    (split : fs ++ rest = c.fields) (width : Width env (decl.nparams + block + fs.length)) :
    ∃ z, inputs decl block j c env params fs.length rest = some z := by
  induction rest generalizing Γ fs with
  | nil =>
    rw [List.append_nil] at split
    subst fs
    have boundIndices : ∀ i ∈ c.ret, i.ClosedN (decl.nparams + c.fields.length) := valid.ret _ ctor
    have result : (original decl block j c).ClosedN (decl.nparams + block + c.fields.length) :=
      ((InductDecl.closedN_toRec (valid.typeApp j boundIndices)).liftN _ _).mono (by omega)
    have indices : ∀ i ∈ returns decl c block, i.ClosedN (decl.nparams + block + c.fields.length) := by
      intro i mem
      obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
      exact ((InductDecl.closedN_toRec (boundIndices x hit)).liftN _ _).mono (by omega)
    obtain ⟨xs,ready⟩ := Option.isSome_iff_exists.mp ((arguments_iff width _).mpr indices)
    obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp ((write_iff width _).mpr result)
    exact ⟨_,finish.mpr ⟨_,_,ready,ok,rfl⟩⟩
  | cons a rest ih =>
    have next : (fs ++ [a]) ++ rest = c.fields := by simpa using split
    have fields : FieldsScoped decl decl.nparams ((fs ++ [a]) ++ rest) := next.symm ▸ valid.fields _ ctor
    obtain ⟨⟨u,w⟩,dom⟩ := present params width (split_fields fields).1
    obtain ⟨⟨b,t⟩,tail⟩ := ih (later params) next (env := env.push)
      (by simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using width.push)
    rw [List.length_append,List.length_singleton] at tail
    exact ⟨_,start.mpr ⟨u,w,b,t,dom,tail,rfl⟩⟩

end MethodInput
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
