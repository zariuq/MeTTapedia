module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodInput
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A constructor method at any prefix of its fields

The fields that mention the mutual family require recursive
hypotheses. The hypotheses form a second telescope after the fields.
The constructor, motive and remaining obligation are moved through
each new argument together.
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

namespace MinorType

open Elimination (under)
open ContainerInstance (shift substitute applyArgs)
open UnseenValues (head)
open AppliedFamily (field appAt)
open ParametricSource (ParameterTerms)
open AtMotive (along)
open ScopedConstructors (arguments Width write_iff)
open FieldIndices (Scope)
open MotiveTable (Table Positions ArgsIn former member later)
open MinorInputs (ask)
open DeclaredFeatures (recTy recurs)
open MethodContinuation (insert)
open MethodInput (inputs)
open Mettapedia.Languages.Lean
open Spec.InductDecl (FieldsScoped)
open Spec.Expr (forallTel liftTel)
open Spec.FieldPrefix (close hypotheses target)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ} {A : ClosedJudgment Judged B → Prop}
  {hs : Facts Judged B Γ} {owner : T B Γ head} {params values saved : ArgsIn B Γ}
  {decl : InductDecl} {fs rest : List Spec.Field} {f : Spec.Field}
  {j : Nat} {c : Spec.Constructor} {a : T B Γ expr}

/-- One constructor can require recursion but cannot by itself
require that the entire mutual block is nonrecursive. -/
def Permits (r : T B Γ recTy) (fs : List Spec.Field) :=
  ∀ f ∈ fs, ∀ ws i is, f.kind = .recursive ws i is → r = recurs

theorem always (fs : List Spec.Field) : Permits (B := B) (Γ := Γ) recurs fs :=
  fun _ _ _ _ _ _ => rfl

theorem after_plain (simple : f.kind = .nonrecursive) (r : T B Γ recTy) :
    Permits r (f :: fs) ↔ Permits (under r) fs := by
  constructor
  · intro known g mem ws i is kind
    rw [known g (List.mem_cons_of_mem _ mem) ws i is kind]
    rfl
  · intro known g mem ws i is kind
    rcases List.mem_cons.mp mem with rfl | later
    · rw [simple] at kind; contradiction
    exact rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) expr)
      (show under r = under recurs from known _ later _ _ _ kind)

theorem at_recursive {ws i is} (kind : f.kind = .recursive ws i is) (r : T B Γ recTy) :
    Permits r (f :: fs) ↔ r = recurs := by
  constructor
  · exact fun known => known f List.mem_cons_self _ _ _ kind
  · rintro rfl
    exact always _

def remaining (d : InductDecl) (j : Nat) (c : Spec.Constructor)
    (n : Nat) (fs : List Spec.Field) : Spec.Expr :=
  forallTel (liftTel d.ntypes n (fs.map fun f => d.toRec f.type))
    (close (hypotheses d c.fields) (target d j c))

theorem remaining_cons (decl : InductDecl) (j : Nat) (c : Spec.Constructor)
    (n : Nat) (f : Spec.Field) (fs : List Spec.Field) :
    remaining decl j c n (f :: fs) = .forallE ((decl.toRec f.type).liftN decl.ntypes n)
      (remaining decl j c (n+1) fs) := rfl

theorem emits {w y : T B Γ expr} {x q : Spec.Expr} (dom : env.write x = some w) :
    env.write (.forallE x q) = some y ↔
      ∃ z, y = field w z ∧ env.push.write q = some z := by
  rw [EveryProduct.written_field,dom]
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨_,z,rfl,tail,eq⟩
    exact ⟨z,eq,tail⟩
  · rintro ⟨z,eq,tail⟩
    exact ⟨w,z,rfl,tail,eq⟩

theorem next_argument {n : Nat} {x : T B Γ expr} (ready :
    env.write (FieldPrefix.constructor decl j c decl.ntypes n) = some x) :
    env.push.write (FieldPrefix.constructor decl j c decl.ntypes (n+1)) = some (MotiveTelescope.applied x) := by
  rw [← FieldPrefix.next_constructor]
  exact ScopeShift.apply_fresh ready

variable [DecidableEq V] (ok : MinorSteps.Scope A hs)
    (tab : Table hs owner params values)
include ok tab

theorem terminal {p : T B Γ expr} (selected : values[j]? = some p)
    (xs : ArgsIn B Γ) (r : T B Γ recTy) (w op n : T B Γ expr) (h : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask r (member owner j) (along (former j params) xs) w op h n⟩ ↔
      n = substitute h (appAt noSorts (applyArgs p xs) op) := by
  rw [MinorSteps.last ok _ _ ((MotiveTable.root _ _).along_args _) w op h n]
  constructor
  · rintro ⟨q,i,hit,ans⟩
    obtain ⟨_,got,rfl⟩ := (MotiveTable.select ok.library ok.ctx tab _ _).mp hit
    cases Option.some.inj (selected.symm.trans got)
    rw [MinorInputs.atIndex,show substitute (along (.var .zero) xs) p =
      applyArgs p xs from RecursiveArguments.supply_args _ _] at ans
    exact ans
  · intro eq
    refine ⟨p,along (.var .zero) xs,(MotiveTable.select ok.library ok.ctx tab _ _).mpr
      ⟨rfl,selected,rfl⟩,?_⟩
    rw [MinorInputs.atIndex,show substitute (along (.var .zero) xs) p =
      applyArgs p xs from RecursiveArguments.supply_args _ _]
    exact eq

theorem finish (length : values.length = decl.ntypes) (positions : Positions env c.fields.length values)
    (inside : j < decl.ntypes)
    (ctor : env.write (FieldPrefix.constructor decl j c decl.ntypes c.fields.length) = some a)
    (pending : arguments env (hypotheses decl c.fields) = some saved)
    {b w} (rendering : inputs decl decl.ntypes j c env params c.fields.length [] = some (b,w))
    (r : T B Γ recTy) (n : T B Γ expr) :
    From A ⟨Γ,hs,ask r (member owner j) b w a (insert saved) n⟩ ↔
      env.write (remaining decl j c c.fields.length []) = some n := by
  obtain ⟨p,slot,read⟩ := positions.fields (i := j) (length.symm ▸ inside)
  rw [length] at read
  obtain ⟨xs,_,args,_,same⟩ := MethodInput.finish.mp rendering
  cases same
  have reached : env.write (target decl j c) = some (appAt noSorts (applyArgs p xs) a) := by
    rw [target,Scope.write,RecursiveArguments.applies args read,ctor]
    rfl
  change _ ↔ env.write (close _ _) = some n
  rw [terminal ok tab slot,MethodContinuation.hypotheses pending reached,Option.some.injEq,eq_comm]


/-- Strip a recursive field. A successful lookup has to name its
member. The unique permitted hypothesis is appended to the accumulator
under the fresh field before moving on. -/
theorem recursion (length : values.length = decl.ntypes) (positions : Positions env fs.length values)
    (width : Width env (decl.nparams + decl.ntypes + fs.length))
    (fields : FieldsScoped decl decl.nparams (fs ++ [f]))
    {i : Nat} {ws is : List Spec.Expr} {ts : Determined.Telescope B Γ}
    (acts : f.kind = .recursive ws i is)
    (given : FieldSupply.read env decl decl.ntypes fs.length fs.length ws is = some ts)
    (r : T B Γ recTy) (d : T B Γ head) (w : T B Γ expr)
    (b : T B (head :: expr :: Γ) expr) (t : T B (expr :: Γ) expr)
    (op n : T B Γ expr) (h : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask r d (field (RecursiveArguments.family ts (former i params)) (swapFirst b))
        (field w t) op h n⟩ ↔
      r = recurs ∧ ∃ y m,
        env.push.write (decl.ihType (fs.length+1) (fs.length,ws,i,is)) = some y ∧
        n = field w m ∧
        From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask recurs (under d) b t (MotiveTelescope.applied op)
            (MinorInputs.add (reopenUnder expr h) y) m⟩ := by
  rw [MinorSteps.recursive ok _ _ (MinorSteps.dependent (MotiveTable.root i params) ts)]
  have equality := (FieldSupply.hypothesis ok.library ok.ctx tab width length positions fields acts given).2
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,p,e,v,m,dom,call,body⟩
    refine ⟨substitute e (under p),m,?_,dom,body⟩
    exact (equality _).mp ⟨z,p,e,v,call,rfl⟩
  · rintro ⟨y,m,encoded,dom,body⟩
    obtain ⟨z,p,e,v,call,rfl⟩ := (equality y).mpr encoded
    exact ⟨z,p,e,v,m,dom,call,body⟩

omit ok tab [DecidableEq V] in
theorem no_extra {env : Scope B Γ} {saved : ArgsIn B Γ}
    (pending : arguments env (hypotheses decl fs) = some saved)
    (simple : f.kind = .nonrecursive) :
    arguments env.push (hypotheses decl (fs ++ [f])) = some (later saved) := by
  rw [FieldPrefix.hypotheses_snoc,FieldPrefix.entry,simple]
  exact (by simpa using MethodContinuation.lift pending)

omit ok tab [DecidableEq V] in
theorem one_more {env : Scope B Γ} {saved : ArgsIn B Γ}
    (pending : arguments env (hypotheses decl fs) = some saved)
    {i : Nat} {ws is : List Spec.Expr} {y : T B (expr :: Γ) expr}
    (acts : f.kind = .recursive ws i is)
    (extra : env.push.write (decl.ihType (fs.length+1) (fs.length,ws,i,is)) = some y) :
    arguments env.push (hypotheses decl (fs ++ [f])) = some (later saved ++ [y]) := by
  rw [FieldPrefix.hypotheses_snoc,FieldPrefix.entry,acts]
  exact MethodContinuation.single (MethodContinuation.lift pending) extra


/-- The outstanding part of a method is determined by the fields
already bound, the accumulated hypotheses, and the remaining inputs.
The saved list is in the current scope and in constructor order. -/
theorem type_iff (length : values.length = decl.ntypes) (positions : Positions env fs.length values)
    (width : Width env (decl.nparams + decl.ntypes + fs.length))
    (inside : j < decl.ntypes) (fields : FieldsScoped decl decl.nparams c.fields)
    (split : fs ++ rest = c.fields)
    (ctor : env.write (FieldPrefix.constructor decl j c decl.ntypes fs.length) = some a)
    (pending : arguments env (hypotheses decl fs) = some saved)
    {b w} (rendering : inputs decl decl.ntypes j c env params fs.length rest = some (b,w))
    (r : T B Γ recTy) (n : T B Γ expr) :
    From A ⟨Γ,hs,ask r (member owner j) b w a (insert saved) n⟩ ↔
      Permits r rest ∧ env.write (remaining decl j c fs.length rest) = some n := by
  induction rest generalizing Γ fs with
  | nil =>
    rw [List.append_nil] at split
    subst fs
    rw [finish ok tab length positions inside ctor pending rendering]
    exact (and_iff_right (by simp [Permits])).symm
  | cons top rest ih =>
    obtain ⟨abstracted,w',tail,actual,domain,read,same⟩ := MethodInput.start.mp rendering
    cases same
    have progress : (fs ++ [top]) ++ rest = c.fields := by simpa using split
    have allFields : FieldsScoped decl decl.nparams ((fs ++ [top]) ++ rest) := by
      rw [progress]
      exact fields
    have prefixFields := (MethodInput.split_fields allFields).1
    have next (more : ArgsIn B (expr :: Γ))
        (held : arguments env.push (hypotheses decl (fs ++ [top])) = some more)
        (flag : T B (expr :: Γ) recTy) (m : T B (expr :: Γ) expr) :
        From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask flag (under (member owner j)) tail actual (MotiveTelescope.applied a) (insert more) m⟩ ↔
        Permits flag rest ∧ env.push.write (remaining decl j c (fs.length+1) rest) = some m := by
      rw [MotiveTable.after_member]
      have result := ih ok.weaken tab.weaken (fs := fs ++ [top]) (env := env.push)
        (a := MotiveTelescope.applied a) (b := tail) (w := actual)
        (by simpa [later] using length)
        (by simpa only [List.length_append,List.length_singleton] using positions.push)
        (by simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using width.push)
        progress
        (by simpa only [List.length_append,List.length_singleton] using next_argument ctor)
        held (by simpa only [List.length_append,List.length_singleton] using read)
        flag m
      simpa only [List.length_append,List.length_singleton] using result
    rw [remaining_cons]
    cases how : top.kind with
    | nonrecursive =>
      obtain ⟨x,dom,equal⟩ := (MethodInput.plain how).mp domain
      cases equal
      rw [MinorSteps.plain ok,MethodContinuation.apply_after,after_plain how,emits dom]
      have more := next _ (no_extra pending how) (under r)
      constructor
      · rintro ⟨m,eq,step⟩
        obtain ⟨allows,written⟩ := (more m).mp step
        exact ⟨allows,m,eq,written⟩
      · rintro ⟨allows,m,eq,written⟩
        exact ⟨m,eq,(more m).mpr ⟨allows,written⟩⟩
    | recursive ws i is =>
      obtain ⟨x,ts,dom,given,equal⟩ := (MethodInput.recursive how).mp domain
      cases equal
      rw [recursion ok tab length positions width prefixFields how given,
        MethodContinuation.apply_after,at_recursive how,emits dom]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨y,m,encoded,eq,step⟩
        rw [MethodContinuation.add] at step
        exact ⟨m,eq,((next _ (one_more pending how encoded) recurs m).mp step).2⟩
      · rintro ⟨m,eq,written⟩
        have result := FieldSupply.hypothesis ok.library ok.ctx tab width length positions prefixFields how given
        obtain ⟨y,supplied,_⟩ := result.1
        have encoded := (result.2 y).mp supplied
        refine ⟨y,m,encoded,eq,?_⟩
        rw [MethodContinuation.add]
        exact (next _ (one_more pending how encoded) recurs m).mpr ⟨always _,written⟩


/-- The selected constructor supplied to the initial minor judgment.
Its continuation is the identity on the eventual result. -/
def Forms (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (env : Scope B Γ) (owner : T B Γ head) (params : ArgsIn B Γ)
    (decl : InductDecl) (j : Nat) (c : Spec.Constructor) (r : T B Γ recTy)
    (n : T B Γ expr) : Prop :=
  ∃ b w a, inputs decl decl.ntypes j c env params 0 c.fields = some (b,w) ∧
    env.write (FieldPrefix.constructor decl j c decl.ntypes 0) = some a ∧
    From A ⟨Γ,hs,ask r (member owner j) b w a (.var .zero) n⟩

omit ok tab [DecidableEq V] in
theorem writable (valid : decl.Scoped) (j : Nat) (c : Spec.Constructor)
    (width : Width env (decl.nparams + decl.ntypes)) :
    ∃ a, env.write (FieldPrefix.constructor decl j c decl.ntypes 0) = some a := by
  apply Option.isSome_iff_exists.mp
  apply (write_iff width _).mpr
  unfold FieldPrefix.constructor
  rw [Nat.zero_add]
  exact InductDecl.closedN_toRec (valid.ctorApp j c (fun _ h => by cases h))

/-- The full constructor method. A successful answer determines the
corresponding type in the independent indexed declaration, and every
such representation can be recovered when the block permits recursion
at all the required positions. -/
theorem agrees (length : values.length = decl.ntypes) (positions : Positions env 0 values)
    (width : Width env (decl.nparams + decl.ntypes))
    (valid : decl.Scoped) (ctor : (j,c) ∈ decl.ctors) (r : T B Γ recTy) (n : T B Γ expr) :
    Forms A hs env owner params decl j c r n ↔
      Permits r c.fields ∧ env.write (decl.minorType j c) = some n := by
  obtain ⟨⟨b,w⟩,written⟩ := MethodInput.available (fs := []) params valid ctor (List.nil_append _) width
  obtain ⟨a,arg⟩ := writable valid j c width
  have result := type_iff ok tab (fs := []) (saved := []) length positions width
    (InductDecl.lt_ntypes_of_mem_ctors ctor) (valid.fields _ ctor)
    (List.nil_append _) arg rfl written r n
  have same : remaining decl j c 0 c.fields = decl.minorType j c := FieldPrefix.minor ..
  change From A ⟨Γ,hs,ask r (member owner j) b w a (.var .zero) n⟩ ↔
    Permits r c.fields ∧ env.write (remaining decl j c 0 c.fields) = some n at result
  rw [same] at result
  constructor
  · rintro ⟨b',w',a',shown,subject,found⟩
    cases written.symm.trans shown
    cases arg.symm.trans subject
    exact result.mp found
  · exact fun ready => ⟨b,w,a,written,arg,result.mpr ready⟩

theorem determined (length : values.length = decl.ntypes) (positions : Positions env 0 values)
    (width : Width env (decl.nparams + decl.ntypes))
    (valid : decl.Scoped) (ctor : (j,c) ∈ decl.ctors) (r : T B Γ recTy) :
    (∃! n, Forms A hs env owner params decl j c r n) ↔ Permits r c.fields := by
  constructor
  · rintro ⟨n,found,_⟩
    exact ((agrees ok tab length positions width valid ctor r n).mp found).1
  · intro flag
    obtain ⟨n,written⟩ := Option.isSome_iff_exists.mp
      ((write_iff width _).mpr (valid.minorType ctor))
    refine ⟨n,(agrees ok tab length positions width valid ctor r n).mpr ⟨flag,written⟩,?_⟩
    intro m found
    have other := (agrees ok tab length positions width valid ctor r m).mp found
    exact Option.some.inj (other.2.symm.trans written)

theorem recursion_required (length : values.length = decl.ntypes) (positions : Positions env 0 values)
    (width : Width env (decl.nparams + decl.ntypes))
    (valid : decl.Scoped) (ctor : (j,c) ∈ decl.ctors)
    (hasField : f ∈ c.fields) {xs i is} (kind : f.kind = .recursive xs i is)
    (n : T B Γ expr) :
    ¬ Forms A hs env owner params decl j c (DeclaredFeatures.simpleAt noSorts) n := by
  intro answer
  have flag := (agrees ok tab length positions width valid ctor _ _).mp answer
  cases flag.1 f hasField xs i is kind

end MinorType
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
