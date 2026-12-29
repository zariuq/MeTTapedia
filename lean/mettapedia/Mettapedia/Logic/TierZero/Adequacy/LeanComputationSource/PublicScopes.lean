module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicPolicy
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalTransfer
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BlockEnvironment

/-!
# Changing the scope used to construct the recursor

Before the new head is opened, the constructor of a recursor reads
the universe variables of its own block. The ordinary spelling of a
declaration may use the surrounding vocabulary directly. On scoped
expressions these readings coincide, including below the variables
that stand for the public type formers.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FieldIndices (Scope)
open Files (Names)
open UnseenValues (expr)
open FamilyIndices (outside)
open Elimination (under)
open FormationSpine (Header)
open ScopedConstructors (Width Owners arguments product domain readFields)
open InductiveFiles (Family)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

variable {N : Type} {U k : Nat} {Ω Δ : List (Ty H Empty)}
    {src dst : Scope (Names N) Ω} {ns : Owners Ω} {ps is : List Expr}
    {ts : List InductiveType} {h : Header (Names N) Ω Δ} {P : Name → Prop}
    {d : InductDecl} {f : Spec.Field} {fs : List Spec.Field}
    {ms : List (Family (Names N) Ω)} {mark : Nat → Option Bool}

structure Agrees (U : Nat) (src dst : Scope (Names N) Ω) : Prop where
  slots : src.localAt = dst.localAt
  level : ∀ l, Lean4Lean.VLevel.WF U l → src.universeAt l = dst.universeAt l
  named : ∀ name ls, (∀ l ∈ ls, Lean4Lean.VLevel.WF U l) → src.constantAt name ls = dst.constantAt name ls
  record : src.recordAt = dst.recordAt
  literal : src.literalAt = dst.literalAt

namespace Agrees

theorem block (d : InductDecl) (env : Scope (Names N) Ω) (empty : ∀ i, env.localAt i = none) :
    Agrees d.uvars (BlockEnvironment.source d env) env :=
  ⟨funext (fun i => (empty i).symm),fun _ => BlockEnvironment.level_agrees d env,
    fun n _ => BlockEnvironment.constant_agrees d env n,rfl,rfl⟩

variable (same : Agrees U src dst)
include same

theorem width (h : Width dst k) : Width src k := by
  intro i
  rw [same.slots,h]

theorem push : Agrees U src.push dst.push :=
  ⟨ScopedAgreement.pushed same.slots,
    fun l wf => congrArg under (same.level l wf),
    fun n ls wf => congrArg under (same.named n ls wf),
    by simp only [Scope.push,same.record],by simp only [Scope.push,same.literal]⟩

theorem former : Agrees U (outside src) (outside dst) := by
  refine ⟨?_,fun l wf => congrArg under (same.level l wf),
    fun n ls wf => congrArg under (same.named n ls wf),?_,?_⟩
  all_goals simp only [outside,FamilyIndices.move,same.slots,same.record,same.literal]

theorem members (h : Header (Names N) Ω Δ) :
    Agrees U (HeaderScope.push h src) (HeaderScope.push h dst) := by
  induction h with
  | stop => exact same
  | parameter _ _ ih => exact ih same.push
  | former _ _ ih => exact ih same.former

theorem uses {x : Expr} (wf : x.LevelWF U) : ScopedAgreement.Uses src dst x := by
  induction x with
  | bvar => exact .slot
  | sort => exact .sortAt (same.level _ wf)
  | const => exact .constant (same.named _ _ wf)
  | lit => exact .literal (congrFun same.literal _)
  | app _ _ l r => exact .app (l wf.1) (r wf.2)
  | lam _ _ l r => exact .lam (l wf.1) (r wf.2)
  | forallE _ _ l r => exact .forallE (l wf.1) (r wf.2)
  | letE _ _ _ l v r => exact .letE (l wf.1) (v wf.2.1) (r wf.2.2)
  | proj _ _ _ ih => exact .proj (congrFun same.record _) (ih wf)

theorem write {x : Expr} (wf : x.LevelWF U) : src.write x = dst.write x :=
  (same.uses wf).write same.slots

theorem formers (scope : ∀ ty ∈ ts, Scoped U P (ProductFormation.signature ty)) :
    PublicHeader.formers src ts = PublicHeader.formers dst ts := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons ty ts ih =>
    rw [PublicHeader.formers,PublicHeader.formers,same.write (scope _ List.mem_cons_self).1,
      ih same.former (fun _ m => scope _ (.tail _ m))]

theorem parameters (dom : ∀ x ∈ ps, Scoped U P x)
    (scope : ∀ ty ∈ ts, Scoped U P (ProductFormation.signature ty)) :
    PublicHeader.write src ps ts = PublicHeader.write dst ps ts := by
  induction ps generalizing Ω with
  | nil => exact same.formers scope
  | cons _ _ ih =>
    rw [PublicHeader.write,PublicHeader.write,same.write (dom _ List.mem_cons_self).1,
      ih same.push (fun _ m => dom _ (.tail _ m))]

theorem args (scope : ∀ x ∈ is, Scoped U P x) : arguments src is = arguments dst is := by
  induction is with
  | nil => rfl
  | cons _ _ ih =>
    rw [arguments,arguments,same.write (scope _ List.mem_cons_self).1,ih (fun _ m => scope _ (.tail _ m))]

theorem result (domains : ∀ x ∈ ps, Scoped U P x) (indices : ∀ x ∈ is, Scoped U P x) :
    product is src ps = product is dst ps := by
  induction ps generalizing Ω with
  | nil => rw [product,product,same.args indices]
  | cons _ _ ih =>
    rw [product,product,same.write (domains _ List.mem_cons_self).1,
      ih same.push (fun _ m => domains _ (.tail _ m))]

theorem field (size : Width dst k) (ns : Owners Ω) (scope : Outside U P f) :
    domain src ns f = domain dst ns f := by
  unfold domain
  unfold Outside at scope
  cases shape : f.kind with
  | nonrecursive =>
    rw [shape] at scope
    rw [same.write scope.1]
  | recursive xs j is =>
    rw [shape] at scope
    simp only [same.result scope.1 scope.2]
    have agrees := (ScopedConstructors.write_iff (same.width size) f.type).trans
      (ScopedConstructors.write_iff size f.type).symm
    cases l : src.write f.type <;> cases r : dst.write f.type <;> simp [l,r] at agrees ⊢

theorem fields (size : Width dst k) (ns : Owners Ω)
    (scope : ∀ f ∈ fs, Outside U P f) (indices : ∀ x ∈ is, Scoped U P x) :
    readFields is src ns fs = readFields is dst ns fs := by
  induction fs generalizing Ω k with
  | nil => rw [readFields,readFields,same.args indices]
  | cons _ _ ih =>
    rw [readFields,readFields,same.field size ns (scope _ List.mem_cons_self),
      ih same.push size.push _ (fun _ m => scope _ (.tail _ m))]

theorem rows (size : Width dst k) (scope : Inputs U P d)
    (written : MemberRendering.rows dst ns mark d = some ms) :
    MemberRendering.rows src ns mark d = some ms := by
  have pairs := MemberRendering.rows_iff.mp written
  apply MemberRendering.rows_iff.mpr
  rw [List.forall₂_iff_get] at pairs ⊢
  refine ⟨pairs.1,?_⟩
  intro i l r
  obtain ⟨pos,flag,ctors⟩ := pairs.2 i l r
  refine ⟨pos,flag,?_⟩
  rw [List.forall₂_iff_get] at ctors ⊢
  refine ⟨ctors.1,?_⟩
  intro j u v
  let p := d.types.zipIdx.get ⟨i,l⟩
  have occurred : (p.1,p.2) ∈ d.types.zipIdx := List.getElem_mem l
  have atType := List.mk_mem_zipIdx_iff_getElem?.mp occurred
  have member : (p.2,p.1.ctors.get ⟨j,u⟩) ∈ d.ctors :=
    InductDecl.mem_ctors.mpr ⟨p.1,atType,List.getElem_mem u⟩
  exact (same.fields size ns (scope.fields _ member) (scope.indices _ member)).trans (ctors.2 j u v)

end Agrees

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
