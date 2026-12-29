module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackScope
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Interpreting an open comparison in the reference context

Read all three expressions together. When an application or a
conversion uses two different premises, the shared source term has
a unique reading in the given vocabulary. A guard may be used only
with a typed proof of that comparison in the receiving context.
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

namespace ReadbackTerms

noncomputable section

variable {N : Type} {M : Places N} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {root : Scope (Names N) (params U)}
    {hs : Facts Judged (Names N) Ω} {Γ : List LocalDecl}
    {P : Name → Prop} {u v : VLevel} {x y A : Expr}
    {a b d e f g h k w : TermAt N Ω} {c j B : TermAt N (expr :: Ω)}
    {t : Revision.Theory} {s : DefinitionSafety} {l m : T (Names N) Ω level}

variable {D : ReadbackScope.Reader N U P}

def Pair (U : Nat) (P : Name → Prop) (t : Revision.Theory) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (Γ : List LocalDecl) (a b w : TermAt N Ω)
    (D : ReadbackScope.Reader N U P := ReadbackScope.printed N U P) :=
  ∃ x y A, D.term env a x ∧ D.term env b y ∧ D.term env w A ∧
    Revision.Derives t U s Γ x y A

theorem Pair.adapt (q : Pair U P t s env Γ a b w) (path : D.path root env hs Γ) (slots : Slots env) :
    Pair U P t s env Γ a b w D := by
  obtain ⟨_,_,_,x,y,A,proof⟩ := q
  exact ⟨_,_,_,D.accepts path slots x,D.accepts path slots y,D.accepts path slots A,proof⟩

theorem Pair.reverse (q : Pair (D := D) U P t s env Γ a b w) : Pair (D := D) U P t s env Γ b a w := by
  obtain ⟨_,_,_,x,y,A,proof⟩ := q
  exact ⟨_,_,_,y,x,A,.symm proof⟩

/-- Some libraries can be read in any well-scoped local environment.
Others need a record of how the declarations entered the telescope. -/
inductive LocalRule where
  | scoped
  | introduced

inductive Entered (rule : LocalRule) (U : Nat) (P : Name → Prop) (t : Revision.Theory)
    (s : DefinitionSafety) : List LocalDecl → Prop where
  | initial : Entered rule U P t s []
  | external {Γ : List LocalDecl} :
      rule = .scoped → (∀ d ∈ Γ, LocalDecl.LevelWF U d) → Spec.ContextNamesIn P Γ →
      Entered rule U P t s Γ
  | formed {Γ : List LocalDecl} {d : Expr} {l : VLevel} :
      Entered rule U P t s Γ → Revision.Derives t U s Γ d d (.sort l) →
      Entered rule U P t s (.cdecl d :: Γ)
  | inhabited {Γ : List LocalDecl} {d v : Expr} :
      Entered rule U P t s Γ → Revision.Derives t U s Γ v v d →
      Entered rule U P t s (.cdecl d :: Γ)
  | domain {Γ : List LocalDecl} {d b f : Expr} :
      Entered rule U P t s Γ → Revision.Derives t U s Γ f f (.forallE d b) →
      Entered rule U P t s (.cdecl d :: Γ)
  | defined {Γ : List LocalDecl} {d v : Expr} :
      Entered rule U P t s Γ → Revision.Derives t U s Γ v v d →
      Entered rule U P t s (.ldecl d v :: Γ)

/-- A local definition introduced during a derivation cannot give
an arbitrary body an arbitrary type. -/
theorem Entered.value {d v : Expr}
    (h : Entered .introduced U P t s (.ldecl d v :: Γ)) :
    Entered .introduced U P t s Γ ∧ Revision.Derives t U s Γ v v d := by
  cases h with
  | external bad => cases bad
  | defined prior typed => exact ⟨prior,typed⟩

/-- An assumed comparison is a branch condition. Its interpretation
is carried below new binders using closure of the receiving signature. -/
def Guards (D : ReadbackScope.Reader N U P) (t : Revision.Theory) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl) :=
  ∀ ⦃x y A⦄, convert x y A ∈ hs →
    Spec.EnvClosed t.visible t.equations ∧ Pair U P t s env Γ x y A D

theorem Guards.plain (path : Extension root env hs Γ) : Guards D t s env hs Γ := by
  intro x y A mem
  exact (ReadbackScope.no_comparison path mem rfl).elim

theorem Guards.inside (guards : Guards D t s env hs Γ) (locals : Locals hs)
    (a : TermAt N Ω) (entry : LocalDecl) :
    Guards D t s env.push (inside hs a) (entry :: Γ) := by
  intro x y A mem
  rcases List.mem_cons.mp mem with impossible | prior
  · cases impossible
  obtain ⟨q,hit,eq⟩ := List.mem_map.mp prior
  cases locals _ hit with
  | guard left right ty =>
    change convert (under left) (under right) (under ty) = convert x y A at eq
    cases eq
    obtain ⟨closed,X,Y,T,l,r,w,proof⟩ := guards hit
    exact ⟨closed,_,_,_,D.lift l,D.lift r,D.lift w,proof.weak closed entry⟩
  | parameter | lookup | value | family => cases eq

theorem Guards.letE (guards : Guards D t s env hs Γ) (locals : Locals hs)
    (a b : TermAt N Ω) (entry : LocalDecl) :
    Guards D t s env.push (letFacts hs a b) (entry :: Γ) := by
  intro x y A mem
  rcases List.mem_cons.mp mem with impossible | prior
  · cases impossible
  exact guards.inside locals a entry prior

theorem Guards.guard (guards : Guards D t s env hs Γ) (closed : Spec.EnvClosed t.visible t.equations)
    (given : Pair U P t s env Γ a b w D) : Guards D t s env (convert a b w :: hs) Γ := by
  intro x y A mem
  rcases List.mem_cons.mp mem with eq | prior
  · cases eq; exact ⟨closed,given⟩
  · exact guards prior

structure Context (M : Places N) (U : Nat) (P : Name → Prop) (t : Revision.Theory)
    (s : DefinitionSafety) (rule : LocalRule) (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl)
    (D : ReadbackScope.Reader N U P := ReadbackScope.printed N U P) : Prop
    extends ReadbackScope.State M U P env hs Γ D where
  entered : Entered rule U P t s Γ
  guards : Guards D t s env hs Γ

/-- An open premise also has a reading after any extension of the
context that interprets the hypotheses of that premise. -/
def Valid (M : Places N) (U : Nat) (P : Name → Prop) (t : Revision.Theory) (s : DefinitionSafety)
    (rule : LocalRule) (root : Scope (Names N) (params U)) (hs : Facts Judged (Names N) Ω) (a b w : TermAt N Ω)
    (D : ReadbackScope.Reader N U P := ReadbackScope.printed N U P) :=
  ∀ ⦃env : Scope (Names N) Ω⦄ ⦃Γ⦄, D.path root env hs Γ →
    Context M U P t s rule env hs Γ D → Pair (D := D) U P t s env Γ a b w

variable (ctx : ReadbackScope.State M U P env hs Γ D)
include ctx

theorem interpret (q : Pair (D := D) U P t s env Γ a b w)
    (left : D.term env a x) (right : D.term env b y) (ty : D.term env w A) :
    Revision.Derives t U s Γ x y A := by
  obtain ⟨_,_,_,i,j,k,p⟩ := q
  rwa [D.unique left i ctx.distinct,D.unique right j ctx.distinct,D.unique ty k ctx.distinct]

theorem diagonal (q : Pair (D := D) U P t s env Γ a a w) :
    ∃ x A, D.term env a x ∧ D.term env w A ∧ Revision.Derives t U s Γ x x A := by
  obtain ⟨_,_,_,i,j,k,p⟩ := q
  obtain rfl := D.unique i j ctx.distinct
  exact ⟨_,_,i,k,p⟩

theorem domain (q : Pair (D := D) U P t s env Γ a b (sortAt noSorts l)) :
    ∃ x y, ∃ u : VLevel, D.term env a x ∧ D.term env b y ∧ u.WF U ∧
      env.universeAt u = l ∧ Revision.Derives t U s Γ x y (.sort u) := by
  obtain ⟨_,_,_,i,j,k,p⟩ := q
  obtain ⟨u,rfl,wf,eq⟩ := D.atSort ctx.distinct.left k
  exact ⟨_,_,u,i,j,wf,eq,p⟩

theorem variableAt (seen : From (Issued old) ⟨Ω,hs,bindsAt noSorts a w⟩) :
    Pair (D := D) U P t s env Γ a a w := by
  cases ctx.facts _ (LocalSubstitution.lookup_iff.mp seen) with
  | hypothesis slot ty h => exact ⟨_,_,_,slot,slot,ty,.bvar h⟩

theorem valueAt (seen : From (Issued old) ⟨Ω,hs,ContextualAssumptions.valueAt noSorts a b w⟩) :
    Pair (D := D) U P t s env Γ a b w := by
  cases ctx.facts _ (LocalSubstitution.value_iff.mp seen) with
  | definition slot val ty h => exact ⟨_,_,_,slot,val,ty,.bvarZeta h⟩

theorem sorts (same : From (Issued old) ⟨Ω,hs,sameLevel l m⟩) :
    Pair (D := D) U P t s env Γ (sortAt noSorts l) (sortAt noSorts m)
      (sortAt noSorts (FieldSorting.riseAt noSorts l)) := by
  obtain ⟨u,v,wf,ok,rfl,rfl,eq⟩ := ctx.scale.compare ctx.locals same
  exact ⟨.sort u,.sort v,.sort (.succ u),D.sort wf rfl,D.sort ok rfl,
    D.sort wf (ctx.scale.succ _),.sortDF wf ok eq⟩

theorem transitive (left : Pair (D := D) U P t s env Γ a b w) (right : Pair (D := D) U P t s env Γ b d w) :
    Pair (D := D) U P t s env Γ a d w := by
  obtain ⟨_,_,_,i,j,k,p⟩ := left
  obtain ⟨_,_,_,l,m,n,q⟩ := right
  obtain rfl := D.unique j l ctx.distinct
  obtain rfl := D.unique k n ctx.distinct
  exact ⟨_,_,_,i,m,k,.trans p q⟩

theorem apply (fn : Pair (D := D) U P t s env Γ f g (field a c)) (arg : Pair (D := D) U P t s env Γ b d a) :
    Pair (D := D) U P t s env Γ (appAt noSorts f b) (appAt noSorts g d) (substitute c b) := by
  obtain ⟨_,_,_,left,right,ty,fn⟩ := fn
  obtain ⟨_,_,rfl,dom,cod⟩ := D.atProduct ctx.distinct.left ty
  obtain ⟨_,_,_,i,j,k,arg⟩ := arg
  obtain rfl := D.unique dom k ctx.distinct
  exact ⟨_,_,_,D.app left i,D.app right j,D.plug cod i,.appDF fn arg⟩

theorem change (types : Pair (D := D) U P t s env Γ a b (sortAt noSorts l))
    (terms : Pair (D := D) U P t s env Γ f g a) : Pair (D := D) U P t s env Γ f g b := by
  obtain ⟨_,_,_,src,dst,_,_,proof⟩ := domain ctx types
  obtain ⟨_,_,_,left,right,ty,q⟩ := terms
  obtain rfl := D.unique src ty ctx.distinct
  exact ⟨_,_,_,left,right,dst,.defeqDF proof q⟩

theorem eta (fn : Pair (D := D) U P t s env Γ f f (field a c)) :
    Pair (D := D) U P t s env Γ (Scope.lam a (appAt noSorts (under f) (.var .zero))) f (field a c) := by
  obtain ⟨_,_,left,ty,proof⟩ := diagonal ctx fn
  obtain ⟨_,_,rfl,dom,_⟩ := D.atProduct ctx.distinct.left ty
  have fresh : D.term env.push (.var .zero) (.bvar 0) := D.fresh env
  exact ⟨_,_,_,D.lam dom (D.app (D.lift left) fresh),left,ty,.eta proof⟩

theorem irrelevant (p : Pair (D := D) U P t s env Γ a a prop) (first : Pair (D := D) U P t s env Γ h h a)
    (second : Pair (D := D) U P t s env Γ k k a) : Pair (D := D) U P t s env Γ h k a := by
  obtain ⟨_,_,ty,sort,formed⟩ := diagonal ctx p
  have zero : D.term env prop (.sort .zero) := D.sort trivial ctx.scale.zero
  obtain rfl := D.unique sort zero ctx.distinct
  obtain ⟨_,_,x,A,one⟩ := diagonal ctx first
  obtain ⟨_,_,y,B,two⟩ := diagonal ctx second
  obtain rfl := D.unique ty A ctx.distinct
  obtain rfl := D.unique ty B ctx.distinct
  exact ⟨_,_,_,x,y,ty,.proofIrrel formed one two⟩

variable {rule : LocalRule} (path : D.path root env hs Γ) (entered : Entered rule U P t s Γ)
    (guards : Guards D t s env hs Γ)
include path entered guards

theorem lambda (dom : Pair (D := D) U P t s env Γ a d (sortAt noSorts l))
    (body : Valid (D := D) M U P t s rule root (inside hs a) c j B) :
    Pair (D := D) U P t s env Γ (Scope.lam a c) (Scope.lam d j) (field a B) := by
  obtain ⟨_,_,_,left,right,_,_,proof⟩ := domain ctx dom
  obtain ⟨_,_,_,one,two,ty,inner⟩ := body (D.next path left)
    ⟨ctx.bind left,.formed entered (.trans proof (.symm proof)),guards.inside ctx.locals _ _⟩
  exact ⟨_,_,_,D.lam left one,D.lam right two,D.product left ty,.lamDF proof inner⟩

theorem forallE (dom : Pair (D := D) U P t s env Γ a d (sortAt noSorts l))
    (body : Valid (D := D) M U P t s rule root (inside hs a) c j (sortAt noSorts (under m))) :
    Pair (D := D) U P t s env Γ (field a c) (field d j)
      (sortAt noSorts (ProjectionInputs.productAt noSorts l m)) := by
  obtain ⟨_,_,u,left,right,wf,eq,proof⟩ := domain ctx dom
  obtain ⟨_,_,v,one,two,ok,atV,inner⟩ := domain (ctx.bind left) (body (D.next path left)
    ⟨ctx.bind left,.formed entered (.trans proof (.symm proof)),guards.inside ctx.locals _ _⟩)
  have eq' : env.universeAt v = m := ScopeReflection.cancel atV
  exact ⟨_,_,.sort (.imax u v),D.product left one,D.product right two,
    D.sort ⟨wf,ok⟩ (by rw [ctx.scale.product,eq,eq']),.forallEDF proof inner⟩

theorem beta (body : Valid (D := D) M U P t s rule root (inside hs a) c c B)
    (arg : Pair (D := D) U P t s env Γ b b a) :
    Pair (D := D) U P t s env Γ (appAt noSorts (Scope.lam a c) b) (substitute c b) (substitute B b) := by
  obtain ⟨_,_,val,ty,proof⟩ := diagonal ctx arg
  obtain ⟨_,_,word,sort,inner⟩ := diagonal (ctx.bind ty) (body (D.next path ty)
    ⟨ctx.bind ty,.inhabited entered proof,guards.inside ctx.locals _ _⟩)
  exact ⟨_,_,_,D.app (D.lam ty word) val,D.plug word val,D.plug sort val,.beta inner proof⟩

theorem letE (dom : Pair (D := D) U P t s env Γ a d (sortAt noSorts l))
    (arg : Pair (D := D) U P t s env Γ b e a) (body : Valid (D := D) M U P t s rule root (letFacts hs a b) c j B) :
    Pair (D := D) U P t s env Γ (Scope.bind a b c) (Scope.bind d e j) (substitute B b) := by
  obtain ⟨_,_,_,left,right,_,_,proof⟩ := domain ctx dom
  obtain ⟨_,_,_,val,val',ty,step⟩ := arg
  obtain rfl := D.unique ty left ctx.distinct
  obtain ⟨_,_,_,one,two,sort,inner⟩ := body (D.letE path ty val)
    ⟨ctx.letE ty val,.defined entered (.trans step (.symm step)),guards.letE ctx.locals _ _ _⟩
  exact ⟨_,_,_,D.shared ty val one,D.shared right val' two,D.plug sort val,.letDF proof step inner⟩

theorem zeta (arg : Pair (D := D) U P t s env Γ b b a) (body : Valid (D := D) M U P t s rule root (letFacts hs a b) c c B) :
    Pair (D := D) U P t s env Γ (Scope.bind a b c) (substitute c b) (substitute B b) := by
  obtain ⟨_,_,val,ty,proof⟩ := diagonal ctx arg
  obtain ⟨_,_,word,sort,inner⟩ := diagonal (ctx.letE ty val) (body (D.letE path ty val)
    ⟨ctx.letE ty val,.defined entered proof,guards.letE ctx.locals _ _ _⟩)
  exact ⟨_,_,_,D.shared ty val word,D.plug word val,D.plug sort val,.zeta proof inner⟩

end
end ReadbackTerms
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
