module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.LanguageDef.DeclaredOccurrences
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
public import Mettapedia.OSLF.MeTTaIL.OccurrenceZipperAddress

/-! # Extracting a single captured and produced body from an authored rule

A proper input hole has an injective list of local variable arguments. The
output hole retains its full occurrence substitution, including constructed
arguments. The two surrounding contexts keep their rigid siblings.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSource
open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts RuleBinding
open GeneralTypedSites (contextAddress)
open OccurrenceZipperAddress (termZipperAt? binderCount)
open LanguageDef.ModuleSource (Module ApplicationPolicy)

/-- The selected syntax path reconstructs the exact derivative context,
including every sibling and binder annotation. -/
theorem zipper_fill (c : OneHoleContext) (x : String) :
    termZipperAt? (c.fill (.fvar x)) (contextAddress c) = some (x,c) := by
  induction c with
  | hole => simp [OneHoleContext.fill,contextAddress,termZipperAt?]
  | apply h pre c post ih =>
    simp [OneHoleContext.fill,contextAddress,termZipperAt?,ih,List.drop_append]
  | lambda n c ih | multiLambda _ n c ih | substBody c _ ih | substReplacement _ c ih =>
    simp [OneHoleContext.fill,contextAddress,termZipperAt?,ih]
  | collection k pre c post rest ih =>
    simp [OneHoleContext.fill,contextAddress,termZipperAt?,ih,List.drop_append]

def only {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

private theorem only_iff {α : Type} (xs : List α) (a : α) : only xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [only]
  | cons x xs => cases xs <;> simp [only]

def endpoint? (x : String) (p : Pattern) : Option OneHoleContext :=
  if p.freeFvarNames = [x] then
    match zippersAt (.fvar x) p with
    | c :: cs => if cs.all (· == c) then some c else none
    | [] => none
  else none

/-- A structural context filling a pattern at its only metavariable
occurrence. Collection rests are mentioned by the name traversal but
cannot fill a term hole. -/
def Endpoint (x : String) (p : Pattern) (c : OneHoleContext) : Prop :=
  p.freeFvarNames = [x] ∧ c.fill (.fvar x) = p ∧ ∀ other, other.fill (.fvar x) = p → other = c

private theorem zipper_mem (x : String) (p : Pattern) (c : OneHoleContext) :
    c ∈ zippersAt (.fvar x) p ↔ c.fill (.fvar x) = p :=
  ⟨fun h => (zippersAt_sound h).fill_eq,fun eq => eq ▸ zippersAt_complete (Selects.of_fill c (.fvar x))⟩

private theorem endpoint_iff (x : String) (p : Pattern) (c : OneHoleContext) :
    endpoint? x p = some c ↔ Endpoint x p c := by
  by_cases names : p.freeFvarNames = [x]
  · have member := fun d => zipper_mem x p d
    cases h : zippersAt (.fvar x) p with
    | nil =>
      simp only [h,List.not_mem_nil,false_iff] at member
      simp [endpoint?,names,h,Endpoint,member c]
    | cons d ds =>
      rw [h] at member
      by_cases all : ∀ z ∈ ds, z = d
      · have cover : ds.all (· == d) = true := by simpa using all
        simp [endpoint?,names,h,cover,Endpoint]
        constructor
        · rintro rfl
          exact ⟨(member d).mp List.mem_cons_self,fun z eq => (List.mem_cons.mp ((member z).mpr eq)).elim id (all z)⟩
        · rintro ⟨_,unique⟩
          exact unique d ((member d).mp List.mem_cons_self)
      · have miss : ds.all (· == d) = false := by simpa using all
        simp only [endpoint?,names,h,miss,ite_true,Bool.false_eq_true,ite_false,reduceCtorEq,Endpoint,true_and,false_iff]
        rintro ⟨_,unique⟩
        obtain rfl := unique d ((member d).mp List.mem_cons_self)
        exact all (fun z hz => unique z ((member z).mp (List.mem_cons_of_mem _ hz)))
  · simp [endpoint?,Endpoint,names]

structure Shape where
  name : String
  sort : TypeExpr
  dependencies : List TypeExpr
  left : OneHoleContext
  right : OneHoleContext
  capture : List Nat
  arguments : List Pattern
  deriving Repr, DecidableEq

def extract? (l : LanguageDef.Source) (r : RewriteRule) : Option Shape :=
  if r.premises.isEmpty then do
    let (name,sort) ← only r.typeContext
    let spec ← r.bindings
    if admittedFor r spec && dependencySortsDeclared l spec then
      let deps ← dependencies? spec name
      let left ← endpoint? name r.left
      let right ← endpoint? name r.right
      if !(contextAddress left).isEmpty then
        let args ← arguments? r spec name .left (contextAddress left)
        let capture ← variableSpine? (binderCount left) args
        let use ← arguments? r spec name .right (contextAddress right)
        return ⟨name,sort,deps,left,right,capture,use⟩
      else none
    else none
  else none

/-- Syntax and declaration data on the original endpoints. Both fillings
are unique. The input variable sequence is in bounds and pairwise distinct;
the output arguments are exactly the terms attached to the output site. -/
def Describes (l : LanguageDef.Source) (r : RewriteRule) (q : Shape) : Prop :=
  r.premises = [] ∧ r.typeContext = [(q.name,q.sort)] ∧ ∃ d, r.bindings = some d ∧
  admittedFor r d = true ∧ dependencySortsDeclared l d = true ∧ dependencies? d q.name = some q.dependencies ∧
  Endpoint q.name r.left q.left ∧ Endpoint q.name r.right q.right ∧ contextAddress q.left ≠ [] ∧
  arguments? r d q.name .left (contextAddress q.left) = some (q.capture.map Pattern.bvar) ∧
  (∀ i ∈ q.capture, i < binderCount q.left) ∧ q.capture.Nodup ∧
  arguments? r d q.name .right (contextAddress q.right) = some q.arguments

theorem extract_iff (l : LanguageDef.Source) (r : RewriteRule) (q : Shape) : extract? l r = some q ↔ Describes l r q := by
  simp only [extract?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,Prod.exists,
    Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff,Option.pure_def,Option.some.injEq,only_iff,endpoint_iff]
  constructor
  · rintro ⟨quiet,name,sort,ctx,d,attached,⟨good,declared⟩,deps,known,left,leftSite,right,rightSite,proper,args,actual,indices,spine,use,used,rfl⟩
    obtain ⟨rfl,below,distinct⟩ := variableSpine?_arguments spine
    exact ⟨quiet,ctx,d,attached,good,declared,known,leftSite,rightSite,proper,actual,below,distinct,used⟩
  · rintro ⟨quiet,ctx,d,attached,good,declared,known,leftSite,rightSite,proper,actual,below,distinct,used⟩
    exact ⟨quiet,q.name,q.sort,ctx,d,attached,⟨good,declared⟩,q.dependencies,known,q.left,leftSite,q.right,rightSite,proper,
      q.capture.map Pattern.bvar,actual,q.capture,LanguageDef.DeclaredOccurrences.variableSpine?_map_bvar below distinct,
      q.arguments,used,rfl⟩

/-- Start with the unmodified public module reader and use the exact
rewrite ordinal of the execution language after binder metadata erasure. -/
def read? (lib : ModuleProgram.Library) (src : Module) (i : Nat) (policy : ApplicationPolicy := .nominal) :
    Except LanguageDef.ModuleSource.Error (Option (RewriteRule × Shape)) := do
  let e ← ModuleProgram.read lib src policy
  let l := e.language.eraseBinderMetadata
  return (do let r ← l.rewrites[i]?; let shape ← extract? l r; pure (r,shape))

theorem read_iff (lib : ModuleProgram.Library) (src : Module) (i : Nat) (policy : ApplicationPolicy) (r : RewriteRule) (q : Shape) :
    read? lib src i policy = .ok (some (r,q)) ↔ ∃ e, ModuleProgram.read lib src policy = .ok e ∧
      e.language.eraseBinderMetadata.rewrites[i]? = some r ∧ Describes e.language.eraseBinderMetadata r q := by
  cases h : ModuleProgram.read lib src policy with
  | error err => simp [read?,h,bind,Except.bind]
  | ok e => simp [read?,h,bind,Except.bind,pure,Except.pure,Option.bind_eq_some_iff,extract_iff]

theorem read_error_iff (lib : ModuleProgram.Library) (src : Module) (i : Nat) (policy : ApplicationPolicy)
    (err : LanguageDef.ModuleSource.Error) :
    read? lib src i policy = .error err ↔ ModuleProgram.read lib src policy = .error err := by
  cases h : ModuleProgram.read lib src policy <;> simp [read?,h,bind,Except.bind,pure,Except.pure]

/-- At a successfully read module a missing result identifies either an
absent source ordinal or a selected row outside the single-body class. -/
theorem read_none_iff (lib : ModuleProgram.Library) (src : Module) (i : Nat) (policy : ApplicationPolicy) :
    read? lib src i policy = .ok none ↔ ∃ e, ModuleProgram.read lib src policy = .ok e ∧
      (e.language.eraseBinderMetadata.rewrites[i]? = none ∨ ∃ r, e.language.eraseBinderMetadata.rewrites[i]? = some r ∧
        ∀ q, ¬Describes e.language.eraseBinderMetadata r q) := by
  cases h : ModuleProgram.read lib src policy with
  | error err => simp [read?,h,bind,Except.bind]
  | ok e =>
    cases site : e.language.eraseBinderMetadata.rewrites[i]? with
    | none =>
      simp [read?,h,site,bind,Except.bind,pure,Except.pure]
      simpa using site
    | some r =>
      cases hit : extract? e.language.eraseBinderMetadata r with
      | none => simp [read?,h,site,hit,bind,Except.bind,pure,Except.pure,←extract_iff]
      | some q =>
        simp [read?,h,site,hit,bind,Except.bind,pure,Except.pure,←extract_iff]
        exact (List.getElem?_eq_some_iff.mp site).1

#print axioms read_none_iff
#print axioms zipper_fill
#print axioms extract_iff
#print axioms read_iff
end Mettapedia.GSLT.Compilation.EvaluationScopedSource
