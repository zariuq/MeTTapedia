module

public import Mettapedia.GSLT.Compilation.Correctness.DependentBinders
public import Mettapedia.GSLT.Compilation.Correctness.DependentArguments
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDependentFamilies

/-!
# Formation of a declared operation equation

For a defining equation with a complete formal spine on the left,
the operation declaration supplies the common telescope and result
family. The names of the arguments of the equation come from its own
spine. An omitted binder argument opens its own local telescope.
In particular its variables are inside any enclosing argument binder.

This checks the two boundaries of a declared equation. Neither endpoint
is required to reduce to the other before that declaration is available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (Equation Pattern)
open DependentSignatures (Scope Profile)
open FormationSensitiveRuleSignature (judgment)
open DependentArguments (expand widths)

variable {n : Nat} (e : Entry)

namespace Equations

def declaration (label : String) : Option (program e).Index := do
  let i := e.registration.profiles.findIdx (fun d => d.1 == defaults.qualify label)
  if inside : i < e.registration.profiles.length then return ⟨i,inside⟩
  else none

/-- The formal variables of an equation are object variables. Their
dependency lists are determined by the declared argument positions. -/
def locals (labels : List String) : Scope Tower.Head labels.length :=
  fun x =>
    let i := labels.idxOf x
    if localVar : i < labels.length then some (.var (Fin.rev ⟨i,localVar⟩))
    else (e.read (.name x)).map liftClosed

mutual
def term : {n : Nat} → Scope Tower.Head n → Nat → Pattern → Option (Tower.Tm n)
  | _,env,k,.fvar x => return expand k (← env x)
  | n,_,_,.bvar i => if h : i < n then some (.var ⟨i,h⟩) else none
  | _,env,k,.lambda hint body => return .lam (← term (DependentBinders.push env hint) (k-1) body)
  | _,env,_,.subst body v =>
    return inst0 (← term env 0 v) (← term (DependentBinders.push env none) 0 body)
  | _,env,_,.apply label args => do
    if label = Pattern.evalHead then
      let g :: xs ← fields env (List.replicate args.length 0) args | none
      return xs.foldl Tm.app g
    let i ← declaration e label
    let xs ← fields env (widths e.value.operations label ((program e).profile i)) args
    return xs.foldl Tm.app (.const ((program e).name i))
  | _,env,k,.multiLambda s names body =>
    DependentBinders.group (fun scope => term scope (k-s) body) env s names
  | _,_,_,.collection .. => none
termination_by structural _ _ _ p => p

def fields : {n : Nat} → Scope Tower.Head n → List Nat → List Pattern → Option (List (Tower.Tm n))
  | _,_,[],[] => some []
  | _,env,k :: ks,t :: ts => return (← term env k t) :: (← fields env ks ts)
  | _,_,_,_ => none
termination_by structural _ _ _ ps => ps
end

theorem named_group (env : Scope Tower.Head n) (k : Nat) (names : List String)
    (written : names ≠ []) (p : Pattern) :
    term e env k (.multiLambda names.length names p) =
      term e env k (Mettapedia.OSLF.MeTTaIL.CoreReduction.nestBinders names p) := by
  rw [term]
  exact DependentBinders.named (term e)
    (by intro n env k name t; rfl) env k names written p

theorem anonymous_group (env : Scope Tower.Head n) (k s : Nat) (positive : 0 < s) (p : Pattern) :
    term e env k (.multiLambda s [] p) =
      term e env k (Mettapedia.OSLF.MeTTaIL.CoreReduction.wrapBinders s p) := by
  rw [term]
  exact DependentBinders.anonymous (term e)
    (by intro n env k name t; rfl) env k s positive p

/-- The selected domain and codomain of a declaration have a single
origin. No external result type can be substituted by a caller. -/
structure Boundaries where
  operation : (program e).Index
  left : Tower.Tm ((program e).profile operation).arity
  right : Tower.Tm ((program e).profile operation).arity

def form (eq : Equation) : Option (Boundaries e) := do
  guard (eq.typeContext.isEmpty && eq.premises.isEmpty && eq.bindings.isNone)
  let .apply head args := eq.left | none
  let i ← declaration e head
  let labels ← args.mapM fun t => match t with | .fvar x => some x | _ => none
  guard labels.Nodup
  let p := (program e).profile i
  if count : labels.length = p.arity then
    let env : Scope Tower.Head p.arity := count ▸ locals e labels
    return ⟨i,← term e env 0 eq.left,← term e env 0 eq.right⟩
  else none

structure Certificate (b : Boundaries e) where
  left : Evidence ((program e).profile b.operation).arity
  right : Evidence ((program e).profile b.operation).arity

def verify (b : Boundaries e) (h : Certificate e b) : Bool :=
  let p := (program e).profile b.operation
  verifies e p.arguments b.left p.result h.left && verifies e p.arguments b.right p.result h.right

def Valid (b : Boundaries e) :=
  let p := (program e).profile b.operation
  Answers (program e) (.check (judgment p.arguments b.left p.result)) ∧
  Answers (program e) (.check (judgment p.arguments b.right p.result))

theorem verify_iff (b : Boundaries e) :
    (∃ h, verify e b h) ↔ Valid e b := by
  constructor
  · rintro ⟨h,ok⟩
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(certificate_iff e _ _ _).mp ⟨_,l⟩,(certificate_iff e _ _ _).mp ⟨_,r⟩⟩
  · rintro ⟨left,right⟩
    obtain ⟨l,a⟩ := (certificate_iff e _ _ _).mpr left
    obtain ⟨r,b⟩ := (certificate_iff e _ _ _).mpr right
    exact ⟨⟨l,r⟩,Bool.and_eq_true_iff.mpr ⟨a,b⟩⟩

def propose (fuel : Nat) (b : Boundaries e) : Option (Certificate e b) := do
  let p := (program e).profile b.operation
  return ⟨← proposeAt e fuel p.arguments b.left p.result,
    ← proposeAt e fuel p.arguments b.right p.result⟩

def review (fuel : Nat) (b : Boundaries e) : Bool :=
  match propose e fuel b with
  | some h => verify e b h
  | none => false

theorem reviewed {fuel : Nat} {b : Boundaries e} (yes : review e fuel b) : Valid e b := by
  apply (verify_iff e b).mp
  unfold review at yes
  split at yes
  · exact ⟨_,yes⟩
  · contradiction


def incompatible (b : Boundaries e) : Bool :=
  let p := (program e).profile b.operation
  mismatchAt e.registration b.left p.result || mismatchAt e.registration b.right p.result

theorem refutes {b : Boundaries e} (different : incompatible e b) : ¬ Valid e b := by
  rintro ⟨left,right⟩
  rcases Bool.or_eq_true_iff.mp different with l | r
  · exact mismatchAt_refutes l _ ((formation _ _).mp left)
  · exact mismatchAt_refutes r _ ((formation _ _).mp right)

/-- An equation with ill-matched rigid indices has no successful
certificate, irrespective of how much search is allowed. -/
theorem no_certificate {b : Boundaries e} (different : incompatible e b) :
    ¬ ∃ h, verify e b h := fun h => refutes e different ((verify_iff e b).mp h)


/-- Formation at a declaration yields independent evidence at every
typed instance, even when the caller has additional free variables. -/
theorem Valid.instantiate {b : Boundaries e} (formed : Valid e b)
    {Γ : Tower.Ctx n} {σ : Sub Tower.Head ((program e).profile b.operation).arity n}
    (context : FormationSensitive.ContextFormation (rules e) Γ)
    (arguments : FormationSensitive.CtxMor (rules e)
      ((program e).profile b.operation).arguments Γ σ) :
    let result := subst σ ((program e).profile b.operation).result
    ∃ left right, verifies e Γ (subst σ b.left) result left ∧
      verifies e Γ (subst σ b.right) result right := by
  intro result
  have pair := And.imp ((formation _ _).mp) ((formation _ _).mp) formed
  obtain ⟨l,ok⟩ := (certificate_iff e Γ (subst σ b.left) result).mpr
    ((formation _ _).mpr ⟨context,pair.1.typing.substitute arguments⟩)
  obtain ⟨r,yes⟩ := (certificate_iff e Γ (subst σ b.right) result).mpr
    ((formation _ _).mpr ⟨context,pair.2.typing.substitute arguments⟩)
  exact ⟨l,r,ok,yes⟩

/-- Select an equation at its original declaration position, including
the origin chosen by the module application. -/
def laws := (ModuleSource.presented e.name e.value).equations

def Prepared (i : Nat) : Prop :=
  AllFormed e ∧ ∃ q b, (laws e)[i]? = some q ∧ form e q = some b ∧ Valid e b

def Checked (i : Nat) : Prop :=
  (∃ h, checkedAll e h) ∧
    ∃ q b, (laws e)[i]? = some q ∧ form e q = some b ∧ ∃ h, verify e b h

theorem checked_iff (i : Nat) : Checked e i ↔ Prepared e i := by
  simp only [Checked,Prepared,checkedAll_iff,verify_iff]

end Equations

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard


namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader

open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentFormation.Standard (defaults)
open DependentFormation.Standard.Equations (Checked Prepared)

/-- Selection at an actual module source. The parse and both boundary
certificates can be supplied independently. -/
theorem defining_equation (R : Reader) (input : Files String) (policy : ApplicationPolicy) (i : Nat) :
    (∃ e, (∃ n p, (p,e) ∈ R.enumerate input (families defaults policy) n) ∧ Checked e i) ↔
      ∃ e, R.Presents input policy e ∧ Prepared e i :=
  exists_congr fun e => and_congr (R.family_enumeration input policy e)
    (DependentFormation.Standard.Equations.checked_iff e i)

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Reader.defining_equation
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.Equations.Valid.instantiate

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.Equations.verify_iff

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.Equations.no_certificate

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.Equations.named_group
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.Equations.anonymous_group
