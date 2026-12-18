module

public import Mettapedia.OSLF.MeTTaIL.ContextualArguments
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Contextual variables at their declared applications

The object part of an occurrence is its formal applied to the ordered
arguments of its declared substitution. A lambda, a collection element or
a nested premise changes the address at which that substitution is read.
Applications record their original addresses before introducing the
arguments. In particular two syntactically identical formal leaves can
stand for two different substitutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications

open Mettapedia.OSLF.MeTTaIL
open Syntax
open RuleBinding

structure Uses where
  all : List MetavariableOccurrence := []
  remainders : List MetavariableOccurrence := []

def Uses.record (s : Uses) (entry : MetavariableOccurrence) (tail : Bool) : Uses :=
  ⟨entry :: s.all, if tail then entry :: s.remainders else s.remainders⟩

abbrev Read := StateT Uses (Except String)

structure Prepared where
  rule : RewriteRule
  uses : List MetavariableOccurrence
  remainders : List MetavariableOccurrence

def applyAt (x : String) : List Pattern → Pattern
  | [] => .fvar x
  | args => .apply Pattern.evalHead (.fvar x :: args)

theorem applyAt_injective (x : String) : Function.Injective (applyAt x) := by
  intro args bs h
  cases args <;> cases bs <;> simp_all [applyAt]

variable (r : RewriteRule) (spec : RuleBindingSpec)

def use (locals : List String) (site : RulePatternSite) (path : List Nat)
    (x : String) (tail := false) : Read (List Pattern) := do
  if x ∈ locals then
    -- A resolved member can have an explicit occurrence at this site.
    -- It denotes the current element. The final coverage check rejects
    -- any different arguments claiming the same address.
    modify (·.record ⟨x,site,path,[]⟩ tail)
    return []
  if (dependencies? spec x).isNone then
    if implicitCapture r spec x then modify (·.record ⟨x,site,path,[]⟩ tail)
    return []
  let some args := arguments? r spec x site path
    | throw s!"{r.name} lacks an argument list for {x}"
  modify (·.record ⟨x,site,path,args⟩ tail)
  return args

mutual
def term (locals : List String) (site : RulePatternSite) (path : List Nat) : Pattern → Read Pattern
  | .fvar x => return applyAt x (← use r spec locals site path x)
  | .bvar i => return .bvar i
  | .apply f xs => return .apply f (← terms locals site path 0 xs)
  | .lambda name b => return .lambda name (← term locals site (path ++ [0]) b)
  | .multiLambda n names b =>
    return .multiLambda n names (← term locals site (path ++ [0]) b)
  | .subst b v =>
    return .subst (← term locals site (path ++ [0]) b)
      (← term locals site (path ++ [1]) v)
  | .collection k xs tail => do
    let fields ← terms locals site path 0 xs
    if let some x := tail then
      let _ ← use r spec locals site (path ++ [xs.length]) x true
    return .collection k fields tail
termination_by structural p => p

def terms (locals : List String) (site : RulePatternSite) (path : List Nat)
    (i : Nat) : List Pattern → Read (List Pattern)
  | [] => return []
  | x :: xs =>
    return (← term locals site (path ++ [i]) x) ::
      (← terms locals site path (i+1) xs)
termination_by structural xs => xs
end

def input (locals : List String) (site : RulePatternSite) (p : Pattern) : Read Pattern :=
  term r spec locals site [] (CoreReduction.bindNames [] p)

/-- A site distinguishes the enclosing premise, nested quantifier depth
and argument number. Its child path starts over at that argument. -/
def premise (i q : Nat) (locals : List String) : Premise → Read Premise
  | .freshness c =>
    return .freshness ⟨c.varName,← input r spec locals (.premise i q 0) c.term⟩
  | .congruence s t =>
    return .congruence (← input r spec locals (.premise i q 0) s)
      (← input r spec locals (.premise i q 1) t)
  | .scopedStep p => do
    let s ← input r spec locals (.premise i q 0) p.source
    let t ← input r spec locals (.premise i q 1) p.target
    return .scopedStep {p with source := s, target := t}
  | .relationQuery j args => do
    let args ← args.zipIdx.mapM fun (arg,n) => input r spec locals (.premise i q n) arg
    return .relationQuery j args
  | .forAll xs x p => return .forAll xs x (← premise i (q+1) (x :: locals) p)

def parameter (p : String × TypeExpr) : Except String (String × TypeExpr) := do
  if implicitCapture r spec p.1 then return p
  let some bs := dependencies? spec p.1 | throw s!"no dependency list for {p.1}"
  return (p.1,bs.foldr TypeExpr.arrow p.2)

def action : Read RewriteRule := do
  let ctx ← (r.typeContext.mapM (parameter r spec) : Except String _)
  let ps ← r.premises.zipIdx.mapM fun (p,i) => premise r spec i 0 [] p
  let l ← input r spec [] .left r.left
  let t ← input r spec [] .right r.right
  return {r with typeContext := ctx, premises := ps, left := l, right := t}

def prepare : Except String Prepared := do
  match r.bindings with
  | none => return ⟨r,[],[]⟩
  | some b =>
    unless admittedCalls r b do throw s!"invalid dependency declaration in {r.name}"
    let (typed,visits) ← (action r b).run {}
    let uses := visits.all.reverse
    unless b.occurrences.all (fun o => decide (o ∈ uses)) do
      throw s!"an occurrence in {r.name} is hidden by a binder"
    return ⟨typed,uses,visits.remainders.reverse⟩

theorem prepared_uses {b : RuleBindingSpec} (bound : r.bindings = some b)
    {p : Prepared} (ok : prepare r = .ok p) :
    admittedCalls r b ∧ ∀ o ∈ b.occurrences, o ∈ p.uses := by
  unfold prepare at ok
  rw [bound] at ok
  simp only at ok
  split at ok
  · rename_i valid
    refine ⟨valid,?_⟩
    cases h : (action r b).run {} with
    | error msg => rw [h] at ok; contradiction
    | ok pair =>
      obtain ⟨s,uses⟩ := pair
      rw [h] at ok
      change (if _ then Except.ok _ else _) = _ at ok
      split at ok
      · rename_i covers
        obtain rfl := Except.ok.inj ok
        simpa [List.all_eq_true] using covers
      · contradiction
  · contradiction

end Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications
