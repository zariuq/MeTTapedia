module

public import Mettapedia.OSLF.Syntax.ContextualValueComparison
public import Mettapedia.OSLF.MeTTaIL.PremiseScope

/-!
# Occurrence substitution and sequence projection in the pattern signature

A closure and the arguments of an occurrence can be refined separately.
After refinement, application is substitution in the binding signature.
Its erasure agrees with the partial operation on patterns, including
unsuccessful applications. A collection operation exposes an ordered
list of arguments only at a closed tail of the requested kind.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.PatternPresentation.Execution

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding ReferenceStep

abbrev Value (n : ℕ) := Term patSig (ctxOf n) PatSrt.pat

def read (n : ℕ) (p : Pattern) (h : p.isWellScopedAt n) : Value n :=
  toTerm (ScopedSyntax.refine n p h)

@[simp] theorem erase_read (n : ℕ) (p : Pattern) (h : p.isWellScopedAt n) :
    erase (read n p h) = p := by
  rw [read,erase_toTerm,ScopedSyntax.refine_readout]

def ports (ambient d n : ℕ) (args : List Pattern) (width : args.length = n)
    (ok : args.all (fun a => a.isWellScopedAt (d + ambient))) : Fin n → Value (d + ambient) :=
  fun i =>
    have inside : i.val < args.length := by rw [width]; exact i.isLt
    read _ args[i.val] (List.all_eq_true.mp ok _ (List.getElem_mem inside))

theorem ports_exact (ambient d n : ℕ) (args : List Pattern) (width : args.length = n)
    (ok : args.all (fun a => a.isWellScopedAt (d + ambient))) :
    rawArguments (ambient := ambient) (depth := d) (ports ambient d n args width ok) = args := by
  subst n
  apply List.ext_getElem
  · simp [rawArguments]
  · intro i hi hj
    simp [rawArguments,ports]

/-- At each successful occurrence we obtain an intrinsic term before
inspecting any possible collection shape. -/
def apply (v : ContextualValue) (ambient d : ℕ) (args : List Pattern) :
    Option (Value (d + ambient)) :=
  if v.ambient != ambient then none else
  if width : args.length = v.dependencies.length then
    if valid : v.body.isWellScopedAt (v.dependencies.length + ambient) then
      if ok : args.all (fun a => a.isWellScopedAt (d + ambient)) then
        some (bind (occurrenceSub v.dependencies.length ambient d
          (ports ambient d _ args width ok)) (read _ v.body valid))
      else none
    else none
  else none

theorem erase_apply (v : ContextualValue) (ambient d : ℕ) (args : List Pattern) :
    (apply v ambient d args).map erase = instantiateValue? v ambient d args := by
  obtain ⟨ds,m,p⟩ := v
  by_cases same : m = ambient
  · subst m
    by_cases width : args.length = ds.length
    · by_cases body : p.isWellScopedAt (ds.length + ambient)
      · by_cases ok : args.all (fun a => a.isWellScopedAt (d + ambient))
        · have eq := instantiateValue?_erase_bind ds ambient d (read _ p body)
            (ports ambient d _ args width ok)
          rw [ports_exact, erasedValue,erase_read] at eq
          simp [apply,width,body,ok,eq]
        · simp [apply,instantiateValue?,ok,body,width]
      · simp [apply,instantiateValue?,body,width]
    · simp [apply,instantiateValue?,width]
  · simp [apply,instantiateValue?,same]

variable {Γ : Ctx patSig}

abbrev Object (Γ : Ctx patSig) := Term patSig Γ PatSrt.pat
abbrev Fields (Γ : Ctx patSig) (n : ℕ) := Args patSig (List.replicate n ([],PatSrt.pat)) Γ

def pack : (ts : List (Object Γ)) → Fields Γ ts.length
  | [] => .nil
  | t :: ts => .cons t (pack ts)

def members : {n : ℕ} → Fields Γ n → List (Object Γ)
  | 0, .nil => []
  | _+1, .cons t ts => t :: members ts

theorem members_pack : ∀ ts : List (Object Γ), members (pack ts) = ts
  | [] => rfl
  | t :: ts => congrArg (t :: ·) (members_pack ts)

theorem erase_pack : ∀ ts : List (Object Γ), eraseArgs (pack ts) = ts.map erase
  | [] => rfl
  | t :: ts => congrArg (erase t :: ·) (erase_pack ts)

theorem erase_members : ∀ {n : ℕ} (args : Fields Γ n), (members args).map erase = eraseArgs args
  | 0, .nil => rfl
  | _+1, .cons t ts => congrArg (erase t :: ·) (erase_members ts)

def project (k : CollType) : {s : PatSrt} → Term patSig Γ s → Option (List (Object Γ))
  | _, .op (.collOp other _ none) args => if other == k then some (members args) else none
  | _, _ => none

theorem erase_project (k : CollType) : ∀ {Γ : Ctx patSig} {s : PatSrt} (t : Term patSig Γ s),
    (project k t).map (List.map erase) = closedElements k (erase t)
  | _, _, .var _ => rfl
  | _, _, .op (.fvarOp _) _ => rfl
  | _, _, .op (.applyOp _ _) _ => rfl
  | _, _, .op (.lamOp nm) (.cons b .nil) => rfl
  | _, _, .op (.multiLamOp ar ns) (.cons b .nil) => rfl
  | _, _, .op .substOp (.cons b (.cons r .nil)) => rfl
  | _, _, .op (.collOp _ _ (some _)) _ => rfl
  | _, _, .op (.collOp _ _ none) args => by
    rw [project,erase,closedElements]
    split
    · exact congrArg some (erase_members args)
    · rfl

end Mettapedia.OSLF.Binding.PatternPresentation.Execution
