module

public import Mettapedia.Languages.MM0.LeanLogic.Compiler
public import Mettapedia.Languages.MM0.LeanLogic.Binding
public import Mettapedia.Languages.MM0.Kernel.DefinitionFreeConversion

/-!
# Reflection of environment facts in the Lean MM0 signature

Neither constant lookup nor the right to use an environment equation may
be fabricated by a target proof. This includes arbitrary MM0 derivations
with conversion, independently of the source proof producer. Check the
heads of all public assertions, including derived theorems. Substitution
preserves a fixed head and a definition-free conversion is an equality.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.World

open Kernel

def ruleHead : Preterm → Bool
  | .var _ => false
  | .term i => decide (i ≠ Symbol.has.ctorIdx ∧ i ≠ Symbol.equation.ctorIdx)
  | .app f _ => ruleHead f

def checkTable (rules : List TheoremDecl) : Bool :=
  rules.all fun d => ruleHead d.conclusion

theorem instance_head {σ : Substitution} {a b : Preterm} (h : Preterm.Substitutes σ a b)
    (fixed : ruleHead a = true) : ruleHead b = true := by
  induction h with
  | var => cases fixed
  | term => exact fixed
  | app _ _ ih _ => exact ih fixed

variable {sig : TermSignature} {rules : List TheoremDecl} {ctx : Context} {hs : List Term}

/-- Every assertion outside the rule heads comes from the hypotheses,
with exactly the same arguments. No restriction on the proof producer. -/
theorem origin (safe : checkTable rules = true) {t : Term}
    (proof : Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs t) :
    t ∈ hs ∨ ruleHead t = true := by
  induction proof using Derives.rec
      (motive_2 := fun ts _ => ∀ t ∈ ts, t ∈ hs ∨ ruleHead t = true) with
  | hypothesis h => exact .inl h
  | theoremApp found inst _ _ =>
    have ok := List.all_eq_true.mp safe _ (List.mem_of_getElem? found)
    exact .inr (instance_head inst.conclusion ok)
  | conversion equal _ ih =>
    rw [← Converts.eq_of_no_definitions (fun _ => rfl) equal]
    exact ih
  | nil => contradiction
  | cons _ _ ih it =>
    rename_i t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ih
    · exact it _ h

theorem constant_iff (safe : checkTable rules = true) (E c n A : Term) :
    Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs (op .has [E,c,n,A]) ↔
      op .has [E,c,n,A] ∈ hs :=
  ⟨fun d => (origin safe d).resolve_right (by simp [ruleHead,op]),Derives.hypothesis⟩

theorem equation_iff (safe : checkTable rules = true) (E n a b T : Term) :
    Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs (op .equation [E,n,a,b,T]) ↔
      op .equation [E,n,a,b,T] ∈ hs :=
  ⟨fun d => (origin safe d).resolve_right (by simp [ruleHead,op]),Derives.hypothesis⟩

/-- Even a single extra world-producing axiom invalidates the check. -/
theorem rejects_extra (rules : List TheoremDecl) (E c n A : Term) :
    checkTable (rules ++ [⟨[],[],op .has [E,c,n,A]⟩]) = false := by
  simp [checkTable,ruleHead,op]

open Lean4Lean Mettapedia.Logic.TierZero.Adequacy

/-- A proof may use a finite subset of a world's actual records. -/
def Licensed (env : VEnv) (hs : List Term) : Prop :=
  ∀ h ∈ hs, (∃ c ci, env.constants c = some ci ∧ h = declaration c ci) ∨
    (∃ df, env.defeqs df ∧ h = equation df)

variable {env : VEnv}

theorem reflect_constant (safe : checkTable rules = true) (closed : LeanCore.EnvClosed env)
    (licensed : Licensed env hs) {c : Lean.Name} {ci : VConstant} (scopedType : ci.type.ClosedN)
    (proof : Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs (declaration c ci)) :
    env.constants c = some ci := by
  have mem := (constant_iff safe _ _ _ _).mp proof
  rcases licensed _ mem with ⟨d,k,hk,e⟩ | ⟨df,_,e⟩
  · simp only [declaration,op,List.foldl_cons,List.foldl_nil,Preterm.app.injEq,
      Binding.name_injective.eq_iff,Universe.num_injective.eq_iff] at e
    have typeEq := Binding.expr_injective scopedType (closed.constants d k hk) e.2
    have same : ci = k := by
      have count := e.1.2
      cases ci; cases k
      simp_all
    rw [e.1.1.2,same,hk]
  · simp [equation,op] at e

theorem reflect_equation (safe : checkTable rules = true) (closed : LeanCore.EnvClosed env)
    (licensed : Licensed env hs) {df : VDefEq}
    (scopedTerms : df.lhs.ClosedN ∧ df.rhs.ClosedN ∧ df.type.ClosedN)
    (proof : Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs (equation df)) :
    env.defeqs df := by
  have mem := (equation_iff safe _ _ _ _ _).mp proof
  rcases licensed _ mem with ⟨_,_,_,e⟩ | ⟨d,hd,e⟩
  · simp [declaration,op] at e
  · simp only [equation,op,List.foldl_cons,List.foldl_nil,Preterm.app.injEq,
      Universe.num_injective.eq_iff] at e
    obtain ⟨hl,hr,ht⟩ := closed.defeqs d hd
    have left := Binding.expr_injective scopedTerms.1 hl e.1.1.2
    have right := Binding.expr_injective scopedTerms.2.1 hr e.1.2
    have ty := Binding.expr_injective scopedTerms.2.2 ht e.2
    have count := e.1.1.1.2
    have same : df = d := by
      cases df; cases d
      simp_all
    exact same.symm ▸ hd

#print axioms reflect_constant
#print axioms reflect_equation
#print axioms constant_iff
#print axioms equation_iff

end Mettapedia.Languages.MM0.LeanLogic.World
