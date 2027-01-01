module

public import Mettapedia.Languages.Lean.Spec.OpenAllocation
public import Mettapedia.Languages.Lean.Spec.OpenReuse
public import Mettapedia.Languages.Lean.Spec.InferControls

/-!
# Controls for naming open terms

The two contexts can be allocated independently of a question. The
calculation below identifies a dependent variable across an insertion,
yet keeps two inhabitants of Nat distinct. It also distinguishes three
uses of one domain and shows why a negative answer can expire.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Check

/-- Two fresh variables of one type, as in a uniqueness comparison,
receive different names, neither of which could already be in scope. -/
theorem fresh_pair (ρ : Nat → Nat) (i : Nat) :
    up (up ρ) 0 ≠ up (up ρ) 1 ∧ up (up ρ) 0 ≠ up (up ρ) (i+2) ∧
      up (up ρ) 1 ≠ up (up ρ) (i+2) := by
  simp [up]

/-- Comparison from the constructed names alone, at fixed parameters. -/
theorem compare_together {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {L : List Equation} {ops : List NatLitArith.NatOp} {U fuel : Nat}
    {safety : Lean.DefinitionSafety} {eqs : Equation → Prop}
    (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (Γ Δ : List LocalDecl) (x y a b : Expr)
    (left : ren (together Γ Δ).left x = ren (together Γ Δ).right a)
    (right : ren (together Γ Δ).left y = ren (together Γ Δ).right b) :
    (run ext pg E L ops U safety fuel (.synth Γ x y)).map (ren (together Γ Δ).left) =
      (run ext pg E L ops U safety fuel (.synth Δ a b)).map (ren (together Γ Δ).right) :=
  compare_named hE allow (joint Γ Δ).1 (joint Γ Δ).2 left right

namespace Controls

def small : List LocalDecl :=
  [.cdecl (.bvar 0), .cdecl (.sort (.succ .zero))]

def larger : List LocalDecl :=
  [.cdecl (.bvar 1), .cdecl (.sort .zero), .cdecl (.sort (.succ .zero))]

theorem dependent :
    (together small larger).table.context.length = 3 ∧
    (together small larger).left 0 = (together small larger).right 0 ∧
    (together small larger).left 1 = (together small larger).right 2 := by decide +kernel

theorem exchange :
    let a := LocalDecl.cdecl (.sort .zero)
    let b := LocalDecl.cdecl (.sort (.succ .zero))
    let pair := together [a,b] [b,a]
    pair.table.context.length = 2 ∧ pair.left 0 = pair.right 1 ∧ pair.left 1 = pair.right 0 := by
  decide +kernel

def source : List LocalDecl := [.cdecl (.const natName []), .cdecl (.const natName [])]

/-- Erasing the ordinal makes a false comparison look like reflexivity. -/
theorem collapse :
    opened id source 0 = opened id source 1 ∧
    (register source).ordinal 0 ≠ (register source).ordinal 1 ∧
    run true .semEqZero natEnvI [] [] 0 .safe 5 (.synth source (.bvar 0) (.bvar 1)) = .no ∧
    run true .semEqZero natEnvI [] [] 0 .safe 5 (.synth source (.bvar 0) (.bvar 0)) =
      .ok (.const natName []) := by
  rw [natEnvI, Env.foldl_extend_empty]
  exact ⟨rfl, by decide +kernel, rfl, rfl⟩

def nat : Expr := .const natName []
def z : Expr := .const natZeroName []
def one : Expr := .app (.const natSuccName []) z
def ordinary : List LocalDecl := [.cdecl nat]
def zeroLet : List LocalDecl := [.ldecl nat z]
def oneLet : List LocalDecl := [.ldecl nat one]

theorem lets :
    (together ordinary zeroLet).left 0 ≠ (together ordinary zeroLet).right 0 ∧
    (together zeroLet oneLet).left 0 ≠ (together zeroLet oneLet).right 0 ∧
    localVal? ordinary 0 = none ∧ localVal? zeroLet 0 = some (z, nat) ∧
    localVal? oneLet 0 = some (one, nat) := by decide +kernel

def newer : Env :=
  Env.empty.extend (.defnInfo `smallSort 0 (.sort (.succ .zero)) (.sort .zero) .safe)

def term : Expr := .const `smallSort []

/-- A missing definition can become available. An old head answer
still induces a conversion, although more unfolding is now possible. -/
theorem growth :
    Env.empty.LE newer ∧
    run true .semEqZero Env.empty [] [] 0 .safe 2 (.synth [] term term) = .no ∧
    run true .semEqZero newer [] [] 0 .safe 2 (.synth [] term term) =
      .ok (.sort (.succ .zero)) ∧
    run true .semEqZero Env.empty [] [] 0 .safe 2 (.whnfTy [] term) = .ok term ∧
    run true .semEqZero newer [] [] 0 .safe 2 (.whnfTy [] term) = .ok (.sort .zero) := by
  refine ⟨Env.LE.extend rfl, rfl, ?_, rfl, ?_⟩
  all_goals
    have form : newer = Env.ofInfos
        [.defnInfo `smallSort 0 (.sort (.succ .zero)) (.sort .zero) .safe] :=
      Env.foldl_extend_empty [.defnInfo `smallSort 0 (.sort (.succ .zero)) (.sort .zero) .safe]
    rw [form]
    rfl

end Controls

end Mettapedia.Languages.Lean.Spec.OpenTerms
