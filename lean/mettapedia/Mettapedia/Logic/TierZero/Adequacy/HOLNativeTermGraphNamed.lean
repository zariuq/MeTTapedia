module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
public import Mettapedia.Languages.HOLLight.InferenceAdapters
public import Mettapedia.Languages.OpenTheory.SourceBinding

/-! # Named syntax and HOL Light's source-sensitive BETA instruction

Different binder spellings may share a canonical handle. The named syntax
keeps those spellings for primitive BETA. Each named child is entered as a
standalone term before abstraction, so the valid reduct is already available
at the child's canonical handle.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

def putNamed (g : Graph) (k : NamedKey) (term : Id) : Graph × Id :=
  let (rows,i) := internBy NamedNode.key g.named ⟨k,term⟩
  ({g with named := rows},i)

def compileNamed (g : Graph) : NamedKey → Option (Graph × Id)
  | .var n ty => mkFree g n ty
  | .const c ty => mkConst g c ty
  | .app f a => do mkApp g (← g.named[f]?).term (← g.named[a]?).term
  | .abs n ty b => do «abstract» g n ty (← g.named[b]?).term

def pushNamed (g : Graph) (k : NamedKey) : Option (Graph × Id) := do
  let (g',i) ← compileNamed g k
  return putNamed {g' with named := g.named} k i

def betaNamed? (g : Graph) (root : Id) : Option (Id × Id) := do
  let r ← g.named[root]?
  let .app f a := r.key | none
  let fn ← g.named[f]?
  let .abs n ty b := fn.key | none
  let arg ← g.named[a]?
  let .var m aty := arg.key | none
  guard (n = m ∧ ty = aty)
  return (r.term,(← g.named[b]?).term)

inductive NamedAt (τ : Id → Ty) (κ : Id → Const) (g : Graph) : Id → SourceTerm → Prop where
  | var (r : g.named[i]? = some ⟨.var n t,c⟩) (live : t < g.types.size) :
    NamedAt τ κ g i (.var n (τ t))
  | const (r : g.named[i]? = some ⟨.const k t,c⟩) (live : t < g.types.size) :
    NamedAt τ κ g i (.const (κ k) (τ t))
  | app (r : g.named[i]? = some ⟨.app f a,c⟩) (fn : NamedAt τ κ g f ft) (arg : NamedAt τ κ g a at') :
    NamedAt τ κ g i (.app ft at')
  | abs (r : g.named[i]? = some ⟨.abs n ty b,c⟩) (live : ty < g.types.size) (body : NamedAt τ κ g b bt) :
    NamedAt τ κ g i (.abs n (τ ty) bt)

theorem NamedAt.row (h : NamedAt τ κ g i t) : ∃ n, g.named[i]? = some n := by
  cases h <;> exact ⟨_,by assumption⟩

private theorem sameKey (faithful : FaithfulTypes g τ) (n m : Name) (ty other : Id)
    (lt : ty < g.types.size) (rt : other < g.types.size) (pair : Id × Id) :
    ((guard (n = m ∧ ty = other) : Option Unit).bind (fun _ => some pair)).isSome =
      sourceVarSame ⟨n,τ ty⟩ ⟨m,τ other⟩ := by
  by_cases same : n = m ∧ ty = other
  · rcases same with ⟨rfl,rfl⟩; simp [guard]
  · have semantic : sourceVarSame ⟨n,τ ty⟩ ⟨m,τ other⟩ = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have eq := (sourceVarSame_eq_true_iff ..).mp yes
      exact same ⟨congrArg Var.name eq,faithful _ _ lt rt (congrArg Var.ty eq)⟩
    simp [guard,same,semantic]

/-- Exact primitive admission, including refused alpha-equivalent named inputs. -/
theorem betaNamed_exact (faithful : FaithfulTypes g τ) (h : NamedAt τ κ g i t) :
    (betaNamed? g i).isSome = trivialBetaB t := by
  cases h with
  | var r _ | const r _ | abs r _ _ => simp [betaNamed?,r,trivialBetaB]
  | app r fn arg =>
    cases fn with
    | var rf _ | const rf _ | app rf _ _ => cases arg <;> simp [betaNamed?,r,rf,trivialBetaB]
    | abs rf tf body =>
      obtain ⟨node,rb⟩ := body.row
      cases arg with
      | const ra _ | app ra _ _ | abs ra _ _ => simp [betaNamed?,r,rf,ra,trivialBetaB]
      | var ra ta =>
        simpa [betaNamed?,r,rf,ra,rb,trivialBetaB] using sameKey faithful _ _ _ _ tf ta _

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
