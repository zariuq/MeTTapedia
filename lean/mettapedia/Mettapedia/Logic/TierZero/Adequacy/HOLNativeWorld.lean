module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceIngress

/-! A live, fixed-theory receiver for the address-only HOL graph. The caller
owns the initial graph, declaration identities, schemas and axiom grants.
Untrusted clients can construct types and named syntax, or issue instructions
in any of the three views. Every new constant occurrence is checked at its
actual type instance before that operation can return an updated session. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
open HOLNativeTermGraph
open HOLNativeSignature
open HOLNativeInference (Primitive Instruction Frame Command FlatOp)

structure World where
  registry : Registry
  initial : Graph
  grants : Array Id

def equalitySchema (g : Graph) (reg : Registry) : Bool := (do
  let schema ← reg.schemes[g.ops.eqConst]?
  let .op fn [a,mid] ← g.types[schema]? | none
  let .op fn' [a',b] ← g.types[mid]? | none
  let .var _ ← g.types[a]? | none
  let .op bool [] ← g.types[b]? | none
  return fn == g.ops.fnOp && fn' == fn && a == a' && bool == g.ops.boolOp).getD false

def segment (start stop : Nat) (check : Id → Bool) : Bool :=
  start ≤ stop && (List.range' start (stop-start)).all check

theorem segment_iff (start stop : Nat) (check : Id → Bool) :
    segment start stop check = true ↔ start ≤ stop ∧ ∀ i, start ≤ i → i < stop → check i = true := by
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro ⟨le,ok⟩
    exact ⟨le,fun i lo hi => ok i (List.mem_range'_1.mpr ⟨lo,by omega⟩)⟩
  · intro ⟨le,ok⟩
    exact ⟨le,fun i h => by have limits := List.mem_range'_1.mp h; exact ok i limits.1 (by omega)⟩

def licensedSince (reg : Registry) (nt nv : Id) (g : Graph) : Bool :=
  segment nt g.types.size (fun i => (g.types[i]?).any (typeLicensed reg)) &&
  segment nv g.terms.size (fun i => (g.terms[i]?).any (termLicensed reg g))

theorem new_constant_licensed (world : Interprets reg sig ops consts τ) (model : TypeModel g ops τ)
    (ok : licensedSince reg nt nv g = true) (older : nv ≤ i)
    (row : g.terms[i]? = some v) (constant : v.key = .const c a) :
    Mettapedia.Languages.OpenTheory.SignatureFormation.ConstantInstance sig (consts c) (τ a) := by
  have good := ((segment_iff ..).mp (Bool.and_eq_true_iff.mp ok).2).2 i older (Array.getElem?_eq_some_iff.mp row).1
  apply licensed_instance world model v constant
  simpa [row] using good

def licensedGraph (reg : Registry) (g : Graph) : Bool :=
  reg.arities[g.ops.fnOp]? == some 2 && reg.arities[g.ops.boolOp]? == some 0 &&
    reg.schemes.all (· < g.types.size) && equalitySchema g reg && licensedSince reg 0 0 g

inductive Build where
  | typeRow (key : TyKey)
  | namedRow (key : NamedKey)

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
