module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRules
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphIngress

/-! A receiving signature licenses the symbol table. The structural gates
independently validate type/term metadata, binder ownership and the named
redex table. A proof session keeps its externally supplied grant vector
fixed across all proof methods. -/

public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

theorem DecodesTypes.model {w : Symbols} {g : Graph} (h : DecodesTypes w g) :
    TypeModel g w.operator w.type := by
  intro i k r
  cases k with
  | var n => exact h.varType i n r
  | op op ks => exact h.applyOp i op ks r

theorem checked_operand {g : Graph} {summaries : Array Summary} (got : checkTerms g = some summaries)
    {w : Symbols} (decode : DecodesTypes w g) (i : Id) (closed : closedB g i = true) :
    ∃ t : CanonicalTerm, Operand w g i t ∧ Located w.type w.constant g [] i t.term := by
  obtain ⟨node,r,_⟩ := (Option.any_eq_true ..).mp closed
  obtain ⟨t,here,infer⟩ := checkTerms_closed got r closed w.operator w.type w.constant decode.model decode.fnName
  obtain ⟨_,_,size,ok⟩ := checkTerms_spec got
  have bound : i < summaries.size := size ▸ (Array.getElem?_eq_some_iff.mp r).1
  let summary := ok i _ (Array.getElem?_eq_getElem bound)
  obtain ⟨n,seen,ty,_⟩ := summary.record
  have eq := Option.some.inj (seen.symm.trans r)
  subst n
  have live : node.ty < g.types.size := ty ▸ summary.live
  let source : CanonicalTerm := ⟨t,w.type node.ty,infer⟩
  exact ⟨source,⟨here.raw,closed,node,g.types[node.ty],r,Array.getElem?_eq_getElem live,rfl⟩,here⟩

theorem checkedOperands {g : Graph} {s : Array Summary} (checked : checkTerms g = some s)
    {w : Symbols} (types : DecodesTypes w g) : ClosedOperands w g := by
  intro i closed
  obtain ⟨t,p,_⟩ := checked_operand checked types i closed
  exact ⟨t,p⟩

/-- Only graph-issued proof occurrences are reachable. A caller cannot seed
the initial theorem cache with a fabricated assertion. -/
inductive Issued (grants : Array Id) (initial : Graph) : State → Prop where
  | initialState : Issued grants initial ⟨initial,#[],#[]⟩
  | next {s out : State} {i : Instruction} : Issued grants initial s → step grants s i = some out → Issued grants initial out

structure Session (grants : Array Id) where
  private mk ::
  initial : Graph
  state : State
  issued : Issued grants initial state

def begin (licenced : Graph → Bool) (grants : Array Id) (g : Graph) : Option (Session grants) := do
  guard (licenced g)
  let _ ← admitSyntax g
  guard (grants.all (isBoolean g))
  return ⟨g,⟨g,#[],#[]⟩,.initialState⟩

def Session.apply {grants : Array Id} (s : Session grants) (i : Instruction) : Option (Session grants) :=
  match h : step grants s.state i with
  | none => none
  | some out => some ⟨s.initial,out,.next s.issued h⟩

theorem begin_iff (signed : Graph → Bool) (grants : Array Id) (g : Graph) :
    (begin signed grants g).isSome = true ↔ signed g = true ∧
      (admitSyntax g).isSome = true ∧ grants.all (isBoolean g) = true := by
  cases h : admitSyntax g with
  | none => by_cases s : signed g <;> simp [begin,h,s]
  | some a =>
    by_cases s : signed g <;> by_cases b : grants.all (isBoolean g) <;> simp [begin,h,s,b]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
