module

public import Mettapedia.Logic.TierZero.Adequacy.LeanCertificateCoding

/-!
# From a claim to a replayable Tier-0 certificate

The checker recovers the arguments of every rule from the cited child
judgments. The producer first tries a syntax-directed proof. It can also
check additional suggestions. For an accepted claim, exhaustive enumeration
is a constructive last resort. It provides termination on this domain,
with no useful cost bound. Use `tryProduce` to stay within the proposals.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean
open LeanCore (levels nilT)

namespace Certificate

def replay (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (fr : Frame) (c : DeclClaim) (b : Certificate) : Bool :=
  ProofReconstruction.checkImplicit (matcherOf (extTable ext pg E eqs c.U c.safety) fr
    (extTable_determined ext pg E eqs c.U c.safety))
    (b.cited.map givenTm) b.proof b.root (encJX c.Γ c.e c.e' c.A)

private theorem unpack (gs : List Tm) (hg : ∀ g ∈ gs, IsGiven g) :
    ∃ ts : List Tm, gs = ts.map givenTm := by
  induction gs with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    obtain ⟨t, rfl⟩ := hg g List.mem_cons_self
    obtain ⟨ts, rfl⟩ := ih (fun g h => hg g (List.mem_cons_of_mem _ h))
    exact ⟨t :: ts, rfl⟩

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Equation → Prop}
    [dec : DecidablePred eqs] {fr : Frame} {c : DeclClaim}

theorem accepted_iff_replay :
    Accepted ext pg E eqs fr c ↔ ∃ b, replay ext pg E eqs fr c b = true := by
  unfold Accepted
  have he : (fun d => Classical.propDecidable (eqs d)) = dec := Subsingleton.elim _ _
  cases he
  constructor
  · rintro ⟨gs, hg, ns, k, hk⟩
    obtain ⟨ts, rfl⟩ := unpack gs hg
    exact ⟨⟨ts, ns, k⟩, hk⟩
  · rintro ⟨b, hb⟩
    refine ⟨b.cited.map givenTm, ?_, b.proof, b.root, hb⟩
    rintro g hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨t, rfl⟩

theorem replay_iff_typed (closed : Spec.EnvClosed E eqs) :
    (∃ b, replay ext pg E eqs fr c b = true) ↔
      TypedDefEq ext pg E eqs c.U c.safety c.Γ c.e c.e' c.A :=
  accepted_iff_replay.symm.trans (accepted_iff closed c)

namespace Proposal

structure Board where
  cited : Array Tm := #[]
  nodes : Array (RuleNameX × List Kid) := #[]

abbrev Build := StateT Board Option

def cite (t : Tm) : Build Kid := do
  let b ← get
  set { b with cited := b.cited.push t }
  return .hyp b.cited.size

def applyRule (r : RuleNameX) (kids : List Kid) : Build Kid := do
  let b ← get
  set { b with nodes := b.nodes.push (r,kids) }
  return .node b.nodes.size

def context (Γ : List LocalDecl) := encCtxX (levels Γ.length) Γ

def lookup : List LocalDecl → Nat → Build Kid
  | [], _ => failure
  | d :: Γ, i => do
    let suffix := match d with
      | .cdecl _ => ""
      | .ldecl .. => "-let"
    let ctx ← cite (context (d :: Γ))
    match i with
    | 0 => applyRule (.core ("lean:lookup.here" ++ suffix)) [ctx]
    | i+1 => applyRule (.core ("lean:lookup.there" ++ suffix)) [← lookup Γ i, ctx]

/-- Infer a diagonal proof without conversion, passing all scoped binders
to the existing term encoder. The result is only a candidate until replay. -/
def infer (Γ : List LocalDecl) : Expr → Build Kid
  | .sort l => do
    let ctx ← cite (context Γ)
    let eq ← applyRule (.level l l) []
    applyRule (.core "lean:sort") [ctx,eq]
  | .const n ls => do
    let ctx ← cite (context Γ)
    let kids ← ls.mapM fun l => applyRule (.level l l) []
    applyRule (.const n) (ctx :: kids)
  | .bvar i => do applyRule (.core "lean:var") [← lookup Γ i]
  | .app f x => do applyRule (.core "lean:app") [← infer Γ f, ← infer Γ x]
  | .lam a b => do applyRule (.core "lean:lam") [← infer Γ a, ← infer (.cdecl a :: Γ) b]
  | .forallE a b => do applyRule (.core "lean:pi") [← infer Γ a, ← infer (.cdecl a :: Γ) b]
  | .letE a v b => do
    applyRule (.core "lean:let") [← infer Γ a, ← infer Γ v, ← infer (.ldecl a v :: Γ) b]
  | .proj .. | .lit .. => failure

def build (c : DeclClaim) : Option Certificate := do
  let (k,b) ← (infer c.Γ c.e).run {}
  return ⟨b.cited.toList,b.nodes.toList,k⟩

end Proposal

/-- Return a proof with its replay equation. Exhausting the proposals produces
no negative judgment. -/
def tryProduce (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (fr : Frame) (c : DeclClaim) (hints : List Certificate := []) :
    Option {b // replay ext pg E eqs fr c b = true} :=
  let test := replay ext pg E eqs fr c
  match h : ((Proposal.build c).toList ++ hints).find? test with
  | none => none
  | some b => some ⟨b, List.find?_some h⟩

/-- Produce actual proof data for any accepted claim with a decidable equation
table. The fallback uses proof of existence solely to justify termination. -/
def produce (ok : Accepted ext pg E eqs fr c) (hints : List Certificate := []) :
    {b // replay ext pg E eqs fr c b = true} :=
  match tryProduce ext pg E eqs fr c hints with
  | some b => b
  | none =>
    ⟨Encodable.choose (accepted_iff_replay.mp ok),
      Encodable.choose_spec (accepted_iff_replay.mp ok)⟩

#print axioms accepted_iff_replay
#print axioms produce
end Certificate
end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner
