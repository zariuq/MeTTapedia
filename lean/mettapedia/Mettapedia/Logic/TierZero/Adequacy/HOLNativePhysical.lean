module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
public import Mettapedia.Logic.TierZero.ScopedTransform

/-! Addressed HOL equality elimination as an ordinary Transform rule.
Persistent reads match the two application nodes, equality declaration
identity, both arrow nodes, boolean result type, both closed operands and the
two prior theorem occurrences. The publication cursor and request are consumed.
The matcher needs no prevalidated equality or conversion fact. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysical

open HOLNativeTermGraph
open HOLNativeInference (Parts)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Scoped.Physical (Store bag)
open IndexedOccurrences (label)

inductive Fact where
  | term (i : Id) (row : TermNode)
  | typeRow (i : Id) (row : TyKey)
  | theoremRow (i : Id) (p : Parts)
  | cursor (n : Nat)
  | request (i j : Id)
  | parents (i first second : Id)
  deriving DecidableEq

structure EqualityMatch where
  leftFn : Id
  constant : Id
  annotation : Id
  domain : Id
  partialType : Id
  boolType : Id
  rootNeed : Nat
  fnNeed : Nat
  constNeed : Nat
  leftKey : TermKey
  rightKey : TermKey

def ports (ops : Builtins) (root left right : Id) (w : EqualityMatch) : List Fact := [
  .term root ⟨.app w.leftFn right,w.boolType,w.rootNeed⟩,
  .term w.leftFn ⟨.app w.constant left,w.partialType,w.fnNeed⟩,
  .term w.constant ⟨.const ops.eqConst w.annotation,w.annotation,w.constNeed⟩,
  .typeRow w.annotation (.op ops.fnOp [w.domain,w.partialType]),
  .typeRow w.partialType (.op ops.fnOp [w.domain,w.boolType]),
  .typeRow w.boolType (.op ops.boolOp []),
  .term left ⟨w.leftKey,w.domain,0⟩, .term right ⟨w.rightKey,w.domain,0⟩]

def present (g : Graph) (issued : Id → Option Parts) : Fact → Prop
  | .term i row => g.terms[i]? = some row
  | .typeRow i row => g.types[i]? = some row
  | .theoremRow i p => issued i = some p
  | _ => False

theorem ports_sound (g : Graph) (issued : Id → Option Parts) {root l r} (w : EqualityMatch)
    (ok : ∀ f ∈ ports g.ops root l r w, present g issued f) :
    destEq? g root = some (l,r) := by
  simp [ports,present] at ok
  obtain ⟨a,b,c,d,e,f,h,i⟩ := ok
  simp [destEq?,a,b,c,d,e,f,h,i]

theorem ports_complete (g : Graph) (issued : Id → Option Parts) {root l r}
    (ok : destEq? g root = some (l,r)) :
    ∃ w, ∀ f ∈ ports g.ops root l r w, present g issued f := by
  unfold destEq? at ok
  obtain ⟨nr,hr,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest <;> try contradiction
  rename_i fn rhs e1
  obtain ⟨nf,hf,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i atom lhs e2
  obtain ⟨nc,hc,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i sym ann e3
  obtain ⟨ta,ha,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i fop dom mid
  obtain ⟨tb,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i fop' dom' boolId
  obtain ⟨tc,ht,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i bop
  obtain ⟨nl,hl,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨nx,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
  have names : sym = g.ops.eqConst ∧ fop = g.ops.fnOp ∧ fop' = fop ∧ bop = g.ops.boolOp := by
    by_contra no
    simp [guard,no] at rest
  have types : nc.ty = ann ∧ nf.ty = mid ∧ nr.ty = boolId ∧ nl.ty = dom ∧ nx.ty = dom ∧ dom' = dom := by
    by_contra no
    simp [guard,names,no] at rest
  have closed : nl.need = 0 ∧ nx.need = 0 := by
    by_contra no
    simp [guard,names,types,no] at rest
  have ids : (lhs,rhs) = (l,r) := by simpa [guard,names,types,closed] using rest
  cases ids
  obtain ⟨ns,nf₀,nf₁,nb⟩ := names
  obtain ⟨ct,ft,rt,lt,xt,dt⟩ := types
  obtain ⟨ln,xn⟩ := closed
  refine ⟨⟨fn,atom,ann,dom,mid,boolId,nr.need,nf.need,nc.need,nl.key,nx.key⟩,?_⟩
  simp only [ports,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,present]
  exact ⟨hr.trans (by rw [← e1,← rt]),hf.trans (by rw [← e2,← ft]),
    hc.trans (by rw [← ns,← e3,← ct]),by simpa only [nf₀] using ha,
    by simpa only [nf₁,nf₀,dt] using hb,by simpa only [nb] using ht,
    hl.trans (by rw [← lt,← ln]),by rintro _ rfl; exact hx.trans (by rw [← xt,← xn])⟩

/-- The issued data carry the two supports and their exact parent occurrences.
A separately interned equality predicate or an untrusted hash key cannot mint
the protected result. -/
def conclusion (p q : Parts) (r : Id) : Parts :=
  ⟨HOLNativeInference.canonicalSet (p.hypotheses ++ q.hypotheses),r,
    HOLNativeInference.canonicalSet (p.grants ++ q.grants)⟩

def clause (ops : Builtins) (pc first second : Id) (p q : Parts) (r : Id)
    (w : EqualityMatch) : RuleInstance Fact :=
  ⟨[.request first second,.cursor pc],
    [.theoremRow first p,.theoremRow second q] ++ ports ops p.conclusion q.conclusion r w,[],[],
    [.cursor (pc+1),.theoremRow pc (conclusion p q r),.parents pc first second]⟩


def allowed (g : Graph) (pc first second : Id)
    (p q : Parts) (r : Id) (s : Store Fact) :=
  ∃ (w : EqualityMatch) (after : Store Fact), Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action Fact) label
    (clause g.ops pc first second p q r w) s after

def isData : Fact → Bool
  | .term .. | .typeRow .. | .theoremRow .. => true
  | _ => false

private theorem read_data (ops : Builtins) (pc first second : Id) (p q : Parts) (r : Id) (w : EqualityMatch)
    {f : Fact} (m : f ∈ (clause ops pc first second p q r w).read) : isData f := by
  simp [clause,ports] at m
  rcases m with h|h|h|h|h|h|h|h|h|h <;> subst f <;> rfl

/-- The inventory is observed after reserving the request and its cursor.
Other control and search rows can be present without supplying proof edges. -/
theorem eqMp_iff (g : Graph) (issued : Id → Option Parts) (pc first second : Id)
    (p q : Parts) (r : Id) (s : Store Fact)
    (consistent : (GroundAtomEffects.action Fact).Consistent s.equations)
    (ready : (↑([Fact.request first second,.cursor pc] : List Fact) : Multiset Fact) ≤ bag s)
    (inventory : ∀ f, isData f → (f ∈ bag s - ↑([Fact.request first second,.cursor pc] : List Fact) ↔ present g issued f)) :
    allowed g pc first second p q r s ↔
      issued first = some p ∧ issued second = some q ∧ destEq? g p.conclusion = some (q.conclusion,r) := by
  constructor
  · rintro ⟨w,t,pick,valid,rfl⟩
    have h := GroundAtomEffects.admits_of_valid valid
    have seen (f) (m : f ∈ (clause g.ops pc first second p q r w).read) := (inventory f (read_data _ _ _ _ _ _ _ _ m)).mp (h.reads f m)
    refine ⟨seen (.theoremRow first p) (by simp [clause]),seen (.theoremRow second q) (by simp [clause]),ports_sound g issued w ?_⟩
    intro f m
    exact seen _ (by simp [clause,m])
  · rintro ⟨hp,hq,shape⟩
    obtain ⟨w,ok⟩ := ports_complete g issued shape
    let rule := clause g.ops pc first second p q r w
    have admits : GroundAtomEffects.Admits rule (bag s) := by
      refine ⟨ready,?_,by simp [rule,clause,SubstitutionAction.Models],by simp [rule,clause]⟩
      intro f m
      apply (inventory _ (read_data _ _ _ _ _ _ _ _ m)).mpr
      simp only [rule,clause,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at m
      rcases m with (rfl | rfl) | m
      · exact hp
      · exact hq
      · exact ok _ m
    obtain ⟨t,fire,_⟩ := (GroundAtomEffects.step_exists_iff label s rule consistent IndexedOccurrences.supply
      (GroundAtomEffects.output rule (bag s))).mpr ⟨admits,rfl⟩
    exact ⟨w,t,fire⟩

theorem effect (ops : Builtins) (pc first second : Id) (p q : Parts) (r : Id) (w : EqualityMatch)
    {s t : Store Fact} (fired : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
      (GroundAtomEffects.action Fact) label (clause ops pc first second p q r w) s t) :
    bag t = bag s - ↑([Fact.request first second,.cursor pc] : List Fact) +
      ↑([Fact.cursor (pc+1),.theoremRow pc (conclusion p q r),.parents pc first second] : List Fact) := by
  obtain ⟨_,valid,rfl⟩ := fired
  exact GroundAtomEffects.output_of_valid valid

/-- An arbitrary equality-elimination request has a legal physical commit iff
the live issuing machine can take that step from the same resident graph. -/
theorem eqMp_issue (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (native : HOLNativeInference.State) (first second : Id) (origin : HOLNativeInference.Origin)
    (s : Store Fact) (consistent : (GroundAtomEffects.action Fact).Consistent s.equations)
    (ready : (↑([Fact.request first second,.cursor native.proofs.size] : List Fact) : Multiset Fact) ≤ bag s)
    (inventory : ∀ f, isData f → (f ∈ bag s - ↑([Fact.request first second,.cursor native.proofs.size] : List Fact)
      ↔ present native.graph (HOLNativeInference.view native) f)) :
    (∃ p q r, allowed native.graph native.proofs.size first second p q r s) ↔
      (HOLNativeInference.stepWith ops grants native ⟨.eqMp,[first,second],origin⟩).isSome := by
  simp only [eqMp_iff _ _ _ _ _ _ _ _ _ consistent ready inventory]
  cases p : HOLNativeInference.view native first <;> cases q : HOLNativeInference.view native second <;>
    simp [HOLNativeInference.stepWith,p,q,List.mapM_cons,HOLNativeInference.fireWith]
  rename_i a b
  cases shape : destEq? native.graph a.conclusion with
  | none => simp
  | some lr =>
    obtain ⟨l,r⟩ := lr
    by_cases same : l = b.conclusion <;> simp [same,guard]

#print axioms eqMp_issue
#print axioms eqMp_iff
end Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysical
