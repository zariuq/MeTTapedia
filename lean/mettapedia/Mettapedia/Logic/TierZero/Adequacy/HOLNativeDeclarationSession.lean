module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationMachine
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeOccurrence
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHistory

/-! Conservative extensions and primitive inferences share a chronological
address space. A type definition resolves its existence proof by address
and commits its two outputs in a single transition. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession
open Mettapedia.Languages.OpenTheory (Name)
open HOLNativeTermGraph HOLNativeInference HOLNativePreservation HOLNativeDeclarations

inductive Cause where
  | inference (op : Primitive)
  | constant (event : DeclEvent)
  | absRep (event : DeclEvent)
  | repAbs (event : DeclEvent)
  deriving DecidableEq, Repr

structure Session (grants : Array Id) where
  table : DeclTable
  store : TheoremStore Cause
  cache : Cache store.graph
  frames : List Frame := []

def start (dt : DeclTable) (g : Graph) (grants : Array Id) : Option (Session grants) := do
  guard (dt.aligned && HOLNativeHosted.licensedGraph dt.registry g && grants.all (isBoolean g))
  let cache ← HOLNativePreservation.start g
  return ⟨dt,⟨g,#[],#[]⟩,cache,[]⟩

def Session.build (s : Session gs) (b : HOLNativeHosted.Build) : Option (Session gs × Id) := do
  let out ← match b with
    | .typeRow k => s.cache.buildType k
    | .namedRow k => s.cache.buildNamed k
  guard (HOLNativeHosted.licensedSince s.table.registry s.store.graph.types.size s.store.graph.terms.size out.graph)
  return (⟨s.table,{s.store with graph := out.graph},out.cache,s.frames⟩,out.id)

def Session.dag (s : Session gs) (cmd : Instruction) : Option (Session gs) := do
  let ps ← cmd.parents.mapM (view s.store)
  let out ← HOLNativePreservation.issue s.cache gs cmd.rule ps
  guard (HOLNativeHosted.licensedSince s.table.registry s.store.graph.types.size s.store.graph.terms.size out.graph)
  guard (HOLNativeHistory.closedParts out.graph gs out.parts)
  return ⟨s.table,publishOccurrence s.store out.graph out.parts (.inference cmd.rule) cmd.parents cmd.origin,
    out.cache,s.frames⟩

def Session.flat (s : Session gs) (keys : Array Primitive) (i : FlatOp) : Option (Session gs) := do
  s.dag ⟨← keys[i.key]?,i.parents,i.origin⟩

def Session.frame (s : Session gs) : HOLNativeInference.Command → Option (Session gs)
  | .enter op origin => some {s with frames := ⟨op,[],origin⟩ :: s.frames}
  | .cite i => do
    let f::rest := s.frames | none
    guard (i < s.store.proofs.size)
    return {s with frames := {f with revParents := i::f.revParents}::rest}
  | .ret => do
    let f::rest := s.frames | none
    let out ← s.dag ⟨f.rule,f.revParents.reverse,f.origin⟩
    let pending := match rest with
      | [] => []
      | parent::more => {parent with revParents := s.store.proofs.size::parent.revParents}::more
    return {out with frames := pending}

def Session.define (s : Session gs) (name : Name) (body : Id) (origin : Origin) : Option (Session gs) := do
  let out ← installConstant s.table s.cache name body origin
  guard (HOLNativeHistory.closedParts out.graph gs out.parts)
  return ⟨out.declTable,publishOccurrence s.store out.graph out.parts (.constant out.event) [] origin,
    out.cache,s.frames⟩

def Session.defineType (s : Session gs) (name absName repName : Name) (parameters : List Name)
    (predicate witness : Id) (origin : Origin) : Option (Session gs) := do
  let th ← view s.store witness
  let out ← installType s.table s.cache name absName repName parameters predicate witness th origin
  guard (HOLNativeHistory.closedParts out.graph gs out.absRepParts && HOLNativeHistory.closedParts out.graph gs out.repAbsParts)
  let fst := publishOccurrence s.store out.graph out.absRepParts (.absRep out.event) [witness] origin
  return ⟨out.declTable,publishOccurrence fst out.graph out.repAbsParts (.repAbs out.event) [witness] origin,
    out.cache,s.frames⟩

theorem constant_slot (s : Session gs) (ok : s.define name body origin = some next) :
    ∃ r : ConstantInstallResult s.table s.cache,
      installConstant s.table s.cache name body origin = some r ∧
      next.table = r.declTable ∧ next.store.proofs.size = s.store.proofs.size + 1 ∧
      view next.store s.store.proofs.size = some ⟨[],r.eqId,[]⟩ ∧
      (next.store.proofs[s.store.proofs.size]?).map
        (fun n => (n.rule,n.parents,n.origin)) = some (.constant r.event,[],origin) := by
  obtain ⟨r,ran,ret⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ret
  cases Option.some.inj ret
  refine ⟨r,ran,rfl,by simp,?_,published_provenance ..⟩
  rw [view_published,r.parts_eq]; simp [canonicalSet]

theorem type_slots (s : Session gs) (ok : s.defineType n a b ts pred wi origin = some next) :
    ∃ (prem : Parts) (r : TypeInstallResult s.table s.cache prem),
      view s.store wi = some prem ∧ installType s.table s.cache n a b ts pred wi prem origin = some r ∧
      next.table = r.declTable ∧ next.store.proofs.size = s.store.proofs.size + 2 ∧
      view next.store s.store.proofs.size = some ⟨[],r.eq1Id,canonicalSet prem.grants⟩ ∧
      view next.store (s.store.proofs.size+1) = some ⟨[],r.eq2Id,canonicalSet prem.grants⟩ ∧
      ∀ i p, view s.store i = some p → view next.store i = some p := by
  obtain ⟨prem,has,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,ran,ret⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ret
  cases Option.some.inj ret
  refine ⟨prem,r,has,ran,rfl,by simp,?_,?_,?_⟩
  · apply view_before_publish
    rw [view_published,r.absRep_eq]; simp [canonicalSet]
  · let mid := publishOccurrence s.store r.graph r.absRepParts (.absRep r.event) [wi] origin
    change view (publishOccurrence mid _ _ _ _ _) (s.store.proofs.size+1) = _
    have sz : mid.proofs.size = s.store.proofs.size+1 := by simp [mid]
    rw [← sz,view_published,r.repAbs_eq]; simp [canonicalSet]
  · intro i p old
    exact view_before_publish (view_before_publish old ..) ..

#print axioms type_slots
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession
