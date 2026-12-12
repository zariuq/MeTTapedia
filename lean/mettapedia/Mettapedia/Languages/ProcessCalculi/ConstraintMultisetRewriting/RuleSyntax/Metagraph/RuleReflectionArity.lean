module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher

/-! # A fixed dispatcher is not a fixed finite set of one-firing clauses
A clause has its own read arity even when it matches at proper parts.
A finite set therefore cannot represent arbitrarily wide independent
object reads *with the same selection in one firing*. Packing a state,
using administrative firings, or hiding the read sequence changes that
comparison. There is no bound of this kind on the stored data accepted
by the dispatcher. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleReflectionArity
open Publication RulePositions RuleDomains RuleData GroundLiveDispatcher RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {O : Type} [DecidableEq O]

def readRule (ps : List Tree) : Clause Unit := ⟨⟨(),⟨[],ps,[],[],[]⟩,[]⟩,[],[],[]⟩
def request (slots : List (Slot O)) : Request O := ⟨⟨[],slots,[]⟩,[],[]⟩

omit [DecidableEq O] in
private theorem matching_self (label : Slot O → Tree) (xs : List (Slot O)) :
    (xs.map label).zipWith (fun p i => (p,label i)) xs = xs.map (fun i => (label i,label i)) := by
  induction xs <;> simp_all

theorem reads_live (m : Policy) (s : State T O) (known : ground.Models (a := ()) (b := ()) () s.knowledge)
    (xs : List (Slot O)) (live : ∀ i ∈ xs, i ∈ (expose m s).present) :
    let view := expose m s; let c := readRule (xs.map view.label)
    ∃ t, issueClause? m none (fun _ => true) s c (request xs) = some t := by
  intro view c
  let f := RuleDispatch.detached c (proposal s c (request xs))
  have shape : GroundRuleAdmission.shape view f = true := by
    simp [GroundRuleAdmission.shape,f,RuleDispatch.detached,RuleDispatch.event,proposal,request,c,readRule,
      Clause.specialize]
  have resource : RootCommit.validate view.present f.selection = true := by
    simpa [RootCommit.validate,f,RuleDispatch.detached,RuleDispatch.event,proposal,request] using live
  have info : f.information ground view = s.knowledge ++ xs.map (fun i => (view.label i,view.label i)) := by
    change s.knowledge.map (fun e => (e.1,e.2)) ++ [] ++ ((xs.map view.label).map (fun p => p)).zipWith
        (fun p i => (p,view.label i)) xs ++ [] = _
    simp [Function.comp_def,matching_self]
  have consistent : Interchange.Ground.consistent (f.information ground view) = true := by
    rw [Interchange.Ground.consistent_exact,info]
    refine ⟨(),(),(Interface.Frames.models_append (X := ground) () _ _).mpr ⟨known,?_⟩⟩
    rintro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; rfl
  have check : allowed m none s c (request xs) = true := by
    change (true && (GroundRuleAdmission.shape view f && RootCommit.validate view.present f.selection &&
      Interchange.Ground.consistent (f.information ground view) && true)) = true
    simp [shape,resource,consistent]
  refine ⟨⟨(),f.information ground view,s.present,s.label⟩,?_⟩
  rw [issueClause?,ite_eq_left check]; rfl

def bound (cs : List (Clause Unit)) := (cs.map (fun c => c.core.body.read.length)).sum
private theorem inside_bound (cs : List (Clause Unit)) {c : Clause Unit} (h : c ∈ cs) : c.core.body.read.length ≤ bound cs := by
  induction cs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · simp [bound]
    · exact (ih hs).trans (Nat.le_add_left _ _)

theorem bounded {m : Policy} {sy : Option SymbolCodec} {can : Write O → Bool} {s t : State T O}
    {cs : List (Clause Unit)} {c : Clause Unit} {r : Request O} (h : c ∈ cs) (done_ : issueClause? m sy can s c r = some t) :
    r.selection.read.length ≤ bound cs := by
  cases ok : allowed m sy s c r with
  | false => simp [issueClause?,ok] at done_
  | true =>
    have adm := ((allowed_exact ..).mp ok).2.2.1
    have same : c.core.body.read.length = r.selection.read.length := adm.1.2.2.2.2.1
    exact same ▸ inside_bound cs h

theorem no_fixed_one_firing (cs : List (Clause Unit)) :
    ∃ (s t : State T Nat) (c : Clause Unit) (r : Request Nat),
      issueClause? top none (fun _ => true) s c r = some t ∧ r.selection.read.Nodup ∧
      ∀ d ∈ cs, ∀ (u v : State T Nat) (q : Request Nat),
        issueClause? top none (fun _ => true) u d q = some v → q.selection.read.length < r.selection.read.length := by
  let n := (bound cs).succ
  let s : State T Nat := ⟨(),[],Finset.range n,fun _ => .leaf []⟩
  let slots : List (Slot Nat) := (List.range n).map (fun i => .site (i,[]))
  have valid : ∀ i ∈ slots, i ∈ (expose top s).present := by
    rintro i h; obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
    exact (site_iff ..).mpr ⟨List.mem_range.mp mem |> Finset.mem_range.mpr,by rfl⟩
  obtain ⟨t,issued⟩ := reads_live top s (by intro _ h; cases h) slots valid
  refine ⟨s,t,_,request slots,issued,List.Nodup.map (fun a b eq => by cases eq; rfl) List.nodup_range,?_⟩
  intro d h u v q ok
  have limit := bounded h ok
  simpa [request,slots,n] using (Nat.lt_succ_of_le limit)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleReflectionArity
