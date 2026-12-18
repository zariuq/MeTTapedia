module

public import Mettapedia.GSLT.Compilation.Correctness.SharedObjectRules
public import Mettapedia.GSLT.Compilation.Correctness.ObjectScopes

/-!
# A dependent object step from one application of a source theory

Object checking refines the formation predicate of the ordinary
scoped machine. This applies at every call, including an intermediate
request that is absent from both outside endpoints. Within a collection,
each member uses the context of its capture.

Both endpoints carry their full dependent typing evidence. Each predicate
reply carries a proof at precisely the caller's hypotheses. The ordered
list of selected formations records which reading was used at each
rule occurrence, independently of any reading at a sibling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DependentJudgments
open ModuleGrammar (Files Reader)
open TypedFirings (compile Fires visits)

variable {files : Files Atom} (r : Reading files)
  (γ : r.Caller) (a b : Term γ.depth)

structure Boundary where
  context : List TypeExpr
  input : TypeExpr
  output : TypeExpr
  given : Objects.parameters r.language.entry γ.context = some context
  source : Objects.shape r.language.entry a = some input
  target : Objects.shape r.language.entry b = some output

def boundary : Option (r.Boundary γ a b) :=
  match h : Objects.parameters r.language.entry γ.context,
        i : Objects.shape r.language.entry a, j : Objects.shape r.language.entry b with
  | some ts, some x, some y => some ⟨ts,x,y,h,i,j⟩
  | _,_,_ => none

theorem boundary_read (q : r.Boundary γ a b) : r.boundary γ a b = some q := by
  obtain ⟨ts,x,y,h,i,j⟩ := q
  unfold boundary
  split
  · rename_i u v w first second third
    cases Option.some.inj (h.symm.trans first)
    cases Option.some.inj (i.symm.trans second)
    cases Option.some.inj (j.symm.trans third)
    rfl
  · grind

structure Supply where
  context : r.ScopeEvidence γ
  accepted : r.submitted γ context
  answers : List r.Reply
  approved : answers.all (r.approved γ)

def submit (e : r.ScopeEvidence γ) (ps : List r.Reply) : Option (r.Supply γ) :=
  if h : r.submitted γ e ∧ ps.all (r.approved γ) then some ⟨e,h.1,ps,h.2⟩ else none

variable {r γ a b}

theorem Supply.ready (v : r.Supply γ) : r.Ready γ :=
  (r.submitted_iff γ).mp ⟨v.context,v.accepted⟩

def Supply.provider (v : r.Supply γ) (env : Engine.RelationEnv) :=
  RelationReads.extend env (v.answers.map (·.use))

theorem Supply.supplied (v : r.Supply γ) (env : Engine.RelationEnv) :
    r.submit γ v.context v.answers = some v ∧
      r.issue γ env v.context v.answers = some (v.provider env) := by
  simp [submit,issue,provider,v.accepted,v.approved]

namespace ObjectProgram

variable (p : r.ObjectProgram) (q : r.Boundary γ a b) (env : Engine.RelationEnv)
  (domain : Objects.Domain) (v : r.Supply γ)

abbrev Object (s : Pattern) (u : Term γ.depth) :=
  Objects.Formed r.language.entry γ.context s u

abbrev Traces (s : Pattern) (w : Witness) (t : Pattern) :=
  TypedOccurrences.WithTyping.Trace (v.provider env) p.signature p.sites
    (Objects.typing r.language.entry γ.context domain p.signature)
    q.context.reverse q.input q.output s w t

def Executed (s : Pattern) (w : Witness) (t : Pattern) (data : List p.Offer) :=
  ∃ vs : List p.Visit,
    Fires (compile (v.provider env) p.sites)
      (Objects.typing r.language.entry γ.context domain p.signature)
      q.context.reverse q.input q.output s w t vs ∧
    vs.map ResolvedCollections.Visit.offer = data

theorem exact_steps (s : Pattern) (w : Witness) (t : Pattern) (data : List p.Offer) :
    p.Executed q env domain v s w t data ↔
      ∃ tr : p.Traces q env domain v s w t, (visits tr).map ResolvedCollections.Visit.offer = data := by
  constructor
  · rintro ⟨_,ran,where_⟩
    obtain ⟨tr,rfl⟩ := TypedFirings.exact_trace.mp ran
    exact ⟨tr,where_⟩
  · rintro ⟨tr,h⟩
    exact ⟨_,TypedFirings.issue tr,h⟩

structure Event (s : Pattern) where
  input : Object (γ := γ) s a
  proof : Witness
  target : Pattern
  output : Object (γ := γ) target b
  data : List p.Offer
  checked : p.Executed q env domain v s proof target data

variable {s : Pattern} (h : Objects.Advice)

/-- Checking a proposed witness reads the exact offered list, even
for two different readings at the same ordinal. -/
def check (x : Object (γ := γ) s a) {t : Pattern} (y : Object (γ := γ) t b)
    (w : Witness) (data : List p.Offer) (level : Nat) :
    Option (p.Event q env domain v s) :=
  let test := ResolvedCollections.verify r.entry.literals p.reading (v.provider env)
    (Objects.inspect r.language.entry γ.context domain p.signature h)
    q.context.reverse q.input q.output s w t data
  if seen : test.run level then
    some ⟨x,w,t,y,data,(ResolvedCollections.verify_iff _ _ _ _ _ _ _ _ _ _ _).mp ⟨level,seen⟩⟩
  else none

theorem Event.accepted (event : p.Event q env domain v s) :
    ∃ k, p.check q env domain v h event.input event.output event.proof event.data k = some event := by
  obtain ⟨x,w,t,y,data,ok⟩ := event
  obtain ⟨k,seen⟩ := (ResolvedCollections.verify_iff r.entry.literals p.reading (v.provider env)
    (Objects.inspect r.language.entry γ.context domain p.signature h)
    q.context.reverse q.input q.output s w t data).mpr ok
  exact ⟨k,by simp only [check,dite_eq_left seen]⟩


def answers (s : Pattern) (n : Nat) :=
  ResolvedCollections.answers r.entry.literals p.reading (v.provider env)
    (Objects.inspect r.language.entry γ.context domain p.signature h)
    q.context.reverse q.input q.output s n

theorem answered {n w t data} (seen : (w,t,data) ∈ p.answers q env domain v h s n) :
    p.Executed q env domain v s w t data :=
  (p.exact_steps ..).mpr (ResolvedCollections.sound _ _ _ _ _ _ _ _ _ _ seen)

/-- The machine synthesizes the resulting term. Its actual type is
checked before it is returned at the requested dependent boundary. -/
def moves (x : Object (γ := γ) s a) (give : Objects.Proposal) (n : Nat) :
    List (p.Event q env domain v s) :=
  (p.answers q env domain v h s n).attach.filterMap fun item =>
    let y := Objects.admitWith r.language.entry γ.context item.val.2.1 b give
    y.map fun z => ⟨x,item.val.1,item.val.2.1,z,item.val.2.2,
      p.answered q env domain v h item.property⟩

/-- At each input and chosen proof supply the very same event appears
at a finite rank, including its endpoint receipt and all local choices. -/
theorem Event.seen (event : p.Event q env domain v s) :
    ∃ k n, ∀ m ≥ n, event ∈ p.moves q env domain v h event.input
      (fun checks => (Listing.receipts checks).atRank k) m := by
  obtain ⟨x,w,t,y,data,ok⟩ := event
  obtain ⟨tr,rfl⟩ := (p.exact_steps ..).mp ok
  obtain ⟨n,found⟩ := ResolvedCollections.complete r.entry.literals p.reading (v.provider env)
    (Objects.inspect r.language.entry γ.context domain p.signature h)
    q.context.reverse q.input q.output s w t tr
  obtain ⟨k,admitted⟩ := Objects.eventually _ _ _ _ y
  refine ⟨k,n,fun m le => ?_⟩
  let row : {z // z ∈ p.answers q env domain v h s m} := ⟨_,found m le⟩
  exact List.mem_filterMap.mpr ⟨row,List.mem_attach _ _,Option.map_eq_some_iff.mpr ⟨y,admitted,rfl⟩⟩

theorem Event.replayed (event : p.Event q env domain v s) :
    ∃ vs : List p.Visit, ∃ d : Witness,
      vs.map ResolvedCollections.Visit.offer = event.data ∧
      let l := {p.signature with rewrites := vs.map p.sites.rule}
      checkStep (v.provider env) l s d = some event.target ∧
      d.mapRules (TypedFirings.origin p.sites vs) = event.proof ∧
      (AuthoredStages.RuleObservations.positions d).mapM (fun i => vs[i]?) = some vs := by
  obtain ⟨vs,ran,recorded⟩ := event.checked
  obtain ⟨d,seen,fromSource,order⟩ := ran.replays
  exact ⟨vs,d,recorded,seen,fromSource,order⟩

#print axioms exact_steps
#print axioms Event.accepted
#print axioms Event.seen
#print axioms Event.replayed

end ObjectProgram

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading
