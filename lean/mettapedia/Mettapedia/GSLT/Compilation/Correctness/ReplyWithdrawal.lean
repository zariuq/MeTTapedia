module

public import Mettapedia.GSLT.Compilation.Correctness.RedexSupport
public import Mettapedia.GSLT.Compilation.Correctness.SharedEvidence

/-!
# Withdrawal and necessary reads in a dependent firing

A firing trace records tuple observations. For a fixed reading of the
equations, a replacement provider can replay that witness with the
same ordered reads exactly when each read remains available. Removing
an approval can therefore leave an observation intact.

The constructor test can also prove that a firing must read at least
one of a given set of relations. The proof points to a read in the
trace and to a checked reply that supports it. A negative answer needs
absence from the ambient provider and from the caller's own judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open ReferenceStep (Witness)

variable {s t : Pattern} {l : LanguageDef.Source} {env : Engine.RelationEnv}

namespace RelationReads

/-- Replaying the same witness with the same ordered reads requires
precisely its tuples. The provider may contain unrelated rows, or may
supply an old tuple from a different proof. -/
theorem replay_iff {service : Engine.RelationEnv} {w : Witness} {T : Setoid Pattern}
    {trace : List (RelationReads.EventAt T service l)}
    (ran : Executes T l service s w t trace) (ambient : Engine.RelationEnv) (rows : List Use) :
    (∃ other, Executes T l (extend ambient rows) s w t other ∧ reads other = reads trace) ↔
      ∀ u ∈ reads trace, Available l ambient u ∨ u ∈ rows := by
  constructor
  · rintro ⟨other,run,same⟩ u read
    apply (extend_iff _ _).mp
    exact RelationReads.used run u (same.symm ▸ read)
  · exact fun present => (RelationReads.reuse ran
      (fun u read => (extend_iff _ _).mpr (present u read))).2

/-- Withdraw all approvals with one identity. Replay is lost exactly
when this removes the last support of a read. This interface cannot
distinguish two identities that supply the same tuple. -/
theorem withdraw_iff {Id : Type*} [DecidableEq Id] (supply : Id → Use)
    (ids : List Id) (key : Id) {w : Witness} {T : Setoid Pattern}
    {trace : List (RelationReads.EventAt T (extend env (ids.map supply)) l)}
    (ran : Executes T l (extend env (ids.map supply)) s w t trace) :
    (∃ other, Executes T l (extend env ((ids.filter (· != key)).map supply)) s w t other ∧
        reads other = reads trace) ↔
      (supply key ∈ reads trace →
        Available l env (supply key) ∨ ∃ j ∈ ids, j ≠ key ∧ supply j = supply key) := by
  rw [replay_iff ran]
  constructor
  · intro retained used
    rcases retained _ used with inherited | here
    · exact .inl inherited
    · obtain ⟨j,hj,same⟩ := List.mem_map.mp here
      obtain ⟨seen,distinct⟩ := List.mem_filter.mp hj
      exact .inr ⟨j,seen,bne_iff_ne.mp distinct,same⟩
  · intro retain u used
    rcases (extend_iff _ _).mp (RelationReads.used ran u used) with inherited | here
    · exact .inl inherited
    obtain ⟨j,seen,rfl⟩ := List.mem_map.mp here
    by_cases removed : j = key
    · subst j
      refine (retain used).imp_right ?_
      rintro ⟨k,inside,other,same⟩
      exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨inside,bne_iff_ne.mpr other⟩,same⟩
    · exact .inr (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨seen,bne_iff_ne.mpr removed⟩,rfl⟩)

#print axioms withdraw_iff

end RelationReads

namespace RedexSupport

open RelationReads (Use Available reads extend extend_iff Executes replay_iff)

variable {alphabet names : List String}

private theorem vacant {n : String} :
    EmptyRelation env l n ↔ ∀ u : Use, u.relation = n → ¬ Available l env u := by
  constructor
  · intro empty u same h
    unfold Available at h
    rw [same,empty] at h
    cases h
  · intro missing args
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun result => missing ⟨n,args,result⟩ rfl

/-- A proof that succeeds despite the indicated empty relations in
the ambient provider must actually read one of them from the supply.
A tuple present only in an unused part of the table cannot suffice. -/
theorem required_read {service : Engine.RelationEnv} {w : Witness}
    {trace : List (RelationReads.EventAt ⊥ service l)}
    (has : ConstructorsWithin (· ∈ alphabet) s)
    (rules : l.rewrites.all (impossible alphabet names))
    (empty : ∀ n ∈ names, EmptyRelation env l n)
    (step : Executes ⊥ l service s w t trace) :
    ∃ i : Fin (reads trace).length, ((reads trace).get i).relation ∈ names := by
  by_contra miss
  let dst := extend env (reads trace)
  have shut : ∀ n ∈ names, EmptyRelation dst l n := by
    intro n key
    apply vacant.mpr
    intro u same offered
    rcases (extend_iff _ _).mp offered with old | used
    · exact vacant.mp (empty n key) u same old
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp used
      exact miss ⟨i,same.symm ▸ key⟩
  obtain ⟨other,ran,_⟩ := (replay_iff step env (reads trace)).mpr (fun _ read => .inr read)
  exact no_firing (T := ⊥) (t := t) (fun _ _ h ok => (show _ = _ from h) ▸ ok)
    rules shut has w (RelationReads.executes_iff.mp ⟨other,ran⟩)

#print axioms required_read

section Indexed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open DependentJudgments
open SharedJudgments

variable {files : Files Atom} {r : Reading files} {γ : r.Caller} {a b : Term γ.depth}
  {p : r.ObjectProgram} {q : r.Boundary γ a b} {domain : Objects.Domain} {v : r.Supply γ}

/-- Check the finite constructor resolutions before considering the
possibly infinite family of typed visits. A missing left constructor
or a direct demand is independent of the selected type derivation. -/
def all_sites (p : r.ObjectProgram) (alphabet names : List String) : Bool :=
  let base := r.entry.literals
  p.signature.rewrites.all fun rule =>
    (CollectionViews.choices base (ResolvedCollections.body rule)).all fun cs =>
      match ResolvedCollections.resolve base p.signature rule cs with
      | .error _ => true
      | .ok row => !checkConstructorsIn alphabet row.left || row.premises.any (blocked names)

private theorem retains {r : RewriteRule} {b : Option RuleBindingSpec}
    {goals : List TypedOccurrences.Demand} {n args}
    (len : goals.length = r.premises.length)
    (used : Premise.relationQuery n args ∈ r.premises) :
    Premise.relationQuery n args ∈ ResolvedCollections.expand r b goals := by
  have same : ((r.premises.zipIdx.zip goals).map Prod.fst).map Prod.fst = r.premises := by
    rw [show (r.premises.zipIdx.zip goals).map Prod.fst = r.premises.zipIdx from
      by simp [List.map_fst_zip,len],List.zipIdx_map_fst]
  rw [← same] at used
  obtain ⟨⟨q,i⟩,here,eq⟩ := List.mem_map.mp used
  change q = _ at eq
  subst q
  obtain ⟨⟨⟨e,j⟩,d⟩,found,eq⟩ := List.mem_map.mp here
  cases eq
  exact List.mem_map.mpr ⟨_,found,rfl⟩

theorem visit (ok : all_sites p alphabet names) (v : p.Visit) :
    impossible alphabet names (p.sites.rule v) := by
  have checked := List.all_eq_true.mp ok _ (List.get_mem p.signature.rewrites v.offer.position)
  have row := List.all_eq_true.mp checked _ v.reading.offered
  obtain ⟨raw,selected,_,projected,_⟩ := v.choices
  rw [selected] at row
  have h := ResolvedCollections.projected projected
  change impossible alphabet names v.result.source
  apply Bool.or_eq_true_iff.mpr
  left
  rw [h.shape.2.2.1]
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp row with no | asked
  · exact .inl no
  right
  obtain ⟨arg,inside,blockedHere⟩ := List.any_eq_true.mp asked
  cases arg <;> simp only [blocked,Bool.false_eq_true] at blockedHere
  case relationQuery n args =>
    obtain ⟨b,_,eq⟩ := h.inferred
    rw [eq]
    exact List.any_eq_true.mpr ⟨.relationQuery n args,
      List.mem_filter.mpr ⟨retains h.arity inside,rfl⟩,blockedHere⟩

/-- The test applies to the actual resolved rules in the proof.
A visit can resolve a different constructor than the one suggested by
a first reading of the same source position. The result gives a read
position and a checked reply that can support that read. It does not
choose a unique reply when several justify the same tuple. -/
theorem citation (event : p.Event q env domain v s) :
    ∃ vs : List p.Visit, ∃ d : Witness,
      vs.map ResolvedCollections.Visit.offer = event.data ∧
      d.mapRules (TypedFirings.origin p.sites vs) = event.proof ∧
      (AuthoredStages.RuleObservations.positions d).mapM (fun i => vs[i]?) = some vs ∧
      let l := {p.signature with rewrites := vs.map p.sites.rule}
      ∃ trace : List (RelationReads.EventAt ⊥ (v.provider env) l),
        Executes ⊥ l (v.provider env) s d event.target trace ∧
        ∀ alphabet names, ConstructorsWithin (· ∈ alphabet) s →
          (∀ i ∈ vs, impossible alphabet names (p.sites.rule i)) →
          (∀ n ∈ names, EmptyRelation env p.signature n) →
          ∃ j : Fin (reads trace).length, let u := (reads trace).get j
            u.relation ∈ names ∧ ∃ c ∈ v.answers, c.use = u ∧ ∃ request,
              r.request γ u = some request ∧ r.check request c.proof := by
  obtain ⟨vs,d,origin,same,order,trace,run,justified⟩ :=
    SharedJudgments.Reading.ObjectProgram.Event.citations p q env domain s event
  have ran := (RelationReads.firings_iff _).mp run
  refine ⟨vs,d,origin,same,order,trace,ran,?_⟩
  intro alphabet names has sites empty
  have checked : (vs.map p.sites.rule).all (impossible alphabet names) := by
    apply List.all_eq_true.mpr
    intro row selected
    obtain ⟨visit,seen,rfl⟩ := List.mem_map.mp selected
    exact sites visit seen
  obtain ⟨j,mem⟩ := required_read (env := env)
    (l := {p.signature with rewrites := vs.map p.sites.rule}) has checked (fun n mem => empty n mem) ran
  exact ⟨j,mem,(justified j).resolve_left (vacant.mp (empty _ mem) _ rfl)⟩

/-- A name absent from both routes to a judgment cannot supply a
tuple, regardless of the arguments. A caller may have local hypotheses
even if the language declares no rule with this conclusion. -/
def no_head (r : Reading files) (γ : r.Caller) (name : String) : Bool :=
  let index := r.language.judgments.findIdx (fun d => d.header.name == name)
  γ.assumptions.all (fun c => c.index.val != index) &&
    r.language.instructions.all (fun rule => rule.conclusion.index.val != index)

theorem no_grant {u : Use} (missing : no_head r γ u.relation) : ¬ r.grant γ u := by
  rintro ⟨q,asked,derived⟩
  have excluded :
      (∀ h ∈ q.assumptions, h.index.val ≠ q.goal.index.val) ∧
      ∀ c ∈ r.language.instructions, c.conclusion.index.val ≠ q.goal.index.val := by
    obtain ⟨_,call,seen,rfl⟩ := (Guards.request_iff γ u q).mp asked
    unfold readCall at seen
    dsimp only at seen
    split at seen <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨xs,_,args,_,rfl⟩ := seen
    simpa only [no_head,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] using missing
  cases derived with
  | premise _ bad _ => exact bad
  | hypothesis _ _ _ mem _ => exact excluded.1 _ mem rfl
  | rule i _ _ _ _ _ => exact excluded.2 _ (List.get_mem r.language.instructions i) rfl

#print axioms no_grant

/-- For an unbounded controller, a negative conclusion needs absence
from both the ambient provider and every derivable answer of this
caller. No finite search budget supplies the second premise. -/
theorem no_reply (has : ConstructorsWithin (· ∈ alphabet) s)
    (sites : ∀ i, impossible alphabet names (p.sites.rule i))
    (empty : ∀ n ∈ names, EmptyRelation env p.signature n)
    (closed : ∀ u : Use, u.relation ∈ names → ¬ r.grant γ u)
    (event : p.Event q env domain v s) : False := by
  obtain ⟨vs,_,_,_,_,_,_,required⟩ := citation event
  obtain ⟨j,seen,c,member,same,_⟩ := required alphabet names has (fun i _ => sites i) empty
  exact closed _ seen ((r.granted γ _).mp ⟨c,same,List.all_eq_true.mp v.approved c member⟩)

/-- Exclusion holds for the entire source relation, independently
of the witness enumeration and the proposal used for formation. -/
theorem no_source (has : ConstructorsWithin (· ∈ alphabet) s)
    (checked : all_sites p alphabet names)
    (empty : ∀ n ∈ names, EmptyRelation env p.signature n)
    (closed : ∀ u : Use, u.relation ∈ names → ¬ r.grant γ u)
    (w : Witness) (t : Pattern) (data : List p.Offer) :
    ¬ p.Source q env domain s w t data := by
  intro source
  obtain ⟨_,event,_⟩ :=
    (SharedJudgments.Reading.ObjectProgram.event_iff p q env domain s w t data).mpr source
  exact no_reply has (visit checked) empty closed event

/-- Absence in the ambient provider requires separate evidence.
The other checks use the written language and the current caller. -/
def excludes_object (p : r.ObjectProgram) (γ : r.Caller) (s : Pattern)
    (alphabet names : List String) : Bool :=
  checkConstructorsIn alphabet s && all_sites p alphabet names && names.all (no_head r γ)

theorem excludes_at_every_rank (ok : excludes_object p γ s alphabet names)
    (empty : ∀ n ∈ names, EmptyRelation env p.signature n)
    (q : r.Boundary γ a b) (domain : Objects.Domain) (advice : Objects.Advice) (rank : Nat) :
    p.explore q env domain advice s rank = [] := by
  simp only [excludes_object,Bool.and_eq_true,checkConstructorsIn_eq_true_iff] at ok
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨v,event⟩ _
  exact no_reply ok.1.1 (visit ok.1.2) empty
    (fun _ mem => no_grant (List.all_eq_true.mp ok.2 _ mem)) event

#print axioms excludes_at_every_rank
#print axioms no_source
#print axioms citation
#print axioms no_reply

end Indexed

namespace Examples

open ReferenceStep

def readyUse : Use := ⟨"Ready",[],[]⟩
def noise : Use := ⟨"Other",[],[]⟩
def acceptProof : Witness := .rule 1 [] [.base []]

/-- The selected answer survives deleting one of two equal tuples.
A different tuple in the table cannot stand in for the last copy. -/
theorem approvals :
    checkStep (extend .empty [noise,readyUse,readyUse]) language (delay zero) acceptProof = some done ∧
    checkStep (extend .empty [noise,readyUse]) language (delay zero) acceptProof = some done ∧
    checkStep (extend .empty [noise]) language (delay zero) acceptProof = none := by
  decide +kernel

/-- At least one real execution exists. Every trace of the step
reads the required tuple, even if its table contains irrelevant data. -/
theorem needs_ready :
    let run := Executes ⊥ language (extend .empty [noise,readyUse]) (delay zero) acceptProof done
    (∃ trace, run trace) ∧ ∀ trace, run trace → readyUse ∈ reads trace := by
  intro run
  constructor
  · apply RelationReads.executes_iff.mpr
    exact stepValid_equational_of_presentation _ _
      ((checkStep_eq_some_iff ..).mp approvals.2.1)
  · intro trace ran
    have empty : ∀ n ∈ ["Ready"], EmptyRelation .empty language n := by
      intro n h args
      obtain rfl := List.mem_singleton.mp h
      cases args <;> rfl
    obtain ⟨i,needed⟩ := required_read (alphabet := alphabet)
      ((checkConstructorsIn_eq_true_iff ..).mp (by decide +kernel))
      (by decide +kernel) empty ran
    let u := (reads trace).get i
    have actual : u ∈ reads trace := List.get_mem ..
    have same : u.relation = "Ready" := List.mem_singleton.mp needed
    have supplied := (extend_iff _ _).mp (RelationReads.used ran u actual)
    have mem := supplied.resolve_left (vacant.mp (empty "Ready" (by simp)) u same)
    rcases List.mem_cons.mp mem with unrelated | here
    · rw [unrelated] at same
      exact ((by decide +kernel : noise.relation ≠ "Ready") same).elim
    · rw [List.mem_singleton.mp here] at actual
      exact actual

/-- When identity is a column, a new approval for the same item
supports its own read and cannot restore a read of the old one. -/
def namedUse (id : Pattern) : Use := ⟨"Approved",[zero,.fvar "id"],[zero,id]⟩

def namedLanguage : LanguageDef.Source := {language with
  terms := constant "First" :: constant "Second" :: language.terms
  rewrites := [{action with
    typeContext := [("id",.base "Term")]
    premises := [.relationQuery "Approved" [zero,.fvar "id"]]}]}

theorem reinstallation {old newId : Pattern} (different : old ≠ newId) :
    Available namedLanguage (extend .empty [namedUse old,namedUse newId]) (namedUse old) ∧
    ¬ Available namedLanguage (extend .empty [namedUse newId]) (namedUse old) ∧
    Available namedLanguage (extend .empty [namedUse newId]) (namedUse newId) := by
  refine ⟨(extend_iff ..).mpr (.inr (.head _)),?_,(extend_iff ..).mpr (.inr (.head _))⟩
  intro h
  rcases (extend_iff ..).mp h with oldUse | fresh
  · cases oldUse
  · have eq := congrArg Use.result (List.mem_singleton.mp fresh)
    exact different (List.cons.inj (List.cons.inj eq).2).1

theorem named_proofs :
    let first := Pattern.apply "First" []
    let second := Pattern.apply "Second" []
    let receipt id := Witness.rule 0 [] [.base [("id",id)]]
    let ask id rows := checkStep (extend .empty rows) namedLanguage (delay zero) (receipt id)
    namedLanguage.validate = [] ∧ ask first [namedUse first,namedUse second] = some done ∧
    ask first [namedUse second] = none ∧ ask second [namedUse second] = some done := by
  decide +kernel

#print axioms reinstallation
#print axioms named_proofs
#print axioms approvals
#print axioms needs_ready

end Examples
end RedexSupport

end Mettapedia.GSLT.Compilation.Correctness
