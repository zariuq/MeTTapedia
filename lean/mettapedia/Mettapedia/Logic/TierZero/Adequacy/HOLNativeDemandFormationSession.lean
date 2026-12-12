module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationTypes
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness

/-! # Source formation discharges graph validation for every HOL primitive

Each public proof step obtains typed binder demands from the independently
accepted source event. The receiving signature checks each newly encountered
operator arity and constant type instance under its own declaration policy.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic.DerivationGraph
open HOLNativeTermGraph HOLNativeCompleteness HOLNativeInference

def mapsTerms : Primitive → Bool
  | .inst _ | .instType _ => true
  | _ => false

private theorem quietCoverage (g : Graph) (i : Id) : Covered g g i := fun _ lo hi => (not_lt_of_ge lo hi).elim

private theorem simple_covered (simple : HOLNativePreservation.Simple op) (direct : mapsTerms op = false)
    (ok : fireWith graphBinding gs g op ps = some (h,p)) : Covered g h p.conclusion := by
  cases op with
  | mkComb | abs | inst | instType => contradiction
  | refl i =>
    cases ps <;> try contradiction
    obtain ⟨⟨_,_⟩,built,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj rest; exact eq_covered built
  | assume i =>
    cases ps <;> try contradiction
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj rest; exact quietCoverage _ _
  | «axiom» i =>
    cases ps <;> try contradiction
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj rest; exact quietCoverage _ _
  | beta i =>
    cases ps <;> try contradiction
    obtain ⟨⟨_,_,_⟩,got,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp got
    cases Option.some.inj eq
    obtain ⟨⟨_,_⟩,built,ret⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj ret; exact eq_covered built
  | trans | eqMp | deductAntisym =>
    cases ps <;> try contradiction
    rename_i l rest
    cases rest <;> try contradiction
    rename_i r more
    cases more <;> try contradiction
    first
      | obtain ⟨⟨_,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨_,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨⟨_,_⟩,built,ret⟩ := Option.bind_eq_some_iff.mp tail
        cases Option.some.inj ret; exact eq_covered built
      | obtain ⟨⟨_,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp tail
        cases Option.some.inj ret; exact quietCoverage _ _
      | obtain ⟨⟨_,_⟩,built,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj ret; exact eq_covered built

private theorem app_checked (initial : checkTerms g = some summaries) (roles : Roles v g)
    (x : Resident v g i a) (y : Resident v g j b) (source : CanonicalTerm.ApplicationSemantics a b result) :
    ∃ h k out, mkApp g i j = some (h,k) ∧ checkTerms h = some out ∧ Nonempty (Resident v h k result) := by
  obtain ⟨h,k,run,good,_,⟨res⟩⟩ := app_complete (checked_healthy initial).1 roles x y source
  obtain ⟨out,checked⟩ := suffix_checked initial (intern_mkApp run) good (fun j lo hi =>
    ((app_covered run).1 j lo hi).in_scope (scope_of_source res.source))
  exact ⟨h,k,out,run,checked,⟨res⟩⟩

private theorem comb_stages {p q : Parts} {ms : Array Sequent} (initial : checkTerms g = some rows)
    (roles : Roles v g) (f : Exact v g ms p a) (x : Exact v g ms q b)
    (source : checkApp a b = some c) (allowed : Array Id)
    (ran : fireWith graphBinding allowed g .mkComb [p,q] = some (result,parts)) :
    (checkTerms result).isSome = true ∧ ∀ k, Stage g .mkComb [p,q] k → (checkTerms k).isSome = true := by
  obtain ⟨_,_,_,_,_,_,_,fg,xy,appL,appR,eq,_⟩ := (checkApp_eq_some_iff ..).mp source
  obtain ⟨fr⟩ := f.conclusion; obtain ⟨xr⟩ := x.conclusion
  obtain ⟨_,_,des,⟨left⟩,⟨right⟩⟩ := dest_complete (checked_healthy initial).1 roles fr
    ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr fg)
  obtain ⟨_,_,des',⟨arg⟩,⟨arg'⟩⟩ := dest_complete (checked_healthy initial).1 roles xr
    ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr xy)
  obtain ⟨g1,_,s1,rl,cl,⟨lres⟩⟩ := app_checked initial roles left arg appL
  have e1 := (intern_mkApp rl).grows
  obtain ⟨g2,_,s2,rr,cr,⟨rres⟩⟩ := app_checked cl (roles.later e1) (right.later e1) (arg'.later e1) appR
  have e2 := (intern_mkApp rr).grows
  obtain ⟨h,k,out,build,checked,_⟩ := equality_checked cr (roles.later (e1.trans e2)) (lres.later e2) rres eq.1
  have same : (h,binaryParts p q k) = (result,parts) := by simpa [fireWith,des,des',rl,rr,build] using ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  refine ⟨by simp [checked],?_⟩
  intro k stage
  cases stage with
  | start => simp [initial]
  | applications fn arg lhs rhs =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (des.symm.trans fn))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (des'.symm.trans arg))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rl.symm.trans lhs))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rr.symm.trans rhs))
    simp [cr]

private theorem raw_stages {ps : List Parts} {policy : AxiomPolicy} [DecidablePred policy]
    (initial : checkTerms g = some rows) (roles : Roles v g) (plan : Prepared v g ms gs op src)
    (parents : List.Forall₂ (Exact v g ms) ps src.premises) (source : src.check policy = some c)
    (h : Healthy out) (rep : Exact v out ms q c) (raw : fireWith graphBinding gs g op ps = some (out,q))
    :
    (checkTerms out).isSome = true ∧ ∀ k, Stage g op ps k → (checkTerms k).isSome = true := by
  by_cases simple : HOLNativePreservation.Simple op
  · refine ⟨?_,fun k stage => by rw [HOLNativePreservation.simpleStage simple stage,initial]; rfl⟩
    cases useMap : mapsTerms op with
    | true =>
      cases plan <;> try contradiction
      case inst maps =>
        cases parents with | cons exactParent tl =>
          cases tl
          exact ordinary_checked initial maps exactParent h raw
      case instType maps =>
        cases parents with | cons exactParent tl =>
          cases tl
          exact type_checked initial maps exactParent h raw
    | false =>
      obtain ⟨t⟩ := rep.conclusion
      obtain ⟨done,checked⟩ := suffix_checked initial (HOLNativePreservation.fire_interns raw) h
        (fun i lo hi => (simple_covered simple useMap raw i lo hi).in_scope (scope_of_source t.source))
      simp [checked]
  · cases plan <;> try exact False.elim (simple trivial)
    case abs dom =>
      cases parents with | cons exactParent tl =>
        cases tl
        obtain ⟨h,_,ss,fired,check,_,all⟩ := abs_stages initial roles dom exactParent source gs
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (fired.symm.trans raw))
        exact ⟨by simp [check],all⟩
    case mkComb =>
      cases parents with | cons f tail =>
        cases tail with | cons x tail =>
          cases tail
          exact comb_stages initial roles f x source _ raw

/-- The receiving signature's only trace obligation concerns the actual new
declarations and constant type instances. No syntax-bank acceptance or native
success is required as an input to this authority predicate. -/
def RegisteredHistory (w : HOLNativeHosted.World) : State → List Instruction → Prop
  | _, [] => True
  | s,c::cs => ∀ ps g p, c.parents.mapM (view s) = some ps →
      fireWith graphBinding w.grants s.graph c.rule ps = some (g,p) →
      HOLNativeSessionCompleteness.NewRows w.registry s.graph g ∧
        RegisteredHistory w (publish s g p c) cs

private theorem checked_keys (ok : checkTerms g = some rows) : checkTypeKeys g = true := by
  obtain ⟨_,k,_⟩ := Option.bind_eq_some_iff.mp ok
  exact (Bool.and_eq_true_iff.mp (SummaryChecker.guard_true k)).1

/-- Recover all internal checkpoints from source receipts and a reduced
authority trace. Every completed step forwards its actual checked rows. -/
theorem source_admissions {s : State} {w : HOLNativeHosted.World} {ms : Array Sequent} {policy : AxiomPolicy}
    [DecidablePred policy] (initial : checkTerms s.graph = some summaries)
    (roles : Roles v s.graph) (prefixRows : Aligned v ms s sourceBank)
    (link : List.Forall₂ (RowLink v s.graph ms w.grants) codes receipts)
    (source : replayFrom (ruleWitness policy) sourceBank receipts = some final)
    (permitted : RegisteredHistory w s codes) : HOLNativeSessionCompleteness.Admissions w s codes := by
  induction receipts generalizing s sourceBank codes summaries with
  | nil => cases link; trivial
  | cons r rs ih =>
    cases link with | @cons c _ cs _ link remaining =>
      obtain ⟨next,run,remainingSource⟩ := Option.bind_eq_some_iff.mp source
      obtain ⟨parents,accept,rfl⟩ := (ProofSystem.node_replay_iff policy sourceBank next r).mp run
      obtain ⟨ps,selected,matched⟩ := lookup_exact prefixRows parents
      have actual : c.parents.mapM (view s) = some ps := link.parents ▸ selected
      obtain ⟨g,p,fired,health,e,meaning⟩ := event_complete (checked_healthy initial).1 (checked_keys initial)
        roles link.operation matched accept
      obtain ⟨legal,more⟩ := permitted ps g p actual fired
      obtain ⟨last,safe⟩ := raw_stages initial roles link.operation matched accept health meaning fired
      obtain ⟨ss,checked⟩ := Option.isSome_iff_exists.mp last
      have linked : List.Forall₂ (RowLink v (publish s g p c).graph ms w.grants) cs rs := remaining.imp
        (fun _ _ row => ⟨row.operation.later e (prepared_named_stable link.operation fired),row.parents,row.origin⟩)
      have rest := ih checked (roles.later e) (prefixRows.publish e meaning c) linked remainingSource more
      intro qs h q get run
      cases Option.some.inj (get.symm.trans actual)
      cases Option.some.inj (run.symm.trans fired)
      exact ⟨⟨last,safe,legal⟩,rest⟩

theorem public_history {s : HOLNativeSession.Session w} {ms : Array Sequent} {policy : AxiomPolicy}
    [DecidablePred policy] (extent : ms.size ≤ w.grants.size)
    (roles : Roles v s.store.graph) (prefixRows : Aligned v ms s.store initial)
    (link : List.Forall₂ (RowLink v s.store.graph ms w.grants) codes receipts)
    (source : replayFrom (ruleWitness policy) initial receipts = some final)
    (permitted : RegisteredHistory w s.store codes) :
    ∃ out, codes.foldlM HOLNativeSession.Session.issue s = some out ∧ Aligned v ms out.store final ∧
      identityOf out.store = identityOf s.store ++ codes ∧ out.frames = s.frames :=
  HOLNativeSessionCompleteness.source_history extent roles prefixRows link source
    (source_admissions s.machine.cache.checked roles prefixRows link source permitted)

/-- The receiving DAG, indexed flat and cited-frame programs return one
actual session. The source supplies all binder formation, including both substitution rules.
The cold inspector's matching result follows from this public success. -/
theorem public_triangle {s : HOLNativeSession.Session w} {ms : Array Sequent} {policy : AxiomPolicy}
    [DecidablePred policy] (extent : ms.size ≤ w.grants.size) (empty : s.frames = [])
    (roles : Roles v s.store.graph) (prefixRows : Aligned v ms s.store initial)
    (link : List.Forall₂ (RowLink v s.store.graph ms w.grants) codes receipts)
    (source : replayFrom (ruleWitness policy) initial receipts = some final)
    (permitted : RegisteredHistory w s.store codes) (flat : Linked keys fs codes) :
    ∃ out, codes.foldlM HOLNativeSession.Session.issue s = some out ∧
      fs.foldlM (fun t r => HOLNativeSession.Session.flat t keys r) s = some out ∧
      HOLNativeSession.frameRun s (codes.flatMap frameBlock) = some out ∧
      HOLNativeSessionCompleteness.coldAudit w s.store codes = some out.store ∧
      Aligned v ms out.store final ∧ identityOf out.store = identityOf s.store ++ codes ∧ out.frames = [] := by
  obtain ⟨mid,issued,_⟩ := public_history extent roles prefixRows link source permitted
  have cold := HOLNativeSessionCompleteness.public_audited issued
  obtain ⟨out,dag,fl,fr,same,aligned,ids,stack⟩ :=
    HOLNativeSessionCompleteness.source_triangle extent empty roles prefixRows link source cold flat
  exact ⟨out,dag,fl,fr,same ▸ cold,aligned,ids,stack⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
