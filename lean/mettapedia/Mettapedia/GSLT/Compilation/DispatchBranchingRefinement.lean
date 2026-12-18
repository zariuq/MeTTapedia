module

public import Mettapedia.GSLT.Compilation.DispatchRunRefinement
public import Mettapedia.GSLT.Compilation.DispatchMustResolution

/-! # Dispatch with several legal guard or trial replies

For each visited arm the guest supplies its complete ordered list of first
replies. Each of these prescribes a next control point. The emitted machine
is checked up to that boundary, including every child of every internal
choice. The source and target checks compose across arms. Terminality and
the published store are tested at each reached leaf.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open DerivedEvaluator (Output)
open AuthoredDispatchMachine (Derived)
open DispatchSourceResolution (Result Resolves MustResolve)
open DispatchRunRefinement (Budget checkpoint publish visible guest)
open DeterministicSegments (successors successors_exact stopped stopped_sound firstReply)
open FiniteServiceReplies (collect answers_exact block block_path)
open PrefixVerdicts (Verdict)
open InevitableObservation (Inevitable)

structure Reading where
  out : Output
  dispatch : Derived
  env : RelationEnv
  budget : Budget

def Reading.source (c : Reading) := guest c.dispatch c.env
abbrev Reading.next (c : Reading) := successors c.env c.out.entry.language.eraseBinderMetadata c.budget.premiseDepth
private abbrev Reading.reaches (c : Reading) := Relation.ReflTransGen (Step c.env c.out.entry.language.eraseBinderMetadata)

def finish (c : Reading) (r : Result) : Option (List Result) :=
  if stopped c.next (publish c.out c.dispatch r) then some [r] else none

def branch {A : Type} (c : Reading) (start : Pattern) (alts : List A) (port : A → Pattern)
    (child : A → Option (List Result)) : Option (List Result) :=
  if block c.next (visible c.out c.dispatch) c.budget.machineSteps start (alts.map port) then
    (alts.mapM child).map List.flatten
  else none

def replies {A : Type} (c : Reading) (read : Pattern → Option A) (x : Pattern) : Option (List A) :=
  collect (successors c.env c.source.language c.budget.premiseDepth) read (fun _ => true) c.budget.serviceSteps x

def trialPort (c : Reading) (i : Nat) (arm : String) (w : Pattern) : Option Pattern × Pattern → Pattern
  | (none,v) => checkpoint c.out c.dispatch (.scan (i+1) (c.source.mode.isolation.afterFailure w v))
  | (some a,v) => publish c.out c.dispatch (.commit arm a,c.source.mode.afterSuccess w v)

def guardPort (c : Reading) (i : Nat) (arm : String) (w : Pattern) : Verdict → Pattern
  | .yes => checkpoint c.out c.dispatch (.trial i arm w)
  | .no => checkpoint c.out c.dispatch (.scan (i+1) w)
  | .pending => publish c.out c.dispatch (.pending arm,w)

def tryArm (c : Reading) (i : Nat) (arm : String) (w : Pattern) (nextArm : Pattern → Option (List Result)) :=
  (replies c c.source.trialReply (c.source.trialTerm arm w)).bind fun results =>
    branch c (checkpoint c.out c.dispatch (.trial i arm w)) results (trialPort c i arm w) fun
      | (none,v) => nextArm (c.source.mode.isolation.afterFailure w v)
      | (some a,v) => finish c (.commit arm a,c.source.mode.afterSuccess w v)

def inspect (c : Reading) : List String → Nat → Pattern → Option (List Result)
  | [],i,w =>
    let r : Result := (.exhausted,w)
    branch c (checkpoint c.out c.dispatch (.scan i w)) [r] (publish c.out c.dispatch) (finish c)
  | arm::rest,i,w =>
    (replies c c.source.guardReply (c.source.guardTerm arm w)).bind fun verdicts =>
      branch c (checkpoint c.out c.dispatch (.scan i w)) verdicts (guardPort c i arm w) fun
        | .pending => finish c (.pending arm,w)
        | .no => inspect c rest (i+1) w
        | .yes => tryArm c i arm w (inspect c rest (i+1))

def publication (c : Reading) (accept : Result → Prop) (x : Pattern) : Prop :=
  ∃ r, x = publish c.out c.dispatch r ∧ accept r

private structure Exact (c : Reading) (start : Pattern) (source : Result → Prop)
    (must : (Result → Prop) → Prop) (answers : List Result) : Prop where
  guest : ∀ a, source a ↔ a ∈ answers
  physical : ∀ a, c.reaches start (publish c.out c.dispatch a) ↔ a ∈ answers
  allGuest : ∀ accept, must accept ↔ ∀ r ∈ answers, accept r
  allPhysical : ∀ accept, Inevitable (Step c.env c.out.entry.language.eraseBinderMetadata) (publication c accept) start ↔
    ∀ r ∈ answers, accept r

private theorem Exact.congr {c : Reading} {start : Pattern} {s t : Result → Prop} {u v : (Result → Prop) → Prop}
    {as : List Result} (h : Exact c start s u as) (eq : ∀ a, t a ↔ s a) (univ : ∀ p, v p ↔ u p) :
    Exact c start t v as :=
  ⟨fun a => (eq a).trans (h.guest a),h.physical,fun p => (univ p).trans (h.allGuest p),h.allPhysical⟩

private theorem finish_exact (c : Reading) (r : Result) {as : List Result} (ok : finish c r = some as) :
    Exact c (publish c.out c.dispatch r) (· = r) (fun accept => accept r) as := by
  unfold finish at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    have closed := stopped_sound (fun _ _ found => successors_exact found) h
    refine ⟨fun _ => List.mem_singleton.symm,fun a => ?_,fun _ => by simp,fun accept => ?_⟩
    · rw [List.mem_singleton]
      constructor
      · intro path
        rcases path.cases_head with eq | ⟨z,move,_⟩
        · exact (DispatchRunRefinement.publish_injective _ _ eq).symm
        · exact (closed z move).elim
      · rintro rfl; exact .refl
    · simp only [List.mem_singleton,forall_eq]
      constructor
      · intro must
        cases must with
        | hit h =>
          obtain ⟨a,same,good⟩ := h
          exact (DispatchRunRefinement.publish_injective _ _ same) ▸ good
        | progress enabled _ => obtain ⟨x,move⟩ := enabled; exact (closed x move).elim
      · intro good
        exact .hit ⟨r,rfl,good⟩
  · contradiction

private theorem branch_exact {A : Type} (c : Reading) (start : Pattern) (alts : List A) (port : A → Pattern)
    (child : A → Option (List Result)) (meaning : A → Result → Prop)
    (must : A → (Result → Prop) → Prop) {as : List Result}
    (ok : branch c start alts port child = some as)
    (localSpec : ∀ a ∈ alts, ∀ rs, child a = some rs → Exact c (port a) (meaning a) (must a) rs) :
    Exact c start (fun r => ∃ a ∈ alts, meaning a r) (fun p => ∀ a ∈ alts, must a p) as := by
  unfold branch at ok
  split at ok
  · rename_i closed
    obtain ⟨lists,done,rfl⟩ := Option.map_eq_some_iff.mp ok
    have paired := FiniteServiceReplies.mapM_related _ _ done
    have allFlatten (pred : A → Prop) (accept : Result → Prop)
        (eq : ∀ a ∈ alts, ∀ rs, child a = some rs → (pred a ↔ ∀ y ∈ rs, accept y)) :
        (∀ a ∈ alts, pred a) ↔ ∀ r ∈ lists.flatten, accept r := by
      constructor
      · intro all y mem
        obtain ⟨rs,where_,inside⟩ := List.mem_flatten.mp mem
        obtain ⟨a,member,h⟩ := FiniteServiceReplies.related_right paired where_
        exact (eq a member rs h).mp (all a member) y inside
      · intro all a member
        obtain ⟨rs,where_,h⟩ := FiniteServiceReplies.related_left paired member
        exact (eq a member rs h).mpr (fun y inside => all y (List.mem_flatten.mpr ⟨rs,where_,inside⟩))
    refine ⟨fun r => ?_,fun r => ?_,fun accept => ?_,fun accept => ?_⟩
    · rw [List.mem_flatten]
      constructor
      · rintro ⟨a,inside,denotes⟩
        obtain ⟨rs,mem,value⟩ := FiniteServiceReplies.related_left paired inside
        exact ⟨rs,mem,((localSpec a inside rs value).guest r).mp denotes⟩
      · rintro ⟨rs,mem,hit⟩
        obtain ⟨a,inside,value⟩ := FiniteServiceReplies.related_right paired mem
        exact ⟨a,inside,((localSpec a inside rs value).guest r).mpr hit⟩
    · refine (block_path (step := Step c.env c.out.entry.language.eraseBinderMetadata)
          (fun _ _ h => successors_exact h) _ closed (DispatchRunRefinement.visible_publish c.out c.dispatch r)).trans ?_
      rw [List.mem_flatten]
      constructor
      · rintro ⟨p,member,path⟩
        obtain ⟨a,inside,rfl⟩ := List.mem_map.mp member
        obtain ⟨rs,mem,value⟩ := FiniteServiceReplies.related_left paired inside
        exact ⟨rs,mem,((localSpec a inside rs value).physical r).mp path⟩
      · rintro ⟨rs,mem,hit⟩
        obtain ⟨a,inside,value⟩ := FiniteServiceReplies.related_right paired mem
        exact ⟨_,List.mem_map_of_mem inside,((localSpec a inside rs value).physical r).mpr hit⟩
    · exact allFlatten (fun a => must a accept) accept (fun a h rs ok => (localSpec a h rs ok).allGuest accept)
    · have vis (x : Pattern) (hit : publication c accept x) : visible c.out c.dispatch x = true := by
        obtain ⟨_,rfl,_⟩ := hit
        exact DispatchRunRefinement.visible_publish .. 
      rw [FiniteServiceReplies.block_must (step := Step c.env c.out.entry.language.eraseBinderMetadata)
          (fun _ _ h => successors_exact h) _ closed _ vis]
      simp only [List.forall_mem_map]
      exact allFlatten (fun a => _) accept (fun a h rs ok => (localSpec a h rs ok).allPhysical accept)
  · contradiction

private def trialMeaning (c : Reading) (arm : String) (rest : List String) (w : Pattern) :
    (Option Pattern × Pattern) → Result → Prop
  | (none,v),r => Resolves c.source rest (c.source.mode.isolation.afterFailure w v) r
  | (some a,v),r => r = (.commit arm a,c.source.mode.afterSuccess w v)

private def guardMeaning (c : Reading) (arm : String) (rest : List String) (w : Pattern) : Verdict → Result → Prop
  | .pending,r => r = (.pending arm,w)
  | .no,r => Resolves c.source rest w r
  | .yes,r => ∃ reply, firstReply (Step c.env c.source.language) c.source.trialReply (c.source.trialTerm arm w) reply ∧
                         trialMeaning c arm rest w reply r

private def trialMust (c : Reading) (arm : String) (rest : List String) (w : Pattern) :
    (Option Pattern × Pattern) → (Result → Prop) → Prop
  | (none,v),p => MustResolve c.source rest (c.source.mode.isolation.afterFailure w v) p
  | (some a,v),p => p (.commit arm a,c.source.mode.afterSuccess w v)

private def guardMust (c : Reading) (arm : String) (rest : List String) (w : Pattern) : Verdict → (Result → Prop) → Prop
  | .pending,p => p (.pending arm,w)
  | .no,p => MustResolve c.source rest w p
  | .yes,p => FiniteServiceReplies.EveryReply (Step c.env c.source.language) c.source.trialReply (c.source.trialTerm arm w)
      (fun r => trialMust c arm rest w r p)

private theorem every_congr {X A : Type} {step : X → X → Prop} {read : X → Option A} {x : X} {p q : A → Prop}
    (eq : ∀ a, p a ↔ q a) :
    FiniteServiceReplies.EveryReply step read x p ↔ FiniteServiceReplies.EveryReply step read x q := by
  rw [funext (fun a => propext (eq a))]

private theorem allReplies {A : Type} (c : Reading) (read : Pattern → Option A) (x : Pattern)
    {xs : List A} (ok : replies c read x = some xs) (p : A → Prop) :
    FiniteServiceReplies.EveryReply (Step c.env c.source.language) read x p ↔ ∀ a ∈ xs, p a :=
  FiniteServiceReplies.every_reply_iff (fun _ _ h => successors_exact h) read _ ok p

private theorem replies_exact {A : Type} (c : Reading) (read : Pattern → Option A) (x : Pattern)
    {xs : List A} (ok : replies c read x = some xs) (a : A) :
    firstReply (Step c.env c.source.language) read x a ↔ a ∈ xs :=
  answers_exact (fun _ _ h => successors_exact h) read _ ok a

private theorem trials_exact (c : Reading) (i : Nat) (arm : String) (rest : List String) (w : Pattern)
    (resume : Pattern → Option (List Result))
    (ih : ∀ w' rs, resume w' = some rs → Exact c (checkpoint c.out c.dispatch (.scan (i+1) w')) (Resolves c.source rest w') (MustResolve c.source rest w') rs)
    {answers : List Result} (ok : tryArm c i arm w resume = some answers) :
    Exact c (guardPort c i arm w .yes) (guardMeaning c arm rest w .yes) (guardMust c arm rest w .yes) answers := by
  obtain ⟨xs,services,part⟩ := Option.bind_eq_some_iff.mp ok
  apply Exact.congr (branch_exact c _ xs _ _ (trialMeaning c arm rest w) (trialMust c arm rest w) part ?_)
  · intro r
    simp only [guardMeaning,replies_exact c _ _ services]
  · intro p
    exact allReplies c _ _ services _
  · rintro ⟨a,v⟩ _ rs evaluated
    cases a with
    | none => exact ih _ rs evaluated
    | some a => exact finish_exact c _ evaluated

private theorem inspect_exact (c : Reading) (arms : List String) (i : Nat) (w : Pattern) {as : List Result}
    (ok : inspect c arms i w = some as) :
    Exact c (checkpoint c.out c.dispatch (.scan i w)) (Resolves c.source arms w) (MustResolve c.source arms w) as := by
  induction arms generalizing i w as with
  | nil =>
    apply Exact.congr (branch_exact c _ _ _ _ (fun a r => r = a) (fun a p => p a) ok (fun a _ rs done => finish_exact c a done))
    · intro r; simp [Resolves]
    · intro p; simp [MustResolve]
  | cons arm rest ih =>
    obtain ⟨xs,services,part⟩ := Option.bind_eq_some_iff.mp ok
    apply Exact.congr (branch_exact c _ xs _ _ (guardMeaning c arm rest w) (guardMust c arm rest w) part ?_)
    · intro r
      rw [Resolves]
      apply exists_congr
      intro v
      apply and_congr (replies_exact c _ _ services v)
      cases v with
      | no | pending => rfl
      | yes =>
        apply exists_congr
        rintro ⟨a,value⟩
        cases a <;> rfl
    · intro p
      rw [MustResolve]
      refine (allReplies c _ _ services _).trans ?_
      apply forall_congr' ; intro v
      apply imp_congr_right ; intro _
      cases v with
      | no | pending => rfl
      | yes =>
        apply every_congr
        rintro ⟨a,newWorld⟩
        cases a <;> rfl
    · intro v _ rs done
      cases v with
      | no => exact ih _ _ done
      | pending => exact finish_exact c _ done
      | yes => exact trials_exact c i arm rest w _ (fun w' _ => ih _ w') done

def check (out : Output) (env : RelationEnv) (budget : Budget) (w : Pattern) : Option (List Result) :=
  match out.boundary with
  | .term => none
  | .dispatch d => inspect ⟨out,d,env,budget⟩ d.declaration.arms 0 w

theorem checked (out : Output) (env : RelationEnv) (budget : Budget) (w : Pattern) (d : Derived)
    (port : out.boundary = .dispatch d) {as : List Result} (ok : check out env budget w = some as) (r : Result) :
    (Resolves (guest d env) d.declaration.arms w r ↔ r ∈ as) ∧
      (Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) (checkpoint out d (.scan 0 w))
        (publish out d r) ↔ r ∈ as) := by
  simp only [check,port] at ok
  have spec := inspect_exact ⟨out,d,env,budget⟩ d.declaration.arms 0 w ok
  exact ⟨spec.guest r,spec.physical r⟩

/-- There are no silently disappearing or endlessly unfinished branches in a
certified dispatch. The source and physical universal observations agree
for every predicate on the decision and final world. -/
theorem checked_must (out : Output) (env : RelationEnv) (budget : Budget) (w : Pattern) (d : Derived)
    (port : out.boundary = .dispatch d) {as : List Result} (ok : check out env budget w = some as) (p : Result → Prop) :
    (MustResolve (guest d env) d.declaration.arms w p ↔ ∀ r ∈ as, p r) ∧
    (Inevitable (Step env out.entry.language.eraseBinderMetadata) (publication ⟨out,d,env,budget⟩ p)
      (checkpoint out d (.scan 0 w)) ↔ ∀ r ∈ as, p r) := by
  simp only [check,port] at ok
  have spec := inspect_exact ⟨out,d,env,budget⟩ d.declaration.arms 0 w ok
  exact ⟨spec.allGuest p,spec.allPhysical p⟩

/-- When the emitted declarations pass the agreement test, the compiled
reach query finds exactly the returned alternatives. -/
theorem public_exact (out : Output) (env : RelationEnv) (budget : Budget) (w : Pattern) (d : Derived)
    (port : out.boundary = .dispatch d) {as : List Result} (ok : check out env budget w = some as)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (provider : out.Provider env)
    (reading : enabled out.entry.language.eraseBinderMetadata)
    (r : Result) (startTyped : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty [] (.base out.code.sort) (checkpoint out d (.scan 0 w)))
    (goalTyped : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty [] (.base out.code.sort) (publish out d r)) :
    ((∃ depth fuel, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d r) fuel depth = .yes) ↔
      Resolves (guest d env) d.declaration.arms w r) ∧
    (∀ fuel depth, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d r) fuel depth = .no →
      ¬ Resolves (guest d env) d.declaration.arms w r) := by
  obtain ⟨src,dst⟩ := checked out env budget w d port ok r
  rw [src,← dst,← steps_eq env reading]
  exact DerivedEvaluator.equationFree_reach_exact out env provider free []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) ⟨_,startTyped⟩ ⟨_,goalTyped⟩

end Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
