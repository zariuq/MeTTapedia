module

public import Mettapedia.GSLT.Compilation.EvaluationRootFallbackExecution
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-! # Complete ordered histories from two independently loaded machines

Each side runs its own breadth-first observer, starting at its native load.
A physical-machine round and a source-machine round can have different costs.
Exhaustion on both sides permits a comparison of the entire answer sequence,
including repeated endpoints and the original guest ordinals that led to each.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.NativeRootFallback.Histories
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Mettapedia.Machines.Refocusing (Configuration)
open EvaluationMachineLowering
open EvaluationStructuralValues

abbrev Receipt := List (Option Nat) × Pattern

def ordinal : Witness → Option Nat
  | .rule i .. => some i
  | _ => none

def sourceNext {K : Type} (key : Witness → K) (p : EvaluationLocalWords.Program) (mode : String)
    (s : List K × Control.LocalStrategy.Config Pattern String String Witness mode) :=
  let word := (Control.LocalStrategy.eventAt s.2).map key
  (((Control.LocalStrategy.machine p.interface).machine mode).step s.2).map (fun q => (word.reverse ++ s.1,q))

def sourceReport {K : Type} {mode : String} :
    List K × Control.LocalStrategy.Config Pattern String String Witness mode → Option (List K × Pattern)
  | (log,.search (.ret v .nil)) => some (log.reverse,v)
  | _ => none

def sourceWith {K : Type} (key : Witness → K) (p : EvaluationLocalWords.Program) (mode : String)
    (t : Pattern) (budget : Nat) :=
  AnswerDemand.run (sourceNext key p mode) sourceReport budget [([],Configuration.load t)] .all

abbrev source := sourceWith ordinal

def replayLog (l : LanguageDef.Source) (names : List String) (log : List (Option Nat)) (e : Witness) :=
  match ordinal e >>= (fun i => l.rewrites[i]?) with
  | none => none :: log
  | some row => match names.idxOf? row.name with
    | none => log
    | some i => some i :: log

def targetNext (l : LanguageDef.Source) (names : List String) (s : List (Option Nat) × Pattern) :=
  (EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) s.2).map fun (e,v) =>
    (replayLog l names s.1 e,v)

def targetReport (sort : String) : List (Option Nat) × Pattern → Option Receipt
  | (log,.apply h [v]) => if h == NativeTable.layout.done_ sort then some (log.reverse,v) else none
  | _ => none

def target (p : EvaluationLocalWords.Program) (tbl : NativeTable.Table) (sort : String) (t : Pattern) (budget : Nat) :=
  AnswerDemand.run (targetNext {p.presentation with rewrites := tbl.rows} (p.presentation.rewrites.map RewriteRule.name))
    (targetReport sort) budget [([],load NativeTable.layout sort t)] .all

open Control.FairOccurrenceEnumeration (AtDepth eventually_iff)
open Control.LocalStrategy (Config Path eventAt Evaluates machine_iff)
private abbrev State (K : Type) (m : String) := List K × Config Pattern String String Witness m
private abbrev Edge {K : Type} (key : Witness → K) (p : EvaluationLocalWords.Program) (m : String) := fun (q r : State K m) => r ∈ sourceNext key p m q

private theorem readSource {K : Type} {key : Witness → K} {p m t n s} (path : AtDepth (Edge key p m) [([],Configuration.load t)] n s) :
    ∃ w, Path p.interface (Configuration.load t) w s.2 ∧ s.1 = (w.map key).reverse := by
  induction path with
  | root seed =>
    obtain rfl := List.mem_singleton.mp seed
    exact ⟨[],.nil,rfl⟩
  | @advance n q r prior step ih =>
    obtain ⟨w,whole,log⟩ := ih
    obtain ⟨next,used,rfl⟩ := List.mem_map.mp step
    refine ⟨w ++ eventAt q.2,whole.append ?_,?_⟩
    · simpa only [List.append_nil] using (Path.cons used (Path.nil (q := next)))
    · simp [log]

private theorem writeSource {K : Type} {key : Witness → K} {p : EvaluationLocalWords.Program} {m : String} {q r : Config Pattern String String Witness m}
    {w} (path : Path p.interface q w r) (roots : List (State K m)) {n log}
    (prior : AtDepth (Edge key p m) roots n (log,q)) :
    ∃ k, AtDepth (Edge key p m) roots k ((w.map key).reverse ++ log,r) := by
  induction path generalizing n log with
  | nil => exact ⟨n,by simpa using prior⟩
  | @cons q r v suffix_ edge _ ih =>
    have step : Edge key p m (log,q) (((eventAt q).map key).reverse ++ log,r) :=
      List.mem_map.mpr ⟨r,edge,rfl⟩
    obtain ⟨k,done_⟩ := ih (prior.advance step)
    exact ⟨k,by simpa [List.append_assoc] using done_⟩

theorem sourceWith_fair {K : Type} (key : Witness → K) (p : EvaluationLocalWords.Program) (m : String) (t v : Pattern) (h : List K) :
    (∃ n, (h,v) ∈ (sourceWith key p m t n).answers) ↔
      ∃ w, Evaluates p.interface m t (p.interface.word m t) w v ∧ w.map key = h := by
  simp only [sourceWith,AnswerDemand.run_exact,AnswerDemand.observe]
  rw [eventually_iff (step := Edge key p m) _ (fun _ _ => Iff.rfl)]
  constructor
  · rintro ⟨n,⟨log,q⟩,path,pub_⟩
    have ⟨w,run,same⟩ := readSource path
    change log = (w.map key).reverse at same
    have last : q = .search (.ret v .nil) ∧ log.reverse = h := by
      cases q with
      | search s => cases s with
        | eval => contradiction
        | ret a k => cases k with
          | nil =>
            have eq := Prod.mk.inj (Option.some.inj pub_)
            have av : a = v := eq.2
            subst v
            exact ⟨rfl,eq.1⟩
          | cons => contradiction
      | _ => contradiction
    rw [last.1] at run
    exact ⟨w,(machine_iff ..).mp run,by simpa [same] using last.2⟩
  · rintro ⟨w,run,rfl⟩
    obtain ⟨k,done_⟩ := writeSource (key := key) ((machine_iff ..).mpr run) [([],Configuration.load t)]
      (log := []) (.root List.mem_cons_self)
    exact ⟨k,_,done_,by simp [sourceReport]⟩

theorem source_fair (p : EvaluationLocalWords.Program) (m : String) (t v : Pattern) (h : List (Option Nat)) :
    (∃ n, (h,v) ∈ (source p m t n).answers) ↔
      ∃ w, Evaluates p.interface m t (p.interface.word m t) w v ∧ w.map ordinal = h :=
  sourceWith_fair ordinal p m t v h

/-- The native target uses the fixed-input premise machine. Each
step retains its guest position. Administrative names consume none. -/
theorem target_fair_fixed {p : EvaluationLocalWords.Program} {tbl : NativeTable.Table} (sort : String) (t v : Pattern)
    (log : List (Option Nat)) (env : Engine.RelationEnv)
    (ok : EvaluationPremiseMachine.Admitted {p.presentation with rewrites := tbl.rows}) :
    let l := {p.presentation with rewrites := tbl.rows}
    let names := p.presentation.rewrites.map RewriteRule.name
    let edge := fun (a b : List (Option Nat) × Pattern) =>
      ∃ w, Fixed.StepValid env l a.2 w b.2 ∧ b.1 = replayLog l names a.1 w
    (∃ n, (log,v) ∈ (target p tbl sort t n).answers) ↔
      ∃ d, AtDepth edge [([],load NativeTable.layout sort t)] d (log.reverse,value NativeTable.layout sort v) := by
  intro l names edge
  have one (a b) : b ∈ targetNext l names a ↔ edge a b := by
    constructor
    · rintro mem
      obtain ⟨⟨e,u⟩,found,rfl⟩ := List.mem_map.mp mem
      exact ⟨e,(EvaluationPremiseMachine.run_iff l env ok ..).mp found,rfl⟩
    · rintro ⟨e,step,log_⟩
      exact List.mem_map.mpr ⟨(e,b.2),(EvaluationPremiseMachine.run_iff l env ok ..).mpr step,Prod.ext log_.symm rfl⟩
  simp only [target,AnswerDemand.run_exact,AnswerDemand.observe]
  rw [eventually_iff _ one]
  constructor
  · rintro ⟨d,⟨trace,s⟩,path,found⟩
    cases s <;> try contradiction
    rename_i h xs
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases xs with
      | cons => contradiction
      | nil =>
        change (if h == NativeTable.layout.done_ sort then some (trace.reverse,a) else none) = some (log,v) at found
        split at found <;> try contradiction
        rename_i same
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
        change ∃ _, AtDepth edge _ _ (_,Pattern.apply (NativeTable.layout.done_ sort) [_])
        exact ⟨d,by simpa [beq_iff_eq.mp same] using path⟩
  · rintro ⟨d,path⟩
    refine ⟨d,_,path,?_⟩
    change targetReport sort (log.reverse,Pattern.apply (NativeTable.layout.done_ sort) [v]) = _
    simp [targetReport]

/-- Linear heads and in-place replies allow scoped replay at every
state of the history, including open terms under named binders. -/
theorem target_fair {p : EvaluationLocalWords.Program} {tbl : NativeTable.Table} (sort : String) (t v : Pattern)
    (log : List (Option Nat)) (env : Engine.RelationEnv)
    (ok : EvaluationPremiseMachine.Admitted {p.presentation with rewrites := tbl.rows})
    (profile : ReferenceProfile {p.presentation with rewrites := tbl.rows})
    (linear : LinearCongruence.checked {p.presentation with rewrites := tbl.rows}) :
    let l := {p.presentation with rewrites := tbl.rows}
    let names := p.presentation.rewrites.map RewriteRule.name
    let edge := fun (a b : List (Option Nat) × Pattern) =>
      ∃ w, StepValid env l a.2 w b.2 ∧ b.1 = replayLog l names a.1 w
    (∃ n, (log,v) ∈ (target p tbl sort t n).answers) ↔
      ∃ d, AtDepth edge [([],load NativeTable.layout sort t)] d (log.reverse,value NativeTable.layout sort v) := by
  have fixed := target_fair_fixed (p := p) (tbl := tbl) sort t v log env ok
  simpa only [LinearCongruence.witness_iff env profile linear] using fixed

#print axioms target_fair

inductive Comparison where
  | agreement (answers : List Receipt)
  | different (source target : List Receipt)
  | pending (sourceOpen targetOpen : Bool)
  deriving DecidableEq, Repr

def compare (a b : AnswerResult Receipt) : Comparison :=
  if a.status == .exhausted && b.status == .exhausted then
    if a.answers == b.answers then .agreement a.answers else .different a.answers b.answers
  else .pending (a.status != .exhausted) (b.status != .exhausted)

private theorem compare_iff {a b : AnswerResult Receipt} {answers} :
    compare a b = .agreement answers ↔ a.status = .exhausted ∧ b.status = .exhausted ∧
      a.answers = answers ∧ b.answers = answers := by
  simp only [compare, Bool.and_eq_true,beq_iff_eq]
  split <;> (try split) <;> simp_all
  grind

private theorem observed (r : AnswerResult Receipt) {answers} (hs : r.status = .exhausted)
    (vs : r.answers = answers) : r = ⟨answers,.exhausted⟩ := by cases r; simp_all

/-- Agreement at a finite closed pair certifies the same ordered complete
publications at all later budgets on either side. Resource cuts on either
side return a pending comparison. -/
theorem agreement_iff {p mode tbl sort t n m answers} :
    compare (source p mode t n) (target p tbl sort t m) = .agreement answers ↔
      ∀ i j, source p mode t (n+i) = ⟨answers,.exhausted⟩ ∧
        target p tbl sort t (m+j) = ⟨answers,.exhausted⟩ := by
  rw [compare_iff]
  constructor
  · rintro ⟨hs,ht,as_,at_⟩ i j
    have a := AnswerDemand.exhausted_stays _ _ _ n hs i
    have b := AnswerDemand.exhausted_stays _ _ _ m ht j
    change source p mode t (n+i) = source p mode t n at a
    change target p tbl sort t (m+j) = target p tbl sort t m at b
    rw [a,b]
    exact ⟨observed _ hs as_,observed _ ht at_⟩
  · intro later
    obtain ⟨a,b⟩ := later 0 0
    exact ⟨congrArg AnswerResult.status a,congrArg AnswerResult.status b,
      congrArg AnswerResult.answers a,congrArg AnswerResult.answers b⟩

private theorem closed_mem {S A : Type} (next : S → List S) (report : S → Option A)
    (roots : List S) (n : Nat) (xs : List A) (a : A)
    (closed_ : AnswerDemand.run next report n roots .all = ⟨xs,.exhausted⟩) :
    a ∈ xs ↔ ∃ k, a ∈ (AnswerDemand.run next report k roots .all).answers := by
  constructor
  · intro mem; exact ⟨n,by simpa [closed_] using mem⟩
  · rintro ⟨k,mem⟩
    have later := AnswerDemand.exhausted_stays next report roots n (congrArg AnswerResult.status closed_) k
    rw [closed_] at later
    have monotone : a ∈ (AnswerDemand.run next report (n+k) roots .all).answers := by
      simp only [AnswerDemand.run_exact,AnswerDemand.observe,Control.FairOccurrenceEnumeration.prefixAnswers,
        List.mem_flatMap,List.mem_range] at mem ⊢
      obtain ⟨d,below,hit⟩ := mem
      exact ⟨d,by omega,hit⟩
    simpa [later] using monotone

/-- On a closed comparison, a finite source derivation and a reference
execution that publishes its original guest ordinals exist together. -/
theorem replay_iff {p mode tbl sort t n m answers}
    (checked : compare (source p mode t n) (target p tbl sort t m) = .agreement answers)
    (env : Engine.RelationEnv)
    (ok : EvaluationPremiseMachine.Admitted {p.presentation with rewrites := tbl.rows})
    (log : List (Option Nat)) (v : Pattern)
    (profile : ReferenceProfile {p.presentation with rewrites := tbl.rows})
    (linear : LinearCongruence.checked {p.presentation with rewrites := tbl.rows}) :
    let l := {p.presentation with rewrites := tbl.rows}
    let names := p.presentation.rewrites.map RewriteRule.name
    let edge := fun (a b : List (Option Nat) × Pattern) =>
      ∃ w, StepValid env l a.2 w b.2 ∧ b.1 = replayLog l names a.1 w
    (∃ w, Evaluates p.interface mode t (p.interface.word mode t) w v ∧ w.map ordinal = log) ↔
      ∃ d, AtDepth edge [([],load NativeTable.layout sort t)] d (log.reverse,value NativeTable.layout sort v) := by
  obtain ⟨a,b⟩ := agreement_iff.mp checked 0 0
  have src := closed_mem _ _ _ n answers (log,v) a
  have dst := closed_mem _ _ _ m answers (log,v) b
  exact (source_fair p mode t v log).symm.trans (src.symm.trans (dst.trans (target_fair sort t v log env ok profile linear)))


end Mettapedia.GSLT.Compilation.NativeRootFallback.Histories
