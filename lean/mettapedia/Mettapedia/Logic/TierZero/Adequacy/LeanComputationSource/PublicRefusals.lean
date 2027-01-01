module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAcceptance
public import Mettapedia.Languages.Lean.Spec.LevelEquality
public import Mettapedia.Languages.Lean.Spec.Versions.ProjectionExclusion

/-!
# Discharging and refusing public article questions

Universe comparison and the elimination markers of a family can be
decided before term search. A forbidden projection in a computational
position can rule out a term. Passing the permission test alone never
supplies a typing derivation.

A refusal locates the first failed inspection in the original sequence,
including repeated questions and ones whose answers are still pending.
For a file the inspected theories need no separate validity hypothesis.
A successful derivation would itself supply their histories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open FamilyFormation
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open DeclarationOrder (Library)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications)
open RawPublications (Fits)
open CollectedFamilies (Justified)
open UnseenValues (AlikeLists)
open SelectedSpine (Host)
open Execution (Checks)
open Files (Names)

namespace PublicArticle
namespace Inspection

inductive Reason where
  | outOfScope
  | unequalLevels
  | impredicativeProjection
  | unavailableProjection
  deriving DecidableEq

inductive Result where
  | remaining (questions : Tests)
  | refused (index : Nat) (reason : Reason)

/-- Attach the answer for a suffix. The offset counts input occurrences,
including all the questions already discharged. -/
def join (offset : Nat) : Result → Result → Result
  | .refused i e, _ => .refused i e
  | .remaining _, .refused j e => .refused (offset + j) e
  | .remaining xs, .remaining ys => .remaining (xs ++ ys)

theorem join_assoc (i j : Nat) (a b c : Result) :
    join (i + j) (join i a b) c = join i a (join j b c) := by
  cases a <;> cases b <;> cases c <;> simp only [join,List.append_assoc,Nat.add_assoc]

/-- The permission inspection covers the subject of the judgment.
The formation of a type has its own question. -/
def subject : RawArticle.CheckTerm → Expr
  | .formation _ A => A
  | .typing _ x _ => x

def markers (r : Revision.Layout.Request) (a : Features) : Bool :=
  (List.range r.d.ntypes).all fun i =>
    !(RowPermissions.marker r i).isSome || !a.impredicative

theorem markers_iff (r : Revision.Layout.Request) (a : Features) :
    markers r a = true ↔ FamilyReading.Markers a (RowPermissions.marker r) r.d := by
  simp only [markers,List.all_eq_true,List.mem_range,FamilyReading.Markers]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases (RowPermissions.marker r i).isSome <;> simp

def inspect : Theory × Test → Result
  | (t,.term q) =>
    if t.permitted (subject q) then .remaining [(t,.term q)] else .refused 0 .unavailableProjection
  | (_,.level d ty) =>
    if ty.level.WF d.uvars then
      if ty.level ≈ d.resultLevel then .remaining [] else .refused 0 .unequalLevels
    else .refused 0 .outOfScope
  | (_,.markers r a) =>
    if markers r a then .remaining [] else .refused 0 .impredicativeProjection
  | q => .remaining [q]

def scan : Tests → Result
  | [] => .remaining []
  | q::qs => join 1 (inspect q) (scan qs)

theorem scan_append (xs ys : Tests) :
    scan (xs ++ ys) = join xs.length (scan xs) (scan ys) := by
  induction xs with
  | nil => cases h : scan ys <;> simp [scan,join,h]
  | cons q qs ih =>
    rw [List.cons_append,List.length_cons,scan,scan,ih,Nat.add_comm qs.length,join_assoc]

def Result.holds : Result → Prop
  | .remaining qs => Satisfied qs
  | .refused _ _ => False

theorem join_iff (i : Nat) (a b : Result) :
    (join i a b).holds ↔ a.holds ∧ b.holds := by
  cases a <;> cases b <;> simp only [join,Result.holds,Satisfied,List.forall_mem_append,and_false,false_and]

private theorem permitted (t : Theory) (valid : t.Valid) (q : RawArticle.CheckTerm)
    (ok : q.holds t) : t.permitted (subject q) := by
  have empty : t.locals [] := by intro A v h; cases h
  cases q with
  | formation U A =>
    obtain ⟨_,derivation⟩ := ok
    exact (derivation.permitted valid.scoped empty).1
  | typing U x A => exact (ok.permitted valid.scoped empty).1

theorem inspect_sound (q : Theory × Test) : (inspect q).holds → q.2.holds q.1 := by
  obtain ⟨t,q⟩ := q
  cases q with
  | term x =>
    by_cases h : t.permitted (subject x) = true <;> simp [inspect,h,Result.holds,Satisfied]
  | level d ty =>
    by_cases h : ty.level.WF d.uvars
    · by_cases eq : ty.level ≈ d.resultLevel <;> simp [inspect,h,eq,Test.holds,Result.holds]
    · simp [inspect,h,Result.holds]
  | markers r a =>
    by_cases h : markers r a = true
    · exact fun _ => (markers_iff r a).mp h
    · simp [inspect,h,Result.holds]
  | _ => simp [inspect,Result.holds,Satisfied]

theorem inspect_complete (q : Theory × Test) (valid : q.1.Valid) :
    q.2.holds q.1 → (inspect q).holds := by
  obtain ⟨t,q⟩ := q
  intro ok
  cases q with
  | term x =>
    have h := permitted t valid x ok
    simp [inspect,h,Result.holds,Satisfied,ok]
  | level d ty =>
    obtain ⟨wf,eq⟩ := ok
    simp [inspect,wf,eq,Result.holds,Satisfied]
  | markers r a =>
    have h := (markers_iff r a).mpr ok
    simp [inspect,h,Result.holds,Satisfied]
  | _ => simp [inspect,Result.holds,Satisfied,ok]

theorem sound (qs : Tests) : (scan qs).holds → Satisfied qs := by
  induction qs with
  | nil => simp [Satisfied]
  | cons q qs ih =>
    rw [scan,join_iff]
    exact fun h => List.forall_mem_cons.mpr ⟨inspect_sound _ h.1,ih h.2⟩

theorem complete (qs : Tests) (valid : ∀ q ∈ qs, q.1.Valid) :
    Satisfied qs → (scan qs).holds := by
  induction qs with
  | nil => simp [scan,Result.holds,Satisfied]
  | cons q qs ih =>
    rw [scan,join_iff,Satisfied,List.forall_mem_cons]
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp valid
    exact fun h => ⟨inspect_complete _ first h.1,ih later h.2⟩

/-! ## Locating an obstruction -/

private theorem at_zero {q : Theory × Test} {i : Nat} {e : Reason} (h : inspect q = .refused i e) :
    i = 0 := by
  obtain ⟨t,q⟩ := q
  cases q with
  | term x =>
    simp only [inspect] at h
    split at h <;> cases h
    rfl
  | level d ty =>
    simp only [inspect] at h
    split at h
    · split at h <;> cases h
      rfl
    · cases h
      rfl
  | markers r a =>
    simp only [inspect] at h
    split at h <;> cases h
    rfl
  | _ => cases h

/-- An earlier question may still need a derivation. The position is
the first *structural* failure, counted before any tests were removed. -/
theorem locate {qs : Tests} {i : Nat} {e : Reason} (h : scan qs = .refused i e) :
    ∃ (before after : Tests) (q : Theory × Test) (openQuestions : Tests),
      qs = before ++ q :: after ∧ before.length = i ∧
      scan before = .remaining openQuestions ∧ inspect q = .refused 0 e := by
  induction qs generalizing i with
  | nil => cases h
  | cons q qs ih =>
    rw [scan] at h
    cases head : inspect q with
    | refused j r =>
      have zero := at_zero head
      subst j
      rw [head,join] at h
      cases h
      exact ⟨[],qs,q,[],rfl,rfl,rfl,head⟩
    | remaining first =>
      rw [head] at h
      cases tail : scan qs with
      | remaining more => rw [tail,join] at h; cases h
      | refused j r =>
        rw [tail,join] at h
        cases h
        obtain ⟨xs,ys,k,zs,splitAt,count,done,fail⟩ := ih tail
        refine ⟨q::xs,ys,k,first ++ zs,?_,?_,?_,fail⟩
        · rw [splitAt,List.cons_append]
        · rw [List.length_cons,count,Nat.add_comm]
        · rw [scan,head,done,join]

theorem refuses_iff (qs : Tests) (i : Nat) (e : Reason) :
    scan qs = .refused i e ↔
      ∃ (before after : Tests) (q : Theory × Test) (openQuestions : Tests),
        qs = before ++ q :: after ∧ before.length = i ∧
        scan before = .remaining openQuestions ∧ inspect q = .refused 0 e := by
  refine ⟨locate,?_⟩
  rintro ⟨xs,ys,q,zs,rfl,rfl,first,hit⟩
  rw [scan_append,first,scan,hit,join,join,Nat.add_zero]

/-! ## Revision of the library -/

/-- Exactly the permission queries used by the subject inspection.
In particular, an annotation not inspected by a reduction is not
silently promoted to a condition on that reduction. -/
def projections : Expr → List Name
  | .app f x | .forallE f x => projections f ++ projections x
  | .lam _ b => projections b
  | .letE _ v b => projections v ++ projections b
  | .proj n _ x => n :: projections x
  | _ => []

theorem all_projections (t : Theory) (x : Expr) :
    t.permitted x = (projections x).all (t.allow Features.projections) := by
  induction x <;> simp_all only [Theory.permitted,projections,List.all_append,List.all_cons,List.all_nil]

def reads : Test → List Name
  | .term q => projections (subject q)
  | _ => []

def unchanged (change : Theory → Theory) (qs : Tests) : Prop :=
  ∀ q ∈ qs, ∀ n ∈ reads q.2,
    (change q.1).allow Features.projections n = q.1.allow Features.projections n

def revise (change : Theory → Theory) (qs : Tests) : Tests :=
  qs.map (fun q => (change q.1,q.2))

def Result.revise (change : Theory → Theory) : Result → Result
  | .remaining qs => .remaining (Inspection.revise change qs)
  | .refused i e => .refused i e

private theorem join_revision (change : Theory → Theory) (n : Nat) (a b : Result) :
    (join n a b).revise change = join n (a.revise change) (b.revise change) := by
  cases a <;> cases b <;> simp [join,Result.revise,revise]

private theorem subject_revision (change : Theory → Theory) (t : Theory) (x : Expr)
    (same : ∀ n ∈ projections x,
      (change t).allow Features.projections n = t.allow Features.projections n) :
    (change t).permitted x = t.permitted x := by
  rw [all_projections,all_projections]
  generalize projections x = ns at *
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp same
    rw [List.all_cons,List.all_cons,h,ih tail]

private theorem inspect_revision (change : Theory → Theory) (q : Theory × Test)
    (same : ∀ n ∈ reads q.2,
      (change q.1).allow Features.projections n = q.1.allow Features.projections n) :
    inspect (change q.1,q.2) = (inspect q).revise change := by
  obtain ⟨t,q⟩ := q
  cases q with
  | term x =>
    simp only [inspect,subject_revision change t (subject x) same]
    split <;> rfl
  | level d ty =>
    simp only [inspect]
    split
    · split <;> rfl
    · rfl
  | markers r a =>
    simp only [inspect]
    split <;> rfl
  | _ => rfl

/-- A revision agreeing on these observations preserves the position
and reason for a refusal. Pending judgments are handed back in the
*new* theories. No proof of a pending judgment is transported here. -/
theorem scan_revision (change : Theory → Theory) (qs : Tests) (same : unchanged change qs) :
    scan (revise change qs) = (scan qs).revise change := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp same
    change scan ((change q.1,q.2) :: revise change qs) = _
    rw [scan,scan,inspect_revision change q head,ih more,join_revision]

end Inspection

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {old short : Library N} {t : Theory} {p : Policy} {ss : Steps N p} {xs : List Action} {qs : Tests}

theorem File.valid_inputs (file : File M f refer α p old t ss xs qs) (prior : t.Valid)
    (success : Justified α t (publications xs)) : ∀ q ∈ qs, q.1.Valid := by
  induction file with
  | empty => simp
  | ask item rest ih =>
    rw [List.forall_mem_append,List.forall_mem_map]
    exact ⟨fun _ _ => prior,ih prior success⟩
  | @publish before base j line tail event rest tests later item reserved more ih =>
    change Justified α base (event :: publications rest) at success
    obtain ⟨_,rel,admitted⟩ := success
    cases rel with
    | cons h hs =>
      cases admitted with
      | next issued remaining =>
        have valid := (issued.step.preserves prior).2
        rw [(h.action base).1] at valid remaining
        rw [List.forall_mem_append,List.forall_mem_map]
        exact ⟨fun _ _ => prior,ih valid ⟨_,hs,remaining⟩⟩

variable (pinned : α.allowUnsafe = false)
include pinned

theorem File.inspect_iff (file : File M f refer α p old t ss xs qs) (F : Host N)
    (prior : Base f α old t) (same : AlikeLists old short) (free : Fits t xs)
    (projections : ProjectionUniverses.checked t (publications xs) = true) :
    Checks F p short ss ↔ (publishing N p).Scoped (old.map Prod.fst) ss ∧ (Inspection.scan qs).holds := by
  rw [file.relative pinned F prior same free projections]
  refine and_congr_right fun scope => ⟨?_,Inspection.sound _⟩
  intro yes
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have built := (file.read C pinned prior free projections scope).2 yes
  exact Inspection.complete _ (file.valid_inputs prior.history.valid built.1) yes

theorem File.inspect_source (file : File M f refer α p [] .empty ss xs qs)
    (free : Fits .empty xs)
    (projections : ProjectionUniverses.checked .empty (publications xs) = true)
    (C : GuardedPremises.Interpretation (Names N)) (scope : (publishing N p).Scoped [] ss) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked p.term ((publishing N p).articleOf ss)⟩ ↔ (Inspection.scan qs).holds := by
  rw [file.source pinned free projections C scope]
  refine ⟨fun yes => ?_,Inspection.sound _⟩
  exact Inspection.complete _ (file.valid_inputs Revision.Theory.init
    (file.both pinned free projections scope yes).2.1) yes

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
