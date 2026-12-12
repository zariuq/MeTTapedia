module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralQueries
public import Mettapedia.GSLT.Control.StructuralContractionRuns

/-! # Answer demand measured in guest contractions

The same answer-demand scheduler can visit either logical machine steps or
guest contractions. Here its initial layer settles administration before
reporting, and subsequent layers advance one guest contraction apiece.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.StructuralValues (Cut GuestRun Safe settleGuest Evaluates)
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Control.FairOccurrenceEnumeration (layer batch prefixAnswers status)

abbrev SafeState := {q : Control.StructuralValues.State Control.TermView.ofPattern // Safe q}
abbrev GuestCut := Cut Control.TermView.ofPattern Witness
abbrev GuestThread := List Witness × GuestCut

def Program.cut (p : Program) (env : Engine.RelationEnv) (q : SafeState) : GuestCut :=
  settleGuest _ p.scan (p.accurate env) p.wellScoped.2.2.wellFormed.nodup q

def seed (t : Pattern) : SafeState := ⟨.run (.eval t) [],by simp [Safe]⟩

def guestReport : GuestThread → Option (List Witness × Pattern)
  | (h,.value v) => some (h.reverse,v)
  | (_,.branches _) => none

def guestNext (p : Program) (env : Engine.RelationEnv) : GuestThread → List GuestThread
  | (_,.value _) => []
  | (h,.branches xs) => xs.map (fun (word,q) => (word.reverse ++ h,p.cut env q))

def Program.askGuest (p : Program) (env : Engine.RelationEnv) (t : Pattern) (rounds : Nat) (q : AnswerDemand) :=
  q.run (guestNext p env) guestReport rounds [([],p.cut env (seed t))]

def guestBatch (p : Program) (env : Engine.RelationEnv) : Nat → GuestCut → List (List Witness × Pattern)
  | 0,.value v => [([],v)]
  | 0,.branches _ | _+1,.value _ => []
  | n+1,.branches xs => xs.flatMap fun (prefix_,q) => (guestBatch p env n (p.cut env q)).map
      (fun (suffix_,v) => (prefix_ ++ suffix_,v))

private def addHistory (revHistory : List Witness) (a : List Witness × Pattern) :=
  (revHistory.reverse ++ a.1,a.2)

private theorem batches (p : Program) (env : Engine.RelationEnv) (threads : List GuestThread) (n : Nat) :
    batch (guestNext p env) guestReport threads n = threads.flatMap fun (h,c) => (guestBatch p env n c).map (addHistory h) := by
  induction n generalizing threads with
  | zero =>
    simp only [batch,layer]
    induction threads with
    | nil => rfl
    | cons hd rest ih =>
      obtain ⟨h,c⟩ := hd
      cases c <;> simp [List.filterMap_cons,guestReport,guestBatch,addHistory,ih]
  | succ n ih =>
    rw [batch,← AnswerDemand.layer_shift]
    change batch _ _ _ n = _
    rw [ih,List.flatMap_assoc]
    apply List.flatMap_congr
    rintro ⟨h,c⟩ _
    cases c with
    | value => rfl
    | branches xs =>
      simp only [guestNext,guestBatch,List.flatMap_map,List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨w,q⟩ _
      simp [addHistory,List.map_map,Function.comp_def,List.append_assoc]

theorem Program.guest_exact (p : Program) (env : Engine.RelationEnv) (t : Pattern) (n : Nat) (q : AnswerDemand) :
    p.askGuest env t n q = q.observe ((List.range n).flatMap (fun depth => guestBatch p env depth (p.cut env (seed t))))
      (status (guestNext p env) [([],p.cut env (seed t))] n) := by
  have one d : batch (guestNext p env) guestReport [([],p.cut env (seed t))] d = guestBatch p env d (p.cut env (seed t)) := by
    have unit : addHistory [] = id := by funext a; cases a; simp [addHistory]
    simp [batches,unit]
  simp only [Program.askGuest,AnswerDemand.run_exact,prefixAnswers]
  rw [funext one]

private theorem guest_run_iff (p : Program) (env : Engine.RelationEnv) (q : SafeState) (w : List Witness) (v : Pattern) :
    (∃ n, (w,v) ∈ guestBatch p env n (p.cut env q)) ↔
      GuestRun _ p.scan (p.accurate env) p.wellScoped.2.2.wellFormed.nodup q w v := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing q w v with
    | zero =>
      cases c : p.cut env q with
      | branches => simp [guestBatch,c] at h
      | value a =>
        obtain ⟨rfl,rfl⟩ := (by simpa [c,guestBatch] using h : w = [] ∧ v = a)
        exact .value c
    | succ n ih =>
      cases c : p.cut env q with
      | value => simp [guestBatch,c] at h
      | branches xs =>
        rw [c,guestBatch] at h
        obtain ⟨⟨word,r⟩,atRow,takes⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨tail,u⟩,h',same⟩ := List.mem_map.mp takes
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact .fire c atRow (ih r tail u h')
  · intro run
    induction run with
    | @value q v last => exact ⟨0,by simp [Program.cut,last,guestBatch]⟩
    | @fire q xs x r y v c member _ ih =>
      obtain ⟨n,found⟩ := ih
      refine ⟨n+1,?_⟩
      change p.cut env q = .branches xs at c
      rw [c,guestBatch]
      exact List.mem_flatMap.mpr ⟨_,member,List.mem_map.mpr ⟨_,found,rfl⟩⟩

/-- Measuring breadth by contractions preserves and reflects every finite
source witness, including repeated witnesses for a single endpoint. -/
theorem Program.guest_fair (p : Program) (env : Engine.RelationEnv) (t v : Pattern) (w : List Witness) :
    (∃ n, (w,v) ∈ (p.askGuest env t n .all).answers) ↔ Evaluates (p.code.strategy p.language env) (.eval t) w v := by
  simp only [Program.guest_exact,AnswerDemand.observe,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨_,n,_,h⟩
    have body := (guest_run_iff p env (seed t) w v).mp ⟨n,h⟩
    exact Control.StructuralValues.runs_iff.mp body.raw
  · intro body
    have path := GuestRun.of_raw (q := seed t) (accurate := p.accurate env) (orders := p.wellScoped.2.2.wellFormed.nodup)
      (Control.StructuralValues.runs_iff.mpr body)
    obtain ⟨n,h⟩ := (guest_run_iff p env (seed t) w v).mpr path
    exact ⟨n+1,n,Nat.lt_succ_self _,h⟩

theorem guest_depth (p : Program) (env : Engine.RelationEnv) (q : SafeState) (n : Nat) (w : List Witness) (v : Pattern)
    (reported : (w,v) ∈ guestBatch p env n (p.cut env q)) : w.length = n := by
  induction n generalizing q w v with
  | zero =>
    cases c : p.cut env q with
    | value a =>
      obtain ⟨rfl,_⟩ := (by simpa [c,guestBatch] using reported : w = [] ∧ v = a)
      rfl
    | branches => simp [c,guestBatch] at reported
  | succ n ih =>
    cases c : p.cut env q with
    | value => simp [c,guestBatch] at reported
    | branches rows =>
      rw [c,guestBatch] at reported
      obtain ⟨⟨word,r⟩,atRow,takes⟩ := List.mem_flatMap.mp reported
      obtain ⟨⟨tail,u⟩,found,same⟩ := List.mem_map.mp takes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      rw [List.length_append,Control.StructuralValues.branch_unit c atRow,ih r tail u found,Nat.add_comm]

/-- At a budget of n reporting layers, exactly the returning words of
length below n have been published. The initial layer has guest depth zero. -/
theorem Program.guest_prefix_iff (p : Program) (env : Engine.RelationEnv) (t v : Pattern) (w : List Witness) (n : Nat) :
    (w,v) ∈ (p.askGuest env t n .all).answers ↔ w.length < n ∧ Evaluates (p.code.strategy p.language env) (.eval t) w v := by
  simp only [Program.guest_exact,AnswerDemand.observe,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨d,below,seen⟩
    exact ⟨(guest_depth p env _ d w v seen).symm ▸ below,
      Control.StructuralValues.runs_iff.mp ((guest_run_iff p env _ w v).mp ⟨d,seen⟩).raw⟩
  · rintro ⟨below,run⟩
    obtain ⟨m,hit⟩ := (p.guest_fair env t v w).mpr run
    simp only [Program.guest_exact,AnswerDemand.observe,List.mem_flatMap,List.mem_range] at hit
    obtain ⟨d,_,seen⟩ := hit
    exact ⟨d,guest_depth p env _ d w v seen ▸ below,seen⟩

/-- Query grain is observable when requesting an ordered prefix. -/
inductive QueryGrain where
  | machineStep | guestContraction
  deriving Repr, DecidableEq

def askAt (grain : QueryGrain) (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (key : String)
    (env : Engine.RelationEnv) (free : LanguageDef.WellSorted.FreeTypeContext) (bound : List TypeExpr) (sort : TypeExpr)
    (t : Pattern) (rounds : Nat) (q : AnswerDemand) (theoryName : Option String := none) :=
  withInput lib d key free bound sort t theoryName fun p => match grain with
    | .machineStep => p.ask env t rounds q
    | .guestContraction => p.askGuest env t rounds q

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
