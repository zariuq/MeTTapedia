module

public import Mettapedia.Data.List.ExceptMapM
public import Mettapedia.OSLF.MeTTaIL.ScopedPattern
public import Mettapedia.Tools.Formats.GSLT.TermGraph
import Batteries.Tactic.OpenPrivate
public import Mettapedia.Tools.Formats.GSLT.CallGraphReport
public import Mettapedia.Tools.Formats.GSLT.ScopedOperands

import all Mettapedia.Tools.Formats.GSLT.GuestReplies
import all Mettapedia.Tools.Formats.GSLT.CallGraphReport
import all Mettapedia.Tools.Formats.GSLT.ScopedOperands

/-! # Scope strengthening for encoded call keys

An outer scope is unnecessary when the enclosed key is closed within
its remaining binders and contains no relative ambient offsets. This
observation concerns graph keys. A caller that plugs a returned body
back into a binder still receives that body's abstraction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.ScopeStrengthening

open Mettapedia.Tools.Formats.GSLT

open Mettapedia.OSLF.MeTTaIL Syntax
open PrivateCalls.Execution.Operands (wireClosed)
open PrivateCalls.Queries.Must.Certificate (Request readEntry readKey)
open PrivateCalls.Queries.Ordered.GuestDepth (ScopeView betaNames modeAt verifyCallSort subjectIn suffixAt)
open EvaluationLocalWords (Program)
open Control.LocalStrategy.Must (Call)
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (readTerm freeName ScopeView.ambient ScopeView.free)

def hasAmbientOffset : Pattern → Bool
  | .apply head children =>
    (head == "PcAmbient" && children.length == 1) || children.any hasAmbientOffset
  | _ => false

/-- The wire terms can be read at a smaller outer scope when their bound
indices fit and no ambient offset relies on the old depth. -/
def canStrengthenTo (depth : Nat) (raw : Pattern) : Bool :=
  wireClosed depth raw && !hasAmbientOffset raw

def dropVacuousScopes : Pattern → Pattern
  | key@(.apply "PcCallScope" [.apply "PcBinder" [inner]]) =>
    if canStrengthenTo 0 inner then dropVacuousScopes inner else key
  | key@(.apply "PcCallOpen" [mode,sort,.apply "PcBinder" [body]]) =>
    if canStrengthenTo 0 body then .apply "PcCallEntry" [mode,sort,body] else key
  | key => key
termination_by key => sizeOf key
decreasing_by simp_wf; omega

def scopeDepth : Pattern → Nat
  | .apply "PcCallScope" [.apply "PcBinder" [inner]] => scopeDepth inner + 1
  | .apply "PcCallOpen" [_,_,.apply "PcBinder" [_]] => 1
  | _ => 0

private theorem all_canReadAt (atDepth : Nat) (children : List Pattern) :
    children.all (canStrengthenTo atDepth) =
      (children.all (wireClosed atDepth) && !children.any hasAmbientOffset) := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    simp only [List.all_cons,List.any_cons,ih,canStrengthenTo,Bool.not_or]
    ac_rfl

private theorem term_read_narrow {constructors : Array GrammarRule} {usesBinders : Bool}
    {older younger : Nat} (narrow : younger < older) (raw : Pattern) {decoded : Pattern}
    (read : readTerm constructors usesBinders .outer older raw = .ok decoded) :
    canStrengthenTo younger raw = decoded.isWellScopedAt younger ∧
      (decoded.isWellScopedAt younger = true → readTerm constructors usesBinders .outer younger raw = .ok decoded) := by
  generalize original : raw = key at read ⊢
  rw [readTerm.eq_def] at read ⊢
  split at read
  next index =>
    by_cases valid : (usesBinders && decide (index < older)) = true
    · obtain rfl : .bvar index = decoded := by simpa [valid] using read
      have binders : usesBinders = true := (Bool.and_eq_true_iff.mp valid).1
      simp [canStrengthenTo,wireClosed,hasAmbientOffset,Pattern.isWellScopedAt,binders]
    · simp [valid] at read
  next body =>
    cases usesBinders
    · cases read
    · cases found : readTerm constructors true .outer (older+1) body with
      | error reason => simp [found,Except.map] at read
      | ok subject =>
        obtain rfl : .lambda none subject = decoded := by simpa [found,Except.map] using read
        have inside := term_read_narrow (Nat.succ_lt_succ narrow) body found
        refine ⟨?_,?_⟩
        · simpa [canStrengthenTo,wireClosed,hasAmbientOffset,Pattern.isWellScopedAt] using inside.1
        · intro goodScope
          simp [inside.2 goodScope,Except.map]
  next offset =>
    cases usesBinders
    · cases read
    · cases index : offset.toNat? with
      | none => simp [index] at read
      | some value =>
        obtain rfl : .bvar (older + value) = decoded := by simpa [index,ScopeView.ambient] using read
        have outside : ¬ older + value < younger := by omega
        simp [canStrengthenTo,hasAmbientOffset,Pattern.isWellScopedAt,outside]
  next bytes =>
    cases usesBinders
    · cases read
    · cases name : freeName bytes with
      | error why => simp [name,Except.map] at read
      | ok value =>
        obtain rfl : .fvar value = decoded := by simpa [name,Except.map,ScopeView.free] using read
        simp [Except.map,ScopeView.free,canStrengthenTo,wireClosed,hasAmbientOffset,Pattern.isWellScopedAt]
  next ordinal =>
    cases usesBinders
    · cases read
    · cases index : ordinal.toNat? <;> simp [index,ScopeView.opened] at read
      split at read <;> contradiction
  next label children _ _ _ _ =>
    cases ordinal : TermGraph.taggedOrdinal "PcCtor" label with
    | none => simp only [ordinal] at read; cases read
    | some index =>
      cases found : constructors[index]? with
      | none => simp only [ordinal,found] at read; cases read
      | some row =>
        by_cases width : (row.params.length == children.length) = true
        · simp only [ordinal,found,width,ite_true] at read ⊢
          cases readChildren : children.attach.mapM (fun child => readTerm constructors usesBinders .outer older child.val) with
          | error why => simp [readChildren,Except.map] at read
          | ok terms =>
            obtain rfl : .apply row.label terms = decoded := by simpa [readChildren,Except.map] using read
            have binder : label ≠ "PcBinder" := by
              intro same; subst label; simp [TermGraph.taggedOrdinal] at ordinal
            have ambient : label ≠ "PcAmbient" := by
              intro same; subst label; simp [TermGraph.taggedOrdinal] at ordinal
            have noAmbient : (label == "PcAmbient") = false := by simp [ambient]
            have childrenRead := Mettapedia.Data.List.mapM_narrow (rawScope := fun child => canStrengthenTo younger child.val)
              (decodedScope := Pattern.isWellScopedAt younger) readChildren
              (fun child term read => term_read_narrow narrow child.val read)
            refine ⟨?_,?_⟩
            · have same : children.all (canStrengthenTo younger) = terms.all (Pattern.isWellScopedAt younger) := by
                simpa using childrenRead.1
              rw [all_canReadAt] at same
              simpa [canStrengthenTo,wireClosed,binder,hasAmbientOffset,noAmbient,Pattern.isWellScopedAt,ScopedPattern.well_scoped_all] using same
            · intro good
              have suits : terms.all (Pattern.isWellScopedAt younger) = true := by
                simpa only [Pattern.isWellScopedAt,ScopedPattern.well_scoped_all] using good
              simp [childrenRead.2 suits,Except.map]
        · simp only [ordinal,found,ite_eq_right width] at read; cases read
  next => contradiction
termination_by sizeOf raw
decreasing_by
  all_goals rw [original]; simp_wf
  have childSmaller := List.sizeOf_lt_of_mem child.property
  omega

private theorem subject_read_narrow {p : Program} {older younger : Nat} (narrow : younger < older)
    {raw decoded : Pattern} (read : subjectIn p .outer older raw = .ok decoded) :
    canStrengthenTo younger raw = decoded.isWellScopedAt younger ∧
      (decoded.isWellScopedAt younger = true → subjectIn p .outer younger raw = .ok decoded) :=
  term_read_narrow narrow raw read

private theorem entry_read_narrow {p : Program} {older younger : Nat} (narrow : younger < older)
    {mode sort : String} {raw : Pattern} {call : Request}
    (read : readEntry p .outer older mode sort raw = .ok call) :
    canStrengthenTo younger raw = call.term.isWellScopedAt younger ∧
      (call.term.isWellScopedAt younger = true → readEntry p .outer younger mode sort raw = .ok call) := by
  cases ordinal : TermGraph.taggedOrdinal "PcMode" mode with
  | none => simp [readEntry,ordinal] at read
  | some index =>
    cases resolved : modeAt p index with
    | error why => simp [readEntry,ordinal,resolved,bind,Except.bind] at read
    | ok name =>
      cases got : subjectIn p .outer older raw with
      | error why => simp [readEntry,ordinal,resolved,got,bind,Except.bind] at read
      | ok subject =>
        cases sorts : verifyCallSort p sort subject with
        | error why => simp [readEntry,ordinal,resolved,got,sorts,bind,Except.bind] at read
        | ok _ =>
          obtain rfl : Call.entry p.interface name subject = call := by
            simpa [readEntry,ordinal,resolved,got,sorts,bind,Except.bind,pure,Except.pure] using read
          obtain ⟨stable,available⟩ := subject_read_narrow narrow got
          refine ⟨stable,?_⟩
          intro good
          simp [readEntry,ordinal,resolved,available good,sorts,bind,Except.bind,pure,Except.pure]

private theorem entry_shape (younger : Nat) (mode sort : String) (term : Pattern) :
    canStrengthenTo younger (.apply "PcCallEntry" [.apply mode [],.apply sort [],term]) = canStrengthenTo younger term := by
  simp [canStrengthenTo,wireClosed,hasAmbientOffset]

private theorem suffix_shape (younger : Nat) (stage : String) (term : Pattern) :
    canStrengthenTo younger (.apply "PcCallSuffix" [.apply stage [],term]) = canStrengthenTo younger term := by
  simp [canStrengthenTo,wireClosed,hasAmbientOffset]

private theorem open_shape (younger : Nat) (mode sort : String) (term : Pattern) :
    canStrengthenTo younger (.apply "PcCallOpen" [.apply mode [],.apply sort [],.apply "PcBinder" [term]]) =
      canStrengthenTo (younger+1) term := by
  simp [canStrengthenTo,wireClosed,hasAmbientOffset]

private theorem scope_shape (younger : Nat) (inner : Pattern) :
    canStrengthenTo younger (.apply "PcCallScope" [.apply "PcBinder" [inner]]) = canStrengthenTo (younger+1) inner := by
  simp [canStrengthenTo,wireClosed,hasAmbientOffset]

/-- Shrinking the outer scope preserves a call exactly when its decoded
subject fits the remaining binders. Relative ambient offsets prevent
this strengthening since their decoded indices include the old scopeDepth. -/
theorem readKey_strengthen {p : Program} {older younger : Nat} (narrow : younger < older)
    (raw : Pattern) {call : Request} {atDepth : Nat}
    (read : readKey p .outer older raw = .ok (call,atDepth)) :
    atDepth = older + scopeDepth raw ∧
      canStrengthenTo younger raw = call.term.isWellScopedAt (younger + scopeDepth raw) ∧
      (call.term.isWellScopedAt (younger + scopeDepth raw) = true →
        readKey p .outer younger raw = .ok (call,younger + scopeDepth raw)) := by
  generalize input : raw = key at read ⊢
  rw [readKey.eq_def] at read ⊢
  split at read
  next mode sort subject =>
    cases got : readEntry p .outer older mode sort subject with
    | error why => simp [got,bind,Except.bind] at read
    | ok request =>
      obtain ⟨rfl,rfl⟩ : request = call ∧ older = atDepth := by
        simpa [got,bind,Except.bind,pure,Except.pure] using read
      obtain ⟨stable,available⟩ := entry_read_narrow narrow got
      refine ⟨rfl,?_,?_⟩
      · change canStrengthenTo younger (.apply "PcCallEntry" [.apply mode [],.apply sort [],subject]) =
          request.term.isWellScopedAt younger
        rw [entry_shape,stable]
      · intro fits
        have narrowed := available fits
        rw [narrowed]
        rfl
  next stage subject =>
    cases got : subjectIn p .outer older subject with
    | error why => simp [got,bind,Except.bind] at read
    | ok value =>
      cases staged : suffixAt p stage value with
      | error why => simp [got,staged,bind,Except.bind] at read
      | ok pair =>
        obtain ⟨mode,position⟩ := pair
        obtain ⟨rfl,rfl⟩ : (⟨mode,value,(p.interface.word mode value).drop position⟩ : Request) = call ∧
            older = atDepth := by
          simpa [got,staged,bind,Except.bind,pure,Except.pure] using read
        obtain ⟨stable,available⟩ := subject_read_narrow narrow got
        refine ⟨rfl,?_,?_⟩
        · change canStrengthenTo younger (.apply "PcCallSuffix" [.apply stage [],subject]) =
            value.isWellScopedAt younger
          rw [suffix_shape,stable]
        · intro fits
          have narrowed := available fits
          simp only [narrowed,staged,bind,Except.bind,pure,Except.pure]
          rfl
  next mode sort subject =>
    by_cases usesBinders : (betaNames p).isSome = true
    · cases got : readEntry p .outer (older+1) mode sort subject with
      | error why => simp [got,usesBinders,bind,Except.bind] at read
      | ok request =>
        obtain ⟨rfl,rfl⟩ : request = call ∧ older+1 = atDepth := by
          simpa [got,usesBinders,bind,Except.bind,pure,Except.pure] using read
        obtain ⟨stable,available⟩ := entry_read_narrow (Nat.succ_lt_succ narrow) got
        refine ⟨rfl,?_,?_⟩
        · simpa only [open_shape,scopeDepth] using stable
        · intro fits
          have narrowed := available (by simpa only [scopeDepth] using fits)
          simp [narrowed,usesBinders,scopeDepth,bind,Except.bind,pure,Except.pure]
    · simp [usesBinders,bind,Except.bind,throw] at read
  next inner =>
    by_cases usesBinders : (betaNames p).isSome = true
    · have got : readKey p .outer (older+1) inner = .ok (call,atDepth) := by
        simpa [usesBinders,bind,Except.bind,pure,Except.pure] using read
      obtain ⟨endAt,stable,available⟩ := readKey_strengthen (Nat.succ_lt_succ narrow) inner got
      have olderDepth : older + scopeDepth (.apply "PcCallScope" [.apply "PcBinder" [inner]]) =
          older + 1 + scopeDepth inner := by simp only [scopeDepth]; omega
      have youngerDepth : younger + scopeDepth (.apply "PcCallScope" [.apply "PcBinder" [inner]]) =
          younger + 1 + scopeDepth inner := by simp only [scopeDepth]; omega
      refine ⟨endAt.trans olderDepth.symm,?_,?_⟩
      · rw [scope_shape,youngerDepth]; exact stable
      · rw [youngerDepth]
        intro fits
        simpa [usesBinders,bind,Except.bind,pure,Except.pure] using available fits
    · simp [usesBinders,bind,Except.bind,throw] at read
  next => contradiction
termination_by sizeOf raw
decreasing_by rw [input]; simp_wf; omega

/-- The observed key denotes the same call. Any remaining outer
envelopes are bounded by the loose indices of that source subject. -/
theorem readKey_dropVacuousScopes {p : Program} (raw : Pattern) {call : Request} {atDepth : Nat}
    (read : readKey p .outer 0 raw = .ok (call,atDepth)) :
    readKey p .outer 0 (dropVacuousScopes raw) = .ok (call,scopeDepth (dropVacuousScopes raw)) ∧
      scopeDepth (dropVacuousScopes raw) ≤ call.term.looseBVarRange := by
  have originalRead := read
  generalize input : raw = key at read originalRead ⊢
  rw [readKey.eq_def] at read
  split at read
  next mode sort subject =>
    cases got : readEntry p .outer 0 mode sort subject with
    | error why => simp [got,bind,Except.bind] at read
    | ok request =>
      obtain ⟨_,rfl⟩ : request = call ∧ 0 = atDepth := by
        simpa [got,bind,Except.bind,pure,Except.pure] using read
      have unchanged : dropVacuousScopes (.apply "PcCallEntry" [.apply mode [],.apply sort [],subject]) =
          .apply "PcCallEntry" [.apply mode [],.apply sort [],subject] := by
        rw [dropVacuousScopes.eq_def]
        split <;> first | rfl | simp_all
      rw [unchanged]
      exact ⟨originalRead, Nat.zero_le _⟩
  next stage subject =>
    cases got : subjectIn p .outer 0 subject with
    | error why => simp [got,bind,Except.bind] at read
    | ok value =>
      cases staged : suffixAt p stage value with
      | error why => simp [got,staged,bind,Except.bind] at read
      | ok pair =>
        obtain ⟨mode,position⟩ := pair
        obtain ⟨_,rfl⟩ : (⟨mode,value,(p.interface.word mode value).drop position⟩ : Request) = call ∧
            0 = atDepth := by
          simpa [got,staged,bind,Except.bind,pure,Except.pure] using read
        have unchanged : dropVacuousScopes (.apply "PcCallSuffix" [.apply stage [],subject]) =
            .apply "PcCallSuffix" [.apply stage [],subject] := by
          rw [dropVacuousScopes.eq_def]
          split <;> first | rfl | simp_all
        rw [unchanged]
        exact ⟨originalRead, Nat.zero_le _⟩
  next mode sort subject =>
    by_cases binder : (betaNames p).isSome = true
    · cases got : readEntry p .outer 1 mode sort subject with
      | error why => simp [binder,got,bind,Except.bind] at read
      | ok request =>
        obtain ⟨rfl,rfl⟩ : request = call ∧ 1 = atDepth := by
          simpa [binder,got,bind,Except.bind,pure,Except.pure] using read
        obtain ⟨fits,available⟩ := entry_read_narrow (younger := 0) (by decide) got
        by_cases safe : canStrengthenTo 0 subject = true
        · have closed := available (fits ▸ safe)
          simp only [dropVacuousScopes,safe,ite_true]
          constructor
          · rw [readKey.eq_def]
            simp only [closed,bind,Except.bind,pure,Except.pure]
            rfl
          · exact Nat.zero_le _
        · simp only [dropVacuousScopes,ite_eq_right safe]
          refine ⟨originalRead,?_⟩
          have needs : ¬ request.term.looseBVarRange ≤ 0 := by
            intro tooSmall
            exact safe (fits.trans ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr tooSmall))
          exact Nat.pos_of_ne_zero (fun zero => needs (Nat.le_of_eq zero))
    · simp [binder,bind,Except.bind,throw] at read
  next inner =>
    by_cases binder : (betaNames p).isSome = true
    · have got : readKey p .outer 1 inner = .ok (call,atDepth) := by
        simpa [binder,bind,Except.bind,pure,Except.pure] using read
      obtain ⟨endAt,fits,available⟩ := readKey_strengthen (younger := 0) (by decide) inner got
      by_cases safe : canStrengthenTo 0 inner = true
      · simp only [dropVacuousScopes,safe,ite_true]
        exact readKey_dropVacuousScopes inner (available (fits ▸ safe))
      · simp only [dropVacuousScopes,ite_eq_right safe]
        have depthSame : atDepth = scopeDepth inner + 1 := by omega
        refine ⟨by simpa only [scopeDepth,← depthSame] using originalRead,?_⟩
        have needs : ¬ call.term.looseBVarRange ≤ scopeDepth inner := by
          intro tooSmall
          exact safe (fits.trans ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)))
        have strict := Nat.lt_of_not_ge needs
        simpa only [scopeDepth] using Nat.succ_le_of_lt strict
    · simp [binder,bind,Except.bind,throw] at read
  next => contradiction
termination_by sizeOf raw
decreasing_by rw [input]; simp_wf; omega

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.ScopeStrengthening
