module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementBinders
public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSelection

/-!
# Checked uses of variable-width judgments in a dependent program

Ordinary and variadic hypotheses are checked by the same movement
program. A finite list of further queries can contribute more widths.
This gives a finite checking problem for each submission. Formation
at one width does not certify an unchecked instance at another.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Variadic

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open JudgmentTelescopes (Library)
open LbnfDecode (Decode)
open ModuleGrammar (Files)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic (Reading preserved users)

variable (raw : Files Atom) (pick : Option String) (extra : List Judgments.Call)

structure Checked where
  input : Reading raw.library raw.main pick extra
  theory : Theory
  formation : Receipts theory.declarations
  issued : compile input.selection Binders.advise = .ok theory
  registered : replay theory.entry theory.declarations formation

def issue : Decode (Checked raw pick extra) := do
  let input ← Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic.select
    raw.library raw.main pick extra
  match issued : compile input.selection Binders.advise with
  | .error msg => throw msg
  | .ok t =>
    let some h := propose t.entry (allowance t.entry) t.declarations
      | throw "incomplete formation of an indexed field"
    if ok : replay t.entry t.declarations h then return ⟨input,t,h,issued,ok⟩
    else throw "field formation failed to replay"

variable {raw pick extra} (t : Checked raw pick extra)

theorem formed : t.theory.Formed :=
  t.theory.verified.mp ⟨t.formation,t.registered⟩

theorem original : t.theory.source = t.input.selection := by
  have h := t.issued
  unfold compile at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · exact congrArg Theory.source (Except.ok.inj h).symm

theorem positions :
    List.Forall₂ t.input.slots.Preserved
      (t.input.syntaxParts.flatMap Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic.Part.sites)
      t.theory.source.sites := by
  rw [original]
  exact preserved t.input

/-- Resolving a header by arity is followed by checking the actual
arguments. Arity alone gives no authority to use a query. -/
structure RequestAt (surface : Judgments.Call) where
  selected : Judgments.Call
  application : Call t.theory.judgments 0
  renamed : t.input.slots.call surface = .ok selected
  read : readCall t.theory.entry t.theory.judgments (fun _ => none) selected = some application
  formation : Receipts (application.requirements .nil)
  registered : replay t.theory.entry (application.requirements .nil) formation

def request (surface : Judgments.Call) : Decode (RequestAt t surface) := do
  match named : t.input.slots.call surface with
  | .error msg => throw msg
  | .ok c =>
    let T := t.theory
    match seen : readCall T.entry T.judgments (n := 0) (fun _ => none) c with
    | none => throw "unresolved arguments"
    | some q =>
      let obligations := q.requirements .nil
      let some h := propose T.entry (allowance T.entry) obligations
        | throw "missing argument formation"
      if verified : replay T.entry obligations h then
        return ⟨c,q,named,seen,h,verified⟩
      else throw "argument formation did not replay"

variable {t} {surface : Judgments.Call}

theorem arguments (r : RequestAt t surface) :
    r.selected.args = surface.args ∧
    FormationSensitive.CtxMor (rules t.theory.entry)
      (t.theory.judgments.get r.application.index).telescope .nil r.application.values :=
  ⟨(t.input.slots.retains r.renamed).1,
   ((Call.checked t.theory.entry .nil r.application).mp ⟨r.formation,r.registered⟩).2⟩

def ask (r : RequestAt t surface) : Query t.theory :=
  ⟨0,.nil,[],.judgment r.application⟩

theorem replay_iff (r : RequestAt t surface) :
    (∃ h log, accept t.theory (ask r) h log) ↔
      Valid t.theory.entry (ask r).requirements ∧ Derives t.theory (ask r) := by
  rw [accept_iff]
  exact and_iff_right (formed t)

theorem at_header {ds : Signature} {entry : Entry} {c : Judgments.Call} {q : Call ds 0}
    (read : readCall entry ds (fun _ => none) c = some q) :
    (ds.get q.index).header.name = c.head ∧
    q.index.val = ds.findIdx (fun d => d.header.name == c.head) := by
  simp only [readCall] at read
  split at read
  · rename_i h
    obtain ⟨xs,_,found⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨values,_,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    exact ⟨eq_of_beq (List.findIdx_getElem (p := fun d : Declaration => d.header.name == c.head)
      (xs := ds) (w := h)),rfl⟩
  · contradiction

/-- Two uses share a checking position exactly when they ask for
the same family and shape. This property places no equality demand
on the values of the two arguments. -/
theorem same_position {x y : Judgments.Call} (a : RequestAt t x) (b : RequestAt t y) :
    a.application.index = b.application.index ↔ t.input.slots.locate x = t.input.slots.locate y := by
  rw [← t.input.slots.reflects a.renamed b.renamed]
  obtain ⟨left,p⟩ := at_header a.read
  obtain ⟨right,q⟩ := at_header b.read
  constructor
  · intro eq
    rw [← left,← right,eq]
  · intro same
    exact Fin.ext (by rw [p,q,same])

/-- A checked source use recovers all of the caller's displayed
arguments, including its scope annotations. -/
theorem unaltered (r : RequestAt t surface) :
    ∃ k ∈ t.input.slots.keys, k.1 = surface.head ∧
      t.input.slots.locate surface = some k ∧
      (t.theory.judgments.get r.application.index).header.name =
        Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic.position t.input.slots.keys k ∧
      r.selected.args = surface.args := by
  obtain ⟨args,k,inside,name,eq,id⟩ := t.input.slots.retains r.renamed
  exact ⟨k,inside,name,eq,(at_header r.read).1.trans id,args⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Variadic
