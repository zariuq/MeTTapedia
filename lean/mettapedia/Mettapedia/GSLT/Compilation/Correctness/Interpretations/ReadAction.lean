module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadPorts
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionRegistry
public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservations

/-!
# From a family generator to a typed action on sequents

The two argument declarations of an arrow determine a pair of installed
programs. A single interpreter reads the written label in their signatures.
It checks all constants and judgment calls, including the implicit ones.
No premise about the action on individual questions is required. Rule and
provider preservation will additionally depend on the declared actions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)
open OperatorSubstitution (registry registry_at headImage)

variable {r : ModuleGrammar.Reader} {x y : Program} {v w : Vertex} {h : Hop}
    {label : Atom} {n : Nat}

abbrev MapOf (x y : Program) := OpenAction x.root.judgments y.root.judgments

def action (h : Hop) (x y : Program) : Option (MapOf x y) := do
  let symbols ← registry x.root.entry y.root.entry h
  withPorts h x y symbols

theorem action_iff {a : MapOf x y} :
    action h x y = some a ↔ registry x.root.entry y.root.entry h = some a.symbols ∧
      ∀ i, portCall h y (x.root.judgments.get i) = some (a.ports i) := by
  simp [action,Option.bind_eq_some_iff,withPorts_iff]

/-- Every registration participates, even if its spelling never occurs
in any question in the diagram. -/
theorem acts_on_all {a : MapOf x y} (seen : action h x y = some a) :
    (∀ row ∈ (program x.root.entry).profiles,
      headImage x.root.entry y.root.entry h row.1 = some (a.symbols row.1)) ∧
    ∀ i, portCall h y (x.root.judgments.get i) = some (a.ports i) := by
  obtain ⟨symbols,ports⟩ := action_iff.mp seen
  exact ⟨fun _ member => registry_at symbols member,ports⟩

abbrev ActionOf (x y : Program) :=
  {a : MapOf x y // OpenAction.Typed x.root.signature y.root.signature a}

def ActionOf.claim (a : ActionOf x y) (q : x.Claim) : y.Claim :=
  ⟨a.val.sequent q.val,a.property.sequent q.property⟩

def ActionOf.state (a : ActionOf x y) (p : x.State) : y.State :=
  ⟨a.val.point p.val,OpenAction.Typed.point a.property p.property⟩

theorem ActionOf.shape (a : ActionOf x y) (q : x.Claim) :
    Motion.observe (a.claim q).val = (Motion.observe q.val).map a.val.point :=
  a.val.observe q.val

theorem sourceFormed (x : Submission) : Formed x.program.root.signature :=
  ⟨x.stage.formed.constants,x.stage.formed.judgments,by simp [Motion.Theory.signature]⟩

def atRank (h : Hop) (x y : Program) (n : Nat) : Option (ActionOf x y) := do
  let a ← action h x y
  if ok : (resolveChecks y.root.entry (OpenAction.checks x.root.signature y.root.signature a) n).isSome
  then
    return ⟨a,OpenAction.checked (by
      obtain ⟨e,read⟩ := Option.isSome_iff_exists.mp ok
      exact (replay_iff _ _).mp ⟨e,resolves _ _ read⟩)⟩
  else none

theorem atRank_iff {a : ActionOf x y} :
    atRank h x y n = some a ↔ action h x y = some a.val ∧
      (resolveChecks y.root.entry (OpenAction.checks x.root.signature y.root.signature a.val) n).isSome := by
  unfold atRank
  constructor
  · intro parsed
    obtain ⟨f,seen,ok⟩ := Option.bind_eq_some_iff.mp parsed
    split at ok
    · cases Option.some.inj ok
      exact ⟨seen,by assumption⟩
    · contradiction
  · rintro ⟨seen,typed⟩
    refine Option.bind_eq_some_iff.mpr ⟨_,seen,?_⟩
    rw [dite_eq_left typed]
    rfl

theorem atRank_eventually (x : Submission) {a : ActionOf x.program y} :
    (∃ limit, ∀ k ≥ limit, atRank h x.program y k = some a) ↔
      action h x.program y = some a.val := by
  constructor
  · rintro ⟨k,all⟩
    exact (atRank_iff.mp (all k le_rfl)).1
  · intro seen
    obtain ⟨k,checks⟩ := (OpenAction.eventually_checked (sourceFormed x)).mpr a.property
    exact ⟨k,fun i hi => atRank_iff.mpr ⟨seen,checks i hi⟩⟩

/-- Only the addresses change when the same interpretation is read at
another occurrence of the same installed source and target. -/
theorem relocate (ok : readHop r v w x y label = .ok h) (s t : Vertex) :
    readHop r s t x y label = .ok {h with before := s, after := t} := by
  obtain ⟨_,a,b,c,fields,⟨ks,ss,fs,ms⟩,⟨ko,so,fo,mo⟩,⟨km,sm,fm,mm⟩⟩ :=
    readHop_source ok
  have name := (readHop_source ok).endpoints.2.2
  simp only [readHop,fields,fs,ms,fo,mo,fm,mm,unique,ks,ko,km,↓reduceIte,
    bind,Except.bind,pure,Except.pure,name]

theorem relocated_rank (s t : Vertex) :
    atRank {h with before := s, after := t} x y n = atRank h x y n := by
  rfl

/-- A parser for a written label can use any local address to read it.
The declaration theorem below identifies the actual generator in the plan. -/
def interpret (r : ModuleGrammar.Reader) (base : Vertex) (n : Nat) : Interpret :=
  fun x y label q => do
    let h ← readHop r base base x.program y.program label
    let some a := atRank h x.program y.program n | throw "no typed interpretation at this rank"
    return a.claim q

theorem written {x y : Submission} {a : ActionOf x.program y.program}
    (seen : readHop r v w x.program y.program label = .ok h)
    (approved : atRank h x.program y.program n = some a)
    (base : Vertex) (q : x.Claim) :
    interpret r base n x y label q = .ok (a.claim q) := by
  simp only [interpret,relocate seen base base,relocated_rank,approved,
    bind,Except.bind,pure,Except.pure]

#print axioms acts_on_all
#print axioms atRank_eventually
#print axioms written

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
