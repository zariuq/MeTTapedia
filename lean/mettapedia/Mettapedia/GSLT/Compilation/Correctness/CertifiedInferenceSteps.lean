module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceSupport
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveGate

/-!
# Cofinal tests for step, path, conversion and apartness premises

The interpretation is fixed by the installed language, step mode
and external environment. Increasing the
witness budget changes only the test for an instance. A successful
test and its exact dependent derivation persist at every larger budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep EngineCoded.Schematic
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.JudgmentDerivation (Algebra Derivation interpret)
open Mettapedia.Computability

structure Steps where
  headers : List Declaration
  rules : List Judgments.Inference
  env : Engine.RelationEnv
  language : LanguageDef.Source
  mode : Paths.Mode := .presentation

def selectedSteps {input : ModuleGrammar.Files String} {q : Request}
    (a : ModuleAt input q) (e : Engine.RelationEnv) (mode : Paths.Mode := .presentation) : Steps :=
  ⟨FormationLaws.declarations a.family,a.family.inferences,e,a.definition,mode⟩

namespace Steps

variable (s : Steps)

def supplied (offers : s.mode.Offers) : Family :=
  ⟨s.headers,s.rules,s.mode.gate s.env s.language offers⟩

def atBound (n : Nat) : Family := s.supplied (s.mode.generate n)

abbrev system := (s.atBound 0).system

def Proper {q : s.system.Judgment} : s.system.Rule q → Prop
  | .inl v => v.idx < q.hyps.length
  | .inr ⟨i,d⟩ =>
    Family.Complete ((s.rules.get i).context.map Prod.fst) d.assign ∧
    Family.Scoped q.vars d.assign

def assignment : Algebra s.system where
  Carrier _ := Prop
  conclude := fun {_} r sub => s.Proper r ∧ ∀ j, sub j

abbrev Representable {q : s.system.Judgment} (d : Derivation s.system q) : Prop :=
  interpret s.assignment d

theorem guard_mono {n m : Nat} (le : n ≤ m)
    {c : Judgments.Claim} {A B : TypeExpr} {x y : Pattern} {depth : Nat}
    (ok : (s.atBound n).gate.check c A B x y depth) :
    (s.atBound m).gate.check c A B x y depth := by
  exact s.mode.test_mono s.env s.language le (x := (A,x)) (y := (B,y)) ok

theorem permit_mono {n m : Nat} (le : n ≤ m) {a : Assign Pattern} {c : Condition}
    (ok : (s.atBound n).permitted a c) :
    (s.atBound m).permitted a c := by
  unfold Family.permitted at ok ⊢
  split at ok
  · rename_i x y left right
    have left' : (s.atBound m).object.read c.input (names c.scope) a c.left = some x := left
    have right' : (s.atBound m).object.read c.output (names c.scope) a c.right = some y := right
    rw [left',right']
    exact s.guard_mono le ok
  · contradiction

theorem activate_mono {n m : Nat} (le : n ≤ m) {q : s.system.Judgment}
    {i : Fin s.rules.length} {args : Values}
    {inst : Instance (s.atBound 0).object s.headers (s.rules.get i) q.concl}
    (hit : (s.atBound n).activate q i args = some inst) :
    (s.atBound m).activate q i args = some inst := by
  obtain ⟨decl,scope,same,valid⟩ := ((s.atBound n).activate_iff args inst).mp hit
  exact ((s.atBound m).activate_iff args inst).mpr
    ⟨decl,scope,same,fun c h => s.permit_mono le (valid c h)⟩

variable {n m : Nat}

mutual
theorem replay_mono (le : n ≤ m) (p : Receipt) {q : s.system.Judgment} {d : Derivation s.system q}
    (h : (s.atBound n).replay q p = some d) : (s.atBound m).replay q p = some d := by
  cases p with
  | hyp i =>
    erw [Family.replay] at h ⊢
    obtain ⟨index,seen,eq⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨index,seen,Eq.trans ?_ eq⟩
    apply congrArg some
    congr 1
    funext j
    nomatch j
  | rule i args kids =>
    erw [Family.replay] at h ⊢
    by_cases valid : i < s.rules.length
    · erw [dite_eq_left valid] at h ⊢
      obtain ⟨inst,read,tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨children,seen,eq⟩ := Option.bind_eq_some_iff.mp tail
      exact Option.bind_eq_some_iff.mpr ⟨inst,s.activate_mono le read,
        Option.bind_eq_some_iff.mpr ⟨children,forest_mono le kids seen,eq⟩⟩
    · erw [dite_eq_right valid] at h
      contradiction
termination_by structural p

theorem forest_mono (le : n ≤ m) (ds : List Receipt) {qs : List s.system.Judgment}
    {children : ∀ i, Derivation s.system (qs.get i)}
    (h : (s.atBound n).forest qs ds = some children) :
    (s.atBound m).forest qs ds = some children := by
  cases ds with
  | nil =>
    cases qs with
    | nil => exact h
    | cons => contradiction
  | cons p ds =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      erw [Family.forest] at h ⊢
      obtain ⟨d,seen,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp more
      exact Option.bind_eq_some_iff.mpr ⟨d,replay_mono le p seen,
        Option.bind_eq_some_iff.mpr ⟨tail,forest_mono le ds rest,eq⟩⟩
termination_by structural ds
end

end Steps
end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
