module

public import Mettapedia.GSLT.Compilation.Correctness.RelationReads
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls

/-!
# The judgments of a conditional rewrite

A computation can occur as a premise of an inference. A condition of
a rewrite can in turn ask for a judgment. Both are positive calls in
one inductive system. In particular a cycle without a base case has no
derivation.

The source uses the ordinary schematic step. Its relation environment
can be extended by any finite family of judgments established in the
calling context. In the program, a computation has exactly the ports
in its execution. Each port reads an ambient fact or cites a subproof
of a judgment. Repetition and order belong to the derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentConditions

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.TypeTheory.JudgmentDerivation
open RelationReads

variable {Context Judgment Instance Site : Type}

inductive Goal (Context Judgment : Type) where
  | prove (j : Judgment)
  | step (context : Context) (source target : Pattern)

/-- A judgment includes its own local assumptions. An inference can
ask a premise in an extended context. The interpretation of a guard
identifies the requested sequent, without establishing it. -/
structure Rules (Context Judgment Instance Site : Type) where
  language : Context → LanguageDef.Source
  equality : Context → Setoid Pattern
  ambient : Context → Engine.RelationEnv
  request : Context → Use → Judgment → Prop
  origin : Instance → Site
  head : Instance → Judgment
  body : Instance → List (Goal Context Judgment)

namespace Rules

variable (R : Rules Context Judgment Instance Site)
local notation "Query" => Goal Context Judgment

def enabled (D : Query → Prop) (γ : Context) (u : Use) : Prop :=
  ∃ j, R.request γ u j ∧ D (.prove j)

structure Closed (D : Query → Prop) : Prop where
  infer : ∀ i, (∀ q ∈ R.body i, D q) → D (.prove (R.head i))
  move : ∀ γ s t w, Supplied (R.ambient γ) (R.enabled D γ) (R.language γ) (R.equality γ) s w t →
    D (.step γ s t)

def Derives (q : Query) : Prop := ∀ D, R.Closed D → D q

/-- Only the actual list of reads is made available in a replay.
The trace is on the compiled higher-order step. -/
structure Run (γ : Context) (s t : Pattern) where
  index : Nat
  assignment : Bindings
  children : List Witness
  inputs : List Use
  history : List (EventAt (R.equality γ) (extend .empty inputs) (R.language γ))
  executes : Executes (R.equality γ) (R.language γ) (extend .empty inputs)
    s (.rule index assignment children) t history
  exactReads : reads history = inputs

/-- Each position chooses its own justification even when two reads
are equal. -/
inductive Wiring (γ : Context) : List Use → Type where
  | nil : Wiring γ []
  | ambient {u us} (found : Available (R.language γ) (R.ambient γ) u)
      (rest : Wiring γ us) : Wiring γ (u :: us)
  | ask {u us} (j : Judgment) (site : R.request γ u j)
      (rest : Wiring γ us) : Wiring γ (u :: us)

variable {R} {γ : Context}

def Wiring.ports : {us : List Use} → R.Wiring γ us → List Query
  | _, .nil => []
  | _, .ambient _ rest => rest.ports
  | _, .ask j _ rest => .prove j :: rest.ports

theorem wiring_iff (D : Query → Prop) (us : List Use) :
    (∃ h : R.Wiring γ us, ∀ q ∈ h.ports, D q) ↔
      ∀ u ∈ us, Available (R.language γ) (R.ambient γ) u ∨ R.enabled D γ u := by
  induction us with
  | nil => exact ⟨fun _ _ h => by contradiction,fun _ => ⟨.nil,by simp [Wiring.ports]⟩⟩
  | cons u us ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨wire,all⟩
      cases wire with
      | ambient yes rest => exact ⟨.inl yes,rest,all⟩
      | ask j yes rest =>
        rw [Wiring.ports,List.forall_mem_cons] at all
        exact ⟨.inr ⟨j,yes,all.1⟩,rest,all.2⟩
    · rintro ⟨yes,rest,all⟩
      rcases yes with found | ⟨j,request,ok⟩
      · exact ⟨.ambient found rest,all⟩
      · exact ⟨.ask j request rest, List.forall_mem_cons.mpr ⟨ok,all⟩⟩

variable (R)

/-- The only two sources of an operation are a declared inference
instance and an execution of a declared rewrite. -/
inductive Rule : Query → Type where
  | infer (i : Instance) : Rule (.prove (R.head i))
  | move {γ s t} (run : R.Run γ s t) (wiring : R.Wiring γ run.inputs) : Rule (.step γ s t)

variable {R}

def Rule.ports : {q : Query} → R.Rule q → List Query
  | _, .infer i => R.body i
  | _, .move _ wiring => wiring.ports

def Rule.site : {q : Query} → R.Rule q → Site ⊕ Nat
  | _, .infer i => .inl (R.origin i)
  | _, .move run _ => .inr run.index

variable (R)

/-- A source consequence and an enabled compiled operation coincide
for every provisional family of answers, before taking either closure. -/
theorem move_iff (D : Query → Prop) (γ : Context) (s t : Pattern) :
    (∃ w, Supplied (R.ambient γ) (R.enabled D γ) (R.language γ) (R.equality γ) s w t) ↔
    ∃ r : R.Rule (.step γ s t), ∀ q ∈ r.ports, D q := by
  constructor
  · rintro ⟨w,ok⟩
    obtain ⟨env,trace,run,good⟩ := supplied_iff.mp ok
    have valid := (executes_iff (env := env) (l := R.language γ) (T := R.equality γ) (s := s) (w := w) (t := t)).mp ⟨_,run⟩
    cases valid with
    | equationalRule present seen premises finish =>
      obtain ⟨other,replayed,exactReads⟩ := restrict run
      obtain ⟨wiring,all⟩ := (wiring_iff D _).mpr good
      exact ⟨.move ⟨_,_,_,reads trace,other,replayed,exactReads⟩ wiring,all⟩
  · rintro ⟨r,all⟩
    cases r with
    | move run wiring =>
      refine ⟨_,supplied_iff.mpr ⟨_,_,run.executes,?_⟩⟩
      rw [run.exactReads]
      exact (wiring_iff D _).mp ⟨wiring,all⟩

theorem closed_iff (D : Query → Prop) :
    R.Closed D ↔ ∀ q, ∀ r : R.Rule q, (∀ p ∈ r.ports, D p) → D q := by
  constructor
  · intro done q r all
    cases r with
    | infer i => exact done.infer i all
    | move run wiring =>
      obtain ⟨w,yes⟩ := (R.move_iff D _ _ _).mpr ⟨.move run wiring,all⟩
      exact done.move _ _ _ w yes
  · intro done
    refine ⟨fun i all => done _ (.infer i) all,?_⟩
    intro γ s t w yes
    obtain ⟨r,all⟩ := (R.move_iff D γ s t).mp ⟨w,yes⟩
    exact done _ r all

def signature : Signature where
  Judgment := Query
  Rule := R.Rule
  Premise r := Fin r.ports.length
  hypothesis r i := r.ports.get i

def layout : JudgmentCalls.Layout R.signature where
  Site := Site ⊕ Nat
  site r := Rule.site r
  count r := (Rule.ports r).length
  port _ := Equiv.refl _

theorem derivation_iff (q : Query) : R.Derives q ↔ Nonempty (Derivation R.signature q) := by
  constructor
  · intro h
    apply h (fun p => Nonempty (Derivation R.signature p))
    rw [closed_iff]
    intro p r one
    exact ⟨.node r (fun i => Classical.choice (one _ (List.get_mem r.ports i)))⟩
  · rintro ⟨proof⟩ D closed
    have applyRule := (R.closed_iff D).mp closed
    refine Derivation.rec (motive := fun p _ => D p) ?_ proof
    intro j r children ih
    apply applyRule j r
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ih i

theorem answers_iff (q : Query) :
    (∃ t, JudgmentCalls.returns R.layout q t) ↔ R.Derives q :=
  (JudgmentCalls.answers_iff R.layout q).trans (R.derivation_iff q).symm

theorem replay_iff (q : Query) (tree : JudgmentCalls.Tree R.signature) :
    JudgmentCalls.returns R.layout q tree ↔ ∃! d : Derivation R.signature q,
      JudgmentCalls.emit R.layout d = tree :=
  JudgmentCalls.returns_iff R.layout q tree

#print axioms move_iff
#print axioms answers_iff
#print axioms replay_iff

end Rules
end Mettapedia.GSLT.Compilation.Correctness.JudgmentConditions
