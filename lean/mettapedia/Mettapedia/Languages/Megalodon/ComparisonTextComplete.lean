module

public import Mettapedia.Languages.Megalodon.ComparisonTextSound

/-!
# What the comparison decides, the emitted program finds

`ComparisonTextSound` shows that the program emitted for Megalodon's conversion says nothing false. Here it is shown to say
everything: its store carries out every rule of the abstract comparison (`held_closed`), so it holds the answer to every
question the comparison decides.

A run needs its terms to have the shapes the program knows, and every name in them to be defined or to be listed as folded
(`Runnable`). The store then evaluates a term as the comparison does (`moves`, `halts`), with the substitutions done by the
library, and each abstract rule is one or a few firings (`carries_same` to `carries_again`). The answer to the question of the run is its verdict (`verdict_given`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar instantiateBVarAt)
open Mettapedia.GSLT.Control.Comparison (Frame End Language)
open Mettapedia.GSLT.Compilation
open ProgramText
open ProgramText.Scope (zero succ two three clauses)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.PortRules (str cells)
open EvaluationLocalWords.Payload (raw args opt raw_injective)
open EvaluationComparison (Key)

/-! ## What a run needs of its terms -/

/-- The terms a machine can evaluate. -/
inductive Shape : Pattern → Prop
  /-- An application to a term. -/
  | app (f x : Pattern) : Shape (.apply "App" [f, x])
  /-- An application to a type. -/
  | typeApp (f a : Pattern) : Shape (.apply "TypeApp" [f, a])
  /-- A value. -/
  | value (v : Val) : Shape v.term
  /-- A bound variable. -/
  | bound (i : ℕ) : Shape (.bvar i)
  /-- A constant. -/
  | named (x : Pattern) : Shape (.apply "Named" [x])
  /-- A primitive. -/
  | prim (ts : List Pattern) : Shape (.apply "Prim" ts)

/-- **Terms a run can go on with**: `Good` of terms to compare, and `Runs` of a term under frames. A name that is not
defined is `folded`. -/
structure Runnable (L : Language Pattern Key) (definitions : List (ℕ × Pattern × Pattern)) (folded : List Pattern)
    (Good : Pattern → Prop) (Runs : Pattern → List Around → Prop) : Prop where
  /-- A term is evaluated. -/
  start {a : Pattern} : Good a → Runs a []
  /-- It has one of the shapes. -/
  shape {t : Pattern} {fs : List Around} : Runs t fs → Shape t
  /-- The function of an application. -/
  app {f x : Pattern} {fs : List Around} : Runs (.apply "App" [f, x]) fs → Runs f (.app x :: fs)
  /-- The function of an application to a type. -/
  typeApp {f a : Pattern} {fs : List Around} : Runs (.apply "TypeApp" [f, a]) fs → Runs f (.typeApp a :: fs)
  /-- The beta of terms. -/
  beta {a b x : Pattern} {fs : List Around} : Runs (Val.lam a b).term (.app x :: fs) → Runs (instantiateBVar x b) fs
  /-- The beta of types. -/
  typeBeta {a b : Pattern} {fs : List Around} : Runs (Val.typeLam b).term (.typeApp a :: fs) →
    Runs (instantiateBVar a b) fs
  /-- The parts of a value. -/
  parts {v : Val} : Runs v.term [] → ∀ p ∈ v.parts, Good p
  /-- The terms of the frames. -/
  argument {t x : Pattern} {fs : List Around} : Runs t fs → .app x ∈ fs → Good x
  /-- A head under its frames, applied to a new variable. -/
  eta {h : Pattern} {fs : List Around} : Runs h fs → Good (.apply "App" [liftBVars 0 1 (L.plug h (frames fs)), .bvar 0])
  /-- The same for a new type variable. -/
  typeEta {h : Pattern} {fs : List Around} : Runs h fs →
    Good (.apply "TypeApp" [liftBVars 0 1 (L.plug h (frames fs)), .bvar 0])
  /-- A name is defined, or it is folded. -/
  named {x : Pattern} {fs : List Around} : Runs (.apply "Named" [x]) fs →
    x ∈ folded ∨ ∃ i t, (i, x, t) ∈ definitions
  /-- A definition unfolds. -/
  unfold {x t : Pattern} {i : ℕ} {fs : List Around} : Runs (.apply "Named" [x]) fs → (i, x, t) ∈ definitions → Runs t fs

section Firing

variable {rules : List Rule} {start : Finset Atom} (installed : ∀ r ∈ comparison, r ∈ rules)

/-- Values for the variables of a rule, by name. -/
def values (named : List (String × Atom)) (x : String) : Atom := (named.lookup x).getD nil

attribute [local simp] state ended done stuck entry body none_ holds plain ComparisonText.compare
  compared yes no wait waitLeft waitRight meet pair pairs spine along differ ComparisonText.whole question verdict apart
  below tm nil cell ap con bv fv app typeApp lam typeLam imp all typeAll halt appFrame typeAppFrame eval returned reduce
  finished cells ask reply two three zero succ substitute_str values List.lookup

include installed in
/-- A rule of the comparison fires. -/
theorem fires {r : Rule} (listed : r ∈ comparison) (named : List (String × Atom))
    (checked : ∀ check ∈ r.checks, Holds (substitute (values named) check))
    (reads : ∀ a ∈ r.reads, substitute (values named) a ∈ store rules start) :
    ∀ a ∈ r.makes, substitute (values named) a ∈ store rules start :=
  store_fires (installed r listed) (values named) checked reads

/-- Fires the rule at a place of the list, under values for its variables. -/
macro "fire" k:num "with" named:term "from" here:term : tactic => `(tactic|
  simpa [comparison, machine, parts, questions, etas, common, startP, stackP, raw, args, opt_none, Val.term, Machine.pattern,
      EvaluationLocalWords.Payload.nat, Final.atom, pairList, bit] using
    fires installed (r := comparison[$k]) (List.getElem_mem (by decide)) $named
      (by simp [comparison, machine, parts, questions, etas, common])
      (by simpa [comparison, machine, parts, questions, etas, common, startP, stackP, raw, args, opt_none, Val.term, Machine.pattern,
        EvaluationLocalWords.Payload.nat, Final.atom, pairList, bit] using $here))

/-- The same for a rule with checks. -/
macro "fire" k:num "with" named:term "when" checks:term "from" here:term : tactic => `(tactic|
  simpa [comparison, machine, parts, questions, etas, common, startP, stackP, raw, args, opt_none, Val.term, Machine.pattern,
      EvaluationLocalWords.Payload.nat, Final.atom, pairList, bit] using
    fires installed (r := comparison[$k]) (List.getElem_mem (by decide)) $named
      (by simpa [comparison, machine, parts, questions, etas, common, holds_apart, holds_below, place] using $checks)
      (by simpa [comparison, machine, parts, questions, etas, common, startP, stackP, raw, args, opt_none, Val.term,
        Machine.pattern, EvaluationLocalWords.Payload.nat, Final.atom, pairList, bit] using $here))

/-! ## The evaluation -/

include installed in
/-- A value goes back to its frames. -/
theorem value_returns {x : Atom} (v : Val) {fs : List Around} (here : state x (raw (startP v.term fs)) ∈ store rules start) :
    state x (raw (Machine.returned v fs).pattern) ∈ store rules start := by
  cases v with
  | lam a b => fire 4 with [("v0", x), ("v1", raw a), ("v2", raw b), ("v3", raw (stackP fs))] from here
  | typeLam b => fire 5 with [("v0", x), ("v1", raw b), ("v2", raw (stackP fs))] from here
  | imp p q => fire 6 with [("v0", x), ("v1", raw p), ("v2", raw q), ("v3", raw (stackP fs))] from here
  | all a b => fire 7 with [("v0", x), ("v1", raw a), ("v2", raw b), ("v3", raw (stackP fs))] from here
  | typeAll b => fire 8 with [("v0", x), ("v1", raw b), ("v2", raw (stackP fs))] from here

variable {L : Language Pattern Key} {definitions : List (ℕ × Pattern × Pattern)} {folded : List Pattern}
  {Good : Pattern → Prop} {Runs : Pattern → List Around → Prop}

/-- The store says what waits at a head. -/
def Entered (L : Language Pattern Key) (stored : Set Atom) (h : Pattern) : Prop :=
  match L.waiting h with
  | none => entry (raw h) none_ ∈ stored
  | some (i, t) => entry (raw h) (body (place i) (raw t)) ∈ stored

/-- An end that the run can go on with. -/
def Reached (L : Language Pattern Key) (stored : Set Atom) (Good : Pattern → Prop) (Runs : Pattern → List Around → Prop) :
    Final → Prop
  | .value v => ∀ p ∈ v.parts, Good p
  | .stuck h fs => Runs h fs ∧ Entered L stored h

/-- The atoms a run starts with. -/
structure Started (definitions : List (ℕ × Pattern × Pattern)) (folded : List Pattern) (stored : Set Atom) : Prop where
  /-- The constructors no equation is about. -/
  plain {c : String} : c ∈ ["Imp", "All", "TypeAll"] → plain (str c) ∈ stored
  /-- The definitions. -/
  holds {i : ℕ} {x t : Pattern} : (i, x, t) ∈ definitions →
    holds (str "defined") (place i) (cell (raw x) (cell (raw t) nil)) ∈ stored
  /-- The names that stay folded. -/
  folded {x : Pattern} : x ∈ folded → entry (raw (.apply "Named" [x])) none_ ∈ stored

variable (library : ∀ c ∈ clauses id, ∀ r ∈ c.rules, r ∈ rules) (laws : Laws L definitions)
  (runs : Runnable L definitions folded Good Runs) (started : Started definitions folded (store rules start))
  (apart_ : ∀ x ∈ folded, ∀ i t, (i, x, t) ∉ definitions)

include installed runs started laws apart_ in
/-- A name has its entry. -/
theorem name_entered {x : Pattern} {fs : List Around} (running : Runs (.apply "Named" [x]) fs) :
    Entered L (store rules start) (.apply "Named" [x]) := by
  rcases runs.named running with stays | ⟨i, t, member⟩
  · have none : L.waiting (.apply "Named" [x]) = none := laws.folded fun y same i t => by
      simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      exact same ▸ apart_ x stays i t
    simp only [Entered, none]
    exact started.folded stays
  · simp only [Entered, laws.defined member]
    fire 51 with [("v0", place i), ("v1", raw x), ("v2", raw t)] from started.holds member

include installed library laws runs in
/-- **A run moves in the store as the comparison moves it.** -/
theorem moves {x : Atom} {t : Pattern} {fs : List Around} (running : Runs t fs)
    (here : state x (raw (startP t fs)) ∈ store rules start) {c : Pattern × List (Frame Pattern Key)}
    (moved : L.move t (frames fs) = .inl c) :
    ∃ (u : Pattern) (gs : List Around), c = (u, frames gs) ∧ Runs u gs ∧ state x (raw (startP u gs)) ∈ store rules start := by
  cases runs.shape running with
  | app f y =>
    rw [laws.app] at moved
    cases moved
    exact ⟨f, .app y :: fs, rfl, runs.app running, by
      fire 9 with [("v0", x), ("v1", raw f), ("v2", raw y), ("v3", raw (stackP fs))] from here⟩
  | typeApp f a =>
    rw [laws.typeApp] at moved
    cases moved
    exact ⟨f, .typeApp a :: fs, rfl, runs.typeApp running, by
      fire 11 with [("v0", x), ("v1", raw f), ("v2", raw a), ("v3", raw (stackP fs))] from here⟩
  | bound i => rw [laws.bound] at moved; cases moved
  | named y => rw [laws.atomic (.inl rfl)] at moved; cases moved
  | prim ts => rw [laws.atomic (.inr rfl)] at moved; cases moved
  | value v =>
    have back := value_returns installed v here
    cases fs with
    | nil => rw [show frames [] = [] from rfl, laws.value] at moved; cases moved
    | cons f gs =>
      cases f with
      | app y =>
        have tried : state x (raw (Machine.app v y gs).pattern) ∈ store rules start := by
          fire 10 with [("v0", x), ("v1", raw v.term), ("v2", raw y), ("v3", raw (stackP gs))] from back
        by_cases function : ∃ a b, v = .lam a b
        · obtain ⟨a, b, rfl⟩ := function
          rw [show frames (.app y :: gs) = (AuthoredConversion.appKey, [y]) :: frames gs from rfl, laws.beta] at moved
          cases moved
          refine ⟨instantiateBVar y b, gs, rfl, runs.beta running, ?_⟩
          have asked : ask "instantiate" (three zero (raw y) (raw b)) ∈ store rules start := by
            fire 0 with [("v0", x), ("v1", raw a), ("v2", raw b), ("v3", raw y), ("v4", raw (stackP gs))] from tried
          have answer := Scope.answers_instantiate library y b 0 asked
          fire 1 with [("v0", x), ("v1", raw a), ("v2", raw b), ("v3", raw y), ("v4", raw (stackP gs)),
            ("v5", raw (instantiateBVar y b))] from ⟨tried, answer⟩
        · rw [show frames (.app y :: gs) = (AuthoredConversion.appKey, [y]) :: frames gs from rfl,
            laws.unapplied fun a b same => function ⟨a, b, same⟩] at moved
          cases moved
      | typeApp a =>
        have tried : state x (raw (Machine.typeApp v a gs).pattern) ∈ store rules start := by
          fire 12 with [("v0", x), ("v1", raw v.term), ("v2", raw a), ("v3", raw (stackP gs))] from back
        by_cases function : ∃ b, v = .typeLam b
        · obtain ⟨b, rfl⟩ := function
          rw [show frames (.typeApp a :: gs) = (AuthoredConversion.typeAppKey a, []) :: frames gs from rfl,
            laws.typeBeta] at moved
          cases moved
          refine ⟨instantiateBVar a b, gs, rfl, runs.typeBeta running, ?_⟩
          have asked : ask "instantiate" (three zero (raw a) (raw b)) ∈ store rules start := by
            fire 2 with [("v0", x), ("v1", raw b), ("v2", raw a), ("v3", raw (stackP gs))] from tried
          have answer := Scope.answers_instantiate library a b 0 asked
          fire 3 with [("v0", x), ("v1", raw b), ("v2", raw a), ("v3", raw (stackP gs)),
            ("v4", raw (instantiateBVar a b))] from ⟨tried, answer⟩
        · rw [show frames (.typeApp a :: gs) = (AuthoredConversion.typeAppKey a, []) :: frames gs from rfl,
            laws.unapplied_type fun b same => function ⟨b, same⟩] at moved
          cases moved

theorem entered_none {stored : Set Atom} {h : Pattern} (none : L.waiting h = none)
    (there : entry (raw h) none_ ∈ stored) : Entered L stored h := by
  simpa only [Entered, none] using there

include installed laws runs started apart_ in
/-- **Where a run ends, the store says so.** -/
theorem halts {x : Atom} {t : Pattern} {fs : List Around} (running : Runs t fs)
    (here : state x (raw (startP t fs)) ∈ store rules start) {v : End Pattern Key}
    (ended_ : L.move t (frames fs) = .inr v) :
    ∃ f : Final, v = f.end_ ∧ Reached L (store rules start) Good Runs f ∧ ended x f.atom ∈ store rules start := by
  cases runs.shape running with
  | app f y => rw [laws.app] at ended_; cases ended_
  | typeApp f a => rw [laws.typeApp] at ended_; cases ended_
  | bound i =>
    rw [laws.bound] at ended_
    cases ended_
    have made : ended x (Final.stuck (.bvar i) fs).atom ∈ store rules start ∧ entry (raw (.bvar i)) none_ ∈ store rules start := by
      fire 15 with [("v0", x), ("v1", EvaluationLocalWords.Payload.nat i), ("v2", raw (stackP fs))] from here
    exact ⟨.stuck (.bvar i) fs, rfl, ⟨running, entered_none (laws.folded (by simp)) made.2⟩, made.1⟩
  | named y =>
    rw [laws.atomic (.inl rfl)] at ended_
    cases ended_
    refine ⟨.stuck (.apply "Named" [y]) fs, rfl, ⟨running, name_entered installed laws runs started apart_ running⟩, ?_⟩
    fire 17 with [("v0", x), ("v1", args [y]), ("v2", raw (stackP fs))] from here
  | prim ts =>
    rw [laws.atomic (.inr rfl)] at ended_
    cases ended_
    have made : ended x (Final.stuck (.apply "Prim" ts) fs).atom ∈ store rules start ∧
        entry (raw (.apply "Prim" ts)) none_ ∈ store rules start := by
      fire 18 with [("v0", x), ("v1", args ts), ("v2", raw (stackP fs))] from here
    exact ⟨.stuck (.apply "Prim" ts) fs, rfl, ⟨running, entered_none (laws.folded (by simp)) made.2⟩, made.1⟩
  | value v =>
    have back := value_returns installed v here
    cases fs with
    | nil =>
      rw [show frames [] = [] from rfl, laws.value] at ended_
      cases ended_
      have finished_ : state x (raw (Machine.finished v).pattern) ∈ store rules start := by
        fire 13 with [("v0", x), ("v1", raw v.term)] from back
      refine ⟨.value v, rfl, runs.parts running, ?_⟩
      fire 14 with [("v0", x), ("v1", raw v.term)] from finished_
    | cons f gs =>
      cases f with
      | app y =>
        have tried : state x (raw (Machine.app v y gs).pattern) ∈ store rules start := by
          fire 10 with [("v0", x), ("v1", raw v.term), ("v2", raw y), ("v3", raw (stackP gs))] from back
        by_cases function : ∃ a b, v = .lam a b
        · obtain ⟨a, b, rfl⟩ := function
          rw [show frames (.app y :: gs) = (AuthoredConversion.appKey, [y]) :: frames gs from rfl, laws.beta] at ended_
          cases ended_
        · have other : ∀ a b, v ≠ .lam a b := fun a b same => function ⟨a, b, same⟩
          rw [show frames (.app y :: gs) = (AuthoredConversion.appKey, [y]) :: frames gs from rfl,
            laws.unapplied other] at ended_
          cases ended_
          have made : ended x (Final.stuck v.term (.app y :: gs)).atom ∈ store rules start ∧
              entry (raw v.term) none_ ∈ store rules start := by
            cases v with
            | lam a b => exact absurd rfl (other a b)
            | typeLam b => fire 19 with [("v0", x), ("v1", str "TypeLam"), ("v2", args [.lambda none b]), ("v3", raw y), ("v4", raw (stackP gs))]
                when (by simp [str] : str "TypeLam" ≠ str "Lam") from tried
            | imp p q => fire 19 with [("v0", x), ("v1", str "Imp"), ("v2", args [p, q]), ("v3", raw y), ("v4", raw (stackP gs))]
                when (by simp [str] : str "Imp" ≠ str "Lam") from tried
            | all a b => fire 19 with [("v0", x), ("v1", str "All"), ("v2", args [a, .lambda none b]), ("v3", raw y), ("v4", raw (stackP gs))]
                when (by simp [str] : str "All" ≠ str "Lam") from tried
            | typeAll b => fire 19 with [("v0", x), ("v1", str "TypeAll"), ("v2", args [.lambda none b]), ("v3", raw y), ("v4", raw (stackP gs))]
                when (by simp [str] : str "TypeAll" ≠ str "Lam") from tried
          exact ⟨.stuck v.term (.app y :: gs), rfl,
            ⟨running, entered_none (laws.folded (by cases v <;> simp [Val.term])) made.2⟩, made.1⟩
      | typeApp a =>
        have tried : state x (raw (Machine.typeApp v a gs).pattern) ∈ store rules start := by
          fire 12 with [("v0", x), ("v1", raw v.term), ("v2", raw a), ("v3", raw (stackP gs))] from back
        by_cases function : ∃ b, v = .typeLam b
        · obtain ⟨b, rfl⟩ := function
          rw [show frames (.typeApp a :: gs) = (AuthoredConversion.typeAppKey a, []) :: frames gs from rfl,
            laws.typeBeta] at ended_
          cases ended_
        · have other : ∀ b, v ≠ .typeLam b := fun b same => function ⟨b, same⟩
          rw [show frames (.typeApp a :: gs) = (AuthoredConversion.typeAppKey a, []) :: frames gs from rfl,
            laws.unapplied_type other] at ended_
          cases ended_
          have made : ended x (Final.stuck v.term (.typeApp a :: gs)).atom ∈ store rules start ∧
              entry (raw v.term) none_ ∈ store rules start := by
            cases v with
            | typeLam b => exact absurd rfl (other b)
            | lam c b => fire 20 with [("v0", x), ("v1", str "Lam"), ("v2", args [c, .lambda none b]), ("v3", raw a), ("v4", raw (stackP gs))]
                when (by simp [str] : str "Lam" ≠ str "TypeLam") from tried
            | imp p q => fire 20 with [("v0", x), ("v1", str "Imp"), ("v2", args [p, q]), ("v3", raw a), ("v4", raw (stackP gs))]
                when (by simp [str] : str "Imp" ≠ str "TypeLam") from tried
            | all c b => fire 20 with [("v0", x), ("v1", str "All"), ("v2", args [c, .lambda none b]), ("v3", raw a), ("v4", raw (stackP gs))]
                when (by simp [str] : str "All" ≠ str "TypeLam") from tried
            | typeAll b => fire 20 with [("v0", x), ("v1", str "TypeAll"), ("v2", args [.lambda none b]), ("v3", raw a), ("v4", raw (stackP gs))]
                when (by simp [str] : str "TypeAll" ≠ str "TypeLam") from tried
          exact ⟨.stuck v.term (.typeApp a :: gs), rfl,
            ⟨running, entered_none (laws.folded (by cases v <;> simp [Val.term])) made.2⟩, made.1⟩

/-! ## What the store holds -/

/-- **An atom of the comparison that the store holds**: it is written there, and the run can go on with its terms. -/
def Held (L : Language Pattern Key) (stored : Set Atom) (Good : Pattern → Prop) (Runs : Pattern → List Around → Prop) :
    Mettapedia.GSLT.Control.Comparison.Atom Pattern Key → Prop
  | .question a b => Good a ∧ Good b ∧ ComparisonText.compare tm (raw a) (raw b) ∈ stored
  | .at x c => ∃ fs gs, x.2 = frames fs ∧ c.2 = frames gs ∧ Runs c.1 gs ∧
      state (raw (startP x.1 fs)) (raw (startP c.1 gs)) ∈ stored
  | .ended x v => ∃ fs f, x.2 = frames fs ∧ v = f.end_ ∧ Reached L stored Good Runs f ∧
      ended (raw (startP x.1 fs)) f.atom ∈ stored
  | .wait a b x y => ∃ fs gs, x.2 = frames fs ∧ y.2 = frames gs ∧
      wait tm (raw a) (raw b) (raw (startP x.1 fs)) (raw (startP y.1 gs)) ∈ stored
  | .waitLeft a b x w => ∃ fs f, x.2 = frames fs ∧ w = f.end_ ∧ Reached L stored Good Runs f ∧
      waitLeft tm (raw a) (raw b) (raw (startP x.1 fs)) f.atom ∈ stored
  | .waitRight a b v y => ∃ gs f, y.2 = frames gs ∧ v = f.end_ ∧ Reached L stored Good Runs f ∧
      waitRight tm (raw a) (raw b) f.atom (raw (startP y.1 gs)) ∈ stored
  | .meet a b v w => ∃ f g, v = f.end_ ∧ w = g.end_ ∧ Reached L stored Good Runs f ∧ Reached L stored Good Runs g ∧
      meet tm (raw a) (raw b) f.atom g.atom ∈ stored
  | .pairs a b ps qs => ∃ rs : List (Pattern × Pattern), ps = rs.map Prod.fst ∧ qs = rs.map Prod.snd ∧
      (∀ r ∈ rs, Good r.1 ∧ Good r.2) ∧ pairs tm (raw a) (raw b) (pairList rs) ∈ stored
  | .spine a b h k l fs gs => ∃ ks ls ms ns, k = frames ks ∧ l = frames ls ∧ fs = frames ms ∧ gs = frames ns ∧
      Runs h ks ∧ Runs h ls ∧ Entered L stored h ∧ (∀ x, .app x ∈ ms → Good x) ∧ (∀ x, .app x ∈ ns → Good x) ∧
        spine tm (raw a) (raw b) (raw h) (raw (stackP ks)) (raw (stackP ls)) (raw (stackP ms)) (raw (stackP ns)) ∈ stored
  | .along a b h k l ps qs fs gs => ∃ ks ls ms ns, ∃ rs : List (Pattern × Pattern), k = frames ks ∧ l = frames ls ∧
      fs = frames ms ∧ gs = frames ns ∧ ps = rs.map Prod.fst ∧ qs = rs.map Prod.snd ∧ Runs h ks ∧ Runs h ls ∧
        Entered L stored h ∧ (∀ x, .app x ∈ ms → Good x) ∧ (∀ x, .app x ∈ ns → Good x) ∧
          (∀ r ∈ rs, Good r.1 ∧ Good r.2) ∧ along tm (raw a) (raw b) (raw h) (raw (stackP ks)) (raw (stackP ls))
            (pairList rs) (raw (stackP ms)) (raw (stackP ns)) ∈ stored
  | .differ a b h k l => ∃ ks ls, k = frames ks ∧ l = frames ls ∧ Runs h ks ∧ Runs h ls ∧ Entered L stored h ∧
      differ tm (raw a) (raw b) (raw h) (raw (stackP ks)) (raw (stackP ls)) ∈ stored
  | .answer a b r => compared tm (raw a) (raw b) (bit r) ∈ stored

theorem frames_injective : Function.Injective frames := by
  refine List.map_injective_iff.mpr ?_
  intro f g same
  cases f <;> cases g <;> simp_all [Around.frame, AuthoredConversion.appKey, AuthoredConversion.typeAppKey]

theorem end_value {k : Key} {ps : List Pattern} {f : Final} (same : End.value k ps = f.end_) :
    ∃ v : Val, f = .value v ∧ k = v.key ∧ ps = v.parts := by
  cases f <;> simp_all [Final.end_]

theorem end_stuck {h : Pattern} {fs : List (Frame Pattern Key)} {f : Final} (same : End.stuck h fs = f.end_) :
    ∃ gs : List Around, f = .stuck h gs ∧ fs = frames gs := by
  cases f <;> simp_all [Final.end_]

/-- A value is its constructor with its arguments. -/
theorem Val.applied (v : Val) : ∃ ts : List Pattern, v.term = .apply v.key.label ts := by cases v <;> exact ⟨_, rfl⟩

include laws in
/-- What waits at a head is a definition of its name. -/
theorem waiting_defined {h u : Pattern} {i : ℕ} (waits : L.waiting h = some (i, u)) :
    ∃ x, h = .apply "Named" [x] ∧ (i, x, u) ∈ definitions := by
  by_contra none
  simp only [not_exists, not_and] at none
  have : L.waiting h = Option.none := laws.folded fun x same j t member => by
    subst same
    rw [laws.defined member] at waits
    cases waits
    exact none x rfl member
  rw [this] at waits
  cases waits

include laws in
/-- A value that no equation reads a term as is no abstraction, and its constructor is plain. -/
theorem view_plain {v : Val} {t : Pattern} (none : L.view v.key t = Option.none) :
    v.key.label ∈ ["Imp", "All", "TypeAll"] := by
  cases v with
  | lam a b => rw [laws.eta] at none; cases none
  | typeLam b => rw [laws.typeEta] at none; cases none
  | _ => simp [Val.key]

include installed laws in
/-- A head under its frames is put together in the store. -/
theorem builds {h : Pattern} {ks : List Around} : ∀ (fs : List Around) (t : Pattern),
    whole (raw h) (raw (stackP ks)) (raw t) (raw (stackP fs)) ∈ store rules start →
      whole (raw h) (raw (stackP ks)) (raw (L.plug t (frames fs))) halt ∈ store rules start
  | [], t, here => by
      rw [show frames [] = [] from rfl, laws.plug_nil]
      exact here
  | .app x :: fs, t, here => by
      rw [show frames (.app x :: fs) = Around.frame (.app x) :: frames fs from rfl, laws.plug_cons]
      refine builds fs (.apply "App" [t, x]) ?_
      fire 29 with [("v0", raw h), ("v1", raw (stackP ks)), ("v2", raw t), ("v3", raw x), ("v4", raw (stackP fs))] from here
  | .typeApp x :: fs, t, here => by
      rw [show frames (.typeApp x :: fs) = Around.frame (.typeApp x) :: frames fs from rfl, laws.plug_cons]
      refine builds fs (.apply "TypeApp" [t, x]) ?_
      fire 31 with [("v0", raw h), ("v1", raw (stackP ks)), ("v2", raw t), ("v3", raw x), ("v4", raw (stackP fs))] from here

include installed library laws in
/-- And lifted past a new variable. -/
theorem lifts {h : Pattern} {ks : List Around}
    (here : whole (raw h) (raw (stackP ks)) (raw h) (raw (stackP ks)) ∈ store rules start) :
    whole (raw h) (raw (stackP ks)) (raw (L.plug h (frames ks))) halt ∈ store rules start ∧
      reply "lift" (three zero (succ zero) (raw (L.plug h (frames ks))))
        (raw (liftBVars 0 1 (L.plug h (frames ks)))) ∈ store rules start := by
  have built := builds installed laws ks h here
  refine ⟨built, Scope.answers_lift library (L.plug h (frames ks)) 0 1 ?_⟩
  change ask "lift" (three zero (succ zero) (raw (L.plug h (frames ks)))) ∈ store rules start
  fire 42 with [("v0", raw h), ("v1", raw (stackP ks)), ("v2", raw (L.plug h (frames ks)))] from built

/-! ## Every rule of the comparison is carried out -/

include installed in
theorem carries_same {a : Pattern}
    (ready : ∀ f ∈ ([.question a a] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a a true] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨-, -, here⟩ := ready _ (List.mem_singleton_self _)
  change compared tm (raw a) (raw a) yes ∈ store rules start
  fire 52 with [("s", tm), ("a", raw a)] from here

include installed runs in
theorem carries_ask {a b : Pattern} (ne : a ≠ b)
    (ready : ∀ f ∈ ([.question a b] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at (a, []) (a, []), .at (b, []) (b, []), .wait a b (a, []) (b, [])] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨goodA, goodB, here⟩ := ready _ (List.mem_singleton_self _)
  have made_ : state (raw (startP a [])) (raw (startP a [])) ∈ store rules start ∧
      state (raw (startP b [])) (raw (startP b [])) ∈ store rules start ∧
        wait tm (raw a) (raw b) (raw (startP a [])) (raw (startP b [])) ∈ store rules start := by
    fire 33 with [("v0", raw a), ("v1", raw b)] when (fun same => ne (raw_injective same) : raw a ≠ raw b) from here
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl | rfl
  · exact ⟨[], [], rfl, rfl, runs.start goodA, made_.1⟩
  · exact ⟨[], [], rfl, rfl, runs.start goodB, made_.2.1⟩
  · exact ⟨[], [], rfl, rfl, made_.2.2⟩

include installed library laws runs in
theorem carries_move {x c c' : Pattern × List (Frame Pattern Key)} (moved : L.move c.1 c.2 = .inl c')
    (ready : ∀ f ∈ ([.at x c] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at x c'] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨fs, gs, hx, hc, running, here⟩ := ready _ (List.mem_singleton_self _)
  rw [hc] at moved
  obtain ⟨u, hs, rfl, later, next⟩ := moves installed library laws runs running here moved
  exact ⟨fs, hs, hx, rfl, later, next⟩

include installed laws runs started apart_ in
theorem carries_halt {x c : Pattern × List (Frame Pattern Key)} {v : End Pattern Key} (moved : L.move c.1 c.2 = .inr v)
    (ready : ∀ f ∈ ([.at x c] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.ended x v] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨fs, gs, hx, hc, running, here⟩ := ready _ (List.mem_singleton_self _)
  rw [hc] at moved
  obtain ⟨f, rfl, reached, next⟩ := halts installed laws runs started apart_ running here moved
  exact ⟨fs, f, hx, rfl, reached, next⟩

include installed in
theorem carries_meet {a b : Pattern} {x y : Pattern × List (Frame Pattern Key)} {v w : End Pattern Key}
    (ready : ∀ f ∈ ([.wait a b x y, .ended x v, .ended y w] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.meet a b v w] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨fs, gs, hx, hy, here⟩ := ready (.wait a b x y) (by simp)
  obtain ⟨fs', f, hx', rfl, reachedF, first⟩ := ready (.ended x v) (by simp)
  obtain ⟨gs', g, hy', rfl, reachedG, second⟩ := ready (.ended y w) (by simp)
  obtain rfl := frames_injective (hx.symm.trans hx')
  obtain rfl := frames_injective (hy.symm.trans hy')
  refine ⟨f, g, rfl, rfl, reachedF, reachedG, ?_⟩
  fire 53 with [("s", tm), ("a", raw a), ("b", raw b), ("x", raw (startP x.1 fs)), ("y", raw (startP y.1 gs)),
    ("v", f.atom), ("w", g.atom)] from ⟨here, first, second⟩

include installed in
theorem carries_meetLeft {a b : Pattern} {x : Pattern × List (Frame Pattern Key)} {v w : End Pattern Key}
    (ready : ∀ f ∈ ([.waitLeft a b x w, .ended x v] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.meet a b v w] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨fs, g, hx, rfl, reachedG, here⟩ := ready (.waitLeft a b x w) (by simp)
  obtain ⟨fs', f, hx', rfl, reachedF, first⟩ := ready (.ended x v) (by simp)
  obtain rfl := frames_injective (hx.symm.trans hx')
  refine ⟨f, g, rfl, rfl, reachedF, reachedG, ?_⟩
  fire 54 with [("s", tm), ("a", raw a), ("b", raw b), ("x", raw (startP x.1 fs)), ("v", f.atom), ("w", g.atom)]
    from ⟨here, first⟩

include installed in
theorem carries_meetRight {a b : Pattern} {y : Pattern × List (Frame Pattern Key)} {v w : End Pattern Key}
    (ready : ∀ f ∈ ([.waitRight a b v y, .ended y w] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.meet a b v w] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨gs, f, hy, rfl, reachedF, here⟩ := ready (.waitRight a b v y) (by simp)
  obtain ⟨gs', g, hy', rfl, reachedG, second⟩ := ready (.ended y w) (by simp)
  obtain rfl := frames_injective (hy.symm.trans hy')
  refine ⟨f, g, rfl, rfl, reachedF, reachedG, ?_⟩
  fire 55 with [("s", tm), ("a", raw a), ("b", raw b), ("y", raw (startP y.1 gs)), ("v", f.atom), ("w", g.atom)]
    from ⟨here, second⟩

include installed in
theorem carries_value {a b : Pattern} {k : Key} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.meet a b (.value k ps) (.value k qs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.pairs a b ps qs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hf
  obtain ⟨w, rfl, same, rfl⟩ := end_value hg
  cases v <;> cases w <;> simp [Val.key] at same
  · rename_i d b₁ d' b₂
    subst same
    refine ⟨[(b₁, b₂)], rfl, rfl, by simpa using ⟨reachedF b₁ (by simp [Val.parts]), reachedG b₂ (by simp [Val.parts])⟩, ?_⟩
    fire 21 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw d), ("v4", raw b₁), ("v5", raw b₂)] from here
  · rename_i b₁ b₂
    refine ⟨[(b₁, b₂)], rfl, rfl, by simpa using ⟨reachedF b₁ (by simp [Val.parts]), reachedG b₂ (by simp [Val.parts])⟩, ?_⟩
    fire 23 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw b₁), ("v4", raw b₂)] from here
  · rename_i b₁ c₁ b₂ c₂
    refine ⟨[(b₁, b₂), (c₁, c₂)], rfl, rfl, by simpa using ⟨⟨reachedF b₁ (by simp [Val.parts]),
      reachedG b₂ (by simp [Val.parts])⟩, reachedF c₁ (by simp [Val.parts]), reachedG c₂ (by simp [Val.parts])⟩, ?_⟩
    fire 24 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw b₁), ("v4", raw c₁), ("v5", raw b₂), ("v6", raw c₂)]
      from here
  · rename_i d b₁ d' b₂
    subst same
    refine ⟨[(b₁, b₂)], rfl, rfl, by simpa using ⟨reachedF b₁ (by simp [Val.parts]), reachedG b₂ (by simp [Val.parts])⟩, ?_⟩
    fire 25 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw d), ("v4", raw b₁), ("v5", raw b₂)] from here
  · rename_i b₁ b₂
    refine ⟨[(b₁, b₂)], rfl, rfl, by simpa using ⟨reachedF b₁ (by simp [Val.parts]), reachedG b₂ (by simp [Val.parts])⟩, ?_⟩
    fire 27 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw b₁), ("v4", raw b₂)] from here

include installed in
theorem carries_clash {a b : Pattern} {k l : Key} {ps qs : List Pattern} (differs : k ≠ l)
    (ready : ∀ f ∈ ([.meet a b (.value k ps) (.value l qs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hf
  obtain ⟨w, rfl, rfl, rfl⟩ := end_value hg
  change compared tm (raw a) (raw b) no ∈ store rules start
  by_cases label : v.key.label = w.key.label
  · cases v <;> cases w <;> simp [Val.key] at label differs
    · rename_i d b₁ d' b₂
      fire 22 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw d), ("v4", raw b₁), ("v5", raw d'), ("v6", raw b₂)]
        when (fun same => differs (raw_injective same) : raw d ≠ raw d') from here
    · rename_i d b₁ d' b₂
      fire 26 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw d), ("v4", raw b₁), ("v5", raw d'), ("v6", raw b₂)]
        when (fun same => differs (raw_injective same) : raw d ≠ raw d') from here
  · obtain ⟨ts, hv⟩ := v.applied
    obtain ⟨us, hw⟩ := w.applied
    simp only [Final.atom, hv, hw] at here
    fire 56 with [("s", tm), ("a", raw a), ("b", raw b), ("c", str v.key.label), ("xs", args ts), ("d", str w.key.label),
      ("ys", args us)] when (fun same => label (str_eq.mp same) : str v.key.label ≠ str w.key.label) from here

include installed library laws runs in
theorem carries_viewRight {a b h : Pattern} {k : Key} {ps qs : List Pattern} {fs : List (Frame Pattern Key)} (viewed : L.view k (L.plug h fs) = some qs)
    (ready : ∀ f ∈ ([.meet a b (.value k ps) (.stuck h fs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.pairs a b ps qs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hf
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hg
  obtain ⟨running, -⟩ := reachedG
  cases v with
  | lam d b₁ =>
    rw [laws.eta] at viewed
    cases viewed
    have begun : whole (raw h) (raw (stackP ks)) (raw h) (raw (stackP ks)) ∈ store rules start := by
      fire 43 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw d), ("v4", raw b₁), ("v5", raw h), ("v6", raw (stackP ks))]
        from here
    refine ⟨[(b₁, .apply "App" [liftBVars 0 1 (L.plug h (frames ks)), .bvar 0])], rfl, rfl,
      by simpa using ⟨reachedF b₁ (by simp [Val.parts]), runs.eta running⟩, ?_⟩
    fire 45 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw d), ("v4", raw b₁), ("v5", raw h), ("v6", raw (stackP ks)),
      ("v7", raw (L.plug h (frames ks))), ("v8", raw (liftBVars 0 1 (L.plug h (frames ks))))]
      from ⟨here, lifts installed library laws begun⟩
  | typeLam b₁ =>
    rw [laws.typeEta] at viewed
    cases viewed
    have begun : whole (raw h) (raw (stackP ks)) (raw h) (raw (stackP ks)) ∈ store rules start := by
      fire 47 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw b₁), ("v4", raw h), ("v5", raw (stackP ks))]
        from here
    refine ⟨[(b₁, .apply "TypeApp" [liftBVars 0 1 (L.plug h (frames ks)), .bvar 0])], rfl, rfl,
      by simpa using ⟨reachedF b₁ (by simp [Val.parts]), runs.typeEta running⟩, ?_⟩
    fire 49 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw b₁), ("v4", raw h), ("v5", raw (stackP ks)),
      ("v6", raw (L.plug h (frames ks))), ("v7", raw (liftBVars 0 1 (L.plug h (frames ks))))]
      from ⟨here, lifts installed library laws begun⟩
  | _ => rw [laws.noView ⟨by simp, by simp⟩] at viewed; cases viewed

include installed library laws runs in
theorem carries_viewLeft {a b h : Pattern} {k : Key} {ps qs : List Pattern} {fs : List (Frame Pattern Key)} (viewed : L.view k (L.plug h fs) = some qs)
    (ready : ∀ f ∈ ([.meet a b (.stuck h fs) (.value k ps)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.pairs a b qs ps] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hg
  obtain ⟨running, -⟩ := reachedF
  cases v with
  | lam d b₁ =>
    rw [laws.eta] at viewed
    cases viewed
    have begun : whole (raw h) (raw (stackP ks)) (raw h) (raw (stackP ks)) ∈ store rules start := by
      fire 44 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw d), ("v6", raw b₁)]
        from here
    refine ⟨[(.apply "App" [liftBVars 0 1 (L.plug h (frames ks)), .bvar 0], b₁)], rfl, rfl,
      by simpa using ⟨runs.eta running, reachedG b₁ (by simp [Val.parts])⟩, ?_⟩
    fire 46 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw d), ("v6", raw b₁),
      ("v7", raw (L.plug h (frames ks))), ("v8", raw (liftBVars 0 1 (L.plug h (frames ks))))]
      from ⟨here, lifts installed library laws begun⟩
  | typeLam b₁ =>
    rw [laws.typeEta] at viewed
    cases viewed
    have begun : whole (raw h) (raw (stackP ks)) (raw h) (raw (stackP ks)) ∈ store rules start := by
      fire 48 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw b₁)]
        from here
    refine ⟨[(.apply "TypeApp" [liftBVars 0 1 (L.plug h (frames ks)), .bvar 0], b₁)], rfl, rfl,
      by simpa using ⟨runs.typeEta running, reachedG b₁ (by simp [Val.parts])⟩, ?_⟩
    fire 50 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw b₁),
      ("v6", raw (L.plug h (frames ks))), ("v7", raw (liftBVars 0 1 (L.plug h (frames ks))))]
      from ⟨here, lifts installed library laws begun⟩
  | _ => rw [laws.noView ⟨by simp, by simp⟩] at viewed; cases viewed

include installed laws runs started in
theorem carries_fireRight {a b h u : Pattern} {i : ℕ} {k : Key} {ps : List Pattern} {fs : List (Frame Pattern Key)} (unviewed : L.view k (L.plug h fs) = none) (waits : L.waiting h = some (i, u))
    (ready : ∀ f ∈ ([.meet a b (.value k ps) (.stuck h fs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at (u, fs) (u, fs), .waitRight a b (.value k ps) (u, fs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hf
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hg
  obtain ⟨running, entered⟩ := reachedG
  obtain ⟨x, rfl, member⟩ := waiting_defined laws waits
  simp only [Entered, waits] at entered
  obtain ⟨ts, hv⟩ := v.applied
  have made_ : state (raw (startP u ks)) (raw (startP u ks)) ∈ store rules start ∧
      waitRight tm (raw a) (raw b) (Final.value v).atom (raw (startP u ks)) ∈ store rules start := by
    simp only [Final.atom, hv] at here ⊢
    fire 40 with [("v0", raw a), ("v1", raw b), ("v2", str v.key.label), ("v3", args ts),
      ("v4", raw (.apply "Named" [x])), ("v5", raw (stackP ks)), ("v6", place i), ("v7", raw u)]
      from ⟨here, started.plain (view_plain laws unviewed), entered⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl
  · exact ⟨ks, ks, rfl, rfl, runs.unfold running member, made_.1⟩
  · exact ⟨ks, .value v, rfl, rfl, reachedF, made_.2⟩

include installed laws runs started in
theorem carries_fireLeft {a b h u : Pattern} {i : ℕ} {k : Key} {ps : List Pattern} {fs : List (Frame Pattern Key)} (unviewed : L.view k (L.plug h fs) = none) (waits : L.waiting h = some (i, u))
    (ready : ∀ f ∈ ([.meet a b (.stuck h fs) (.value k ps)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at (u, fs) (u, fs), .waitLeft a b (u, fs) (.value k ps)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hg
  obtain ⟨running, entered⟩ := reachedF
  obtain ⟨x, rfl, member⟩ := waiting_defined laws waits
  simp only [Entered, waits] at entered
  obtain ⟨ts, hv⟩ := v.applied
  have made_ : state (raw (startP u ks)) (raw (startP u ks)) ∈ store rules start ∧
      waitLeft tm (raw a) (raw b) (raw (startP u ks)) (Final.value v).atom ∈ store rules start := by
    simp only [Final.atom, hv] at here ⊢
    fire 41 with [("v0", raw a), ("v1", raw b), ("v2", raw (.apply "Named" [x])), ("v3", raw (stackP ks)),
      ("v4", str v.key.label), ("v5", args ts), ("v6", place i), ("v7", raw u)]
      from ⟨here, started.plain (view_plain laws unviewed), entered⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl
  · exact ⟨ks, ks, rfl, rfl, runs.unfold running member, made_.1⟩
  · exact ⟨ks, .value v, rfl, rfl, reachedG, made_.2⟩

include installed laws started in
theorem carries_foldedRight {a b h : Pattern} {k : Key} {ps : List Pattern} {fs : List (Frame Pattern Key)} (unviewed : L.view k (L.plug h fs) = none) (none : L.waiting h = none)
    (ready : ∀ f ∈ ([.meet a b (.value k ps) (.stuck h fs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hf
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hg
  obtain ⟨running, entered⟩ := reachedG
  simp only [Entered, none] at entered
  obtain ⟨ts, hv⟩ := v.applied
  simp only [Final.atom, hv] at here
  change compared tm (raw a) (raw b) no ∈ store rules start
  fire 70 with [("s", tm), ("a", raw a), ("b", raw b), ("c", str v.key.label), ("xs", args ts), ("h", raw h),
    ("k", raw (stackP ks))] from ⟨here, started.plain (view_plain laws unviewed), entered⟩

include installed laws started in
theorem carries_foldedLeft {a b h : Pattern} {k : Key} {ps : List Pattern} {fs : List (Frame Pattern Key)} (unviewed : L.view k (L.plug h fs) = none) (none : L.waiting h = none)
    (ready : ∀ f ∈ ([.meet a b (.stuck h fs) (.value k ps)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨v, rfl, rfl, rfl⟩ := end_value hg
  obtain ⟨running, entered⟩ := reachedF
  simp only [Entered, none] at entered
  obtain ⟨ts, hv⟩ := v.applied
  simp only [Final.atom, hv] at here
  change compared tm (raw a) (raw b) no ∈ store rules start
  fire 71 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("c", str v.key.label),
    ("xs", args ts)] from ⟨here, started.plain (view_plain laws unviewed), entered⟩

include installed runs in
theorem carries_head {a b h : Pattern} {k l : List (Frame Pattern Key)}
    (ready : ∀ f ∈ ([.meet a b (.stuck h k) (.stuck h l)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.spine a b h k l k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨ls, rfl, rfl⟩ := end_stuck hg
  refine ⟨ks, ls, ks, ls, rfl, rfl, rfl, rfl, reachedF.1, reachedG.1, reachedF.2, fun x => runs.argument reachedF.1,
    fun x => runs.argument reachedG.1, ?_⟩
  fire 61 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls))] from here

include installed in
theorem carries_apart {a b h g : Pattern} {fs gs : List (Frame Pattern Key)} (ne : h ≠ g) (first : L.waiting h = none) (second : L.waiting g = none)
    (ready : ∀ f ∈ ([.meet a b (.stuck h fs) (.stuck g gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨f, g, hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨ls, rfl, rfl⟩ := end_stuck hg
  obtain ⟨-, enterH⟩ := reachedF
  obtain ⟨-, enterG⟩ := reachedG
  simp only [Entered, first] at enterH
  simp only [Entered, second] at enterG
  change compared tm (raw a) (raw b) no ∈ store rules start
  fire 69 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("g", raw g),
    ("l", raw (stackP ls))] when (fun same => ne (raw_injective same) : raw h ≠ raw g) from ⟨here, enterH, enterG⟩

include installed laws runs in
theorem carries_leftHead {a b h g t : Pattern} {i : ℕ} {fs gs : List (Frame Pattern Key)} (ne : h ≠ g) (waits : L.waiting h = some (i, t)) (order : ∀ j u, L.waiting g = some (j, u) → L.yields i j = false)
    (ready : ∀ f ∈ ([.meet a b (.stuck h fs) (.stuck g gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at (t, fs) (t, fs), .waitLeft a b (t, fs) (.stuck g gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨f, g', hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨ls, rfl, rfl⟩ := end_stuck hg
  obtain ⟨running, enterH⟩ := reachedF
  obtain ⟨-, enterG⟩ := id reachedG
  obtain ⟨x, rfl, member⟩ := waiting_defined laws waits
  simp only [Entered, waits] at enterH
  have differs : raw (.apply "Named" [x]) ≠ raw g := fun same => ne (raw_injective same)
  have made_ : state (raw (startP t ks)) (raw (startP t ks)) ∈ store rules start ∧
      waitLeft tm (raw a) (raw b) (raw (startP t ks)) (Final.stuck g ls).atom ∈ store rules start := by
    cases other : L.waiting g with
    | none =>
      simp only [Entered, other] at enterG
      fire 39 with [("v0", raw a), ("v1", raw b), ("v2", raw (.apply "Named" [x])), ("v3", raw (stackP ks)), ("v4", raw g),
        ("v5", raw (stackP ls)), ("v6", place i), ("v7", raw t)] from ⟨here, enterH, enterG⟩
    | some c =>
      obtain ⟨j, u⟩ := c
      simp only [Entered, other] at enterG
      have le : j ≤ i := by simpa [laws.later] using order j u other
      rcases le.lt_or_eq with lt | rfl
      · fire 36 with [("v0", raw a), ("v1", raw b), ("v2", raw (.apply "Named" [x])), ("v3", raw (stackP ks)),
          ("v4", raw g), ("v5", raw (stackP ls)), ("v6", place i), ("v7", raw t), ("v8", place j), ("v9", raw u)]
          when (⟨differs, lt⟩ : raw (.apply "Named" [x]) ≠ raw g ∧ j < i) from ⟨here, enterH, enterG⟩
      · fire 37 with [("v0", raw a), ("v1", raw b), ("v2", raw (.apply "Named" [x])), ("v3", raw (stackP ks)),
          ("v4", raw g), ("v5", raw (stackP ls)), ("v6", place j), ("v7", raw t), ("v8", raw u)]
          when differs from ⟨here, enterH, enterG⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl
  · exact ⟨ks, ks, rfl, rfl, runs.unfold running member, made_.1⟩
  · exact ⟨ks, .stuck g ls, rfl, rfl, reachedG, made_.2⟩

include installed laws runs in
theorem carries_rightHead {a b h g t : Pattern} {i : ℕ} {fs gs : List (Frame Pattern Key)} (ne : h ≠ g) (waits : L.waiting g = some (i, t)) (order : ∀ j u, L.waiting h = some (j, u) → L.yields j i = true)
    (ready : ∀ f ∈ ([.meet a b (.stuck h fs) (.stuck g gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at (t, gs) (t, gs), .waitRight a b (.stuck h fs) (t, gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨f, g', hf, hg, reachedF, reachedG, here⟩ := ready _ (List.mem_singleton_self _)
  obtain ⟨ks, rfl, rfl⟩ := end_stuck hf
  obtain ⟨ls, rfl, rfl⟩ := end_stuck hg
  obtain ⟨-, enterH⟩ := id reachedF
  obtain ⟨running, enterG⟩ := reachedG
  obtain ⟨x, rfl, member⟩ := waiting_defined laws waits
  simp only [Entered, waits] at enterG
  have differs : raw h ≠ raw (.apply "Named" [x]) := fun same => ne (raw_injective same)
  have made_ : state (raw (startP t ls)) (raw (startP t ls)) ∈ store rules start ∧
      waitRight tm (raw a) (raw b) (Final.stuck h ks).atom (raw (startP t ls)) ∈ store rules start := by
    cases other : L.waiting h with
    | none =>
      simp only [Entered, other] at enterH
      fire 38 with [("v0", raw a), ("v1", raw b), ("v2", raw h), ("v3", raw (stackP ks)), ("v4", raw (.apply "Named" [x])),
        ("v5", raw (stackP ls)), ("v6", place i), ("v7", raw t)] from ⟨here, enterH, enterG⟩
    | some c =>
      obtain ⟨j, u⟩ := c
      simp only [Entered, other] at enterH
      have lt : j < i := by simpa [laws.later] using order j u other
      fire 35 with [("v0", raw a), ("v1", raw b), ("v2", raw h), ("v3", raw (stackP ks)), ("v4", raw (.apply "Named" [x])),
        ("v5", raw (stackP ls)), ("v6", place j), ("v7", raw u), ("v8", place i), ("v9", raw t)]
        when (⟨differs, lt⟩ : raw h ≠ raw (.apply "Named" [x]) ∧ j < i) from ⟨here, enterH, enterG⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl
  · exact ⟨ls, ls, rfl, rfl, runs.unfold running member, made_.1⟩
  · exact ⟨ls, .stuck h ks, rfl, rfl, reachedF, made_.2⟩

include installed in
theorem carries_pairsEnd {a b : Pattern}
    (ready : ∀ f ∈ ([.pairs a b [] []] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b true] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨rs, hp, hq, good, here⟩ := ready (.pairs a b [] []) (by simp)
  obtain rfl : rs = [] := by simpa using hp.symm
  change compared tm (raw a) (raw b) yes ∈ store rules start
  fire 57 with [("s", tm), ("a", raw a), ("b", raw b)] from here

include installed in
theorem carries_pairsAsk {a b x y : Pattern} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.pairs a b (x :: ps) (y :: qs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.question x y] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨rs, hp, hq, good, here⟩ := ready (.pairs a b (x :: ps) (y :: qs)) (by simp)
  cases rs with
  | nil => simp at hp
  | cons r rs =>
    simp only [List.map_cons, List.cons.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨(good r (by simp)).1, (good r (by simp)).2, ?_⟩
    fire 58 with [("s", tm), ("a", raw a), ("b", raw b), ("t", tm), ("x", raw r.1), ("y", raw r.2), ("r", pairList rs)] from here

include installed in
theorem carries_pairsYes {a b x y : Pattern} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.pairs a b (x :: ps) (y :: qs), .answer x y true] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.pairs a b ps qs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨rs, hp, hq, good, here⟩ := ready (.pairs a b (x :: ps) (y :: qs)) (by simp)
  have answer := ready (.answer x y true) (by simp)
  cases rs with
  | nil => simp at hp
  | cons r rs =>
    simp only [List.map_cons, List.cons.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨rs, rfl, rfl, fun q inside => good q (by simp [inside]), ?_⟩
    fire 59 with [("s", tm), ("a", raw a), ("b", raw b), ("t", tm), ("x", raw r.1), ("y", raw r.2), ("r", pairList rs)] from ⟨here, answer⟩

include installed in
theorem carries_pairsNo {a b x y : Pattern} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.pairs a b (x :: ps) (y :: qs), .answer x y false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨rs, hp, hq, good, here⟩ := ready (.pairs a b (x :: ps) (y :: qs)) (by simp)
  have answer := ready (.answer x y false) (by simp)
  cases rs with
  | nil => simp at hp
  | cons r rs =>
    simp only [List.map_cons, List.cons.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    change compared tm (raw a) (raw b) no ∈ store rules start
    fire 60 with [("s", tm), ("a", raw a), ("b", raw b), ("t", tm), ("x", raw r.1), ("y", raw r.2), ("r", pairList rs)] from ⟨here, answer⟩

theorem carries_pairsShort {a b : Pattern} {ps qs : List Pattern} (short : ps = [] ↔ qs ≠ [])
    (ready : ∀ f ∈ ([.pairs a b ps qs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨rs, hp, hq, good, here⟩ := ready (.pairs a b ps qs) (by simp)
  cases rs <;> simp_all

include installed in
theorem carries_spineEnd {a b h : Pattern} {k l : List (Frame Pattern Key)}
    (ready : ∀ f ∈ ([.spine a b h k l [] []] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b true] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rfl, rfl, hm, hn, runK, runL, entered, goodM, goodN, here⟩ := ready (.spine a b h k l [] []) (by simp)
  obtain rfl : ms = [] := by simpa [frames] using hm.symm
  obtain rfl : ns = [] := by simpa [frames] using hn.symm
  change compared tm (raw a) (raw b) yes ∈ store rules start
  fire 62 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)), ("c", str "CekHalt_Tm")] from here

include installed in
theorem carries_spineNext {a b h : Pattern} {k l fs gs : List (Frame Pattern Key)} {c : Key} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.spine a b h k l ((c, ps) :: fs) ((c, qs) :: gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.along a b h k l ps qs fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rfl, rfl, hm, hn, runK, runL, entered, goodM, goodN, here⟩ := ready (.spine a b h k l ((c, ps) :: fs) ((c, qs) :: gs)) (by simp)
  cases ms with
  | nil => simp [frames] at hm
  | cons m ms =>
    cases ns with
    | nil => simp [frames] at hn
    | cons n ns =>
      simp only [frames, List.map_cons, List.cons.injEq] at hm hn
      obtain ⟨hm, rfl⟩ := hm
      obtain ⟨hn, rfl⟩ := hn
      cases m <;> cases n <;> simp only [Around.frame, Prod.mk.injEq] at hm hn
      · rename_i x y
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨-, rfl⟩ := hn
        refine ⟨ks, ls, ms, ns, [(x, y)], rfl, rfl, rfl, rfl, rfl, rfl, runK, runL, entered, fun x inside => goodM x (by simp [inside]), fun x inside => goodN x (by simp [inside]),
          by simpa using ⟨goodM x (by simp), goodN y (by simp)⟩, ?_⟩
        fire 28 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw (stackP ls)), ("v6", raw x),
          ("v7", raw (stackP ms)), ("v8", raw y), ("v9", raw (stackP ns))] from here
      · exact absurd (hm.1.symm.trans hn.1) (by simp [AuthoredConversion.appKey, AuthoredConversion.typeAppKey])
      · exact absurd (hm.1.symm.trans hn.1) (by simp [AuthoredConversion.appKey, AuthoredConversion.typeAppKey])
      · rename_i x y
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨same, rfl⟩ := hn
        obtain rfl : x = y := by simpa [AuthoredConversion.typeAppKey] using same
        refine ⟨ks, ls, ms, ns, [], rfl, rfl, rfl, rfl, rfl, rfl, runK, runL, entered, fun x inside => goodM x (by simp [inside]), fun x inside => goodN x (by simp [inside]), by simp, ?_⟩
        fire 30 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw (stackP ls)), ("v6", raw x),
          ("v7", raw (stackP ms)), ("v8", raw (stackP ns))] from here

include installed in
theorem carries_spineClash {a b h : Pattern} {k l fs gs : List (Frame Pattern Key)} {c d : Key} {ps qs : List Pattern} (differs : c ≠ d)
    (ready : ∀ f ∈ ([.spine a b h k l ((c, ps) :: fs) ((d, qs) :: gs)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.differ a b h k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rfl, rfl, hm, hn, runK, runL, entered, goodM, goodN, here⟩ := ready (.spine a b h k l ((c, ps) :: fs) ((d, qs) :: gs)) (by simp)
  cases ms with
  | nil => simp [frames] at hm
  | cons m ms =>
    cases ns with
    | nil => simp [frames] at hn
    | cons n ns =>
      simp only [frames, List.map_cons, List.cons.injEq] at hm hn
      obtain ⟨hm, rfl⟩ := hm
      obtain ⟨hn, rfl⟩ := hn
      refine ⟨ks, ls, rfl, rfl, runK, runL, entered, ?_⟩
      cases m <;> cases n <;> simp only [Around.frame, Prod.mk.injEq] at hm hn
      · exact absurd (hm.1.trans hn.1.symm) differs
      · rename_i x y
        fire 63 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
          ("c", str "CekFrame_App_0"), ("xs", args [x, stackP ms]), ("d", str "CekFrame_TypeApp_0"), ("ys", args [y, stackP ns])]
          when (by simp [str] : str "CekFrame_App_0" ≠ str "CekFrame_TypeApp_0") from here
      · rename_i x y
        fire 63 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
          ("c", str "CekFrame_TypeApp_0"), ("xs", args [x, stackP ms]), ("d", str "CekFrame_App_0"), ("ys", args [y, stackP ns])]
          when (by simp [str] : str "CekFrame_TypeApp_0" ≠ str "CekFrame_App_0") from here
      · rename_i x y
        have ne : raw x ≠ raw y := fun same => differs (by rw [hm.1, hn.1, raw_injective same])
        fire 32 with [("v0", tm), ("v1", raw a), ("v2", raw b), ("v3", raw h), ("v4", raw (stackP ks)), ("v5", raw (stackP ls)), ("v6", raw x),
          ("v7", raw (stackP ms)), ("v8", raw y), ("v9", raw (stackP ns))] when ne from here

include installed in
theorem carries_spineShort {a b h : Pattern} {k l fs gs : List (Frame Pattern Key)} (short : fs = [] ↔ gs ≠ [])
    (ready : ∀ f ∈ ([.spine a b h k l fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.differ a b h k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rfl, rfl, hm, hn, runK, runL, entered, goodM, goodN, here⟩ := ready (.spine a b h k l fs gs) (by simp)
  refine ⟨ks, ls, rfl, rfl, runK, runL, entered, ?_⟩
  cases ms with
  | nil =>
    cases ns with
    | nil => simp [hm, hn, frames] at short
    | cons n ns =>
      cases n with
      | app x => fire 63 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
          ("c", str "CekHalt_Tm"), ("xs", nil), ("d", str "CekFrame_App_0"), ("ys", args [x, stackP ns])] when (by simp [str] : str "CekHalt_Tm" ≠ str "CekFrame_App_0") from here
      | typeApp x => fire 63 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
          ("c", str "CekHalt_Tm"), ("xs", nil), ("d", str "CekFrame_TypeApp_0"), ("ys", args [x, stackP ns])] when (by simp [str] : str "CekHalt_Tm" ≠ str "CekFrame_TypeApp_0") from here
  | cons m ms =>
    cases ns with
    | cons n ns => simp [hm, hn, frames] at short
    | nil =>
      cases m with
      | app x => fire 63 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
          ("c", str "CekFrame_App_0"), ("xs", args [x, stackP ms]), ("d", str "CekHalt_Tm"), ("ys", nil)] when (by simp [str] : str "CekFrame_App_0" ≠ str "CekHalt_Tm") from here
      | typeApp x => fire 63 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
          ("c", str "CekFrame_TypeApp_0"), ("xs", args [x, stackP ms]), ("d", str "CekHalt_Tm"), ("ys", nil)] when (by simp [str] : str "CekFrame_TypeApp_0" ≠ str "CekHalt_Tm") from here

include installed in
theorem carries_alongEnd {a b h : Pattern} {k l fs gs : List (Frame Pattern Key)}
    (ready : ∀ f ∈ ([.along a b h k l [] [] fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.spine a b h k l fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rs, rfl, rfl, rfl, rfl, hp, hq, runK, runL, entered, goodM, goodN, good, here⟩ :=
    ready (.along a b h k l [] [] fs gs) (by simp)
  obtain rfl : rs = [] := by simpa using hp.symm
  refine ⟨ks, ls, ms, ns, rfl, rfl, rfl, rfl, runK, runL, entered, goodM, goodN, ?_⟩
  fire 64 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
      ("m", raw (stackP ms)), ("n", raw (stackP ns))] from here

include installed in
theorem carries_alongAsk {a b h x y : Pattern} {k l fs gs : List (Frame Pattern Key)} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.along a b h k l (x :: ps) (y :: qs) fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.question x y] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rs, rfl, rfl, rfl, rfl, hp, hq, runK, runL, entered, goodM, goodN, good, here⟩ :=
    ready (.along a b h k l (x :: ps) (y :: qs) fs gs) (by simp)
  cases rs with
  | nil => simp at hp
  | cons r rs =>
    simp only [List.map_cons, List.cons.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨(good r (by simp)).1, (good r (by simp)).2, ?_⟩
    fire 65 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
      ("m", raw (stackP ms)), ("n", raw (stackP ns)), ("t", tm), ("x", raw r.1), ("y", raw r.2), ("r", pairList rs)] from here

include installed in
theorem carries_alongYes {a b h x y : Pattern} {k l fs gs : List (Frame Pattern Key)} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.along a b h k l (x :: ps) (y :: qs) fs gs, .answer x y true] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.along a b h k l ps qs fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rs, rfl, rfl, rfl, rfl, hp, hq, runK, runL, entered, goodM, goodN, good, here⟩ :=
    ready (.along a b h k l (x :: ps) (y :: qs) fs gs) (by simp)
  have answer := ready (.answer x y true) (by simp)
  cases rs with
  | nil => simp at hp
  | cons r rs =>
    simp only [List.map_cons, List.cons.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨ks, ls, ms, ns, rs, rfl, rfl, rfl, rfl, rfl, rfl, runK, runL, entered, goodM, goodN,
      fun q inside => good q (by simp [inside]), ?_⟩
    fire 66 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
      ("m", raw (stackP ms)), ("n", raw (stackP ns)), ("t", tm), ("x", raw r.1), ("y", raw r.2), ("r", pairList rs)] from ⟨here, answer⟩

include installed in
theorem carries_alongNo {a b h x y : Pattern} {k l fs gs : List (Frame Pattern Key)} {ps qs : List Pattern}
    (ready : ∀ f ∈ ([.along a b h k l (x :: ps) (y :: qs) fs gs, .answer x y false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.differ a b h k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, ms, ns, rs, rfl, rfl, rfl, rfl, hp, hq, runK, runL, entered, goodM, goodN, good, here⟩ :=
    ready (.along a b h k l (x :: ps) (y :: qs) fs gs) (by simp)
  have answer := ready (.answer x y false) (by simp)
  cases rs with
  | nil => simp at hp
  | cons r rs =>
    simp only [List.map_cons, List.cons.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨ks, ls, rfl, rfl, runK, runL, entered, ?_⟩
    fire 67 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls)),
      ("m", raw (stackP ms)), ("n", raw (stackP ns)), ("t", tm), ("x", raw r.1), ("y", raw r.2), ("r", pairList rs)] from ⟨here, answer⟩

theorem carries_alongShort {a b h : Pattern} {k l fs gs : List (Frame Pattern Key)} {ps qs : List Pattern} (short : ps = [] ↔ qs ≠ [])
    (ready : ∀ f ∈ ([.along a b h k l ps qs fs gs] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.differ a b h k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨ks, ls, ms, ns, rs, rfl, rfl, rfl, rfl, hp, hq, runK, runL, entered, goodM, goodN, good, here⟩ :=
    ready (.along a b h k l ps qs fs gs) (by simp)
  cases rs <;> simp_all

include installed in
theorem carries_differNo {a b h : Pattern} {k l : List (Frame Pattern Key)} (none : L.waiting h = none)
    (ready : ∀ f ∈ ([.differ a b h k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.answer a b false] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain rfl := List.mem_singleton.mp made
  obtain ⟨ks, ls, rfl, rfl, runK, runL, entered, here⟩ := ready (.differ a b h k l) (by simp)
  simp only [Entered, none] at entered
  change compared tm (raw a) (raw b) no ∈ store rules start
  fire 68 with [("s", tm), ("a", raw a), ("b", raw b), ("h", raw h), ("k", raw (stackP ks)), ("l", raw (stackP ls))] from ⟨here, entered⟩

include installed laws runs in
theorem carries_again {a b h u : Pattern} {i : ℕ} {k l : List (Frame Pattern Key)} (waits : L.waiting h = some (i, u))
    (ready : ∀ f ∈ ([.differ a b h k l] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f) :
    ∀ f ∈ ([.at (u, k) (u, k), .at (u, l) (u, l), .wait a b (u, k) (u, l)] : List (Mettapedia.GSLT.Control.Comparison.Atom Pattern Key)), Held L (store rules start) Good Runs f := by
  intro f made
  obtain ⟨ks, ls, rfl, rfl, runK, runL, entered, here⟩ := ready (.differ a b h k l) (by simp)
  obtain ⟨x, rfl, member⟩ := waiting_defined laws waits
  simp only [Entered, waits] at entered
  have made_ : state (raw (startP u ks)) (raw (startP u ks)) ∈ store rules start ∧
      state (raw (startP u ls)) (raw (startP u ls)) ∈ store rules start ∧
        wait tm (raw a) (raw b) (raw (startP u ks)) (raw (startP u ls)) ∈ store rules start := by
    fire 34 with [("v0", raw a), ("v1", raw b), ("v2", raw (.apply "Named" [x])), ("v3", raw (stackP ks)),
      ("v4", raw (stackP ls)), ("v5", place i), ("v6", raw u)] from ⟨here, entered⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at made
  rcases made with rfl | rfl | rfl
  · exact ⟨ks, ks, rfl, rfl, runs.unfold runK member, made_.1⟩
  · exact ⟨ls, ls, rfl, rfl, runs.unfold runL member, made_.2.1⟩
  · exact ⟨ks, ls, rfl, rfl, made_.2.2⟩

include installed library laws runs started apart_ in
/-- **The store carries out every rule of the comparison.** -/
theorem held_closed : Mettapedia.GSLT.Control.Comparison.Closed L (Held L (store rules start) Good Runs) := by
  intro reads makes rule ready f made
  cases rule with
  | same _ => exact carries_same installed ready f made
  | ask ne => exact carries_ask installed runs ne ready f made
  | move moved => exact carries_move installed library laws runs moved ready f made
  | halt moved => exact carries_halt installed laws runs started apart_ moved ready f made
  | meet => exact carries_meet installed ready f made
  | meetLeft => exact carries_meetLeft installed ready f made
  | meetRight => exact carries_meetRight installed ready f made
  | value => exact carries_value installed ready f made
  | clash differs => exact carries_clash installed differs ready f made
  | viewRight viewed => exact carries_viewRight installed library laws runs viewed ready f made
  | viewLeft viewed => exact carries_viewLeft installed library laws runs viewed ready f made
  | fireRight unviewed waits => exact carries_fireRight installed laws runs started unviewed waits ready f made
  | fireLeft unviewed waits => exact carries_fireLeft installed laws runs started unviewed waits ready f made
  | foldedRight unviewed none => exact carries_foldedRight installed laws started unviewed none ready f made
  | foldedLeft unviewed none => exact carries_foldedLeft installed laws started unviewed none ready f made
  | head => exact carries_head installed runs ready f made
  | apart ne first second => exact carries_apart installed ne first second ready f made
  | leftHead ne waits order => exact carries_leftHead installed laws runs ne waits order ready f made
  | rightHead ne waits order => exact carries_rightHead installed laws runs ne waits order ready f made
  | pairsEnd => exact carries_pairsEnd installed ready f made
  | pairsAsk => exact carries_pairsAsk installed ready f made
  | pairsYes => exact carries_pairsYes installed ready f made
  | pairsNo => exact carries_pairsNo installed ready f made
  | pairsShort short => exact carries_pairsShort short ready f made
  | spineEnd => exact carries_spineEnd installed ready f made
  | spineNext => exact carries_spineNext installed ready f made
  | spineClash differs => exact carries_spineClash installed differs ready f made
  | spineShort short => exact carries_spineShort installed short ready f made
  | alongEnd => exact carries_alongEnd installed ready f made
  | alongAsk => exact carries_alongAsk installed ready f made
  | alongYes => exact carries_alongYes installed ready f made
  | alongNo => exact carries_alongNo installed ready f made
  | alongShort short => exact carries_alongShort short ready f made
  | differNo none => exact carries_differNo installed none ready f made
  | again waits => exact carries_again installed laws runs waits ready f made

include installed in
/-- **The answer to the question of the run is its verdict.** -/
theorem verdict_given {a b : Pattern} {r : Bool} (asked : question tm (raw a) (raw b) ∈ store rules start)
    (answered : compared tm (raw a) (raw b) (bit r) ∈ store rules start) : verdict (bit r) ∈ store rules start := by
  cases r with
  | true => fire 72 with [("s", tm), ("a", raw a), ("b", raw b), ("r", yes)] from ⟨asked, answered⟩
  | false => fire 72 with [("s", tm), ("a", raw a), ("b", raw b), ("r", no)] from ⟨asked, answered⟩

end Firing

end Mettapedia.Languages.Megalodon.ComparisonText
