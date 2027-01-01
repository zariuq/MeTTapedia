module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalPresentations
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ContextLabels
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SortWitnesses

/-!
# Formula-directed observations of canonical presentations

A question about the current parallel components need not enumerate all
states reachable by reduction or all subterms of a quoted process.
Descend only into the presentations the formula asks for, using the
listing's two directions to justify existential and universal tests.
One round exposes one connective. A missing listing or unfinished child
does not establish absence. The closed-region procedure remains available
for fixed points and counting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDescent

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

/-- A partial test indexed by the proposition it decides when conclusive. -/
structure Test (P : Prop) where
  result : Option Bool
  exact : ∀ {b}, result = some b → (P ↔ b = true)

namespace Test

variable {P Q : Prop} {α : Type}

def known (b : Bool) (h : P ↔ b = true) : Test P :=
  ⟨some b, by intro x e; cases e; exact h⟩

def unknown : Test P := ⟨none, by intro _ h; contradiction⟩

def transport (p : Test P) (h : P ↔ Q) : Test Q :=
  ⟨p.result, fun e => h.symm.trans (p.exact e)⟩

def neg (p : Test P) : Test (¬ P) where
  result := p.result.map (!·)
  exact := by
    intro b h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [p.exact hx]
    cases x <;> simp

/-- A false left conjunct settles the result without visiting the right one. -/
def both (p : Test P) (q : Unit → Test Q) : Test (P ∧ Q) where
  result := match p.result with
    | some true => (q ()).result
    | some false => some false
    | none => none
  exact := by
    intro b h
    split at h
    · rename_i e
      rw [p.exact e, (q ()).exact h]
      simp
    · rename_i e
      cases h
      rw [p.exact e]
      simp
    · contradiction

def either (p : Test P) (q : Unit → Test Q) : Test (P ∨ Q) :=
  (p.neg.both (fun _ => (q ()).neg)).neg.transport (by tauto)

def all (T : α → Prop) (check : ∀ x, Test (T x)) :
    (xs : List α) → Test (∀ x ∈ xs, T x)
  | [] => known true (by simp)
  | x :: xs => ((check x).both (fun _ => all T check xs)).transport (by simp)

def someOf (T : α → Prop) (check : ∀ x, Test (T x)) :
    (xs : List α) → Test (∃ x ∈ xs, T x)
  | [] => known false (by simp)
  | x :: xs => ((check x).either (fun _ => someOf T check xs)).transport (by simp)

end Test

/-- The semantic presentations satisfying `R`, represented by a finite list
at the points where a property `T` can observe them. -/
structure Listing {α : Type} (R T : α → Prop) where
  items : List α
  covers : ∀ x, R x → ∃ y ∈ items, T x ↔ T y
  realizes : ∀ y ∈ items, ∃ x, R x ∧ (T x ↔ T y)

variable {α : Type} {R T : α → Prop}

def Listing.existsTest (l : Listing R T) (check : ∀ x, Test (T x)) : Test (∃ x, R x ∧ T x) :=
  (Test.someOf T check l.items).transport (by
    constructor
    · rintro ⟨y,mem,h⟩
      obtain ⟨x,rx,eq⟩ := l.realizes y mem
      exact ⟨x,rx,eq.mpr h⟩
    · rintro ⟨x,rx,h⟩
      obtain ⟨y,mem,eq⟩ := l.covers x rx
      exact ⟨y,mem,eq.mp h⟩)

def Listing.forallTest (l : Listing R T) (check : ∀ x, Test (T x)) : Test (∀ x, R x → T x) :=
  (Test.all T check l.items).transport (by
    constructor
    · intro h x rx
      obtain ⟨y,mem,eq⟩ := l.covers x rx
      exact eq.mpr (h y mem)
    · intro h y mem
      obtain ⟨x,rx,eq⟩ := l.realizes y mem
      exact eq.mp (h x rx))

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {reading : LanguageReading}
  {fuel : ℕ} {canon : Pattern → Pattern} {domain : Pattern → Bool}

abbrev holds (relEnv : RelationEnv) (language : LanguageDef.Source) (reading : LanguageReading)
    (formula : Formula 0) : Pattern → Prop :=
  (referenceStructure relEnv language reading).sat Env.closed formula

def child (d : Decider relEnv language reading) (f : Formula 0) (t : Pattern) :
    Test (holds relEnv language reading f t) :=
  ⟨d.decide f t, fun h => d.exact h⟩

def argsAll (d : Decider relEnv language reading) :
    (fs : Formulas 0) → (ps : List Pattern) →
      Test ((referenceStructure relEnv language reading).satAll Env.closed fs ps)
  | .nil, [] => Test.known true (by simp [NativeStructure.satAll])
  | .cons f fs, p :: ps => (child d f p).both fun _ => argsAll d fs ps
  | .nil, _ :: _ | .cons _ _, [] => Test.known false (by simp [NativeStructure.satAll])

def argsSome (d : Decider relEnv language reading) :
    (fs : Formulas 0) → (ps : List Pattern) →
      Test ((referenceStructure relEnv language reading).satSome Env.closed fs ps)
  | .nil, [] => Test.known false (by simp [NativeStructure.satSome])
  | .cons f fs, p :: ps => (child d f p).either fun _ => argsSome d fs ps
  | .nil, _ :: _ | .cons _ _, [] => Test.known true (by simp [NativeStructure.satSome])

variable (canonical : Canonical relEnv language canon domain reading)

include canonical in
theorem canonical_iff (f : Formula 0) {p : Pattern} (hp : domain p = true) :
    holds relEnv language reading f p ↔ holds relEnv language reading f (canon p) :=
  sat_respects_indistinct relEnv language f (canonical.indistinct hp)

include canonical in
theorem argsAll_iff : ∀ (fs : Formulas 0) (ps : List Pattern), (∀ p ∈ ps, domain p = true) →
    ((referenceStructure relEnv language reading).satAll Env.closed fs ps ↔
      (referenceStructure relEnv language reading).satAll Env.closed fs (ps.map canon))
  | .nil, [], _ | .nil, _ :: _, _ | .cons _ _, [], _ => Iff.rfl
  | .cons f fs, p :: ps, good =>
    and_congr (canonical_iff canonical f (good p (by simp)))
      (argsAll_iff fs ps (fun q h => good q (by simp [h])))

include canonical in
theorem argsSome_iff : ∀ (fs : Formulas 0) (ps : List Pattern), (∀ p ∈ ps, domain p = true) →
    ((referenceStructure relEnv language reading).satSome Env.closed fs ps ↔
      (referenceStructure relEnv language reading).satSome Env.closed fs (ps.map canon))
  | .nil, [], _ | .nil, _ :: _, _ | .cons _ _, [], _ => Iff.rfl
  | .cons f fs, p :: ps, good =>
    or_congr (canonical_iff canonical f (good p (by simp)))
      (argsSome_iff fs ps (fun q h => good q (by simp [h])))

variable (rows : PresentationListing relEnv language canon domain reading)
  {state : Pattern} (admitted : domain state = true) (canonicalState : canon state = state)

include admitted canonicalState in
def constructors (name : String) (P : List Pattern → Prop)
    (invariant : ∀ ps, (∀ p ∈ ps, domain p = true) → (P ps ↔ P (ps.map canon))) :
    Listing ((referenceStructure relEnv language reading).built state name) P where
  items := rows.builds state name
  covers := by
    intro ps built
    obtain ⟨good,listed⟩ := rows.builds_complete admitted canonicalState built
    exact ⟨_,listed,invariant ps good⟩
  realizes := by
    intro args mem
    obtain ⟨ps,built,good,rfl⟩ := rows.builds_sound admitted canonicalState mem
    exact ⟨_,built,invariant ps good⟩

include admitted canonicalState in
def parts (kind : CollType) (P : Pattern × Pattern → Prop)
    (invariant : ∀ p q, domain p = true → domain q = true → (P (p,q) ↔ P (canon p,canon q))) :
    Listing (fun pair => (referenceStructure relEnv language reading).split state kind pair.1 pair.2) P where
  items := rows.splits state kind
  covers := by
    rintro ⟨p,q⟩ split
    obtain ⟨hp,hq,listed⟩ := rows.complete admitted canonicalState split
    exact ⟨_,listed,invariant p q hp hq⟩
  realizes := by
    intro pair mem
    obtain ⟨p,q,split,hp,hq,cp,cq⟩ := rows.sound admitted canonicalState mem
    exact ⟨(p,q),split,by simpa only [cp,cq] using invariant p q hp hq⟩

include admitted canonicalState in
def members (kind : CollType) (f : Formula 0) :
    Listing ((referenceStructure relEnv language reading).single state kind) (holds relEnv language reading f) where
  items := rows.singles state kind
  covers := by
    intro p single
    obtain ⟨hp,listed⟩ := rows.singles_complete admitted canonicalState single
    exact ⟨_,listed,canonical_iff canonical f hp⟩
  realizes := by
    intro p mem
    obtain ⟨q,single,hq,rfl⟩ := rows.singles_sound admitted canonicalState mem
    exact ⟨_,single,canonical_iff canonical f hq⟩


include admitted canonicalState in
def atState (successors : Successors relEnv language reading) (d : Decider relEnv language reading) :
    (formula : Formula 0) → Test (holds relEnv language reading formula state)
  | .top => Test.known true (by simp [holds, NativeStructure.sat])
  | .bot => Test.known false (by simp [holds, NativeStructure.sat])
  | .and f g => (child d f state).both fun _ => child d g state
  | .or f g => (child d f state).either fun _ => child d g state
  | .possibly l f =>
    ⟨modalEvalAt successors d.decide 1 (.possibly l f) state, fun h => modalEvalAt_exact d.exact _ _ h⟩
  | .necessarily l f =>
    ⟨modalEvalAt successors d.decide 1 (.necessarily l f) state, fun h => modalEvalAt_exact d.exact _ _ h⟩
  | .built name fs =>
    (constructors rows admitted canonicalState name
      ((referenceStructure relEnv language reading).satAll Env.closed fs)
      (argsAll_iff canonical fs)).existsTest (argsAll d fs)
  | .everyBuilt name fs =>
    (constructors rows admitted canonicalState name
      ((referenceStructure relEnv language reading).satSome Env.closed fs)
      (argsSome_iff canonical fs)).forallTest (argsSome d fs)
  | .split kind f g =>
    ((parts rows admitted canonicalState kind
      (fun p => holds relEnv language reading f p.1 ∧ holds relEnv language reading g p.2)
      (fun _ _ hp hq => and_congr (canonical_iff canonical f hp) (canonical_iff canonical g hq))).existsTest
      (fun p => (child d f p.1).both fun _ => child d g p.2)).transport (by
        constructor
        · rintro ⟨⟨x,y⟩,s,p,q⟩
          exact ⟨x,y,s,p,q⟩
        · rintro ⟨x,y,s,p,q⟩
          exact ⟨(x,y),s,p,q⟩)
  | .everySplit kind f g =>
    ((parts rows admitted canonicalState kind
      (fun p => holds relEnv language reading f p.1 ∨ holds relEnv language reading g p.2)
      (fun _ _ hp hq => or_congr (canonical_iff canonical f hp) (canonical_iff canonical g hq))).forallTest
      (fun p => (child d f p.1).either fun _ => child d g p.2)).transport (by
        constructor
        · exact fun h x y => h (x,y)
        · exact fun h p => h p.1 p.2)
  | .single kind f =>
    (members canonical rows admitted canonicalState kind f).existsTest (child d f)
  | .everySingle kind f =>
    (members canonical rows admitted canonicalState kind f).forallTest (child d f)
  | .empty k => Test.known (rows.empty state k) (rows.empty_iff admitted canonicalState).symm
  | .nonEmpty k => (Test.known (rows.empty state k) (rows.empty_iff admitted canonicalState).symm).neg
  | .typed t =>
    if h : rows.types t then Test.known (rows.typed state t) (rows.typed_iff admitted canonicalState h).symm
    else Test.unknown
  | .untyped t =>
    if h : rows.types t then (Test.known (rows.typed state t) (rows.typed_iff admitted canonicalState h).symm).neg
    else Test.unknown
  | other => child (namedDecider canon domain canonical) other state

variable (forms : CanonicalForms relEnv language fuel)
    (listing : PresentationListing relEnv language forms.canon forms.domain forms.reading)

/-- Descend one layer. The tested state is canonical and the result is
transported back to the original input by invariance of closed formulas. -/
def layer (d : Decider relEnv language forms.reading) : Decider relEnv language forms.reading where
  decide f t :=
    if h : forms.domain t then
      (atState forms.canonical listing (forms.canonical.admitted_canon h) (forms.canonical.idempotent h)
        (ownSuccessors forms) d f).result
    else none
  exact := by
    intro f t b chosen
    split at chosen
    · rename_i h
      exact (canonical_iff forms.canonical f h).trans
        ((atState forms.canonical listing (forms.canonical.admitted_canon h) (forms.canonical.idempotent h)
          (ownSuccessors forms) d f).exact chosen)
    · contradiction

/-- Bounded descent over one formula. The zero-round observation is empty. -/
def bounded : ℕ → Decider relEnv language forms.reading
  | 0 => { decide := fun _ _ => none, exact := by intro _ _ _ h; contradiction }
  | n+1 => layer forms listing (bounded n)

/-- Try local observations first. The finite-region strategy can also decide
queries whose syntax is deeper than the observation budget. -/
def decider (rounds : ℕ) : Decider relEnv language forms.reading :=
  (bounded forms listing rounds).orElse (presentedDecider forms listing rounds)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDescent
