module

public import Mettapedia.GSLT.Control.StrategyLayer
public import Mettapedia.GSLT.LanguageDef.CheckedLayers
public import Mettapedia.GSLT.Control.StrategyDeadlines
public import Mettapedia.GSLT.Control.StrategyQuestions
public import Mettapedia.GSLT.Control.StrategyPresentation
public import Mettapedia.GSLT.Control.OperandInterleaving
public import Mettapedia.GSLT.Control.StrategySelection
public import Mettapedia.GSLT.Control.StrategyTransport
public import Mettapedia.GSLT.Control.ModalQuestions
public import Mettapedia.GSLT.Control.SilentFrontier
public import Mettapedia.GSLT.Control.SharingChoices
public import Mettapedia.GSLT.Control.ControllerMemory
public import Mettapedia.GSLT.Control.StrategyInterfaces
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CommandCoverage
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CommandMemory
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ProgressBasis
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ModalBasis

/-!
# Strategies of an authored language

The checked base fixes the meaning of clause numbers. An authored
strategy layer supplies the declarations. Resolve a name for evaluation,
comparison or search at the point where it is used.

A controller over occurrences says which command to offer. A residual
program keeps the complete list of replies, with their original order
and multiplicity. On states outside the controller's winning computation
a missing or inapplicable decision leaves the original moves intact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyLayer

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.NativeTypes.GeneratedLogic Commands
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.InevitableObservation

variable (d : LanguageDef strategies)

/-- Resolve all modes needed by a selected root, including subsidiary
modes. This accepts the same local words as evaluation of a document. -/
def evaluation (key : String) : Except String EvaluationLocalWords.Strategies :=
  EvaluationLocalWords.resolveBlocks (blocks d.extension) d.base.name d.base.language key

section LocalPrograms

open LocalStrategy.Core
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness)

/-- An evaluator can resolve a mode only in its own catalogue. -/
abbrev Declared (p : EvaluationLocalWords.Strategies) :=
  {m : String // (p.catalogue.lookup m).isSome}

abbrev Scanner := Pattern → List (Witness × Pattern)

/-- A decision to share local code can precede the choice of guest
scanner. In particular the list of root occurrences may still be open.
The observation ranges over the translated strategy questions. -/
theorem share_before_execution (p : EvaluationLocalWords.Strategies)
    (a b : Declared p) (roots : Scanner) (closed : Pattern → Bool) :
    (∃ (N : Type) (key : String → N), key a.val = key b.val ∧
      ∀ (scan : Scanner) (ready : Pattern → Bool),
        Nonempty (Sharing (p.interface scan ready) key)) ↔
      ∀ f, (Records.system (p.interface roots closed)).sat (Records.translate f) (.mode a.val) ↔
        (Records.system (p.interface roots closed)).sat (Records.translate f) (.mode b.val) := by
  let l := p.interface roots closed
  constructor
  · rintro ⟨N,key,eq,family⟩ f
    rw [Records.exact,Records.exact]
    exact (share_iff l a.val b.val).mp ⟨N,key,family roots closed,eq⟩ f
  · intro agree
    have same : classify l a.val = classify l b.val := by
      apply (class_iff ..).mpr
      intro f
      exact (Records.exact l f a.val).symm.trans ((agree f).trans (Records.exact l f b.val))
    refine ⟨ModeClass l,classify l,same,fun scan ready => ⟨?_⟩⟩
    exact ⟨(canonical l).representative,(canonical l).section_key,
      (canonical l).words,(canonical l).values⟩

end LocalPrograms

def search (key : String) :=
  StrategyRoles.plan d.base.language (blocks d.extension) d.base.name key

/-- Use the checked computation and conversion layers together. Every
additional rewrite in the extension must have the form of a waiting
table lookup. The comparison uses the evaluator's resolved words.
The general conversion result is `EvaluationComparison.Theory.accepted`. -/
def compareUsing (compute : LanguageDef strategies) (mode key : String)
    (atoms : String → List (ℕ × List Pattern)) : Except String EvaluationComparison.Theory := do
  let program ← (← evaluation compute mode).withRootScan
  let language := d.base.language
  let chosen ← (StrategyRoles.select language .comparison
    (blocks d.extension) d.base.name key).mapError reprStr
  EvaluationComparison.Theory.attach program mode d.base.name language [chosen] atoms

def disjoint : Bool :=
  (List.finRange d.base.rewrites.length).all (fun i => (names d.extension i).length ≤ 1)

theorem disjoint_iff : disjoint d ↔ Disjoint d.extension := by
  simp [disjoint, Disjoint]

section Authoring

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.GSLT.LanguageDef.ExtensionComposition

/-- Authors can name clauses before any clause numbers exist. -/
def declarations : CompositionalLayer LanguageDef.Source :=
  (FreeDocumentLayer.constant LanguageDef.Source (GSLT.FreeDocumentElaboration.orderedList Phrase)).toCompositionalLayer

inductive Refusal where
  | unresolved | overlapping
  deriving DecidableEq

def resolve (c : CoreLanguageDef) (doc : List Phrase) : Except Refusal (List (Entry c)) :=
  match read c doc with
  | none => .error .unresolved
  | some xs => if disjoint (enrich c xs) then .ok xs else .error .overlapping

theorem resolve_iff (c : CoreLanguageDef) (doc : List Phrase) (entries : List (Entry c)) :
    resolve c doc = .ok entries ↔ read c doc = some entries ∧ Disjoint entries := by
  unfold resolve
  cases read c doc with
  | none => simp
  | some xs =>
    have check : disjoint (enrich c xs) ↔ Disjoint xs := disjoint_iff _
    by_cases ok : disjoint (enrich c xs)
    · simp only [ite_eq_left ok,Except.ok.injEq,Option.some.injEq]
      exact ⟨fun eq => ⟨eq,eq ▸ check.mp ok⟩,And.left⟩
    · simp only [ite_eq_right ok,reduceCtorEq,Option.some.injEq,false_iff]
      exact fun ⟨eq,uniq⟩ => ok (check.mpr (eq.symm ▸ uniq))

/-- Interpret a catalogue over exactly the core issued for this document. -/
def install (doc : LanguageDef declarations) :
    Except (CoreReduction.Failure ⊕ Refusal) (LanguageDef strategies) :=
  doc.lower strategies fun c _ xs => resolve c xs

theorem install_iff (doc : LanguageDef declarations) :
    install doc = .ok d ↔ doc.base.toCore = .ok d.base ∧
      read d.base doc.extension = some d.extension ∧ Disjoint d.extension := by
  refine (doc.lower_iff strategies (fun c _ xs => resolve c xs) d).trans ?_
  rw [exists_prop]
  exact and_congr_right fun _ => resolve_iff d.base doc.extension d.extension

end Authoring

variable {X : Type*} (edges : X → List (Rule d.base × X))

/-- The outer option is undefined off the chosen region. The inner
option is the automatic command at a purely environmental state. -/
abbrev Proposal (X : Type*) := X → Option (Option String)

def controlled (p : Proposal X) (x : X) : List X :=
  match p x with
  | none => (edges x).map Prod.snd
  | some a =>
    if a ∈ menu d.extension edges x then replies d.extension edges x a
    else (edges x).map Prod.snd

theorem controlled_iff (p : Proposal X) (x y : X) :
    y ∈ controlled d edges p x ↔
      ∃ slot, (slot,y) ∈ edges x ∧
        ∀ a, p x = some a → a ∈ menu d.extension edges x →
          names d.extension slot = [] ∨ ∃ name, a = some name ∧ name ∈ names d.extension slot := by
  unfold controlled
  cases h : p x with
  | none => simp [List.mem_map,Prod.exists]
  | some a =>
    by_cases active : a ∈ menu d.extension edges x
    · simp [active]
      exact reply_iff d.extension edges x y a
    · simp [active,List.mem_map,Prod.exists]

theorem keeps_environment (p : Proposal X) {x y : X} {i : Rule d.base}
    (edge : (i,y) ∈ edges x) (mandatory : names d.extension i = []) :
    y ∈ controlled d edges p x :=
  (controlled_iff d edges p x y).mpr ⟨i,edge,fun _ _ _ => .inl mandatory⟩

/-- A nonempty source row cannot become a deadlock, including when
several different occurrences of one clause fire. -/
theorem availability (p : Proposal X) (x : X) :
    controlled d edges p x = [] ↔ edges x = [] := by
  constructor
  · intro empty
    by_contra active
    obtain ⟨⟨slot,t⟩,hit⟩ := List.exists_mem_of_ne_nil _ active
    unfold controlled at empty
    cases decision : p x with
    | none => simp [decision,active] at empty
    | some a =>
      by_cases admitted : a ∈ menu d.extension edges x
      · have ask := admitted
        unfold menu at ask
        cases seen : actions d.extension edges x with
        | nil =>
          have free : names d.extension slot = [] := by
            by_contra bound
            obtain ⟨name,m⟩ := List.exists_mem_of_ne_nil _ bound
            have e : name ∈ actions d.extension edges x := List.mem_flatMap.mpr ⟨_,hit,m⟩
            simp [seen] at e
          have forced := mandatory d.extension edges x t a slot hit free
          simp [decision,admitted] at empty
          simp [empty] at forced
        | cons b rest =>
          rw [seen] at ask
          obtain ⟨name,n,rfl⟩ := List.mem_map.mp ask
          rw [← seen] at n
          obtain ⟨⟨i,y⟩,e,m⟩ := List.mem_flatMap.mp n
          have keep := (reply_iff d.extension edges x y (some name)).mpr ⟨i,e,.inr ⟨name,rfl,m⟩⟩
          simp [decision,admitted] at empty
          simp [empty] at keep
      · simp [decision,admitted,active] at empty
  · intro h
    cases eq : p x <;> simp [controlled,eq,h,replies]

variable (goal : X → Bool)

/-- An automatic transition does not reveal who is moving. If a
controlled command is available, a missing command cannot be disguised
as an automatic move by pointing to a mandatory reply. -/
theorem named_iff (name : String) (declared : name ∈ catalogue d.extension) (x : X) :
    (∃ y, (table d.extension edges goal).step x (some name) y) ↔
      edges x ≠ [] ∧ (actions d.extension edges x = [] ∨ name ∈ actions d.extension edges x) := by
  constructor
  · rintro ⟨y,offered,e⟩
    obtain ⟨slot,hit⟩ := no_invention d.extension edges x y _ e
    refine ⟨List.ne_nil_of_mem hit,?_⟩
    change some name ∈ menu d.extension edges x at offered
    unfold menu at offered
    cases h : actions d.extension edges x with
    | nil => exact .inl rfl
    | cons a rest => exact .inr (by simpa [h] using offered)
  · rintro ⟨active,quiet | controlledHere⟩
    · obtain ⟨_,slot⟩ := List.exists_mem_of_ne_nil _ active
      obtain ⟨allow,same⟩ := quiet_command d.extension edges x quiet name declared
      exact ⟨_,allow,same.symm ▸ List.mem_map_of_mem slot⟩
    · obtain ⟨⟨i,y⟩,hit,h⟩ := List.mem_flatMap.mp controlledHere
      refine ⟨y,?_,(reply_iff d.extension edges x y _).mpr ⟨i,hit,.inr ⟨_,rfl,h⟩⟩⟩
      change some name ∈ menu d.extension edges x
      unfold menu
      cases ha : actions d.extension edges x <;> simp_all

theorem ready_iff (name : String) (declared : name ∈ catalogue d.extension) (I : Set X) :
    Memory.ready (table d.extension edges goal).step (fun x => goal x = true) I (some name) ↔
      ∀ x ∈ I, goal x ≠ true → edges x ≠ [] ∧
        (actions d.extension edges x = [] ∨ name ∈ actions d.extension edges x) := by
  simp only [Memory.ready,named_iff d edges goal name declared]

def forces (start : X) (p : Proposal X) :=
  Inevitable (plays (protocol (table d.extension edges goal).step) p)
    (fun x => goal x = true) start

theorem realizes {start : X} {p : Proposal X} (success : forces d edges goal start p) :
    Inevitable (fun x y => y ∈ controlled d edges p x) (fun x => goal x = true) start := by
  induction success with
  | hit h => exact .hit h
  | @progress s enabled _ ih =>
    obtain ⟨_,a,pick,⟨t,offered,e⟩,rfl⟩ := enabled
    have mem : a ∈ menu d.extension edges s := offered
    have reading : p s = some a := pick
    have chosen : controlled d edges p s = replies d.extension edges s a := by
      simp only [controlled,reading]
      exact ite_eq_left mem
    refine .progress ⟨t,chosen.symm ▸ e⟩ fun z next => ?_
    rw [chosen] at next
    exact ih _ ⟨a,pick,⟨z,offered,next⟩,rfl⟩

theorem synthesize [DecidableEq X] (region : List X)
    (closed : (table d.extension edges goal).Closed region) {start : X} (member : start ∈ region)
    (possible : ∃ p, forces d edges goal start p) :
    Inevitable (fun x y => y ∈ controlled d edges ((table d.extension edges goal).policy region) x)
      (fun x => goal x = true) start :=
  realizes d edges goal (((table d.extension edges goal).policy_iff region closed member).mpr possible)

/-- An observation restricts the proposal, including its response at
states it can actually reach. Global progress is checked for the whole
proposal before any question is removed. -/
theorem least_questions {Q V D : Type*} [DecidableEq Q] (base : X → V) (ask : Q → X → D)
    (pool : Finset Q) (start : X)
    (ok : ∃ f, forces d edges goal start (f ∘ QuestionBasis.view base ask pool)) :
    ∃ qs, QuestionBasis.Minimum base ask (forces d edges goal start) pool qs ∧
      ∃ f, Inevitable (fun x y => y ∈ controlled d edges
        (f ∘ QuestionBasis.view base ask qs) x) (fun x => goal x = true) start := by
  obtain ⟨qs,best⟩ := QuestionBasis.exists_minimum base ask _
    ((QuestionBasis.sufficient_iff_policy base ask _ pool).mpr ok)
  obtain ⟨f,success⟩ := (QuestionBasis.sufficient_iff_policy base ask _ qs).mp best.2.1
  exact ⟨qs,best,f,realizes d edges goal success⟩

/-- A finite row suffices for the memory theorem even if the language
has unboundedly many states. -/
theorem history {V : Type*} (see : X → V) (start : X) :
    let T := table d.extension edges goal
    (∃ p, Inevitable (Memory.run T.step see p) (fun s => goal s.2 = true) ([],start)) ↔
      {start} ∈ winning (protocol (Memory.reply T.step (fun x => goal x = true) see))
        (Memory.done (fun x => goal x = true)) := by
  intro T
  have branch : ∀ s a, {t | T.step s a t}.Finite :=
    fun s a => (List.finite_toSet (T.replies s a)).subset fun _ h => h.2
  simpa using Memory.eventual T.step (fun x => goal x = true) see branch {start}
    (Set.finite_singleton start)

end Mettapedia.GSLT.Control.StrategyLayer
