module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.GSLT.Compilation.EvaluationSourceInventory
public import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public import Mettapedia.GSLT.Control.LocalStrategyRootRestriction

/-! # Root restrictions on executable, named evaluation contexts

A return from any successful field call rebuilds the same parent head. A
value-root restriction therefore specializes throughout a finite frame run,
including under binders. Candidate testing uses the actual reference matcher.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.ValueRoots
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy

def marked (heads : String → Bool) : Pattern → Bool
  | .apply c _ => heads c
  | _ => false

theorem put_head {l : LanguageDef.Source} {t : Pattern} {f place_} (ok : place l t f = some place_)
    (heads : String → Bool) (v : Pattern) : marked heads (place_.val.put v) = marked heads t := by
  cases t <;> try contradiction
  rename_i h args
  unfold place at ok
  obtain ⟨ps,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨i,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · split at ok
    · cases ok; rfl
    · split at ok <;> first | contradiction | cases ok; rfl
    · split at ok <;> first | contradiction | cases ok; rfl
  · contradiction

theorem stable (p : Program) (heads : String → Bool) : RootRestriction.stable p.interface (marked heads) := by
  intro t f x found v
  obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  exact put_head hit heads v

/-- On the real named machine, restricting root firings at selected heads
and deleting their attempts from the plan yield the same complete finite
source-event words and results. Occurrence witnesses retain their original
rule index and premise evidence. -/
theorem runs_iff (p : Program) (heads : String → Bool) (m : String) (t a : Pattern) (w : List Witness) :
    Control.LocalStrategy.Path (RootRestriction.specialize p.interface (marked heads))
      (.search (.eval (kind := m) t .nil)) w (.search (.ret a .nil)) ↔
    Control.LocalStrategy.Evaluates (RootRestriction.restrict p.interface (marked heads)) m t (p.interface.word m t) w a :=
  RootRestriction.runs_iff (stable p heads) m t a w

/-- The same infinite observable streams are possible on the two named
machines, including the menus in which a scheduler made its choices. -/
theorem infinite_iff (p : Program) (heads : String → Bool) (m : String) (t : Pattern)
    (stream : Nat → RootRestriction.Observation Pattern Witness) :
    Distinction.OrderedSimulation.ObservesInfinite
      ((machine (RootRestriction.restrict p.interface (marked heads))).machine m)
      (.search (.eval t .nil)) RootRestriction.observe stream ↔
    Distinction.OrderedSimulation.ObservesInfinite
      ((machine (RootRestriction.specialize p.interface (marked heads))).machine m)
      (.search (.eval t .nil)) RootRestriction.observe stream :=
  RootRestriction.infinite_iff (stable p heads) m t stream

theorem matched_candidate {r : RewriteRule} {h : String} {args initial}
    (used : initial ∈ matchRule r (.apply h args)) : Control.LocalStrategy.candidateAt h r := by
  cases form : r.left <;> simp only [Control.LocalStrategy.candidateAt,form]
  rename_i c xs
  by_contra neq
  have different : (c == h) = false := Bool.eq_false_iff.mpr neq
  simp [matchRule,form,Match.matchPatternReading,different] at used

theorem empty_of_disjoint (p : Program) {h : String} (args : List Pattern)
    (disjoint : p.presentation.rewrites.any (Control.LocalStrategy.candidateAt h) = false) :
    p.interface.roots (.apply h args) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨w,t⟩ mem
  have step_ := (root_occurrences p Engine.RelationEnv.empty _ _ _).mp mem
  cases step_ with
  | rule listed matched _ _ =>
    have candidate := matched_candidate matched
    exact (Bool.eq_false_iff.mp disjoint) (List.any_eq_true.mpr ⟨_,List.mem_of_getElem? listed,candidate⟩)

/-- The structural reader emits the terminal return even on currently
irreducible values. Adding a guest rule later preserves the author's choice. -/
theorem authored_word (code : EvaluationStructuralValues.Code) (head : String) (fs : List String) :
    structuralWord code head fs =
      RootRestriction.strip (code.fields head).isSome (fs.map (fun f => Item.field f none) ++ [.root]) := by
  rw [RootRestriction.strip_visits]
  cases flag : (code.fields head).isSome <;> simp [structuralWord,flag,RootRestriction.strip]

theorem retained_attempt (p : Program) {head : String} (args : List Pattern)
    (disjoint : p.presentation.rewrites.any (Control.LocalStrategy.candidateAt head) = false) (m : String) :
    Control.LocalStrategy.inspect p.interface m (.apply head args) [.root] =
    Control.LocalStrategy.inspect p.interface m (.apply head args) [] :=
  (RootRestriction.terminal_iff ..).mpr ⟨empty_of_disjoint p args disjoint,rfl⟩

/-- After all requested fields have returned, an explicit root publishes
the term on a closed miss if its value grammar accepts it. Otherwise each
guest witness starts its own continuation. -/
theorem terminal_run_iff (p : Program) (m : String) (t a : Pattern) (w : List Witness) :
    Evaluates p.interface m t [.root] w a ↔
      (p.interface.roots t = [] ∧ p.interface.accepts m t = true ∧ w = [] ∧ a = t) ∨
      ∃ e u rest, (e,u) ∈ p.interface.roots t ∧ w = e :: rest ∧
        Evaluates p.interface m u (p.interface.word m u) rest a := by
  constructor
  · intro run
    cases run with
    | value chosen =>
      have seen := (inspect_iff ..).mpr chosen
      cases roots : p.interface.roots t <;> cases accepts : p.interface.accepts m t <;>
        simp [inspect,roots,accepts,show p.interface.closed t = true from rfl] at seen
      exact .inl ⟨rfl,rfl,rfl,rfl⟩
    | contract chosen member more =>
      have seen := (inspect_iff ..).mpr chosen
      cases roots : p.interface.roots t with
      | nil =>
        cases accepts : p.interface.accepts m t <;>
          simp [inspect,roots,accepts,show p.interface.closed t = true from rfl] at seen
      | cons first tail =>
        simp only [inspect,roots,Offer.root.injEq] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact .inr ⟨_,_,_,roots ▸ member,rfl,more⟩
    | field chosen _ _ =>
      have seen := (inspect_iff ..).mpr chosen
      cases roots : p.interface.roots t <;> cases accepts : p.interface.accepts m t <;>
        simp [inspect,roots,accepts,show p.interface.closed t = true from rfl] at seen
  · rintro (⟨miss,ready,rfl,rfl⟩ | ⟨e,u,rest,member,rfl,more⟩)
    · exact .value (.pass miss rfl (.value ready))
    · cases roots : p.interface.roots t with
      | nil => simp [roots] at member
      | cons first tail =>
        exact .contract (.fire roots) (roots ▸ member) more

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.ValueRoots

namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL.Syntax
open EvaluationMachineLowering
open EvaluationMachineLowering.Administration (rawRows)

/-- The structural emitter retains every raw source occurrence when guest
premises need it. Only the indexed roots in the control part are filtered. -/
theorem emitted_value_rows {p : Program} {code : EvaluationMachineLowering.Code} (built : emit p = .ok code) :
    rawRows code = SourceInventory.rows p.language p.code.demand (p.language.rewrites.any (fun r => !r.premises.isEmpty))
      (visibleRoots p.code p.language) ++ returns (layout p.language) p.code p.language.terms := by
  unfold emit at built
  split at built <;> try contradiction
  cases made : emitFor p.language p.code.demand (p.language.rewrites.any (fun r => !r.premises.isEmpty))
      (visibleRoots p.code p.language) with
  | error err => simp [made,Except.mapError,Except.map] at built
  | ok base =>
    obtain rfl : addReturns p base = code := by simpa [made,Except.mapError,Except.map] using built
    have order := SourceInventory.emitted_rows made
    have lay := (Administration.emitted_rows_for made).1
    change rawRows (addReturns p base) = _
    simp only [addReturns,rawRows,List.flatMap_append,List.flatMap_singleton]
    change rawRows base ++ returns base.layout p.code p.language.terms = _
    rw [order,lay]

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
