module

public import Mettapedia.GSLT.Compilation.EvaluationRootProfile

/-! # The reachable control phases of a root-only evaluator

This comparison is for the fixed-input, root-only control table.
The phase relation refers to the source evaluation strategy. Its one
contraction event uses an actual source step. The other events have a
strictly decreasing administrative rank. The checked emitted language
realizes and reflects these transitions on every licensed ground state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Spec)
open Administration

inductive Phase where
  | eval | reduce | returning | done
  deriving DecidableEq, Repr

def wire (n : Layout) (sort : String) (p : Phase) (t : Pattern) : Pattern :=
  match p with
  | .eval => load n sort t
  | .reduce => .apply (n.reduce sort) [t,.apply (n.halt sort) []]
  | .returning => .apply (n.ret sort) [t,.apply (n.halt sort) []]
  | .done => value n sort t

theorem wire_inj (n : Layout) (sort : String) {p q : Phase} {t u : Pattern} :
    wire n sort p t = wire n sort q u ↔ p = q ∧ t = u := by
  cases p <;> cases q <;> simp [wire,load,value,Layout.eval,Layout.reduce,Layout.ret,Layout.done_]

def Licensed (m : Machine) (p : Phase) (t : Pattern) : Prop :=
  match p with
  | .eval => True
  | .reduce => m.spec.declaration.isValue t = false
  | .returning | .done => m.spec.declaration.isValue t = true

inductive Hop (m : Machine) (env : RelationEnv) : Phase → Pattern → Phase → Pattern → Prop where
  | ready {t} (nonvalue : m.spec.declaration.isValue t = false) : Hop m env .eval t .reduce t
  | result {t} (isValue : m.spec.declaration.isValue t = true) : Hop m env .eval t .returning t
  | contract {s t} (step : SourceStep env m.language m.spec s t) : Hop m env .reduce s .eval t
  | halt {t} : Hop m env .returning t .done t

private theorem input_iff (n : Layout) (sort head next name : String) (xs : List Pattern) (k out : Pattern)
    {target : LanguageDef.Source} (h : selectsLayout target name (.whole (n.eval sort) head : OperandView xs.length n.forbidden)
      (.whole next head) = true) (env : RelationEnv) :
    Fixed.Step env target (.apply (n.eval sort) [.apply head xs,k]) out ↔ out = .apply next [.apply head xs,k] := by
  have firing := step_layout_iff h env (fun i : Fin xs.length => xs[i.val]) k out
  simpa only [OperandView.render,List.ofFn_getElem] using firing

theorem halt_iff {n : Layout} {sort : String} {target : LanguageDef.Source} (h : haltChecked n target sort = true)
    (env : RelationEnv) (t out : Pattern) :
    Fixed.Step env target (wire n sort .returning t) out ↔ out = wire n sort .done t := by
  cases sel : (ControlShape.second (n.ret sort) (n.halt sort)).select? target with
  | none => simp [haltChecked,sel] at h
  | some r =>
    have fields : operationalRow r = operationalRow (haltRule n sort) := by simpa [haltChecked,sel] using h
    exact ((ControlShape.second (n.ret sort) (n.halt sort)).step_iff sel env [] t out).trans
      ((same_firing fields _ _).trans (halt_fires_iff n sort t out))

private theorem possibleHead_of_reading {i : Inputs} {r : RewriteRule} {head : String}
    {xs : List Pattern} {bs : Mettapedia.OSLF.MeTTaIL.Match.Bindings}
    (matched : bs ∈ i.matchLeft r (.apply head xs)) : possibleHead head r.left = true := by
  change bs ∈ Mettapedia.OSLF.MeTTaIL.Match.matchPatternReading _ _ [] 0 r.left (.apply head xs) at matched
  cases h : r.left with
  | fvar _ => simp [possibleHead]
  | apply c ps =>
    rw [h] at matched
    unfold Mettapedia.OSLF.MeTTaIL.Match.matchPatternReading at matched
    by_cases eq : c = head
    · simp [possibleHead, eq]
    · simp [eq] at matched
  | bvar _ | lambda _ _ | multiLambda _ _ _ | subst _ _ | collection _ _ _ =>
    rw [h] at matched
    simp [Mettapedia.OSLF.MeTTaIL.Match.matchPatternReading] at matched

theorem no_done_reading {i : Inputs} {n : Layout} {sort : String} {target : LanguageDef.Source}
    (h : finishedChecked n target sort = true) (env : RelationEnv) (t out : Pattern) :
    ¬ ∃ w, Inputs.StepValid i env target (wire n sort .done t) w out := by
  rintro ⟨_, valid⟩
  cases valid with
  | rule found matched _ _ =>
    have absent := List.all_eq_true.mp h _ (List.mem_iff_getElem?.mpr ⟨_, found⟩)
    have possible := possibleHead_of_reading (head := n.done_ sort) (xs := [t]) matched
    simp [possible] at absent

theorem no_done {n : Layout} {sort : String} {target : LanguageDef.Source} (h : finishedChecked n target sort = true)
    (env : RelationEnv) (t out : Pattern) : ¬ Step env target (wire n sort .done t) out :=
  no_done_reading (i := .schematic) h env t out

theorem step_iff {m : Machine} {n : Layout} {target : LanguageDef.Source} {sort : String}
    (checked : check m n target sort = true) (guestEnv targetEnv : RelationEnv)
    {p : Phase} {t : Pattern} (ground : Ground (alphabet m.language sort) t) (licensed : Licensed m p t)
    (out : Pattern) :
    Fixed.Step targetEnv target (wire n sort p t) out ↔ ∃ q u, out = wire n sort q u ∧ Hop m guestEnv p t q u := by
  obtain ⟨root,heads,halts,finished⟩ := check_parts checked
  obtain ⟨head,xs,rfl,decl⟩ := ground_root ground
  have one := heads _ decl
  let k := Pattern.apply (n.halt sort) []
  cases p with
  | eval =>
    by_cases v : head ∈ m.spec.values
    · have valueYes : m.spec.declaration.isValue (.apply head xs) = true := by
        simp [Declaration.isValue,Spec.declaration,TermView.ofPattern,v]
      simp only [headCheck,v,↓reduceIte] at one
      rw [show Fixed.Step targetEnv target (wire n sort .eval (.apply head xs)) out ↔ out = wire n sort .returning (.apply head xs) from
        input_iff n sort head _ _ xs k out one targetEnv]
      constructor
      · rintro rfl; exact ⟨_,_,rfl,.result valueYes⟩
      · rintro ⟨q,u,eq,edge⟩
        cases edge with
        | result _ => exact eq
        | ready no => simp [valueYes] at no
    · have valueNo : m.spec.declaration.isValue (.apply head xs) = false := by
        simp [Declaration.isValue,Spec.declaration,TermView.ofPattern,v]
      simp only [headCheck,v,↓reduceIte,Bool.and_eq_true] at one
      rw [show Fixed.Step targetEnv target (wire n sort .eval (.apply head xs)) out ↔ out = wire n sort .reduce (.apply head xs) from
        input_iff n sort head _ _ xs k out one.1.1 targetEnv]
      constructor
      · rintro rfl; exact ⟨_,_,rfl,.ready valueNo⟩
      · rintro ⟨q,u,eq,edge⟩
        cases edge with
        | ready _ => exact eq
        | result yes => simp [valueNo] at yes
  | reduce =>
    change m.spec.declaration.isValue (.apply head xs) = false at licensed
    have nonvalue : head ∉ m.spec.values := of_decide_eq_false licensed
    simp only [headCheck,nonvalue,↓reduceIte,Bool.and_eq_true] at one
    have next := step_contract_iff one.1.2 targetEnv guestEnv xs k out
    constructor
    · intro targetStep
      obtain ⟨u,source,eq⟩ := next.mp targetStep
      exact ⟨.eval,u,eq,.contract ((source_step_iff root guestEnv).mpr ⟨licensed,source⟩)⟩
    · rintro ⟨q,u,eq,edge⟩
      cases edge with
      | contract st => exact next.mpr ⟨_,((source_step_iff root guestEnv).mp st).2,eq⟩
  | returning =>
    rw [halt_iff halts]
    constructor
    · rintro rfl; exact ⟨_,_,rfl,.halt⟩
    · rintro ⟨q,u,eq,edge⟩; cases edge; exact eq
  | done =>
    constructor
    · exact fun h => (no_done_reading (i := .literal) finished _ _ _ h).elim
    · rintro ⟨q,u,_,h⟩; cases h

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
