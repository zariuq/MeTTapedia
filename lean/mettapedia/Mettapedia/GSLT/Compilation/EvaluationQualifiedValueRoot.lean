module

public import Mettapedia.GSLT.Compilation.EvaluationNonlinearRootMenu
import all Mettapedia.GSLT.Compilation.EvaluationRootFallbackExecution

/-! # The two native terminal-root lowerings agree on visible outcomes

A closed miss reaches the unchanged return by silent forced transfers.
On a hit, the first visible menu retains each original occurrence in order.
A direct positive table may expose the menu immediately. A comparison
machine may first settle tests on the demanded data.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.QualifiedValueRoot
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ConstructorEquality (Object)
open ConstructorEquality.Probe (state)
open EvaluationStructuralValues
open NativeRootFallback (scanEvents Delivers)
open SymbolicTransfer (guestTag guestEnabled)
open Mettapedia.GSLT.Compilation.NativeRootFallback (label)

inductive Lowering (p : EvaluationLocalWords.Program) (mode head : String) (tbl : NativeTable.Table) where
  | direct (rows : NativeRootFallback.Installed p mode head tbl)
  | comparison (rows : ConstructorEquality.Probe.Installed p mode head tbl)

def Lowering.site {p mode head tbl} (s : Lowering p mode head tbl) : NativeRootFallback.Site p mode head :=
  match s with | .direct c => c.atRoot | .comparison c => c.site

structure Certificate (p : EvaluationLocalWords.Program) (mode head : String) (tbl : NativeTable.Table) where
  lowering : Lowering p mode head tbl
  declared : (p.presentation.terms.map GrammarRule.label).Nodup
  admitted : EvaluationPremiseMachine.Admitted {p.presentation with rewrites := tbl.rows}
  argumentSorts : List String
  shape : ConstructorEquality.Wire.signature p.presentation head = some (lowering.site.constructor.category,argumentSorts)
  length_eq : argumentSorts.length = lowering.site.constructor.params.length

def qualify (p : EvaluationLocalWords.Program) (mode head theoryName : String) (tbl : NativeTable.Table) :
    Except String (Certificate p mode head tbl) := do
  let src := p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head)
  let lowering : Lowering p mode head tbl ← if src.any (fun r => !r.left.freeFvarNames.Nodup) then
      Lowering.comparison <$> ConstructorEquality.Probe.qualify p mode head theoryName tbl
    else Lowering.direct <$> NativeRootFallback.qualify p mode head theoryName tbl
  let some ⟨(owner,fields),found⟩ := (ConstructorEquality.Wire.signature p.presentation head).attach
    | throw s!"{head}: expected ordinary constructor fields"
  if ok : (p.presentation.terms.map GrammarRule.label).Nodup ∧ (∀ r ∈ tbl.rows, (EvaluationPremiseMachine.requests? r).isSome = true) ∧
      owner = lowering.site.constructor.category ∧ fields.length = lowering.site.constructor.params.length then
    return ⟨lowering,ok.1,ok.2.1,fields,ok.2.2.1 ▸ found,ok.2.2.2⟩
  else throw s!"{head}: ambiguous constructor declaration or incomplete reference scanner"

/-- Qualify a native table from the same public source and theory selection
used to derive it. A caller supplies the constructor and authored strategy. -/
def read (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (mode head text : String)
    (which : Option String := none) : Except String (Σ p, Σ tbl, Certificate p mode head tbl) := do
  let p ← EvaluationLocalWords.compileLocal lib d mode which
  let tbl ← NativeTable.readText text
  let some src := d.atTheory which | throw "no selected theory"
  let expected := (src.entry.map (String.intercalate "." ·.1)).getD ""
  return ⟨p,tbl,← qualify p mode head expected tbl⟩

def Certificate.site {p mode head tbl} (s : Certificate p mode head tbl) : NativeRootFallback.Site p mode head :=
  s.lowering.site

private theorem projected {l : LanguageDef.Source} (admitted : EvaluationPremiseMachine.Admitted l) (rel : Engine.RelationEnv)
    (tag : RewriteRule → Option String) (s t : Pattern) :
    Fixed.Step rel l s t ↔ ∃ id, (id,t) ∈ scanEvents l tag s := by
  constructor
  · rintro ⟨w,step_⟩
    have read := (EvaluationPremiseMachine.run_iff l rel admitted s t w).mpr step_
    cases step_ with
    | @rule _ _ _ r _ _ _ found _ _ _ =>
      exact ⟨tag r,List.mem_filterMap.mpr ⟨_,read,by simp [label,found]⟩⟩
  · rintro ⟨id,hit⟩
    obtain ⟨⟨w,u⟩,read,seen⟩ := List.mem_filterMap.mp hit
    have step_ := (EvaluationPremiseMachine.run_iff l rel admitted s u w).mp read
    cases step_ with
    | rule found matched prems reduct =>
      simp only [label,found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at seen
      exact ⟨_,seen.2 ▸ Inputs.StepValid.rule found matched prems reduct⟩

private theorem wrapped_linear {stage dest a b} (w : NativeRootFallback.Wrapped stage dest a b)
    (linear : a.freeFvarNames.Nodup) : w.row.left.freeFvarNames.Nodup := by
  rw [w.input]
  change (a.freeFvarNames ++ ([w.k] ++ [])).Nodup
  rw [List.append_nil,List.nodup_append]
  exact ⟨linear,List.nodup_singleton _,fun x hx y hy => by
    simp only [List.mem_singleton] at hy
    subst y
    exact fun eq => w.freshLeft (eq ▸ hx)⟩

def visible (source l : LanguageDef.Source) (s : Pattern) := (scanEvents l (guestTag source) s).any (fun row => row.1.isSome)

private theorem invisible {src target : LanguageDef.Source} {s : Pattern} (ok : EvaluationPremiseMachine.Admitted target)
    (rel : Engine.RelationEnv) (quiet : guestEnabled src target s = false) : visible src target s = false := by
  apply List.any_eq_false.mpr
  rintro ⟨id,t⟩ m named
  obtain ⟨⟨w,u⟩,read,seen⟩ := List.mem_filterMap.mp m
  have step_ := (EvaluationPremiseMachine.run_iff target rel ok s u w).mp read
  cases step_ with
  | @rule _ _ i r b bs prems found matched _ _ =>
    simp only [label,found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at seen
    rw [←seen.1] at named
    have enabled : (src.rewrites.map RewriteRule.name).contains r.name := by
      unfold guestTag at named
      split at named <;> first | assumption | contradiction
    exact (List.any_eq_false.mp quiet r (List.mem_of_getElem? found)) (Bool.and_eq_true_iff.mpr ⟨enabled,
      by cases h : matchRule r s <;> simp_all⟩)

private theorem forget {src target : LanguageDef.Source} {rel : Engine.RelationEnv} {n a b}
    (ok : EvaluationPremiseMachine.Admitted target) (path : ConstructorEquality.Probe.Forced src target rel n a b) :
    DeterministicSegments.Interval (Step rel target) (visible src target) n a b := by
  induction path with
  | nil => exact .nil _
  | advance quiet one _ ih => exact .advance (invisible ok rel quiet) one ih

/-- Check the data at the terminal instruction: the constructor and its
fields are sorted, and every demanded field currently holds a value. -/
def Certificate.ready {p mode head tbl} (cert : Certificate p mode head tbl) (xs : List Pattern) :=
  ConstructorEquality.objectAt (ConstructorEquality.Wire.signature p.presentation) cert.site.constructor.category (.apply head xs) &&
    cert.site.fields.all fun i => xs[i]?.any (p.interface.accepts mode)

theorem Certificate.ready_iff {p mode head tbl} (cert : Certificate p mode head tbl) (xs : List Pattern) :
    cert.ready xs = true ↔ Object (ConstructorEquality.Wire.signature p.presentation) cert.site.constructor.category (.apply head xs) ∧
      ∀ i ∈ cert.site.fields, ∃ v, xs[i]? = some v ∧ p.interface.accepts mode v = true := by
  have one (i : Nat) : xs[i]?.any (p.interface.accepts mode) = true ↔ ∃ v, xs[i]? = some v ∧ p.interface.accepts mode v = true := by
    cases xs[i]? <;> simp
  simp only [Certificate.ready,Bool.and_eq_true,ConstructorEquality.objectAt_iff,List.all_eq_true,one]

/-- After the authored fields have returned, every admitted table realizes
the same terminal instruction. The zero-length interval is observable as
a distinct physical cost when the direct table is already at its offer. -/
theorem Certificate.observation {p mode head tbl} (cert : Certificate p mode head tbl) (xs : List Pattern)
    (ready : cert.ready xs = true)
    (k : Pattern) (rel : Engine.RelationEnv) :
    let t := Pattern.apply head xs
    let l := {p.presentation with rewrites := tbl.rows}
    let start := state cert.site.stage t k
    let block_ := DeterministicSegments.Interval (Step rel l) (visible p.presentation l)
    let sort := cert.site.constructor.category
    match Control.LocalStrategy.inspect p.interface mode t [.root] with
    | .value => ∃ n, block_ n start (state (NativeTable.layout.ret sort) t k)
    | .root e es => ∃ n q, block_ n start q ∧ List.Forall₂ (Delivers p.presentation (NativeTable.layout.eval sort) k)
        (e::es) (scanEvents l (guestTag p.presentation) q)
    | _ => False := by
  obtain ⟨typed,returned⟩ := (cert.ready_iff xs).mp ready
  have arity : xs.length = cert.site.constructor.params.length := by
    cases typed with
    | app found children =>
      have sorts := (Prod.mk.inj (Option.some.inj (found.symm.trans cert.shape))).2
      exact children.length.trans (sorts ▸ cert.length_eq)
  obtain ⟨direct | comparison,unique,admitted,_,_,_⟩ := cert
  · intro t l start block_ sort
    change xs.length = direct.atRoot.constructor.params.length at arity
    change Object _ direct.atRoot.constructor.category _ at typed
    obtain ⟨sortEq,arityEq,stageEq⟩ := (by simpa only [Prod.mk.injEq] using direct.layout :
      direct.sort = direct.atRoot.constructor.category ∧ direct.group.arity = direct.atRoot.constructor.params.length ∧ direct.stage = direct.atRoot.stage)
    have physical := direct.offer xs (arity.trans arityEq.symm) (sortEq ▸ ConstructorEquality.Wire.conforming unique typed) returned k
    change match Control.LocalStrategy.inspect p.interface mode t [.root] with
      | .value => scanEvents l (guestTag p.presentation) (state direct.stage t k) = [(none,state (NativeTable.layout.ret direct.sort) t k)]
      | .root e es => List.Forall₂ _ (e::es) (scanEvents l (guestTag p.presentation) (state direct.stage t k))
      | _ => False at physical
    cases h : Control.LocalStrategy.inspect p.interface mode t [.root] <;> rw [h] at physical <;> try contradiction
    · change ∃ n, block_ n (state direct.atRoot.stage t k) (state (NativeTable.layout.ret direct.atRoot.constructor.category) t k)
      rw [←stageEq,←sortEq]
      have quiet : visible p.presentation l (state direct.stage t k) = false := by simp [visible,physical]
      have exactAt : LocalReading rel l (state direct.stage t k) := by
        apply EvaluationMachineLowering.Administration.Selected.local_reading (canonical := false) (by simp)
        intro r present mode bs hit
        let ctl := EvaluationMachineLowering.Administration.ControlShape.first direct.stage head
        have inside : r ∈ tbl.rows.filter (fun q => ctl.admits q.left) :=
          List.mem_filter.mpr ⟨present,ctl.admits_of_reading r xs k hit⟩
        have all_ : direct.group.hits.map (fun h => h.physical.row) ++
            direct.group.misses.map (fun m => m.physical.row) =
            tbl.rows.filter (fun q => ctl.admits q.left) := direct.physical
        rw [←all_] at inside
        cases List.mem_append.mp inside with
        | inl h =>
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
          simp [EvaluationMachineLowering.Administration.Selected.accepts,
            EvaluationMachineLowering.Administration.Selected.eligible,x.physical.unconditional,
            Uniform.DirectLeftMatching.admits,x.physical.implicit_,x.physical.capture,
            wrapped_linear x.physical x.arm.linear]
        | inr h =>
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
          simp [EvaluationMachineLowering.Administration.Selected.accepts,
            EvaluationMachineLowering.Administration.Selected.eligible,x.physical.unconditional,
            Uniform.DirectLeftMatching.admits,x.physical.implicit_,x.physical.capture,
            wrapped_linear x.physical x.linear]
      exact ⟨1,.advance quiet (fun u => by
        rw [show Step rel l (state direct.stage t k) u ↔ Fixed.Step rel l (state direct.stage t k) u from
          (exists_congr fun _ => exactAt.iff).symm,
          projected admitted rel (guestTag p.presentation),physical]; simp) (.nil _)⟩
    · change ∃ n q, block_ n (state direct.atRoot.stage t k) q ∧ List.Forall₂ (Delivers _ (NativeTable.layout.eval direct.atRoot.constructor.category) _) _ _
      rw [←stageEq,←sortEq]
      exact ⟨0,_,.nil _,physical⟩
  · intro t l start block_ sort
    have result := comparison.offer xs arity typed returned k rel
    change match Control.LocalStrategy.inspect p.interface mode t [.root] with
      | .value => ∃ n, ConstructorEquality.Probe.Forced p.presentation l rel n start (state (NativeTable.layout.ret sort) t k)
      | .root e es => (∃ n, ConstructorEquality.Probe.Forced p.presentation l rel n start (state ("CekOffer_" ++ head) t k)) ∧ List.Forall₂ _ (e::es) _
      | _ => False at result
    cases h : Control.LocalStrategy.inspect p.interface mode t [.root] <;> rw [h] at result <;> try contradiction
    · obtain ⟨n,path⟩ := result; exact ⟨n,forget admitted path⟩
    · obtain ⟨⟨n,path⟩,menu⟩ := result; exact ⟨n,_,forget admitted path,menu⟩

end Mettapedia.GSLT.Compilation.QualifiedValueRoot
