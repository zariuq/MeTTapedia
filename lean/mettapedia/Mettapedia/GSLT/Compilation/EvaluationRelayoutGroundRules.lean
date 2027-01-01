module

public import Mettapedia.GSLT.Compilation.EvaluationRelayoutQueries
public import Mettapedia.GSLT.Compilation.EvaluationStructuralConvergence
public import Mettapedia.GSLT.Control.StructuralTermRelayout
public import Mettapedia.GSLT.Control.StructuralRelayoutFrontiers
public import Mettapedia.GSLT.LanguageDef.DecidableRelations.Stores

/-! # Transport of a complete table of ground guest rewrites

Reading the independent reference matcher on ground inputs fixes each
initial substitution and each premise word. Related left and right sides
at the same rule ordinals preserve these proof-relevant contractions.
Duplicate rules keep their separate ordinals.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
open Control.StructuralValues
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open LanguageDef.DecidableRelations (FirstOrder isFirstOrder isFirstOrder_iff matchPattern_firstOrder)
abbrev Layouts := Layout.Slots Control.TermView.ofPattern

def literal (r : RewriteRule) : Option Pattern := do
  guard (r.premises.isEmpty && isFirstOrder r.left && isFirstOrder r.right && leftByCapture r)
  ruleReduct? r []

private theorem literal_spec {r : RewriteRule} {out} (read : literal r = some out) :
    r.premises = [] ∧ FirstOrder r.left ∧ leftByCapture r = true ∧ ruleReduct? r [] = some out := by
  unfold literal at read
  cases h : r.premises.isEmpty && isFirstOrder r.left && isFirstOrder r.right && leftByCapture r <;>
    simp [h,guard] at read
  simp only [Bool.and_eq_true,List.isEmpty_iff,isFirstOrder_iff] at h
  exact ⟨h.1.1.1,h.1.1.2,h.2,read⟩

def groundRow (p : Layouts) (a b : RewriteRule) : Bool :=
  match literal a,literal b with
  | some t,some u => Layout.aligned p a.left b.left && Layout.aligned p t u
  | _,_ => false

def groundTable (p : Layouts) (a b : LanguageDef.Source) : Bool :=
  decide (List.Forall₂ (fun r s => groundRow p r s = true) a.rewrites b.rewrites)

private theorem row_iff (p : Layouts) (a b : RewriteRule) : groundRow p a b = true ↔
    ∃ t u, literal a = some t ∧ literal b = some u ∧
      Layout.Related (V := Control.TermView.ofPattern) p a.left b.left ∧ Layout.Related (V := Control.TermView.ofPattern) p t u := by
  cases x : literal a <;> cases y : literal b <;> simp [groundRow,x,y,Layout.aligned_iff]

theorem ground_inverse {p : Layouts} {a b : LanguageDef.Source} (ok : groundTable p a b = true) :
    groundTable (fun c => (p c).symm) b a = true := by
  rw [groundTable,decide_eq_true_eq] at ok ⊢
  generalize a.rewrites = xs at ok ⊢
  generalize b.rewrites = ys at ok ⊢
  induction ok with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨t,u,x,y,f,g⟩ := (row_iff ..).mp h
    exact .cons ((row_iff ..).mpr ⟨u,t,y,x,f.inverse,g.inverse⟩) ih

theorem ground_guest {p : Layouts} {a b : LanguageDef.Source} (ok : groundTable p a b = true) (env : Engine.RelationEnv) :
    Guest p id a b env := by
  rw [groundTable,decide_eq_true_eq,List.forall₂_iff_get] at ok
  intro t u v e pair fire
  cases fire with
  | @rule _ _ i r initial final_ events src matched premises reduct =>
    obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp src
    let j : Fin b.rewrites.length := ⟨i,ok.1 ▸ inside⟩
    let s := b.rewrites.get j
    have row : groundRow p r s = true := by simpa [List.get_eq_getElem,same,s,j] using ok.2 i inside j.isLt
    obtain ⟨x,y,one,two,redex,answer⟩ := (row_iff ..).mp row
    obtain ⟨empty,ground,cap,returns⟩ := literal_spec one
    obtain ⟨quiet,ground',cap',returns'⟩ := literal_spec two
    rw [Inputs.left_literal,matchRule_eq_matchPattern cap,matchPattern_firstOrder ground] at matched
    split at matched
    next eq =>
      obtain rfl : initial = [] := by simpa using matched
      rw [empty] at premises
      cases premises
      have targetEq : v = x := Option.some.inj (reduct.symm.trans returns)
      have equal : u = s.left := (eq ▸ redex : Layout.Related (V := Control.TermView.ofPattern) p t s.left).functional pair |>.symm
      refine ⟨y,.rule (rule := s) (List.getElem?_eq_getElem j.isLt) ?_ ?_ returns',targetEq ▸ answer⟩
      · rw [Inputs.left_literal,equal,matchRule_eq_matchPattern cap',matchPattern_firstOrder ground']; simp
      · rw [quiet]; exact .nil []
    next => contradiction

open EvaluationPremiseMachine (table row? requests? run runAt scan Clause)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

private theorem literal_clause {r : RewriteRule} {out} (read : literal r = some out)
    (call : Pattern → EvaluationPremiseMachine.Answers) (i : Nat) (t : Pattern) :
    row? r = some ⟨r,[]⟩ ∧ (Clause.mk r []).fire i call t =
      if r.left = t then [(.rule i [] [],out)] else [] := by
  obtain ⟨quiet,ground,cap,answer⟩ := literal_spec read
  constructor
  · simp [row?,requests?,quiet]
  · simp only [Clause.fire,matchRule_eq_matchPattern cap,matchPattern_firstOrder ground]
    split <;> simp [EvaluationPremiseMachine.resume,answer]

/-- Compare ordered scans by checking the contribution at each shared rule
ordinal. Both calls may have their own recursive continuation. -/
theorem scan_by_ordinal {a b : LanguageDef.Source} (call call' : Pattern → EvaluationPremiseMachine.Answers) {t u : Pattern}
    {R : (Witness × Pattern) → (Witness × Pattern) → Prop} (len : a.rewrites.length = b.rewrites.length)
    (each : ∀ i (inside : i < a.rewrites.length) (other : i < b.rewrites.length),
      List.Forall₂ R (((row? a.rewrites[i]).toList).flatMap (fun row => row.fire i call t))
        (((row? b.rewrites[i]).toList).flatMap (fun row => row.fire i call' u))) :
    List.Forall₂ R (scan (table a) call t) (scan (table b) call' u) := by
  simp only [scan,table,List.length_map,←len,List.getElem?_map]
  apply Distinction.OrderedSimulation.forall₂_flatMap (List.forall₂_refl (Rₐ := Eq) _)
  rintro i _ rfl
  by_cases inside : i < a.rewrites.length
  · have other := len ▸ inside
    have rows := each i inside other
    simp only [List.getElem?_eq_getElem inside,List.getElem?_eq_getElem other,Option.map_some,Option.join_some]
    cases x : row? a.rewrites[i] <;> cases y : row? b.rewrites[i] <;>
      simp only [x,y,Option.toList_some,Option.toList_none,List.flatMap_singleton,List.flatMap_nil] at rows <;> exact rows
  · have past : b.rewrites.length ≤ i := len ▸ Nat.le_of_not_gt inside
    simp [List.getElem?_eq_none (Nat.le_of_not_gt inside),List.getElem?_eq_none past]

private theorem scan_related {p : Layouts} {a b : LanguageDef.Source} (ok : groundTable p a b = true)
    (call call' : Pattern → EvaluationPremiseMachine.Answers) {t u : Pattern}
    (pair : Layout.Related (V := Control.TermView.ofPattern) p t u) :
    List.Forall₂ (Layout.Labeled (Layout.Related (V := Control.TermView.ofPattern) p))
      (scan (table a) call t) (scan (table b) call' u) := by
  rw [groundTable,decide_eq_true_eq,List.forall₂_iff_get] at ok
  apply scan_by_ordinal call call' ok.1
  intro i inside other
  let r := a.rewrites[i]
  let s := b.rewrites[i]'other
  obtain ⟨x,y,one,two,redex,answer⟩ := (row_iff ..).mp (ok.2 i inside other)
  obtain ⟨r',left⟩ := literal_clause one call i t
  obtain ⟨s',right⟩ := literal_clause two call' i u
  rw [List.get_eq_getElem] at r' s'
  rw [r',s']
  simp only [Option.toList_some,List.flatMap_singleton]
  change List.Forall₂ _ ((Clause.mk r []).fire i call t) ((Clause.mk s []).fire i call' u)
  change (Clause.mk r []).fire i call t = (if r.left = t then [(.rule i [] [],x)] else []) at left
  change (Clause.mk s []).fire i call' u = (if s.left = u then [(.rule i [] [],y)] else []) at right
  rw [left,right]
  by_cases hit : r.left = t
  · have also : s.left = u := (hit ▸ redex : Layout.Related (V := Control.TermView.ofPattern) p t s.left).functional pair
    simp only [hit,also,ite_true]
    exact .cons ⟨rfl,answer⟩ .nil
  · have miss : s.left ≠ u := fun h =>
      hit ((h ▸ redex.inverse : Layout.Related (V := Control.TermView.ofPattern) _ u r.left).functional pair.inverse)
    simp [hit,miss]

theorem ground_ordered {p : Layouts} {a b : Program} {env} (control : check p a.code b.code = true)
    (guest : groundTable p a.language b.language = true) :
    Layout.Ordered p (a.code.strategy a.language env) (b.code.strategy b.language env) a.scan b.scan := by
  refine ⟨data_present control,fun c => ((check_iff ..).mp control c).2,?_⟩
  intro t u pair
  have pos (v : Pattern) : 0 < sourceHeight v := by cases v <;> simp [sourceHeight]
  simp only [Program.scan,run]
  cases h : sourceHeight t with
  | zero => have := pos t; omega
  | succ =>
    cases k : sourceHeight u with
    | zero => have := pos u; omega
    | succ => exact scan_related guest _ _ pair

theorem ground_answers_iff {p : Layouts} {a b : Program} {env}
    (control : check p a.code b.code = true) (guest : groundTable p a.language b.language = true)
    {t u v z w} (start : Layout.Related (V := Control.TermView.ofPattern) p t u)
    (stop : Layout.Related (V := Control.TermView.ofPattern) p v z) (n : Nat) :
    (w,v) ∈ (a.askGuest env t n .all).answers ↔ (w,z) ∈ (b.askGuest env u n .all).answers := by
  simpa using guest_answers_iff (Equiv.refl Witness) control (ground_guest guest env)
    (ground_guest (ground_inverse guest) env) start stop n

structure Transfer where
  block : Control.AuthoredEvaluation.Named.StrategyBlock
  source : Program
  target : Program
  control : check (slots source.language target.language) source.code target.code = true
  guest : groundTable (slots source.language target.language) source.language target.language = true

/-- Select the original block and construct its destination spelling. The
destination program is compiled from that block in isolation. Existing
strategy keys in either document are never overwritten. -/
def readTransport (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Document) (sourceName key : String)
    (lib' : ModuleProgram.Library) (dst : LanguageDef.ModuleSource.Document) (targetName : String)
    (policy targetPolicy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) : Except String (Control.AuthoredEvaluation.Named.StrategyBlock × Program × Program) := do
  let a ← compileLocal lib src key (some sourceName) policy
  let original ← (LanguageDef.ModuleSource.selectStrategy src.strategies sourceName key).mapError reprStr
  let some targetModule := dst.atTheory (some targetName) | throw s!"missing destination theory {targetName}"
  let l ← (LanguageDef.ModuleSource.elaborate lib' targetModule targetPolicy).mapError reprStr
  let block ← transportBlock sourceName targetName a.language l original
  let b ← compile l (← readCode targetName l block)
  return (block,a,b)

/-- Ground-rule transport preserves the literal reference witness at every occurrence. -/
def transportLocal (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Document) (sourceName key : String)
    (lib' : ModuleProgram.Library) (dst : LanguageDef.ModuleSource.Document) (targetName : String)
    (policy targetPolicy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) : Except String Transfer := do
  let (block,a,b) ← readTransport lib src sourceName key lib' dst targetName policy targetPolicy
  let p := slots a.language b.language
  if control : check p a.code b.code then
    if guest : groundTable p a.language b.language then
      return ⟨block,a,b,control,guest⟩
    else throw "guest rules must correspond at each ordinal on the ground, premise-free transport route"
  else throw "the destination changes a value field or its evaluation order"

theorem Transfer.answer_iff (tr : Transfer) (env : Engine.RelationEnv) {t u v z w}
    (start : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) t u)
    (stop : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) v z) (n : Nat) :
    (w,v) ∈ (tr.source.askGuest env t n .all).answers ↔ (w,z) ∈ (tr.target.askGuest env u n .all).answers :=
  ground_answers_iff tr.control tr.guest start stop n

/-- Two independently lowered public programs agree on the existence of a
terminating Transform observation of related endpoints. Each observer may
need a different fuel and depth. -/
theorem Transfer.emitted_iff (tr : Transfer) {lib lib' : ModuleProgram.Library}
    {d d' : LanguageDef.ModuleSource.Document} {key key' supply supply' theory theory' policy policy'}
    {code code' : EvaluationMachineLowering.Code} {out : ModuleProgram.Output (.base code.sort)}
    {out' : ModuleProgram.Output (.base code'.sort)} {sort sort' t u v z}
    (source : compileLocal lib d key theory policy = .ok tr.source)
    (target : compileLocal lib' d' key' theory' policy' = .ok tr.target)
    (built : lowerLocal lib d key supply theory policy = .ok ⟨code,out⟩)
    (built' : lowerLocal lib' d' key' supply' theory' policy' = .ok ⟨code',out'⟩)
    (valid : Physical.closedQuery tr.source code out lib d theory supply policy sort t v = true)
    (valid' : Physical.closedQuery tr.target code' out' lib' d' theory' supply' policy' sort' u z = true)
    (start : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) t u)
    (stop : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) v z) :
    (∃ depth fuel, out.reach Engine.RelationEnv.empty []
      (EvaluationMachineLowering.load code.layout sort t) (EvaluationMachineLowering.value code.layout sort v) fuel depth = .yes) ↔
    (∃ depth fuel, out'.reach Engine.RelationEnv.empty []
      (EvaluationMachineLowering.load code'.layout sort' u) (EvaluationMachineLowering.value code'.layout sort' z) fuel depth = .yes) := by
  rw [(Physical.public_convergence source built valid).1,(Physical.public_convergence target built' valid').1]
  apply exists_congr
  intro w
  have observed := tr.answer_iff Engine.RelationEnv.empty (w := w) start stop (w.length+1)
  simpa only [Program.guest_prefix_iff,Nat.lt_succ_self,true_and] using observed

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
