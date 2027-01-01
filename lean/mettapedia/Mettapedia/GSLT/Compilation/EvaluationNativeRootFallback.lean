module

public import Mettapedia.GSLT.Compilation.EvaluationLinearRootPatterns
public import Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable
public import Mettapedia.GSLT.Compilation.EvaluationValueRootAgreement
public import Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-! # Qualifying the emitted native root alternatives and their fallback

The source order, success wrappers, return payloads and uncovered shapes are
read independently. The partition theorem checks the actual residuals; the
emitter is free to compute them by any correct algorithm.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.NativeRootFallback
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Control
open LinearRootPatterns (shape shapes fits outcomes)
open EvaluationMachineLowering
open EvaluationStructuralValues
abbrev Sh := Shape String

def signature (l : LanguageDef.Source) : SortedSignature TermView.ofPattern where
  Sorts := String
  constructors s := ((l.terms.filter fun g => g.category == s && g.params.all (fun p => match p with | .simple _ (.base _) => true | _ => false)).map GrammarRule.label).eraseDups
  arguments h := ((l.terms.find? fun g => g.label == h).map fun g =>
    g.params.map fun p => match p.typeExpr with | .base s => s | _ => "").getD []
  nodup _ := List.nodup_eraseDups _

def wrap (c : String) (t k : Pattern) := Pattern.apply c [t,k]

private theorem wrap_shape {p : Pattern} {s : Sh} (read : shape p = some s) (h k : String) :
    shape (wrap h p (.fvar k)) = some (.con h [s,.hole]) := by simp [wrap,shape,shapes,read]

/-- A source occurrence with a linear left side and total constructor result. -/
structure Arm where
  rule : RewriteRule
  left : Sh
  right : Sh
  readsLeft : shape rule.left = some left
  readsRight : shape rule.right = some right
  linear : rule.left.freeFvarNames.Nodup
  implicit_ : rule.bindings = none
  capture : leftByCapture rule = true
  unconditional : rule.premises = []

def arm? (r : RewriteRule) : Option Arm := do
  let ⟨l,ldef⟩ ← (shape r.left).attach
  let ⟨v,rdef⟩ ← (shape r.right).attach
  if ok : r.left.freeFvarNames.Nodup ∧ r.bindings = none ∧ leftByCapture r = true ∧ r.premises = [] then
    some ⟨r,l,v,ldef,rdef,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  else none

/-- Both sides of the physical row retain one fresh continuation. -/
structure Wrapped (stage dest : String) (source result : Pattern) where
  row : RewriteRule
  k : String
  input : row.left = wrap stage source (.fvar k)
  output : row.right = wrap dest result (.fvar k)
  freshLeft : k ∉ source.freeFvarNames
  freshRight : k ∉ result.freeFvarNames
  implicit_ : row.bindings = none
  capture : leftByCapture row = true
  keeps : readsByCapture row = true
  unconditional : row.premises = []

def wrap? (stage dest : String) (a b : Pattern) (r : RewriteRule) : Option (Wrapped stage dest a b) := do
  let .apply _ [_,.fvar k] := r.left | none
  if ok : r.left = wrap stage a (.fvar k) ∧ r.right = wrap dest b (.fvar k) ∧
      k ∉ a.freeFvarNames ∧ k ∉ b.freeFvarNames ∧ r.bindings = none ∧ leftByCapture r = true ∧
      readsByCapture r = true ∧ r.premises = [] then
    let ⟨left,right,freshLeft,freshRight,plain,capture,keeps,quiet⟩ := ok
    some ⟨r,k,left,right,freshLeft,freshRight,plain,capture,keeps,quiet⟩
  else none

theorem Wrapped.firings {stage dest a b} (r : Wrapped stage dest a b) {s} (rhs : shape b = some s) (t k : Pattern) :
    outcomes r.row (wrap stage t k) =
      (matchPattern a t).map (fun bs => wrap dest (applyBindings bs b) k) := by
  have simple := r.output.symm ▸ wrap_shape rhs dest r.k
  rw [LinearRootPatterns.outcomes_plain _ _ r.implicit_ r.capture (keepsCaptures_of_readsByCapture r.keeps) simple,
    r.input,r.output]
  rw [show wrap stage t k = .apply stage [t,k] from rfl,show wrap stage a (.fvar r.k) = .apply stage [a,.fvar r.k] from rfl,
      ScopedContraction.match_outer stage a t k r.k r.freshLeft,List.map_map]
  apply List.map_congr_left
  intro bs _
  have unchanged := LinearRootPatterns.prepend_fresh r.k k bs b rhs r.freshRight
  change applyBindings ((r.k,k)::bs) (.apply dest [b,.fvar r.k]) = _
  rw [applyBindings.eq_def]
  simp only [List.map_cons,List.map_nil,unchanged]
  have cont : applyBindings ((r.k,k)::bs) (.fvar r.k) = k := by simp [applyBindings.eq_def]
  rw [cont]; rfl

structure Hit (stage next : String) where
  arm : Arm
  physical : Wrapped stage next arm.rule.left arm.rule.right
  identity : physical.row.name = arm.rule.name

structure Miss (stage ret : String) where
  residual : Pattern
  mask : Sh
  parsed : shape residual = some mask
  linear : residual.freeFvarNames.Nodup
  physical : Wrapped stage ret residual residual

theorem Hit.firings {stage next} (h : Hit stage next) (t k : Pattern) :
    outcomes h.physical.row (wrap stage t k) =
      (outcomes h.arm.rule t).map (fun v => wrap next v k) := by
  have kept := LinearRootPatterns.keepsCaptures_of_shape h.arm.readsLeft h.arm.unconditional
  rw [h.physical.firings h.arm.readsRight,
    LinearRootPatterns.outcomes_plain _ _ h.arm.implicit_ h.arm.capture kept h.arm.readsRight,List.map_map]
  rfl

theorem Miss.firings {stage ret} (m : Miss stage ret) (t k : Pattern) :
    outcomes m.physical.row (wrap stage t k) = if fits m.mask t then [wrap ret t k] else [] := by
  rw [m.physical.firings m.parsed]
  have read := LinearRootPatterns.pattern_read m.residual t m.mask m.parsed m.linear
  generalize fits m.mask t = pass at read ⊢
  generalize matchPattern m.residual t = rows at read ⊢
  cases read with
  | miss => rfl
  | hit keys restores =>
    have recover := restores _ (List.Subset.refl _) (keys.nodup_iff.mpr m.linear)
    simp [recover]

def sourceEdges (rows : List Arm) (t : Pattern) := rows.flatMap fun a =>
  (outcomes a.rule t).map (fun v => (a.rule.name,v))

theorem absent {rows : List Arm} (t : Pattern) :
    ((rows.map Arm.left).any (fun s => fits s t)) = !(sourceEdges rows t).isEmpty := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    have count := LinearRootPatterns.outcomes_count a.rule a.readsLeft a.readsRight a.implicit_ a.capture
      a.unconditional a.linear t
    cases yes : fits a.left t <;> cases result : outcomes a.rule t <;> simp_all [sourceEdges,List.any_map]

structure Group (l : LanguageDef.Source) (stage next ret head sort : String) where
  hits : List (Hit stage next)
  misses : List (Miss stage ret)
  arity : Nat
  checked : ValueRootPartition.check (signature l) sort (.con head (Shape.holes arity))
    (hits.map (fun h => h.arm.left)) (misses.map Miss.mask) = true

private theorem miss_rows {stage ret} (ms : List (Miss stage ret)) (t k : Pattern) :
    (ms.flatMap fun m => outcomes m.physical.row (wrap stage t k)) =
      List.replicate ((ms.map Miss.mask).filter (fun s => fits s t)).length (wrap ret t k) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,ih,m.firings]
    cases h : fits m.mask t <;> simp [h,List.replicate_succ]

/-- A backend may share the miss test: consult the original masks, once in
declaration order until a match, and return unchanged only if none fits.
This check concerns the return alone; the successful wrappers still offer
every occurrence in order. -/
def Group.guardedReturn {l stage next ret head sort} (g : Group l stage next ret head sort) (t k : Pattern) :=
  if g.hits.any (fun h => fits h.arm.left t) then [] else [wrap ret t k]

theorem Group.return_iff_guard {l stage next ret head sort} (g : Group l stage next ret head sort)
    (args : List Pattern) (arity : args.length = g.arity)
    (typed : Conforms (signature l) sort (.apply head args)) (k : Pattern) :
    (g.misses.flatMap fun m => outcomes m.physical.row (wrap stage (.apply head args) k)) =
      g.guardedReturn (.apply head args) k := by
  have inside : fits (.con head (Shape.holes g.arity)) (.apply head args) = true := by
    change (decide (head = head) && LinearRootPatterns.fitsArgs _ args) = true
    simp only [decide_true,Bool.true_and]
    exact (Shape.fitsArgs_holes (V := TermView.ofPattern)).trans (decide_eq_true arity)
  rw [miss_rows,ValueRootPartition.return_count _ g.checked _ typed inside]
  simp only [Group.guardedReturn,List.any_map,Function.comp_def]
  split <;> rfl

/-- On every conforming object of the selected head, the physical table
has precisely the source contracta, in order, or one unchanged return. -/
theorem Group.menu {l stage next ret head sort} (g : Group l stage next ret head sort) (args : List Pattern)
    (arity : args.length = g.arity) (typed : Conforms (signature l) sort (.apply head args)) (k : Pattern) :
    let t := Pattern.apply head args
    let hits := sourceEdges (g.hits.map Hit.arm) t
    (g.hits.flatMap fun h => (outcomes h.physical.row (wrap stage t k)).map (fun v => (some h.physical.row.name,v))) ++
      (g.misses.flatMap fun m => (outcomes m.physical.row (wrap stage t k)).map (fun v => (none,v))) =
      if hits.isEmpty then [(none,wrap ret t k)] else hits.map (fun (id,v) => (some id,wrap next v k)) := by
  intro t hits
  have enabled := absent (rows := g.hits.map Hit.arm) t
  change _ = !hits.isEmpty at enabled
  simp only [List.map_map,Function.comp_def] at enabled
  have hrows : (g.hits.flatMap fun h => (outcomes h.physical.row (wrap stage t k)).map (fun v => (some h.physical.row.name,v))) =
      hits.map (fun (id,v) => (some id,wrap next v k)) := by
    simp [hits,sourceEdges,Hit.firings,Hit.identity,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  rw [hrows,←List.map_flatMap,g.return_iff_guard args arity typed k]
  simp only [Group.guardedReturn,List.any_map,Function.comp_def] at enabled ⊢
  rw [enabled]
  cases h : hits.isEmpty with
  | true => rw [List.isEmpty_iff.mp h]; rfl
  | false => simp

def hit? (stage next : String) (pair : RewriteRule × RewriteRule) : Option (Hit stage next) := do
  let a ← arm? pair.1
  let w ← wrap? stage next a.rule.left a.rule.right pair.2
  if id : w.row.name = a.rule.name then some ⟨a,w,id⟩ else none

def miss? (stage ret head : String) (row : RewriteRule) : Option (Miss stage ret) := do
  let .apply _ [pat,_] := row.left | none
  let .apply h _ := pat | none
  guard (h == head)
  let ⟨mask,read_⟩ ← (shape pat).attach
  let w ← wrap? stage ret pat pat row
  if unique : pat.freeFvarNames.Nodup then some ⟨pat,mask,read_,unique,w⟩ else none

def sourceRows (l : LanguageDef.Source) (head : String) :=
  l.rewrites.filter (fun r => Control.LocalStrategy.candidateAt head r)
def targetRows (t : NativeTable.Table) (stage head : String) :=
  t.rows.filter fun r => (Administration.ControlShape.first stage head).admits r.left

structure Site (p : EvaluationLocalWords.Program) (mode head : String) where
  constructor : GrammarRule
  fields : List Nat
  strategy : EvaluationLocalWords.Resolved
  code : EvaluationStructuralValues.Code
  required : List Nat
  selected : p.catalogue.lookup mode = some strategy
  values : strategy.values = some code
  declared : code.fields head = some required
  visits : fields.Perm required

def Site.stage {p m h} (s : Site p m h) := if s.fields.isEmpty then NativeTable.layout.eval s.constructor.category
  else NativeTable.layout.reduce s.constructor.category

/-- At the root boundary, returned operands in exactly the demanded
positions suffice for the authored value test at the parent. -/
theorem Site.ready {p m h} (s : Site p m h) (xs : List Pattern)
    (returned : ∀ i ∈ s.fields, ∃ v, xs[i]? = some v ∧ p.interface.accepts m v = true) :
    p.interface.accepts m (.apply h xs) = true := by
  have membership (v : Pattern) : p.interface.accepts m v =
      Control.StructuralValues.recognizes (V := TermView.ofPattern) s.code.fields v := by
    simp [EvaluationLocalWords.Program.interface, EvaluationLocalWords.Strategies.interface,
      EvaluationLocalWords.Program.strategies, s.selected, s.values]
  rw [membership,Control.StructuralValues.recognizes_iff]
  apply (Control.StructuralValues.value_build (V := TermView.ofPattern) ..).mpr
  refine ⟨_,s.declared,?_⟩
  intro i hi
  obtain ⟨v,atSlot,ready⟩ := returned i (s.visits.mem_iff.mpr hi)
  exact ⟨v,atSlot,Control.StructuralValues.recognizes_iff .. |>.mp ((membership v).symm.trans ready)⟩

/-- At each visited port the emitted frame must select the designated child
and resume in order. With no demanded fields the initial state is the root. -/
def Site.frames {p m h} (s : Site p m h) (l : LanguageDef.Source) : Bool :=
  if s.fields.isEmpty then true else
    ((s.fields.mapM (Physical.readPort s.constructor)).any fun ps =>
      Physical.entry NativeTable.layout l s.constructor ps && Physical.resumes NativeTable.layout l s.constructor 0 ps)

/-- Identify the actual terminal request and the physical point reached
after its strict children. Pure return rows and earlier root attempts do
not denote this site. -/
def site (p : EvaluationLocalWords.Program) (mode head : String) : Except String (Site p mode head) := do
  let some ⟨strategy,selected⟩ := (p.catalogue.lookup mode).attach | throw s!"unknown strategy {mode}"
  let some ⟨values,isValue⟩ := strategy.values.attach | throw s!"{mode} uses normal-form completion"
  let some ⟨fields,declared⟩ := (values.fields head).attach | throw s!"{head} is outside the value grammar"
  let some word := strategy.rows.lookup head | throw s!"unknown constructor {head}"
  let names ← Control.LocalStrategy.sequence mode head word
  let ps ← Control.AuthoredEvaluation.Named.parameters p.presentation head
  let order ← names.mapM fun name => (Control.AuthoredEvaluation.Named.field head ps name).map Fin.val
  let some g := p.presentation.terms.find? (fun row => row.label == head) | throw s!"unknown head {head}"
  if perm : order.Perm fields then return ⟨g,order,strategy,values,fields,selected,isValue,declared,perm⟩
  else throw s!"{head} does not visit the required value fields"

/-- The wrapper adds exactly one continuation to the guest declaration.
Both sides type-check in that declaration and every output variable was
present in the matched term. -/
def Hit.contextOK {a b} (h : Hit a b) (l : LanguageDef.Source) (sort : String) : Bool :=
  let r := h.arm.rule
  let ctx := r.typeContext
  let free := LanguageDef.WellSorted.FreeTypeContext.ofList ctx
  decide (h.physical.row.typeContext.Perm (ctx ++ [(h.physical.k,.base (NativeTable.layout.kont sort))])) &&
    (h.physical.row.typeContext.map Prod.fst).Nodup &&
    LanguageDef.WellSorted.checkHasType l free [] r.left (.base sort) &&
    LanguageDef.WellSorted.checkHasType l free [] r.right (.base sort) &&
    r.right.freeFvarNames.all (fun x => r.left.freeFvarNames.contains x)

/-- A miss has precisely the variables it reads and a continuation of
the result sort. Read its argument sorts from the source grammar. -/
def Miss.contextOK {a b} (m : Miss a b) (l : LanguageDef.Source) (sort : String) : Bool :=
  let ctx := m.physical.row.typeContext
  let free := LanguageDef.WellSorted.FreeTypeContext.ofList ctx
  decide ((ctx.map Prod.fst).Perm (m.residual.freeFvarNames ++ [m.physical.k])) &&
    free m.physical.k == some (.base (NativeTable.layout.kont sort)) &&
    LanguageDef.WellSorted.checkHasType l free [] m.residual (.base sort)

structure Installed (p : EvaluationLocalWords.Program) (mode head : String) (table : NativeTable.Table) where
  sort : String
  stage : String
  group : Group p.presentation stage (NativeTable.layout.eval sort) (NativeTable.layout.ret sort) head sort
  atRoot : Site p mode head
  authored : site p mode head = .ok atRoot
  layout : (sort,group.arity,stage) = (atRoot.constructor.category,atRoot.constructor.params.length,atRoot.stage)
  frames : atRoot.frames {p.presentation with rewrites := table.rows} = true
  original : group.hits.map (fun h => h.arm.rule) = sourceRows p.presentation head
  physical : group.hits.map (fun h => h.physical.row) ++ group.misses.map (fun m => m.physical.row) = targetRows table stage head
  silent : ∀ m ∈ group.misses, m.physical.row.name ∉ p.presentation.rewrites.map RewriteRule.name
  unique : (table.rows.map RewriteRule.name).Nodup
  sourceNames : (p.presentation.rewrites.map RewriteRule.name).Nodup
  typedHits : ∀ h ∈ group.hits, h.contextOK p.presentation sort = true
  typedMisses : ∀ m ∈ group.misses, m.contextOK p.presentation sort = true

def requireProof (claim : Prop) [Decidable claim] (reason : String) : Except String (PLift claim) :=
  if h : claim then .ok ⟨h⟩ else .error reason

def qualify (p : EvaluationLocalWords.Program) (mode head theoryName : String) (table : NativeTable.Table) :
    Except String (Installed p mode head table) := do
  unless table.name = theoryName do throw s!"table for {table.name}, expected {theoryName}"
  match atSite : site p mode head with
  | .error msg => throw msg
  | .ok s => do
    let sort := s.constructor.category
    let arity := s.constructor.params.length
    let stage := s.stage
    let ⟨frames⟩ ← requireProof (s.frames {p.presentation with rewrites := table.rows} = true)
      s!"{head}: incorrect entry or resume for demanded fields"
    let src := sourceRows p.presentation head
    let selected := targetRows table stage head
    let some hits := (src.zip (selected.take src.length)).mapM (hit? stage (NativeTable.layout.eval sort))
      | throw s!"{head}: a hit row changed its rule, payload, continuation or position"
    let some misses := (selected.drop src.length).mapM (miss? stage (NativeTable.layout.ret sort) head)
      | throw s!"{head}: a return row does not reproduce its input and continuation"
    let ⟨source⟩ ← requireProof (hits.map (fun h => h.arm.rule) = src) s!"{head}: incomplete source occurrence table"
    let ⟨target⟩ ← requireProof (hits.map (fun h => h.physical.row) ++ misses.map (fun m => m.physical.row) = selected)
      s!"{head}: incomplete physical rule table"
    let ⟨quiet⟩ ← requireProof (∀ m ∈ misses, m.physical.row.name ∉ p.presentation.rewrites.map RewriteRule.name)
      s!"{head}: a return claims a guest rule identity"
    let ⟨names⟩ ← requireProof (table.rows.map RewriteRule.name).Nodup s!"{head}: duplicate native rule identity"
    let ⟨srcNames⟩ ← requireProof (p.presentation.rewrites.map RewriteRule.name).Nodup "duplicate source rule identity"
    let ⟨valid⟩ ← requireProof (ValueRootPartition.check (signature p.presentation) sort (.con head (Shape.holes arity))
      (hits.map (fun h => h.arm.left)) (misses.map Miss.mask) = true) s!"{head}: the residuals leave a gap or overlap"
    let ⟨typedHits⟩ ← requireProof (∀ h ∈ hits, h.contextOK p.presentation sort = true) s!"{head}: incorrect guest rule context"
    let ⟨typedMisses⟩ ← requireProof (∀ m ∈ misses, m.contextOK p.presentation sort = true) s!"{head}: incorrect residual rule context"
    return ⟨sort,stage,⟨hits,misses,arity,valid⟩,s,atSite,rfl,frames,source,target,quiet,names,srcNames,typedHits,typedMisses⟩

def edges (rows : List RewriteRule) (tag : RewriteRule → Option String) (t : Pattern) :=
  rows.flatMap fun r => (outcomes r t).map fun v => (tag r,v)

private theorem filter_edges (rows : List RewriteRule) (keep : RewriteRule → Bool) (tag) (t : Pattern)
    (complete : ∀ r ∈ rows, ∀ b ∈ matchRule r t, keep r = true) :
    edges (rows.filter keep) tag t = edges rows tag t := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun q mem => complete q (List.mem_cons_of_mem _ mem))
    cases h : keep r with
    | true => simpa [edges,h] using congrArg (fun x => (outcomes r t).map (fun v => (tag r,v)) ++ x) tail
    | false =>
      have absent : matchRule r t = [] := List.eq_nil_iff_forall_not_mem.mpr fun b mem => by
        have := complete r List.mem_cons_self b mem; simp [h] at this
      simpa [edges,h,outcomes,absent] using tail

/-- The complete physical inventory, including every row that could fire
from another part of the program, yields exactly this labelled menu. -/
theorem Installed.rows {p mode head table} (cert : Installed p mode head table) (xs : List Pattern)
    (arity : xs.length = cert.group.arity) (typed : Conforms (signature p.presentation) cert.sort (.apply head xs)) (k : Pattern) :
    let t := Pattern.apply head xs
    let guest := edges p.presentation.rewrites (fun r => some r.name) t
    let tags := fun r : RewriteRule => if (p.presentation.rewrites.map RewriteRule.name).contains r.name then some r.name else none
    edges table.rows tags (wrap cert.stage t k) =
      if guest.isEmpty then [(none,wrap (NativeTable.layout.ret cert.sort) t k)]
      else guest.map (fun (id,v) => (id,wrap (NativeTable.layout.eval cert.sort) v k)) := by
  intro t guest tags
  have source := filter_edges p.presentation.rewrites (Control.LocalStrategy.candidateAt head)
    (fun r => some r.name) t (fun r _ b h => EvaluationLocalWords.ValueRoots.matched_candidate h)
  let ctrl := Administration.ControlShape.first cert.stage head
  have target := filter_edges table.rows (fun r => ctrl.admits r.left) tags (wrap cert.stage t k)
    (fun r _ b matched => ctrl.admits_of_match r xs k matched)
  rw [←target]
  change edges (targetRows table cert.stage head) tags _ = _
  rw [←cert.physical]
  have atHit (h) (mem : h ∈ cert.group.hits) : tags h.physical.row = some h.physical.row.name := by
    have inside : h.arm.rule ∈ sourceRows p.presentation head := cert.original ▸ List.mem_map_of_mem (f := fun h : Hit _ _ => h.arm.rule) mem
    have known := List.mem_map_of_mem (f := RewriteRule.name) (List.mem_filter.mp inside).1
    simp only [tags,h.identity,List.contains_iff_mem,known,ite_true]
  have atMiss (m) (mem : m ∈ cert.group.misses) : tags m.physical.row = none := by simp only [tags,List.contains_iff_mem,cert.silent m mem,ite_false]
  have hs : edges (cert.group.hits.map (fun h => h.physical.row)) tags (wrap cert.stage t k) =
      cert.group.hits.flatMap (fun h => (outcomes h.physical.row (wrap cert.stage t k)).map (fun v => (some h.physical.row.name,v))) := by
    simp only [edges,List.flatMap_map]; apply List.flatMap_congr; intro h mem; simp [atHit h mem]
  have ms : edges (cert.group.misses.map (fun m => m.physical.row)) tags (wrap cert.stage t k) =
      cert.group.misses.flatMap (fun m => (outcomes m.physical.row (wrap cert.stage t k)).map (fun v => (none,v))) := by
    simp only [edges,List.flatMap_map]; apply List.flatMap_congr; intro m mem; simp [atMiss m mem]
  rw [show ∀ as bs, edges (as ++ bs) tags (wrap cert.stage t k) = edges as tags _ ++ edges bs tags _ from fun as bs => List.flatMap_append ..]
  rw [hs,ms,cert.group.menu xs arity typed k]
  have same : guest = (sourceEdges (cert.group.hits.map Hit.arm) t).map (fun (id,v) => (some id,v)) := by
    rw [show guest = edges (sourceRows p.presentation head) (fun r => some r.name) t from source.symm,←cert.original]
    simp [edges,sourceEdges,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  rw [same]
  simp [t,List.map_map,Function.comp_def]

end Mettapedia.GSLT.Compilation.NativeRootFallback
