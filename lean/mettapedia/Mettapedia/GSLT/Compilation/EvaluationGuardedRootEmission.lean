module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

/-! # Emitting the guarded root block from source clauses

Each wrapper retains the source name and child requests. Its only new
variable is the continuation, chosen fresh from all source occurrences
and declarations. The closed miss is appended after the ordered wrappers.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep GeneralFirstOrderProjection
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open EvaluationMachineLowering
open EvaluationStructuralValues
open Control.LocalStrategy (candidateAt)
open EvaluationPremiseMachine (requests? requests_iff request_fields)
open private checked_tree from Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

private theorem arm_read (a : Arm) : arm? a.rule = some a := by
  obtain ⟨r,qs,req,lfo,headed,plain,capture,shape,rfo,targets,moded,ranged⟩ := a
  have attached := Option.attach_eq_some (requests? r) ⟨qs,req⟩
  obtain ⟨h,xs,left⟩ := headed
  have lchecked := checked_tree.mpr lfo
  have rchecked := checked_tree.mpr rfo
  have pchecked : ∀ q ∈ qs, checkFirstOrder q.target = true := fun q mem => checked_tree.mpr (targets q mem)
  have checks : checkFirstOrder r.left = true ∧ r.bindings = none ∧ leftByCapture r = true ∧
      (LinearRootPatterns.shape r.right).isSome = true ∧ checkFirstOrder r.right = true ∧
      (∀ q ∈ qs, checkFirstOrder q.target = true) ∧ (∀ q ∈ qs, q.input ∈ freeVars r.left) ∧
      freeVars r.right ⊆ freeVars r.left ++ outputs qs :=
    ⟨lchecked,plain,capture,shape,rchecked,pchecked,moded,ranged⟩
  unfold arm?
  simp only [attached,bind,Option.bind]
  split
  · rw [dite_eq_left checks]
    rfl
  · rename_i outside
    exact False.elim (outside h xs left)

protected theorem wrap_firstOrder {p : Pattern} (ordinary : FirstOrder p) (h k : String) :
    FirstOrder (Pattern.apply h [p,.fvar k]) := by
  apply FirstOrder.constructor
  intro q mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ordinary
  · cases List.mem_singleton.mp rest
    exact .metavariable _
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (wrap_firstOrder)

def occupied (a : Arm) :=
  freeVars a.rule.left ++ freeVars a.rule.right ++ inputs a.qs ++ outputs a.qs ++
    a.rule.typeContext.map Prod.fst

def register (a : Arm) := GeneratedVariableNames.choose (occupied a) [] "cekK"

def emitHit (stage sort : String) (a : Arm) : RewriteRule :=
  let k := register a
  {a.rule with
    typeContext := a.rule.typeContext ++ [(k,TypeExpr.base (NativeTable.layout.kont sort))]
    left := .apply stage [a.rule.left,.fvar k]
    right := .apply (NativeTable.layout.eval sort) [a.rule.right,.fvar k]}

protected def wrappedArm (stage sort : String) (a : Arm) : Arm := by
  let k := register a
  let w := emitHit stage sort a
  have lhs := wrap_firstOrder a.firstOrder stage k
  have rhs := wrap_firstOrder a.resultFO (NativeTable.layout.eval sort) k
  have reads : leftByCapture w = true :=
    leftByCapture_of_binderFree a.plain (binderFree_of_isMatchCorrectAux _ lhs.isMatchCorrect)
  have modeOK : ∀ q ∈ a.qs, q.input ∈ freeVars w.left := by
    intro q mem
    simp [w,emitHit,freeVars,a.moded q mem]
  have requests : requests? w = some a.qs := by
    apply (requests_iff w a.qs).mpr
    exact ⟨(request_fields a.requests).1,.inr ⟨⟨stage,_,rfl⟩,lhs,reads,modeOK⟩⟩
  refine ⟨w,a.qs,requests,lhs,⟨stage,_,rfl⟩,a.plain,reads,?_,rhs,a.targets,modeOK,?_⟩
  · obtain ⟨sh,parsed⟩ := Option.isSome_iff_exists.mp a.resultShape
    simp [w,emitHit,LinearRootPatterns.shape,LinearRootPatterns.shapes,parsed,pure]
  · intro x mem
    have uses : x ∈ freeVars a.rule.right ∨ x = k := by
      simpa [w,emitHit,freeVars,k] using mem
    have legal : x ∈ freeVars a.rule.left ∨ x = k ∨ x ∈ outputs a.qs := by
      rcases uses with here | rfl
      · rcases List.mem_append.mp (a.ranged here) with lhs | out
        · exact .inl lhs
        · exact .inr (.inr out)
      · exact .inr (.inl rfl)
    simpa [w,emitHit,freeVars,k,List.mem_append,or_assoc] using legal
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation (wrappedArm)

/-- Every emitted wrapper supplies the executable local correspondence
check from the source arm and the generated fresh name. -/
theorem emitHit_checked (stage sort : String) (a : Arm) :
    hit stage sort a.rule (emitHit stage sort a) = true := by
  let w := wrappedArm stage sort a
  let k := register a
  have runtime : arm? (emitHit stage sort a) = some w := arm_read w
  have certificate : Hit stage sort a w k :=
    ⟨rfl,rfl,rfl,rfl,rfl,GeneratedVariableNames.fresh (occupied a) [] "cekK",List.Perm.refl _⟩
  simp only [hit,arm_read a,runtime,Id.run]
  exact decide_eq_true certificate

def emitRootHits {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (stage sort head : String) : List RewriteRule :=
  (source.arms.filter (fun a => candidateAt head a.rule)).map (emitHit stage sort)

def emitGuardedBlock {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (stage sort head : String) (fieldSorts : List String) : List RewriteRule :=
  emitRootHits source stage sort head ++ [guardRow stage sort head fieldSorts]

theorem emitRootHits_checks {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (stage sort head : String) :
    let rows := l.rewrites.filter (candidateAt head)
    let emitted := emitRootHits source stage sort head
    emitted.length = rows.length ∧ (rows.zip emitted).all (fun (r,w) => hit stage sort r w) = true := by
  intro rows emitted
  let active := source.arms.filter (fun a => candidateAt head a.rule)
  have sourceRows : rows = active.map Arm.rule := by
    dsimp [rows,active]
    rw [←source.inventory,List.filter_map]
    rfl
  change (active.map (emitHit stage sort)).length = rows.length ∧ _
  rw [sourceRows]
  change _ ∧ ((active.map Arm.rule).zip (active.map (emitHit stage sort))).all _ = true
  refine ⟨by simp,?_⟩
  induction active with
  | nil => rfl
  | cons a rest ih => simp [emitHit_checked,ih]

theorem emitRootHits_select {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (stage sort head control guest : String) :
    (emitRootHits source stage sort head).filter
        (fun row => (Administration.ControlShape.first control guest).admits row.left) =
      if stage == control && head == guest then emitRootHits source stage sort head else [] := by
  have candidate : ∀ row ∈ emitRootHits source stage sort head,
      (Administration.ControlShape.first control guest).admits row.left =
        (stage == control && head == guest) := by
    intro row included
    obtain ⟨a,chosen,rfl⟩ := List.mem_map.mp included
    obtain ⟨h,xs,left⟩ := a.head
    have atHead := (List.mem_filter.mp chosen).2
    simp only [candidateAt,left,beq_iff_eq] at atHead
    simp [emitHit,left,atHead,Administration.ControlShape.admits,Administration.possibleHead]
  rw [List.filter_congr candidate]
  cases stage == control && head == guest <;> simp

/-- The source-derived ordered block supplies every expected wrapper and
the final guard. The surrounding table has its own candidate-selection law. -/
theorem emitGuardedBlock_checks {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (stage sort head : String) (fieldSorts : List String) :
    let rows := l.rewrites.filter (candidateAt head)
    let emitted := emitGuardedBlock source stage sort head fieldSorts
    emitted.length = rows.length + 1 ∧
      (rows.zip emitted).all (fun (r,w) => hit stage sort r w) = true ∧
      emitted.drop rows.length = [guardRow stage sort head fieldSorts] := by
  intro rows emitted
  let active := source.arms.filter (fun a => candidateAt head a.rule)
  have sourceRows : rows = active.map Arm.rule := by
    dsimp [rows,active]
    rw [←source.inventory,List.filter_map]
    rfl
  have checks (xs : List Arm) :
      ((xs.map Arm.rule).zip (xs.map (emitHit stage sort) ++ [guardRow stage sort head fieldSorts])).all
        (fun (r,w) => hit stage sort r w) = true := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp [emitHit_checked,ih]
  rw [show emitted = active.map (emitHit stage sort) ++ [guardRow stage sort head fieldSorts] from rfl,sourceRows]
  refine ⟨by simp,checks active,?_⟩
  simp

/-- Only the entry with this control tag and guest head can see any
row of a generated guarded block. -/
theorem emitGuardedBlock_select {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (stage sort head : String) (fields : List String) (control guest : String) :
    (emitGuardedBlock source stage sort head fields).filter
        (fun row => (Administration.ControlShape.first control guest).admits row.left) =
      if stage == control && head == guest then emitGuardedBlock source stage sort head fields else [] := by
  simp only [emitGuardedBlock,List.filter_append,emitRootHits_select,List.filter_cons,List.filter_nil]
  have guard : (Administration.ControlShape.first control guest).admits (guardRow stage sort head fields).left =
      (stage == control && head == guest) := rfl
  rw [guard]
  cases stage == control && head == guest <;> simp

/-- Selecting the emitted block at its control key supplies the root check. -/
theorem rootRows_of_selected {p : EvaluationLocalWords.Program} {mode : String} {packet : Wire.Packet}
    (source : ClosedPremises.Program p.presentation) (h : Physical.Header)
    (site : NativeRootFallback.Site p mode h.label)
    (selected : NativeRootFallback.site p mode h.label = .ok site)
    (fields : List String) (decl : ConstructorEquality.Wire.signature p.presentation h.label = some (h.sort,fields))
    (arity : fields.length = h.arity) (sort : site.constructor.category = h.sort)
    (frames : site.frames (combined p.presentation packet) = true)
    (view : packet.table.rows.filter (fun row => (Administration.ControlShape.first site.stage h.label).admits row.left) =
      emitGuardedBlock source site.stage h.sort h.label fields) :
    rootRows p mode packet h = true := by
  obtain ⟨len,pairs,guard⟩ := emitGuardedBlock_checks source site.stage h.sort h.label fields
  simp only [rootRows,selected,decl,Id.run]
  let guest := p.presentation.rewrites.filter (candidateAt h.label)
  let compiled := emitGuardedBlock source site.stage h.sort h.label fields
  change (h.sort == h.sort && site.constructor.category == h.sort && fields.length == h.arity &&
    site.frames (combined p.presentation packet) &&
    (packet.table.rows.filter (fun row => (Administration.ControlShape.first site.stage h.label).admits row.left)).length ==
      guest.length + 1 &&
    (guest.zip (packet.table.rows.filter (fun row => (Administration.ControlShape.first site.stage h.label).admits row.left))).all
      (fun (r,w) => hit site.stage h.sort r w) &&
    (packet.table.rows.filter (fun row => (Administration.ControlShape.first site.stage h.label).admits row.left)).drop
      guest.length == [guardRow site.stage h.sort h.label fields]) = true
  rw [view]
  change (h.sort == h.sort && site.constructor.category == h.sort && fields.length == h.arity &&
    site.frames (combined p.presentation packet) && compiled.length == guest.length + 1 &&
    (guest.zip compiled).all (fun (r,w) => hit site.stage h.sort r w) &&
    compiled.drop guest.length == [guardRow site.stage h.sort h.label fields]) = true
  simp [sort,arity,frames,compiled,guest,len,pairs,guard]

/-- Insertion of the emitted block supplies the guarded-root check. The
surrounding rows may implement other heads, stages or services. Their
disjoint control shapes and the frame check are the composition premises. -/
theorem rootRows_of_emit {p : EvaluationLocalWords.Program} {mode : String} {packet : Wire.Packet}
    (source : ClosedPremises.Program p.presentation) (h : Physical.Header)
    (site : NativeRootFallback.Site p mode h.label)
    (selected : NativeRootFallback.site p mode h.label = .ok site)
    (fields : List String) (decl : ConstructorEquality.Wire.signature p.presentation h.label = some (h.sort,fields))
    (arity : fields.length = h.arity) (sort : site.constructor.category = h.sort)
    (frames : site.frames (combined p.presentation packet) = true)
    (before after_ : List RewriteRule)
    (rows : packet.table.rows = before ++ emitGuardedBlock source site.stage h.sort h.label fields ++ after_)
    (earlier : before.filter (fun row => (Administration.ControlShape.first site.stage h.label).admits row.left) = [])
    (later : after_.filter (fun row => (Administration.ControlShape.first site.stage h.label).admits row.left) = []) :
    rootRows p mode packet h = true := by
  apply rootRows_of_selected source h site selected fields decl arity sort frames
  rw [rows,List.filter_append,List.filter_append,earlier,later,emitGuardedBlock_select]
  simp

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation
