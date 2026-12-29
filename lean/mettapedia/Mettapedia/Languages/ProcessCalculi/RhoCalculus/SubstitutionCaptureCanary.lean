module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.SubstitutionHygiene

/-!
# Open messages and the scope of a receiver

Substituting the free variable 1 for 0 under a receiver binding 1 must
leave 1 free. The first example shows why the internal replacement operation
requires prior freshening. The two alpha-variants now give the same answer
at the checked step. Additional controls exercise tuple patterns, channels,
simultaneous join scope, repeated declarations, freshness and quotation.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic

set_option autoImplicit false

abbrev capturedBody : Proc := Proc.send (Name.free "d") (Data.var 0)
abbrev receiverBindingOne : Proc := .recv (.free "c") (.bind 1) capturedBody
abbrev receiverBindingTwo : Proc := .recv (.free "c") (.bind 2) capturedBody
abbrev capturingSubst : Subst := [(0, .var 1)]

/-- Applying the internal replacer directly would give a spurious closed result. -/
theorem unprepared_capture :
    Hygiene.applyPrepared capturingSubst receiverBindingOne =
      .recv (.free "c") (.bind 1) (.send (.free "d") (.var 1)) ∧
    procWF [] (Hygiene.applyPrepared capturingSubst receiverBindingOne) = true := by
  simp [Hygiene.applyPrepared, capturingSubst, receiverBindingOne, capturedBody,
    substName, substData, lookup, eraseVars, eraseVar, patVars, procWF, nameWF, patWF, dataWF]

theorem substProc_freshens :
    substProc capturingSubst receiverBindingOne =
      .recv (.free "c") (.bind 3) (.send (.free "d") (.var 1)) := by
  simp [substProc, Hygiene.applyPrepared, Hygiene.prepare, Hygiene.renamePat, Hygiene.renameName,
    Hygiene.renameData, Hygiene.Plan.resolve, Hygiene.Plan.binder, Hygiene.plan, Hygiene.indices,
    Hygiene.rangeVars, Hygiene.nameVars, Hygiene.dataVars, substData, substName, lookup, patVars,
    eraseVars, eraseVar, capturingSubst, receiverBindingOne, capturedBody]

theorem substProc_alpha_variant :
    substProc capturingSubst receiverBindingTwo =
      .recv (.free "c") (.bind 2) (.send (.free "d") (.var 1)) := by
  simp [substProc, Hygiene.applyPrepared, Hygiene.prepare, Hygiene.renamePat, Hygiene.renameName,
    Hygiene.renameData, Hygiene.Plan.resolve, Hygiene.Plan.binder, Hygiene.plan, Hygiene.indices,
    Hygiene.rangeVars, Hygiene.nameVars, Hygiene.dataVars, substData, substName, lookup, patVars,
    eraseVars, eraseVar, capturingSubst, receiverBindingTwo, capturedBody]

/-- The actual checked communication cannot close a free message by accident. -/
theorem open_delivery_rejected :
    firstStep (.par [.send ch (.var 1), .recv ch (.bind 0) receiverBindingOne]) = none ∧
    firstStep (.par [.send ch (.var 1), .recv ch (.bind 0) receiverBindingTwo]) = none := by
  simp only [firstStep_recv, ch, nameEq, beq_self_eq_true, ite_true, matchPat,
    checkedSubstProc]
  change (if procWF [] (substProc capturingSubst receiverBindingOne) then _ else _) = _ ∧
         (if procWF [] (substProc capturingSubst receiverBindingTwo) then _ else _) = _
  rw [substProc_freshens, substProc_alpha_variant]
  simp [procWF, patVars, dataWF, patWF, nameWF]

/-- A closed message still communicates. -/
theorem closed_delivery_accepted :
    firstStep (.par [.send ch (.atom "V"), .recv ch (.bind 0) receiverBindingOne]) =
      some (.recv (.free "c") (.bind 1) (.send (.free "d") (.atom "V"))) := by
  simp [firstStep_recv, ch, nameEq, matchPat, checkedSubstProc, substProc, Hygiene.applyPrepared,
    Hygiene.rangeVars, Hygiene.dataVars, receiverBindingOne, capturedBody, substName, substData,
    lookup, patVars, eraseVar, eraseVars, procWF, nameWF, patWF, dataWF]

/-- Channels are outside a join's simultaneous binder. Its own bound
occurrences in a channel or datum follow the renamed declaration. -/
theorem join_scope :
    substProc [(0, .name (.var 1))] (.pjoin [
      ⟨.var 0, .tuple [.bind 1, .bind 1]⟩, ⟨.var 1, .bind 2⟩]
      (.send (.var 1) (.tuple [.var 0, .var 1, .name (.var 2)]))) =
    .pjoin [⟨.var 1, .tuple [.bind 4, .bind 4]⟩, ⟨.var 1, .bind 2⟩]
      (.send (.var 4) (.tuple [.name (.var 1), .var 4, .name (.var 2)])) := by
  simp [substProc, Hygiene.applyPrepared, Hygiene.prepare, Hygiene.renamePat, Hygiene.renameName,
    Hygiene.renameData, Hygiene.Plan.resolve, Hygiene.Plan.binder, Hygiene.plan, Hygiene.indices,
    Hygiene.rangeVars, Hygiene.nameVars, Hygiene.dataVars, Hygiene.renameClauses, Hygiene.clauseVars,
    substJoinClauses, substJoinClause, joinClausesVars, joinClauseVars, substName, substData, lookup,
    patVars, eraseVars, eraseVar]

/-- A binder above a quotation changes spelling consistently. No image
enters the quoted code. The other send checks a nested replacement. -/
theorem quoted_scope :
    substProc [(0, .tuple [.var 1])] (.fresh 1 (.par [
        .quote (.send (.var 1) (.var 0)), .send (.var 1) (.var 0)])) =
      .fresh 3 (.par [.quote (.send (.var 3) (.var 0)), .send (.var 3) (.tuple [.var 1])]) := by
  simp [substProc, Hygiene.applyPrepared, Hygiene.prepare, Hygiene.renameName, Hygiene.renameData,
    Hygiene.Plan.resolve, Hygiene.Plan.binder, Hygiene.plan, Hygiene.indices, Hygiene.rangeVars,
    Hygiene.nameVars, Hygiene.dataVars, substData, substName, lookup, eraseVar]

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
