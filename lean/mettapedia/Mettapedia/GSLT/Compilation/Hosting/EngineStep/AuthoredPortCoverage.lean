module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredOpeningReceipts

/-!
# Installable judgment and family ports for authored inference

The installation check uses the written heads and arities. It traverses
fresh bodies and collection premises before an engine runs. Port
coverage and the ability of a particular engine to lower a declared
premise are separate obligations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPortCoverage

open TCalcSpec (Term)
open TCalcSpec.HigherOrder (HOSolution hoSW hoSWList_eq_map hoSWAppFrom hoSWAppFrom_generic hoFlexSide hoKeyOf)
open TCalcSpec.Theory (ScopedPrem SDerivable)
open RuleFileReader (PaperPrem PaperRule PremInst PremListInst EachPremInst InferInst PaperTheory)
open AuthoredGrounding (Signature)
open AuthoredPaper (Paper Capture)
open ScopedCalls (Judgment)

inductive Problem where
  | unreadableClause
  | invalidConclusion
  | computedConclusion
  | unknownJudgment (name : String)
  | hostConclusion (name : String)
  | wrongArity (name : String) (expected actual : Nat)
  | unknownFamily (name : String)
  | invalidAssumption (family : String)
  deriving Repr, DecidableEq

structure Issue where
  position : Nat
  clause : String
  problem : Problem
  deriving Repr, DecidableEq

def checkAtom (sig : Signature) (head : String) (args : List Term) : Except Problem Unit :=
  if (sig.decode (.app head args)).isSome then .ok () else
    match (sig.portIndex head).bind (fun i => sig.ports[i]?) with
    | none => .error (.unknownJudgment head)
    | some port => .error (.wrongArity head (port.inputs + port.outputs) args.length)

def checkAssumption (sig : Signature) (family : String) (args : List Term) : Except Problem Unit :=
  if (sig.familyIndex family).isNone then .error (.unknownFamily family)
  else if (sig.decodeAssumption family (.app (sig.familyHead family) args)).isSome then .ok ()
  else .error (.invalidAssumption family)

def checkFamilies (sig : Signature) : List String → Except Problem Unit
  | [] => .ok ()
  | family :: more => if (sig.familyIndex family).isSome then checkFamilies sig more else .error (.unknownFamily family)

mutual

def checkPremise (sig : Signature) : PaperPrem → Except Problem Unit
  | .atom head args => checkAtom sig head args
  | .withAssump family args body => checkAssumption sig family args >>= fun _ => checkPremises sig body
  | .reset families body => checkFamilies sig families >>= fun _ => checkPremises sig body
  | .empty families => checkFamilies sig families
  | .fresh _ body => checkPremises sig body
  | .each _ _ _ body => checkPremise sig body
  | .equal .. | .neq .. | .absent _ => .ok ()

def checkPremises (sig : Signature) : List PaperPrem → Except Problem Unit
  | [] => .ok ()
  | first :: later => checkPremise sig first >>= fun _ => checkPremises sig later

end

def checkConclusion (sig : Signature) : List Term → Except Problem Unit
  | [.app head args] =>
      if hoFlexSide (.app head args) then .error .computedConclusion else checkAtom sig head args
  | _ => .error .invalidConclusion

def checkRule (sig : Signature) (rule : PaperRule) : Except Problem Unit :=
  checkConclusion sig rule.concls >>= fun _ => checkPremises sig rule.prems

def missingClause (paper : Paper) (position : Nat) : Issue :=
  match paper.written[position]? with
  | none => ⟨position, "", .unreadableClause⟩
  | some written =>
      let problem := match checkConclusion paper.signature written.concls with
        | .error problem => problem
        | .ok _ => match written.concls with
          | [.app head _] => if (paper.hostIndex head).isSome then .hostConclusion head else .unreadableClause
          | _ => .unreadableClause
      ⟨position, written.name, problem⟩

def checkClauses (paper : Paper) : Nat → List (Option PaperRule) → Except Issue Unit
  | _, [] => .ok ()
  | position, none :: _ => .error (missingClause paper position)
  | position, some rule :: later =>
      match checkRule paper.signature rule with
      | .error problem => .error ⟨position, rule.name, problem⟩
      | .ok _ => checkClauses paper (position + 1) later

def checkInstallation (paper : Paper) : Except Issue Unit := checkClauses paper 0 paper.clauses.toList

abbrev Installed := {paper : Paper // checkInstallation paper = .ok ()}

/-- Read a theory whose authored inference clauses have declared ports. -/
def install (text : String) : Except String Installed := do
  let paper ← AuthoredPaper.read text
  match checked : checkInstallation paper with
  | .ok () => return ⟨paper, checked⟩
  | .error issue => throw s!"clause {issue.clause} at {issue.position + 1}: {repr issue.problem}"

private theorem atomCoverage (sig : Signature) {head : String} {args fields : List Term}
    (same : fields.length = args.length) (checked : checkAtom sig head args = .ok ()) :
    ∃ j, sig.decode (.app head fields) = some j := by
  have present : (sig.decode (.app head args)).isSome = true := by
    unfold checkAtom at checked
    split at checked
    · assumption
    · split at checked <;> cases checked
  apply Option.isSome_iff_exists.mp
  cases named : sig.portIndex head with
  | none => simp [Signature.decode, named] at present
  | some index =>
      cases entry : sig.ports[index]? with
      | none => simp [Signature.decode, named, entry] at present
      | some port => simpa [Signature.decode, named, entry, same] using present

private theorem assumptionCoverage (sig : Signature) {family : String} {args fields : List Term}
    (same : fields.length = args.length) (checked : checkAssumption sig family args = .ok ()) :
    ∃ index j, sig.decodeAssumption family (.app (sig.familyHead family) fields) = some (index, j) := by
  have present : (sig.decodeAssumption family (.app (sig.familyHead family) args)).isSome = true := by
    unfold checkAssumption at checked
    split at checked
    · cases checked
    · split at checked
      · assumption
      · cases checked
  have existsAssumption : (sig.decodeAssumption family (.app (sig.familyHead family) fields)).isSome = true := by
    cases found : sig.familyIndex family with
    | none => simp [Signature.decodeAssumption, found] at present
    | some familyIndex =>
        cases actual : sig.families[familyIndex]? with
        | none => simp [Signature.decodeAssumption, found, actual] at present
        | some declared =>
            cases named : sig.portIndex (sig.familyHead family) with
            | none => simp [Signature.decodeAssumption, Signature.decode, found, named] at present
            | some index =>
                cases entry : sig.ports[index]? with
                | none => simp [Signature.decodeAssumption, Signature.decode, found, named, entry] at present
                | some port =>
                    by_cases arity : args.length = port.inputs + port.outputs
                    · simpa [Signature.decodeAssumption, Signature.decode, found, actual, named, entry, same, arity]
                        using present
                    · simp [Signature.decodeAssumption, Signature.decode, found, named, entry, arity] at present
  obtain ⟨⟨index, j⟩, decoded⟩ := Option.isSome_iff_exists.mp existsAssumption
  exact ⟨index, j, decoded⟩

private theorem familyCoverage (sig : Signature) : ∀ {families},
    checkFamilies sig families = .ok () → ∃ indices, families.mapM sig.familyIndex = some indices
  | [], _ => ⟨[], rfl⟩
  | family :: later, checked => by
      unfold checkFamilies at checked
      split at checked
      · rename_i atFamily
        obtain ⟨index, found⟩ := Option.isSome_iff_exists.mp atFamily
        obtain ⟨indices, decoded⟩ := familyCoverage sig checked
        exact ⟨index :: indices, by simp [List.mapM_cons, found, decoded]⟩
      · cases checked

private theorem passBoth {first later : Except Problem Unit}
    (checked : (first >>= fun _ => later) = .ok ()) : first = .ok () ∧ later = .ok () := by
  cases first with
  | error _ => cases checked
  | ok result => cases result; exact ⟨rfl, checked⟩

private theorem acceptedClauses (paper : Paper) : ∀ {position slots},
    checkClauses paper position slots = .ok () →
      ∀ rule ∈ slots.filterMap id, checkRule paper.signature rule = .ok ()
  | _, [], _, _, present => by simp at present
  | _, none :: _, checked, _, _ => by cases checked
  | position, some first :: later, checked, rule, present => by
      simp only [checkClauses] at checked
      split at checked
      · cases checked
      · rename_i _ ready
        change rule ∈ first :: later.filterMap id at present
        simp only [List.mem_cons] at present
        rcases present with rfl | inTail
        · exact ready.trans (congrArg Except.ok (Subsingleton.elim _ _))
        · exact acceptedClauses paper checked rule inTail

private theorem freshBodies (sig : Signature) {bound count : Nat}
    {children : Nat → Fin count → ScopedPrem String Term}
    (project : ∀ name, bound ≤ name →
      ∃ target, List.Forall₂ sig.ReadsPremise (List.ofFn (children name)) target) :
    ∃ target : Nat → Fin count → ScopedPrem Nat Judgment,
      ∀ name, bound ≤ name → ∀ i, sig.ReadsPremise (children name i) (target name i) := by
  classical
  have openings (name : Nat) := project (max bound name) (Nat.le_max_left _ _)
  choose outputs related using openings
  have length (name : Nat) : (outputs name).length = count := by
    simpa only [List.length_ofFn] using (related name).length_eq.symm
  refine ⟨fun name i => (outputs name)[i.val]'(length name ▸ i.isLt), ?_⟩
  intro name above i
  have left : i.val < (List.ofFn (children (max bound name))).length := by simp
  have right : i.val < (outputs name).length := by simp [length]
  have edge := (related name).get left right
  simpa only [List.get_eq_getElem, List.getElem_ofFn, Nat.max_eq_right above] using edge

private theorem freshCoverage (sig : Signature) {bound count : Nat}
    {children : Nat → Fin count → ScopedPrem String Term}
    (project : ∀ name, bound ≤ name →
      ∃ target, List.Forall₂ sig.ReadsPremise (List.ofFn (children name)) target) :
    ∃ target, List.Forall₂ sig.ReadsPremise (List.ofFn (fun i => .all fun name => children name i)) target := by
  obtain ⟨body, related⟩ := freshBodies sig project
  refine ⟨List.ofFn (fun i => .all fun name => body name i),
    List.forall₂_of_length_eq_of_get (by simp) ?_⟩
  intro i sourceBound _
  have within : i < count := by simpa only [List.length_ofFn] using sourceBound
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact .all (List.range bound) fun name outside =>
    related name (Nat.le_of_not_gt (fun below => outside (List.mem_range.mpr below))) ⟨i, within⟩

mutual

private theorem premiseCoverage (sig : Signature) {store : Term → Prop} {wild : Nat → Bool}
    {bound : Nat} {τ : HOSolution} {prem : PaperPrem} {source : List (ScopedPrem String Term)}
    (checked : checkPremise sig prem = .ok ()) (inst : PremInst store sig.familyHead wild bound τ prem source) :
    ∃ target, List.Forall₂ sig.ReadsPremise source target :=
  match inst with
  | .atom => by
      obtain ⟨j, decoded⟩ := atomCoverage sig (List.length_map _) checked
      exact ⟨[.req j], .cons (.req decoded) .nil⟩
  | .equal _ | .neq _ | .absent _ => ⟨[], .nil⟩
  | .fresh opened => freshCoverage sig (fun name above => premiseListCoverage sig checked (opened name above))
  | .each _ members => eachPremiseCoverage sig (by exact checked) members
  | .withAssump body => by
      obtain ⟨assumption, inside⟩ := passBoth checked
      obtain ⟨index, j, decoded⟩ := assumptionCoverage sig (List.length_map _) assumption
      obtain ⟨targets, related⟩ := premiseListCoverage sig inside body
      exact ⟨targets.map (.withAssump index j), List.rel_map (fun _ _ h => .withAssump decoded h) related⟩
  | .reset body => by
      obtain ⟨families, inside⟩ := passBoth checked
      obtain ⟨indices, decoded⟩ := familyCoverage sig families
      obtain ⟨targets, related⟩ := premiseListCoverage sig inside body
      exact ⟨targets.map (.reset indices), List.rel_map (fun _ _ h => .reset decoded h) related⟩
  | .empty => by
      obtain ⟨indices, decoded⟩ := familyCoverage sig checked
      exact ⟨[.empty indices], .cons (.empty decoded) .nil⟩

private theorem premiseListCoverage (sig : Signature) {store : Term → Prop} {wild : Nat → Bool}
    {bound : Nat} {τ : HOSolution} {prems : List PaperPrem} {source : List (ScopedPrem String Term)}
    (checked : checkPremises sig prems = .ok ()) (inst : PremListInst store sig.familyHead wild bound τ prems source) :
    ∃ target, List.Forall₂ sig.ReadsPremise source target :=
  match inst with
  | .nil => ⟨[], .nil⟩
  | .cons first later => by
      obtain ⟨firstOk, laterOk⟩ := passBoth checked
      obtain ⟨firstTarget, firstRead⟩ := premiseCoverage sig firstOk first
      obtain ⟨laterTarget, laterRead⟩ := premiseListCoverage sig laterOk later
      exact ⟨firstTarget ++ laterTarget, List.rel_append firstRead laterRead⟩

private theorem eachPremiseCoverage (sig : Signature) {store : Term → Prop} {wild : Nat → Bool}
    {bound : Nat} {τ : HOSolution} {slot : Nat} {body : PaperPrem} {members : List Term}
    {source : List (ScopedPrem String Term)} (checked : checkPremise sig body = .ok ())
    (inst : EachPremInst store sig.familyHead wild bound τ slot body members source) :
    ∃ target, List.Forall₂ sig.ReadsPremise source target :=
  match inst with
  | .nil => ⟨[], .nil⟩
  | .cons first later => by
      obtain ⟨firstTarget, firstRead⟩ := premiseCoverage sig checked first
      obtain ⟨laterTarget, laterRead⟩ := eachPremiseCoverage sig checked later
      exact ⟨firstTarget ++ laterTarget, List.rel_append firstRead laterRead⟩

end

/-- A written fresh body's ports are covered at every legal opening. The
frontier is the one in the source instance, including an enclosing name
when this opening lies under another binder. -/
theorem opened_port_coverage (sig : Signature) {store : Term → Prop} {wild : Nat → Bool}
    {τ : HOSolution} {slot bound count : Nat} {body : List PaperPrem}
    {children : Nat → Fin count → ScopedPrem String Term}
    (checked : checkPremises sig body = .ok ())
    (opened : ∀ name, bound ≤ name → PremListInst store sig.familyHead wild (name + 1)
      (RuleFileReader.updLoc τ slot (RuleFileReader.freshAtom name)) body (List.ofFn (children name))) :
    ∃ target : Nat → Fin count → ScopedPrem Nat Judgment,
      ∀ name, bound ≤ name → ∀ i, sig.ReadsPremise (children name i) (target name i) :=
  freshBodies sig fun name above => premiseListCoverage sig checked (opened name above)

open AuthoredOpeningReceipts in
/-- A visited opening is legal at its own source frontier, and the
projection of its written body covers the name that the trace used. -/
theorem trace_opened_ports {paper : Paper} {clause frontier : Nat} {layout : Layout}
    {occupied : List Nat} {events : List Event} {out : ReadTrace} {premise : Use}
    {inner outer : List (Nat × Nat)} {slot word count : Nat}
    {store : Term → Prop} {wild : Nat → Bool} {τ : HOSolution}
    {children : Nat → Fin count → ScopedPrem String Term}
    (source : Layout.ofClause paper clause = some layout)
    (read : readTrace layout frontier occupied events = some out) (visited : Event.use premise ∈ events)
    (located : premise.bindings = inner ++ (slot, word) :: outer)
    (opening : Opening) (assigned : layout.openings[slot]? = some opening)
    (checked : checkPremises paper.signature opening.body = .ok ())
    (opened : ∀ name, localFrontier frontier outer ≤ name →
      PremListInst store paper.signature.familyHead wild (name + 1)
        (RuleFileReader.updLoc τ opening.binder (RuleFileReader.freshAtom name)) opening.body
        (List.ofFn (children name))) :
    ∃ (seen : ReadUse) (target : Nat → Fin count → ScopedPrem Nat Judgment),
      readUse layout (out.frame.getD 0) frontier out.slots premise = some seen ∧
      (frontier + slot, word) ∈ seen.names ∧ layout.openings[slot]? = some opening ∧
      ∀ i, paper.signature.ReadsPremise (children (frontier + slot) i) (target (frontier + slot) i) := by
  obtain ⟨seen, seenAt⟩ := readTrace_use read visited
  have seenName : (frontier + slot, word) ∈ seen.names := by
    obtain ⟨_, _, _, _, _, _, raw, rfl⟩ := readUse_exact seenAt
    exact List.mem_map.mpr ⟨(slot, word), by rw [← raw, located]; simp, rfl⟩
  obtain ⟨target, covered⟩ := opened_port_coverage paper.signature checked opened
  exact ⟨seen, target, seenAt, seenName, assigned, covered _ (trace_local_frontier source read visited located)⟩

private theorem conclusionCoverage (sig : Signature) (τ : HOSolution) {written : Term}
    (checked : checkConclusion sig [written] = .ok ()) : ∃ j, sig.decode (hoSW τ 0 written) = some j := by
  cases written with
  | app head args =>
      change (if hoFlexSide (.app head args) then .error .computedConclusion else checkAtom sig head args) =
        .ok () at checked
      split at checked
      · cases checked
      · rename_i rigid
        have generic : ∀ h a rest, head = "@apply" → args = h :: a :: rest → hoKeyOf h = none := by
          intro h a rest named argsEq
          subst head
          subst args
          cases key : hoKeyOf h with
          | none => rfl
          | some _ => simp [hoFlexSide, key] at rigid
        change ∃ j, sig.decode (hoSWAppFrom τ 0 head args _) = some j
        rw [hoSWAppFrom_generic _ _ _ _ _ generic, hoSWList_eq_map]
        exact atomCoverage sig (List.length_map _) checked
  | _ => cases checked

/-- Admission covers every valid source rule instance at every frontier,
including nested scopes and collections. Captured facts are checked at
their declared host ports. -/
theorem installed_covers {paper : Paper} (installed : checkInstallation paper = .ok ())
    (capture : Capture paper) : AuthoredRuleReadback.CoversSource paper.signature paper.clauses capture.facts := by
  intro instance_ legal
  cases legal with
  | storeFact present =>
      obtain ⟨j, decoded, _, _⟩ := capture.host_origin present
      exact ⟨⟨[], j⟩, decoded, .nil⟩
  | inferRule present instanceProof =>
      obtain ⟨written, τ, _bound, _kind, headForm, _scope, prems, conclusion⟩ := instanceProof
      have checked := acceptedClauses paper installed _ present
      obtain ⟨headOk, bodyOk⟩ := passBoth checked
      rw [headForm] at headOk
      obtain ⟨j, decoded⟩ := conclusionCoverage paper.signature τ headOk
      obtain ⟨targets, related⟩ := premiseListCoverage paper.signature bodyOk prems
      exact ⟨⟨targets, j⟩, by simpa only [conclusion] using decoded, related⟩

/-- The two readings agree on derivability once the written ports and the
initial capture have been checked. -/
theorem derivation_iff {paper : Paper} (installed : checkInstallation paper = .ok ())
    (capture : Capture paper) {source : List (String × Term)} {target : ScopedCalls.Context}
    {atom : Term} {j : Judgment} (context : AuthoredRuleReadback.ReadsContext paper.signature source target)
    (decoded : paper.signature.decode atom = some j) :
    SDerivable (AuthoredGrounding.rules paper.signature paper.clauses capture.facts) target j ↔
      SDerivable (PaperTheory (· ∈ capture.facts) paper.signature.familyHead
        (paper.clauses.toList.filterMap id)) source atom :=
  AuthoredRuleReadback.derivation_iff (installed_covers installed capture) context decoded

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPortCoverage
