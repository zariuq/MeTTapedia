import Mathlib.Logic.Equiv.Basic
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredOpeningReceipts
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPortCoverage
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.PatternNameTransport
import Mettapedia.GSLT.Compilation.Hosting.Premises.FreshCallClosure

set_option autoImplicit false

open Mettapedia.GSLT.Compilation.Hosting.Premises
open CallReturn FreshCallClosure
open Mettapedia.GSLT.Compilation.Hosting.EngineStep

/-! The fixture's child requests ask whether the requested value belongs
to the owner of the local assumption. The table stores the owner relation
and reopens its reply in the scope of each request. -/

private abbrev Request := Bool ⊕ (Nat × Nat)
private abbrev Value := Unit ⊕ Nat
private abbrev Key := Bool ⊕ Bool
private abbrev Code := Body Request Value Unit
private abbrev Check := FiniteBody Request Value Unit

private def ack : Value := .inl ()
private def key : Request → Key
  | .inl mode => .inl mode
  | .inr (owner, asked) => .inr (owner == asked)

private def words : CallTableReplay.Snapshot Key Unit :=
  ⟨[.inl true, .inl false, .inr true, .inr false], [(.inl true, ()), (.inr true, ())]⟩

private def reopen (q : Request) (_ : Unit) : Option Value :=
  some (match q with
    | .inl _ => ack
    | .inr (owner, _) => .inr owner)

private def view : View Request Value := View.ofSnapshot words key reopen

private theorem registered (q : Request) : view.contains q = true := by
  simp only [view, View.ofSnapshot]
  generalize key q = slot
  cases slot with
  | inl mode => cases mode <;> decide
  | inr same => cases same <;> decide

private theorem entryReply (mode : Bool) (value : Value) :
    value ∈ view.read (.inl mode) ↔ mode = true ∧ value = ack := by
  cases mode <;> simp [view, View.ofSnapshot, CallTableReplay.Snapshot.read, words, key, reopen]

private theorem boundReply (owner asked : Nat) (value : Value) :
    value ∈ view.read (.inr (owner, asked)) ↔ owner = asked ∧ value = .inr owner := by
  by_cases same : owner = asked <;>
    simp [view, View.ofSnapshot, CallTableReplay.Snapshot.read, words, key, same, reopen]

private def action (names : Nat ≃ Nat) : Renaming Request Value Unit where
  names := names
  request := (Equiv.refl Bool).sumCongr (names.prodCongr names)
  value := (Equiv.refl Unit).sumCongr names
  test := Equiv.refl Unit

private theorem preserves (names : Nat ≃ Nat) : (action names).Preserves (fun _ => True) view.answer := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro q v
  simp only [View.answer, registered, true_implies]
  rcases q with mode | ⟨owner, asked⟩
  · cases v <;> simp [action, entryReply, ack]
  · cases v <;> simp [action, boundReply]

private def premise (same : Bool) (owner child : Nat) : Code :=
  .invoke (.inr (owner, if same then owner else child)) (fun _ => .yield ack)

private def inside (same : Bool) (owner : Nat) : Code := .fresh (premise same owner) (.yield ack)
private def mainBody (same : Bool) : Code := .fresh (inside same) (.yield ack)

private theorem renamePremise (names : Nat ≃ Nat) (same : Bool) (owner child : Nat) :
    (action names).body (premise same owner child) = premise same (names owner) (names child) := by
  cases same <;> simp [premise, Renaming.body, action, ack]

private theorem renameInside (names : Nat ≃ Nat) (same : Bool) (owner : Nat) :
    (action names).body (inside same owner) = inside same (names owner) := by
  have opened : (fun x => (action names).body (premise same owner (names.symm x))) =
      premise same (names owner) := by
    funext x
    simp [renamePremise]
  change Body.fresh (fun x => (action names).body (premise same owner (names.symm x))) (.yield ack) =
    .fresh (premise same (names owner)) (.yield ack)
  rw [opened]

private def outerRepresentative (same : Bool) :
    FreshRepresentative (fun _ => True) view.answer (inside same) 0 where
  support := []
  fresh := by simp
  transport x _ := by
    refine ⟨action (Equiv.swap 0 x), Equiv.swap_apply_left _ _, ?_, preserves _⟩
    rw [renameInside, Equiv.swap_apply_left]

private def innerRepresentative (same : Bool) (owner child : Nat) (different : child ≠ owner) :
    FreshRepresentative (fun _ => True) view.answer (premise same owner) child where
  support := [owner]
  fresh := by simpa using different
  transport x outside := by
    have different' : x ≠ owner := by simpa using outside
    have fixes := Equiv.swap_apply_of_ne_of_ne (Ne.symm different) (Ne.symm different')
    refine ⟨action (Equiv.swap child x), Equiv.swap_apply_left _ _, ?_, preserves _⟩
    rw [renamePremise, fixes, Equiv.swap_apply_left]

private def chosenPremise (same : Bool) (owner child : Nat) : Check :=
  .invoke (.inr (owner, if same then owner else child)) (fun _ => .yield ack)

private def finiteMain (same : Bool) : Check :=
  .fresh 0 (.fresh 1 (chosenPremise same 0 1) (.yield ack)) (.yield ack)

private theorem qualifies (same : Bool) :
    Qualified view (fun _ => True) (fun _ => true) (mainBody same) (finiteMain same) :=
  .fresh (outerRepresentative same)
    (.fresh (innerRepresentative same 0 1 (by decide)) (.invoke fun _ _ => .yield _)
      (fun _ => .yield _)) (fun _ => .yield _)

private inductive Rule : Request → Unit → Code → Prop where
  | query (same : Bool) : Rule (.inl same) () (mainBody same)
  | owner (name : Nat) : Rule (.inr (name, name)) () (.yield (.inr name))

private def program : Program Request Value Unit Unit := ⟨Rule, fun _ => True, true⟩

private theorem closed : Closed program view (fun _ => true) := by
  intro q id source _ entry
  change Rule q id source at entry
  cases entry with
  | query same => exact ⟨finiteMain same, qualifies same, by cases same <;> decide⟩
  | owner name =>
      refine ⟨.yield (.inr name), .yield _, ?_⟩
      simp [FiniteBody.closedAt, FiniteBody.scan, boundReply]

private theorem trueBranch (owner child : Nat) : ∃ log,
    Evaluation program (.run (premise true owner child)) ack log := by
  exact ⟨_, .invoke (.enter (.owner owner) (.yield _)) (.yield _)⟩

private theorem takeFresh {body : Nat → Code}
    (all : ∀ x, ∃ log, Evaluation program (.run (body x)) ack log) :
    ∃ log, Evaluation program (.run (.fresh body (.yield ack))) ack log := by
  classical
  exact ⟨_, .fresh (avoid := []) (name := 0) (values := fun _ => ack)
    rfl (by simp) (fun x _ => (all x).choose_spec) (.yield _)⟩

private theorem trueQuery : ∃ log, Evaluation program (.call (.inl true)) ack log := by
  have ⟨_, body⟩ := takeFresh (fun owner => takeFresh (trueBranch owner))
  exact ⟨_, .enter (.query true) body⟩

private theorem support (same : Bool) : ∀ value ∈ view.read (.inl same),
    ∃ log, Evaluation program (.call (.inl same)) value log := by
  intro value found
  obtain ⟨rfl, rfl⟩ := (entryReply same value).mp found
  exact trueQuery

theorem ownerQuery_exact (same : Bool) :
    (∃ log, Evaluation program (.call (.inl same)) ack log) ↔ same = true := by
  rw [← exact_at (fun _ => by simp [program]) closed (registered (.inl same)) (support same) ack, entryReply]
  simp

private def aliased : Check :=
  .fresh 0 (.fresh 0 (chosenPremise false 0 0) (.yield ack)) (.yield ack)

example : (aliased.scan view (fun _ => true)).replies = [ack] := by decide

/-- An empty reply set still requires a recorded demand for the opened call. -/
example : (finiteMain false).closedAt
    (View.ofSnapshot {words with requests := words.requests.dropLast} key reopen)
    (fun _ => true) (.inl false) = false := by decide

/-- Reusing the outer name for the inner slot would create a spurious answer. -/
theorem alias_is_refused : ¬ Qualified view (fun _ => True) (fun _ => true) (mainBody false) aliased := by
  intro qualified
  cases qualified with
  | fresh _ inner _ =>
      cases inner with
      | fresh representative _ _ =>
          have cofinite := representative.cofinite_iff.mpr
            ⟨ack, .inr 0, fun _ => (boundReply 0 0 _).mpr ⟨rfl, rfl⟩, rfl⟩
          obtain ⟨avoid, all⟩ := cofinite
          let child := avoid.foldr max 0 + 1
          have outside : child ∉ avoid := fun member =>
            Nat.not_succ_le_self _ (List.le_max_of_le' 0 member le_rfl)
          obtain ⟨_, reply, found, _⟩ := all child outside
          have same := ((boundReply 0 child reply).mp (found (registered (.inr (0, child))))).1
          exact Nat.succ_ne_zero _ same.symm

private def rawName (name : Nat) : Body Unit Unit Nat := .check name (.yield ())

/-- Inspecting a particular raw name can make one opening succeed while
the cofinite premise has no representative at that name. -/
theorem raw_name_is_refused : ¬ Nonempty
    (FreshRepresentative (· = 0) (fun _ _ => True) rawName 0) := by
  rintro ⟨representative⟩
  obtain ⟨avoid, all⟩ := representative.cofinite_iff.mpr ⟨(), rfl, rfl⟩
  let name := avoid.foldr max 0 + 1
  have outside : name ∉ avoid := fun member =>
    Nat.not_succ_le_self _ (List.le_max_of_le' 0 member le_rfl)
  obtain ⟨_, equal, _⟩ := all name outside
  exact Nat.succ_ne_zero _ equal

open TCalcSpec.Theory (ScopedPrem SPremDerivable) in
private def emptyAfterOwner : ScopedPrem Nat ScopedCalls.Judgment :=
  .withAssump 0 (0, .app "Key" [], .app "Yes" []) (.empty [0])

open TCalcSpec.Theory (SPremDerivable) in
example : ¬ SPremDerivable (fun _ => False) [] emptyAfterOwner := by
  intro derived
  cases derived with
  | withAssump inside =>
      cases inside with
      | empty noOwner => exact noOwner _ List.mem_cons_self List.mem_cons_self

open TCalcSpec.Theory (SPremDerivable resetFams) in
example : SPremDerivable (fun _ => False) []
    (.withAssump 0 ((0, .app "Key" [], .app "Yes" []) : ScopedCalls.Judgment) (.reset [0] (.empty [0]))) :=
  .withAssump (.reset (.empty (by simp [resetFams])))

section ActualRule

open TCalcSpec (Term)
open TCalcSpec.HigherOrder (HOSolution hoSW)
open TCalcSpec.Theory (ScopedInst ScopedPrem SDerivable SPremDerivable)
open RuleFileReader (PaperPrem PaperRule PaperTheory PremInst PremListInst InferInst updLoc freshAtom)
open AuthoredGrounding (Signature Port Family)

private def fixtureSignature : Signature :=
  ⟨#[⟨"owned", 1, 1⟩, ⟨"answer", 1, 1⟩], 2, #[⟨"Owner", 0⟩]⟩

private def sameHead : Term := .app "answer" [.app "Same" [], .app "Yes" []]

private def ownOpen : PaperPrem := .fresh 0
  [.withAssump "Owner" [.loc 0, .loc 0] [.fresh 1 [.atom "owned" [.loc 0, .loc 0]]]]

private def sameRule : PaperRule := ⟨.infer, "same-owner", ["", ""], [ownOpen], [sameHead]⟩

private def fixtureOwner (n : Nat) : Term := .app "owned" [freshAtom n, freshAtom n]

private def sourceOpen (n : Nat) : ScopedPrem String Term :=
  .withAssump "Owner" (fixtureOwner n) (.all fun _ => .req (fixtureOwner n))

private def targetOwner (n : Nat) : ScopedCalls.Judgment :=
  (0, .app "arguments" [freshAtom n], .app "arguments" [freshAtom n])

private def targetOpen (n : Nat) : ScopedPrem Nat ScopedCalls.Judgment :=
  .withAssump 0 (targetOwner n) (.all fun _ => .req (targetOwner n))

private def sourceSame : ScopedInst String Term := ⟨[.all sourceOpen], sameHead⟩

private def targetSame : ScopedCalls.Rule :=
  ⟨[.all targetOpen], (1, .app "arguments" [.app "Same" []], .app "arguments" [.app "Yes" []])⟩

private theorem fixturePortOwner : fixtureSignature.portIndex "owned" = some 0 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  exact ⟨by decide, rfl, fun n below => (Nat.not_lt_zero n below).elim⟩

private theorem fixtureFamilyOwner : fixtureSignature.familyIndex "Owner" = some 0 := by
  simp [Signature.familyIndex, fixtureSignature]

private theorem fixtureOwner_read (n : Nat) : fixtureSignature.decode (fixtureOwner n) = some (targetOwner n) := by
  have port : fixtureSignature.ports[0]? = some (⟨"owned", 1, 1⟩ : Port) := rfl
  simp [Signature.decode, fixtureOwner, targetOwner, fixturePortOwner, port]

private theorem fixtureAssumption_read (n : Nat) :
    fixtureSignature.decodeAssumption "Owner" (fixtureOwner n) = some (0, targetOwner n) := by
  have family : fixtureSignature.families[0]? = some (⟨"Owner", 0⟩ : Family) := rfl
  simp [Signature.decodeAssumption, fixtureFamilyOwner, family, fixtureOwner_read, targetOwner]

private theorem sameHead_read : fixtureSignature.decode sameHead = some targetSame.concl := by
  have index : fixtureSignature.portIndex "answer" = some 1 := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by decide, rfl, fun n below => ?_⟩
    have zero : n = 0 := by omega
    subst n
    change ¬ ("owned" == "answer") = true
    decide
  have port : fixtureSignature.ports[1]? = some (⟨"answer", 1, 1⟩ : Port) := rfl
  simp [Signature.decode, sameHead, targetSame, index, port]

private theorem singleFresh {store : Term → Prop} {family : String → String} {wild : Nat → Bool}
    {bound slot : Nat} {τ : HOSolution} {body : List PaperPrem} {child : Nat → ScopedPrem String Term}
    (opened : ∀ n, bound ≤ n → PremListInst store family wild (n + 1) (updLoc τ slot (freshAtom n)) body [child n]) :
    PremInst store family wild bound τ (.fresh slot body) [.all child] := by
  change PremInst _ _ _ _ _ _ (List.ofFn (fun _ : Fin 1 => .all child))
  exact .fresh (children := fun n _ => child n) opened

private theorem sameRule_inst : InferInst (· ∈ ([] : List Term)) fixtureSignature.familyHead sameRule sourceSame := by
  let init : HOSolution := fun _ => some (.app "()" [])
  have localGround : RuleFileReader.solWf sameRule.nlocals 0 init := by
    intro index _
    exact ⟨.app "()" [], rfl, rfl, rfl, fun _ empty => False.elim (List.not_mem_nil empty), rfl, rfl⟩
  refine ⟨sameHead, init, 0, rfl, rfl, localGround, .cons (singleFresh ?_) .nil, rfl⟩
  intro owner _
  have nested : PremInst (· ∈ ([] : List Term)) fixtureSignature.familyHead sameRule.isWild
      (owner + 1) (updLoc init 0 (freshAtom owner)) (.fresh 1 [.atom "owned" [.loc 0, .loc 0]])
      [.all (fun _ => .req (fixtureOwner owner))] := singleFresh (fun _ _ => .cons .atom .nil)
  have family : fixtureSignature.families[0]? = some (⟨"Owner", 0⟩ : Family) := rfl
  have port : fixtureSignature.ports[0]? = some (⟨"owned", 1, 1⟩ : Port) := rfl
  have assumption :
      .app (fixtureSignature.familyHead "Owner") ([Term.loc 0, .loc 0].map (hoSW (updLoc init 0 (freshAtom owner)) 0)) =
        fixtureOwner owner := by
    simp [Signature.familyHead, fixtureFamilyOwner, family, port, fixtureOwner, updLoc, hoSW,
      TCalcSpec.HigherOrder.hoSWKey, TCalcSpec.HigherOrder.hoLift]
  have wrapper := PremInst.withAssump (fam := "Owner") (args := [Term.loc 0, .loc 0]) (.cons nested .nil)
  rw [assumption] at wrapper
  exact .cons wrapper .nil

private theorem samePorts_read : fixtureSignature.ReadsInstance sourceSame targetSame :=
  ⟨sameHead_read,
    .cons (.all [] (fun n _ => .withAssump (fixtureAssumption_read n) (.all [] (fun _ _ => .req (fixtureOwner_read n))))) .nil⟩

private theorem sameRule_native : SDerivable (AuthoredGrounding.rules fixtureSignature #[some sameRule] [])
    [] targetSame.concl := by
  apply SDerivable.rule (r := targetSame)
  · exact ⟨sourceSame, .inferRule (by simp) sameRule_inst, samePorts_read⟩
  · intro p present
    change p ∈ [ScopedPrem.all targetOpen] at present
    obtain rfl := List.mem_singleton.mp present
    exact .all [] (fun _ _ => .withAssump (.all [] (fun _ _ => .req (.assumption List.mem_cons_self))))

example : SDerivable (PaperTheory (· ∈ ([] : List Term)) fixtureSignature.familyHead [sameRule]) [] sameHead := by
  obtain ⟨atom, port, proof⟩ := AuthoredRuleReadback.judgment_readback fixtureSignature
    #[some sameRule] [] .nil sameRule_native
  have exactHead := AuthoredRuleReadback.decode_unique fixtureSignature port sameHead_read
  simpa [exactHead] using proof

example : ¬ fixtureSignature.ReadsPremise (.all fun _ => .req (.app "unknown-port" []))
    (.all fun n => .req (targetOwner n)) := by
  intro translated
  cases translated with
  | all excluded reads =>
      let n := excluded.foldr max 0 + 1
      have outside : n ∉ excluded := fun inside =>
        Nat.not_succ_le_self _ (List.le_max_of_le' 0 inside le_rfl)
      cases reads n outside with
      | req decoded =>
          have unknown : fixtureSignature.portIndex "unknown-port" = none := by
            apply Array.findIdx?_eq_none_iff.mpr
            simp [fixtureSignature]
          simp [Signature.decode, unknown] at decoded

private def differentAtZero (n : Nat) : ScopedPrem Nat ScopedCalls.Judgment :=
  if n = 0 then .req targetSame.concl else .req (targetOwner n)

private theorem readExceptZero : fixtureSignature.ReadsPremise (.all fun n => .req (fixtureOwner n))
    (.all differentAtZero) := by
  refine .all [0] (fun n outside => ?_)
  have different : n ≠ 0 := fun same => outside (List.mem_singleton.mpr same)
  simp only [differentAtZero, different, ite_false]
  exact .req (fixtureOwner_read n)

example (rules : ScopedCalls.Rules) (ctx : ScopedCalls.Context) :
    SPremDerivable rules ctx (.all fun n => .req (targetOwner n)) ↔
      SPremDerivable rules ctx (.all differentAtZero) :=
  AuthoredRuleReadback.projections_derivable_iff (.all [] (fun n _ => .req (fixtureOwner_read n)))
    readExceptZero rules ctx

example : differentAtZero 0 ≠ ScopedPrem.req (targetOwner 0) := by
  intro equal
  have conclusion := ScopedPrem.req.inj equal
  have relation := congrArg Prod.fst conclusion
  exact Nat.one_ne_zero relation

example : SDerivable (PaperTheory (· ∈ ([] : List Term)) fixtureSignature.familyHead [])
    [("Owner", fixtureOwner 7)] (fixtureOwner 7) := by
  let cite : Nat × ScopedCalls.Judgment := (0, targetOwner 7)
  have context : AuthoredRuleReadback.ReadsContext fixtureSignature [("Owner", fixtureOwner 7)] [cite] :=
    .cons (fixtureAssumption_read 7) .nil
  have proof : SDerivable (AuthoredGrounding.rules fixtureSignature #[] []) [cite, cite] cite.2 :=
    .assumption List.mem_cons_self
  obtain ⟨_, port, readback⟩ := AuthoredRuleReadback.judgment_readback_set fixtureSignature #[] []
    context (by decide) proof
  exact AuthoredRuleReadback.decode_unique fixtureSignature port (fixtureOwner_read 7) ▸ readback

end ActualRule

private def checkSource (paper : AuthoredPaper.Paper) : Except String Unit := do
  let ports := paper.signature.ports.toList.map (fun p => (p.name, p.inputs, p.outputs))
  let families := paper.signature.families.toList.map (fun f => (f.name, f.relation))
  unless paper.modeCount = 2 ∧ ports = [("owned", 1, 1), ("answer", 1, 1)] ∧ families = [("Owner", 0)] do
    throw "the live fixture has different judgment or family ports"
  for (position, mode, same) in ([(0, "Same", true), (1, "Other", false)] : List (Nat × String × Bool)) do
    let some rule := paper.clause position | throw "missing scoped source clause"
    let [.app "answer" [.app label [], .app "Yes" []]] := rule.concls
      | throw "unexpected scoped conclusion"
    let [.fresh outer [.withAssump "Owner" [.loc owner, .loc assumed]
      [.fresh inner [.atom "owned" [.loc requestedOwner, .loc requestedName]]]]] := rule.prems
      | throw "expected a nested opening under the owner assumption"
    unless label = mode ∧ outer ≠ inner ∧ owner = outer ∧ assumed = outer ∧
        requestedOwner = outer ∧ requestedName = (if same then outer else inner) do
      throw "paper clause changed its binder owners"
    if same then
      unless rule.kind = .infer ∧ rule.name = sameRule.name ∧ rule.localNames = sameRule.localNames ∧ outer = 0 ∧ inner = 1 do
        throw "the live same-owner rule differs from its source readback case"
  let some retained := paper.clause 7 | throw "missing scoped empty control"
  let [.withAssump "Owner" _ [.empty ["Owner"]]] := retained.prems | throw "empty lost the active family"
  let some cleared := paper.clause 8 | throw "missing scoped reset control"
  let [.withAssump "Owner" _ [.reset ["Owner"] [.empty ["Owner"]]]] := cleared.prems
    | throw "empty lost the reset on the active family"

private def checkPortRefusals : Except String Unit := do
  let declarations := "(mode known (in $x)) (mode goal (in $x)) (family Scope known)
    (mode @apply (in $f $x)) (host-rel external 1) (signature (carrier args members))
    (infer first --- (goal First))\n"
  let controls : List (String × AuthoredPortCoverage.Problem) := [
    ("(each $item (members) (fresh $a (with (Scope $a) (missing $item)))) --- (goal End)",
      .unknownJudgment "missing"),
    ("(fresh $a (known $a $a)) --- (goal End)", .wrongArity "known" 1 2),
    ("(reset (Hidden) (known End)) --- (goal End)", .unknownFamily "Hidden"),
    ("(fresh $a (with (Scope $a $a) (known $a))) --- (goal End)", .invalidAssumption "Scope"),
    ("--- (missing End)", .unknownJudgment "missing"),
    ("--- (external End)", .hostConclusion "external"),
    ("--- (@apply $f End)", .computedConclusion),
    ("--- (goal End) (known End)", .invalidConclusion),
    ("(make (known End)) --- (goal End)", .unreadableClause)]
  for (body, problem) in controls do
    let text := declarations ++ "(infer bad " ++ body ++ ")"
    let paper ← AuthoredPaper.read text
    unless AuthoredPortCoverage.checkInstallation paper == .error ⟨1, "bad", problem⟩ do
      throw s!"expected clause bad to report {repr problem}"

private structure Opening where
  label : String
  schedule : String
  inner : Nat
  outer : Nat
  request : ProductiveScopedCalls.Request
  replies : List TCalcSpec.Term

private def asNat : TCalcSpec.Term → Except String Nat
  | .code (.ofNat n) => .ok n
  | _ => .error "expected a nonnegative journal word"

private def asName : TCalcSpec.Term → Except String TCalcSpec.Term
  | .app "name" [word] => return .name (← asNat word)
  | _ => .error "expected an opened name in the journal"

open AuthoredOpeningReceipts in
private def asBinding : TCalcSpec.Term → Except String (Nat × Nat)
  | .app "binding" [slot, word] => return (← asNat slot, ← asNat word)
  | _ => .error "expected a lexical slot and its native word"

open AuthoredOpeningReceipts in
private def asOpeningEvent : TCalcSpec.Term → Except String Event
  | .app "clause" [.app name []] => .ok (.enter name)
  | .app "acquire" [frame, slot, word] => return .acquire ⟨← asNat frame, ← asNat slot, ← asNat word⟩
  | .app "use" (frame :: written :: prepared :: leaf :: bindings) =>
      return .use ⟨← asNat frame, ← asNat written, ← asNat prepared, ← asNat leaf, ← bindings.mapM asBinding⟩
  | _ => .error "invalid fresh-opening event"

private structure OpeningTrace where
  label : String
  schedule : String
  events : List AuthoredOpeningReceipts.Event

private def readOpeningTrace : TCalcSpec.Term → Except String OpeningTrace
  | .app "opening-trace" (.app label [] :: .app schedule [] :: events) =>
      return ⟨label, schedule, ← events.mapM asOpeningEvent⟩
  | _ => .error "invalid native opening trace"

open AuthoredOpeningReceipts in
private def logicalEvent : ReadEvent → ReadEvent
  | .enter clause => .enter clause
  | .acquire name _ first => .acquire name 0 first
  | .use premise => .use {premise with names := premise.names.map (fun (name, _) => (name, 0))}

open AuthoredOpeningReceipts in
private def checkOpeningTraces (paper : AuthoredPaper.Paper) (traces : List OpeningTrace) : Except String Unit := do
  let clauses := [("Same", "same-owner"), ("Other", "different-owner"), ("Escape", "escaping-name"),
    ("Abstracted", "abstracted-name"), ("Inner", "different-key"), ("GuardDistinct", "distinct-guard"),
    ("GuardAlias", "aliased-guard"), ("Nonempty", "scope-not-empty"), ("Cleared", "scope-reset-empty"),
    ("Siblings", "sibling-openings")]
  let frontier := supportFrontier []
  unless traces.map (fun trace => (trace.label, trace.schedule)) =
      clauses.flatMap (fun (label, _) => [(label, "wide"), (label, "sliced")]) do
    throw "missing native fresh-opening observations"
  for (label, clauseName) in clauses do
    let some position := paper.clauseIndex 1 clauseName | throw "no authored clause for the opening trace"
    let some layout := Layout.ofClause paper position | throw "could not recover the written opening paths"
    let [wide, sliced] := traces.filter (·.label = label) | throw "expected both schedules"
    let some first := readFromSupport layout [] wide.events | throw s!"invalid wide opening trace for {label}"
    let some second := readFromSupport layout [] sliced.events | throw s!"invalid sliced opening trace for {label}"
    unless first.events.length = wide.events.length ∧ second.events.length = sliced.events.length ∧
        first.events.map logicalEvent = second.events.map logicalEvent do
      throw "a cut changed the order or multiplicity of the logical opening events"
    let useSites := first.uses.map (fun use => (use.leaf, use.names.map Prod.fst))
    if label = "Same" then
      let #[outer, inner] := layout.openings | throw "the two written openings were lost"
      let [.withAssump "Owner" _ [.fresh binder [.atom "owned" [.loc left, .loc right]]]] := outer.body
        | throw "opening layout lost the nested source premise"
      let [.atom "owned" [.loc requestedOwner, .loc requestedName]] := inner.body
        | throw "the inner opening lost its written judgment"
      unless binder = inner.binder ∧ requestedOwner = left ∧ requestedName = right ∧
          requestedOwner = outer.binder ∧ requestedName = outer.binder ∧
          (0, [frontier + 1, frontier]) ∈ useSites do
        throw "the visited inner opening does not refer back to its own body and owner"
      let nativeOwner := first.slots.toList.foldr max 0 + 1
      let some withSupport := readFromSupport layout [(19, nativeOwner)] wide.events
        | throw "an unrelated caller name prevented a fresh opening"
      unless [21, 20] ∈ withSupport.uses.map (fun use => use.names.map Prod.fst) do
        throw "the logical opening failed to rise above the caller's support"
    if label = "GuardDistinct" then
      unless (0, [frontier + 1, frontier]) ∈ useSites ∧ (1, [frontier + 1, frontier]) ∈ useSites do
        throw "the guard and call did not use the same two openings"
      let some outer := first.slots[0]? | throw "missing the enclosing name"
      let splitGroup := wide.events.map fun
        | .use u => if u.leaf = 1 then .use {u with bindings := [(1, outer), (0, outer)]} else .use u
        | other => other
      unless (readTrace layout frontier [] splitGroup).isNone do
        throw "a sibling leaf was allowed to rebind the shared fresh name"
      let firstEntry := layout.allocations + 1
      let later := wide.events.drop firstEntry
      unless later.any (fun | .acquire _ => true | _ => false) do
        throw "the fixture did not observe a rule waking again"
      let moved := later.map fun
        | .acquire a => .acquire {a with word := a.word + 1000}
        | other => other
      unless (readTrace layout frontier [] ((wide.events.take firstEntry) ++ moved)).isNone do
        throw "a re-entered rule replaced a previously acquired name"
      let noWakeEntry := wide.events.take 1 ++ (wide.events.drop 1).filter fun
        | .enter _ => false
        | _ => true
      unless (readTrace layout frontier [] noWakeEntry).isNone do
        throw "an acquisition was accepted without a new clause entry"
      let foreign := AuthoredOpeningReceipts.Event.enter "aliased-guard" :: wide.events.drop 1
      unless (readTrace layout frontier [] foreign).isNone do
        throw "a trace from a different source clause was accepted"
      unless (readFromSupport layout [(19, outer)] wide.events).isNone do
        throw "a fresh word collided with one already in scope"
    if label = "Siblings" then
      unless (1, [frontier]) ∈ useSites ∧ (2, [frontier + 1]) ∈ useSites ∧ (3, []) ∈ useSites do
        throw "a sibling or the trailing test inherited an unrelated opening"
      let some outer := first.slots[0]? | throw "missing the first sibling name"
      let wrongScope := wide.events.map fun
        | .use u => if u.leaf = 3 then .use {u with bindings := [(0, outer)]} else .use u
        | other => other
      unless (readTrace layout frontier [] wrongScope).isNone do
        throw "the reader admitted a leaked name at the trailing test"
    if label = "Abstracted" then
      let prepared : List Nat := (first.uses.filter (·.leaf == 0)).map (·.prepared)
      unless prepared.contains 0 && prepared.contains 1 do
        throw "the reply and its closing operation lost their prepared positions"

private def twoOwners : List TCalcSpec.Term := [.name 0, .name 1]

open RuleFileReader TCalcSpec.HigherOrder in
example :
    let solution : HOSolution := updLoc (fun _ => none) 0 (.lam (.bvar 0))
    let applied : TCalcSpec.Term := .app "@apply" [.loc 0, .name 4]
    writtenEqual (fun _ => false) solution applied (.name 4) = true ∧
      writtenEqual (· == 0) solution applied (.name 4) = false ∧
      writtenEqual (fun _ => false) solution (.bvar 0) (.bvar 0) = false := by decide

open TCalcSpec.Sets ScopedTableKeys in
example : (mapNames (Equiv.swap 0 1) (setTerm (setC twoOwners))).beq (setTerm twoOwners) = false := by decide

open TCalcSpec.Sets ScopedTableKeys in
example : (setTerm (setC (twoOwners.map (mapNames (Equiv.swap 0 1))))).beq (setTerm twoOwners) = true := by decide

open TCalcSpec.HigherOrder AuthoredNameTransport in
example :
    let input := TCalcSpec.Term.lam (.app "@apply" [.loc 0, .bvar 0])
    let solution := RuleFileReader.updLoc (fun _ => none) 0 (.lam (.app "Ports" [.bvar 0, .name 1]))
    (hoSW (renameSolution (Equiv.swap 1 4) solution) 0 input).beq
      (.lam (.app "Ports" [.bvar 0, .name 4])) = true := by decide

open TCalcSpec.HigherOrder ScopedTableKeys in
example : hoNoSolution 12
    (mapNames (Equiv.swap 0 1) (.app "Owner" [.name 0, .loc 7]))
    (mapNames (Equiv.swap 0 1) (.app "Owner" [.name 1, .name 0])) [] = true := by decide

open TCalcSpec.HigherOrder ScopedTableKeys in
example : hoNoSolution 12
    (mapNames (Equiv.swap 0 1) (.app "Owner" [.name 0, .loc 7]))
    (mapNames (Equiv.swap 0 1) (.app "Owner" [.name 0, .name 1])) [] = false := by decide

open TCalcSpec.HigherOrder in
example :
    let application := TCalcSpec.Term.app "@apply" [.loc 0, .bvar 1]
    let repeated := TCalcSpec.Term.lam (.lam (.app "pair" [application, application]))
    let different := TCalcSpec.Term.lam (.lam (.app "pair" [.bvar 1, .bvar 0]))
    hoNoSolution hoNoSolutionFuel repeated different [] = false ∧
      hoPatRefutesQ repeated different [] = true := by decide

open TCalcSpec.HigherOrder ScopedTableKeys PatternNameTransport in
example :
    let nameSwap := Equiv.swap 1 4
    let levels : HOScope := ⟨fun _ => 0, fun name => if name = 1 then 1 else 0⟩
    let query := mapNames nameSwap (.app "@apply" [.loc 0, .name 1])
    let candidate := mapNames nameSwap (.app "Box" [.name 1])
    hoPatChoice (renameScope nameSwap levels) 0 query candidate = some (.vLocal 0, .lam (.app "Box" [.bvar 0])) ∧
      hoPatChoice levels 0 query candidate = none := ⟨rfl, rfl⟩

open TCalcSpec.HigherOrder ScopedTableKeys PatternNameTransport in
example :
    let application := TCalcSpec.Term.app "@apply" [.loc 0, .bvar 0]
    let repeated := TCalcSpec.Term.lam (.app "pair" [application, application])
    let apart := TCalcSpec.Term.lam (.app "pair" [.name 0, .name 1])
    hoNoSolution hoNoSolutionFuel repeated apart [] = false ∧
      hoPatRefutesQ (mapNames (Equiv.swap 0 1) repeated) (mapNames (Equiv.swap 0 1) apart) [] = true := by decide

private structure WrittenGuard where
  rule : RuleFileReader.PaperRule
  outer : Nat
  inner : Nat
  left : TCalcSpec.Term
  right : TCalcSpec.Term

private def readGuard (paper : AuthoredPaper.Paper) (position : Nat) (label : String) : Except String WrittenGuard := do
  let some rule := paper.clause position | throw "missing authored scoped guard"
  let [.app "answer" [.app head [], .app "Yes" []]] := rule.concls | throw "unexpected guarded conclusion"
  let [.fresh outer [.fresh inner [.withAssump "Owner" [.loc assumedKey, .loc assumedReply]
    [.neq left right, .atom "owned" [.loc input, .loc output]]]]] := rule.prems
    | throw "expected a disequation in the double opening"
  unless head = label ∧ outer ≠ inner ∧ assumedKey = outer ∧ assumedReply = outer ∧ input = outer ∧ output = outer do
    throw "a guarded clause changed which binder owns the call"
  return ⟨rule, outer, inner, left, right⟩

open TCalcSpec.HigherOrder RuleFileReader in
private def writeGuard (guard : WrittenGuard) (opening : Opening) : TCalcSpec.Term × TCalcSpec.Term :=
  let outer := updLoc (fun _ => none) guard.outer (freshAtom opening.outer)
  let τ := hoMaskWilds guard.rule.isWild (updLoc outer guard.inner (freshAtom opening.inner))
  (hoSW τ 0 guard.left, hoSW τ 0 guard.right)

open ScopedTableKeys (mapNames) in
open TCalcSpec.HigherOrder (hoDiffers hoHasUnknown) in
private def checkGuardTransport (paper : AuthoredPaper.Paper) (wide sliced : Opening) : Except String Unit := do
  let distinct ← readGuard paper 5 "GuardDistinct"
  let aliased ← readGuard paper 6 "GuardAlias"
  let move := (Equiv.swap wide.outer sliced.outer).trans (Equiv.swap wide.inner sliced.inner)
  for (guard, expected) in [(distinct, true), (aliased, false)] do
    let (a, b) := writeGuard guard wide
    let (c, d) := writeGuard guard sliced
    unless !hoHasUnknown a && !hoHasUnknown b && (mapNames move a).beq c && (mapNames move b).beq d do
      throw "the written ground guard did not follow its lexical owners"
    unless hoDiffers 0 RuleFileReader.plainHOState [] a b = expected ∧
        hoDiffers 0 RuleFileReader.plainHOState [] c d = expected do
      throw "the native guard verdict disagrees with the paper check"

private def readOpening : TCalcSpec.Term → Except String Opening
  | .app "scoped" [.app label [], .app slice [], .app "binders" [inside, outside],
      .app "request" [mode, input, .app "assume" [family, relation, subject, result]],
      .app "replies" replies] => do
      let inner ← asNat inside
      let outer ← asNat outside
      let assumption ← (·, ·, ·, ·) <$> asNat family <*> asNat relation <*> asName subject <*> asName result
      let request : ProductiveScopedCalls.Request :=
        ⟨[inner, outer], [assumption], ← asNat mode, ← asName input⟩
      let values ← replies.mapM asName
      let expected := if label = "Inner" then [] else [true]
      unless inner ≠ outer ∧ (values.map (·.beq (.name outer))) = expected do
        throw "the live child reply does not preserve the assumption's owner"
      return ⟨label, slice, inner, outer, request, values⟩
  | _ => .error "malformed scoped call journal"

open ScopedTableKeys (closeRequest openReply storeReply checkSnapshot) in
private def checkKeyTransport (paper : AuthoredPaper.Paper) (openings : List Opening) : Except String Unit := do
  let [sameWide, sameSliced, otherWide, otherSliced, innerWide, innerSliced, guardWide, guardSliced] := openings
    | throw "expected four child calls in both schedules"
  unless openings.map (fun q => (q.label, q.schedule)) =
      ["Same", "Other", "Inner", "GuardDistinct"].flatMap (fun label => [(label, "wide"), (label, "sliced")]) do
    throw "missing native child opening"
  unless (openings.flatMap (fun opening => opening.request.opened)).Nodup do
    throw "fixture reused an actual owner between separate openings"
  checkGuardTransport paper guardWide guardSliced
  let some canonical := closeRequest 0 sameWide.request | throw "could not close the first child request"
  for opening in [sameSliced, otherWide, otherSliced, guardWide, guardSliced] do
    unless closeRequest 0 opening.request = some canonical do
      throw "equal lexical owners must give the same keyed request"
  let some different := closeRequest 0 innerWide.request | throw "could not close the sibling request"
  unless different ≠ canonical ∧ closeRequest 0 innerSliced.request = some different do
    throw "a different lexical owner must give a different key in both schedules"
  let [reply] := sameWide.replies | throw "expected the actual child reply"
  let some stored := storeReply canonical sameWide.request reply | throw "could not store the child reply"
  let retained : CallTableReplay.Snapshot ScopedTableKeys.Key TCalcSpec.Term :=
    ⟨[canonical, different], [(canonical, stored)]⟩
  let some table := checkSnapshot 0 retained | throw "could not admit the retained snapshot"
  for opening in [sameWide, sameSliced, otherWide, otherSliced, guardWide, guardSliced] do
    unless table.contains opening.request do throw "the shared demand disappeared"
    let [opened] := table.read opening.request | throw "could not open a shared reply"
    unless opened.beq (.name opening.outer) && !opened.beq (.name opening.inner) do
      throw "stored reply opened at the wrong lexical owner"
  unless table.contains innerSliced.request && (table.read innerSliced.request).isEmpty do
    throw "the sibling demand must retain its empty reply list"
  unless (openReply canonical innerWide.request stored).isNone do
    throw "a stored reply escaped into the sibling key"
  unless (openReply canonical otherSliced.request (.name 2)).isNone do
    throw "a stored reply named an owner outside the opened scope"
  unless (checkSnapshot 0 {retained with publications := [(canonical, .name 2)]}).isNone do
    throw "a malformed stored reply was mistaken for a complete miss"
  unless (checkSnapshot 0 {retained with requests := [different]}).isNone do
    throw "a publication appeared without its demand"
  unless (closeRequest 0 {otherSliced.request with opened := [otherSliced.outer, otherSliced.outer]}).isNone do
    throw "an aliased scope was admitted"
  unless (closeRequest 0 {otherSliced.request with opened := [otherSliced.inner]}).isNone do
    throw "a hidden local name occurred in an admitted request"
  let some withAmbient := closeRequest 3 sameWide.request | throw "could not close under ambient names"
  unless withAmbient ≠ canonical ∧ (closeRequest (sameWide.outer + 1) sameWide.request).isNone do
    throw "an opened name was conflated with an ambient name"
  let packaged := TCalcSpec.Term.lam (.app "Ports" [.bvar 0, .name 2, .name sameWide.outer, .name sameWide.inner])
  let some closed := storeReply withAmbient sameWide.request packaged | throw "could not store the reply's abstraction"
  let some opened := openReply withAmbient otherSliced.request closed | throw "could not reopen the abstraction"
  unless opened.beq (.lam (.app "Ports" [.bvar 0, .name 2, .name otherSliced.outer, .name otherSliced.inner])) do
    throw "reopening changed an ambient name or a de Bruijn index"
  unless (storeReply withAmbient sameWide.request (.lam (.bvar 1))).isNone do
    throw "an out-of-scope de Bruijn index was admitted"

def main (args : List String) : IO Unit := do
  let [source, journal] := args | throw (IO.userError "expected an authored fixture and a native opening journal")
  let installed ← IO.ofExcept (AuthoredPortCoverage.install (← IO.FS.readFile source))
  let paper := installed.val
  IO.ofExcept (checkSource paper)
  IO.ofExcept checkPortRefusals
  let .ok forms := TCalcSpec.Text.readFile (← IO.FS.readFile journal)
    | throw (IO.userError "invalid opening journal")
  let journal ← IO.ofExcept (forms.mapM fun form => match form with
    | .form term => .ok term
    | _ => .error "unexpected opening journal item")
  let (openingTraces, remainder) := journal.partition (fun
    | .app "opening-trace" _ => true
    | _ => false)
  let (scopes, observations) := remainder.partition (fun
    | .app "scoped" _ => true
    | _ => false)
  let observed : List (String × String × Int × Int) ← IO.ofExcept (observations.mapM fun form => match form with
    | .app "observation" [.app label [], .app slice [], .code replies, .code work] =>
        .ok (label, slice, replies, work)
    | _ => .error "unexpected opening observation")
  let expectations := [("Same", (view.read (.inl true)).length), ("Other", (view.read (.inl false)).length),
    ("Escape", 0), ("Abstracted", 1), ("Inner", 0), ("GuardDistinct", 1), ("GuardAlias", 0),
    ("Nonempty", 0), ("Cleared", 1), ("Siblings", 1)]
  unless observed.map (fun (label, slice, replies, _) => (label, slice, replies)) =
      expectations.flatMap (fun (label, count) => [(label, "wide", Int.ofNat count), (label, "sliced", Int.ofNat count)]) do
    throw (IO.userError "the native closure disagrees with the scoped answer table")
  for (label, _) in expectations do
    let [wide, sliced] := (observed.filter (fun item => item.1 = label)).map (fun (_, _, _, work) => work)
      | throw (IO.userError "missing fresh return cost")
    unless wide = sliced do throw (IO.userError "fresh return changed charged work at a cut")
  IO.println "Checked both native schedules against the scoped answer table. Different owners and escaping names were refused, and explicit abstraction returned a closed term."
  IO.ofExcept (scopes.mapM readOpening >>= checkKeyTransport paper)
  IO.println "Closed eight actual child requests. Shared replies reopened in each caller, and the sibling key and out-of-scope replies were refused."
  IO.println "The written ground guards agreed after native name transport in both schedules. Empty tested the prepared context after with and reset."
  IO.ofExcept (openingTraces.mapM readOpeningTrace >>= checkOpeningTraces paper)
  IO.println "Replayed the lexical fresh paths and ordered acquisitions from both schedules. Split groups, changed reacquisitions and leaked sibling names were refused."
  IO.println "Installed all authored inference ports. Nine malformed clauses were refused at their source labels."

#print axioms AuthoredPortCoverage.derivation_iff
#print axioms AuthoredPortCoverage.trace_opened_ports
#print axioms AuthoredNameTransport.renameEqualPremise
#print axioms ownerQuery_exact
#print axioms alias_is_refused
#print axioms raw_name_is_refused
