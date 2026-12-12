module

public import Mathlib.Data.List.Forall2
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedReturnReplay

/-!
# Grounding authored rules from returned premises

Observed replies propose bindings for the paper reader's local slots.
Substitution and a separate check against the written rule establish a
`PaperTheory` instance. Mode declarations translate that instance to
the judgment and scope ports used in a return receipt.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredGrounding

open TCalcSpec (Term)
open TCalcSpec.HigherOrder (HOSolution hoSW hoDiffers hoHasText hoIsNormal)
open TCalcSpec.Sets (members)
open TCalcSpec.Theory (ScopedInst ScopedPrem SDerivable SPremDerivable)
open RuleFileReader
open ScopedCalls (Judgment Request Rule)
open ScopedCallReceipts (Plan Production FreshChecks Receipt)
open ScopedReturnReplay (Slice Work)

structure Port where
  name : String
  inputs : Nat
  outputs : Nat

structure Family where
  name : String
  relation : Nat

structure Signature where
  ports : Array Port
  modeCount : Nat
  families : Array Family

def Signature.portIndex (sig : Signature) (name : String) : Option Nat :=
  sig.ports.findIdx? (·.name == name)

def Signature.familyIndex (sig : Signature) (name : String) : Option Nat :=
  sig.families.findIdx? (·.name == name)

def Signature.familyHead (sig : Signature) (name : String) : String :=
  ((do
    let index ← sig.familyIndex name
    let family ← sig.families[index]?
    return (← sig.ports[family.relation]?).name) : Option String).getD name

def Signature.decode (sig : Signature) : Term → Option Judgment
  | .app name args => do
    let relation ← sig.portIndex name
    let port ← sig.ports[relation]?
    if args.length != port.inputs + port.outputs then none else
      return (relation, .app "arguments" (args.take port.inputs), .app "arguments" (args.drop port.inputs))
  | _ => none

def Signature.encode (sig : Signature) : Judgment → Option Term
  | (relation, .app "arguments" inputs, .app "arguments" outputs) => do
    let port ← sig.ports[relation]?
    if inputs.length = port.inputs ∧ outputs.length = port.outputs then
      some (.app port.name (inputs ++ outputs))
    else none
  | _ => none

def Signature.decodeAssumption (sig : Signature) (family : String) (atom : Term) : Option (Nat × Judgment) := do
  let index ← sig.familyIndex family
  let expected ← sig.families[index]?
  let fact ← sig.decode atom
  if fact.1 != expected.relation then none else some (index, fact)

def Signature.decodePremise (sig : Signature) : ScopedPrem String Term → Option (ScopedPrem Nat Judgment)
  | .req atom => return .req (← sig.decode atom)
  | .withAssump family atom body => do
    let (index, fact) ← sig.decodeAssumption family atom
    return .withAssump index fact (← sig.decodePremise body)
  | .reset families body => return .reset (← families.mapM sig.familyIndex) (← sig.decodePremise body)
  | .empty families => return .empty (← families.mapM sig.familyIndex)
  | .all _ => none

def Signature.decodeInstance (sig : Signature) : ScopedInst String Term → Option Rule
  | ⟨prems, head⟩ => do
    let head ← sig.decode head
    return ⟨← prems.mapM sig.decodePremise, head⟩

/-- Read source premises at their declared judgment and family ports.
A fresh body's ports must agree at the names where the cofinite premise
is read. Finite exceptions introduce no premise or conclusion. -/
inductive Signature.ReadsPremise (sig : Signature) : ScopedPrem String Term → ScopedPrem Nat Judgment → Prop where
  | req {atom j} : sig.decode atom = some j → ReadsPremise sig (.req atom) (.req j)
  | withAssump {family atom index j source target} :
      sig.decodeAssumption family atom = some (index, j) → ReadsPremise sig source target →
      ReadsPremise sig (.withAssump family atom source) (.withAssump index j target)
  | reset {families indices source target} :
      families.mapM sig.familyIndex = some indices → ReadsPremise sig source target →
      ReadsPremise sig (.reset families source) (.reset indices target)
  | empty {families indices} :
      families.mapM sig.familyIndex = some indices → ReadsPremise sig (.empty families) (.empty indices)
  | all {source target} (excluded : List Nat) :
      (∀ name ∉ excluded, ReadsPremise sig (source name) (target name)) →
      ReadsPremise sig (.all source) (.all target)

def Signature.ReadsInstance (sig : Signature) (source : ScopedInst String Term) (target : Rule) : Prop :=
  sig.decode source.concl = some target.concl ∧ List.Forall₂ sig.ReadsPremise source.prems target.prems

private theorem Signature.decodePremise_reads (sig : Signature) : ∀ {source target},
    sig.decodePremise source = some target → sig.ReadsPremise source target
  | .req atom, _, h => by
      simp only [decodePremise] at h
      obtain ⟨j, decoded, accepted⟩ := Option.bind_eq_some_iff.mp h
      cases accepted
      exact .req decoded
  | .withAssump family atom body, _, h => by
      simp only [decodePremise] at h
      obtain ⟨⟨index, j⟩, existsAssumption, remainder⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨target, inside, accepted⟩ := Option.bind_eq_some_iff.mp remainder
      cases accepted
      exact .withAssump existsAssumption (sig.decodePremise_reads inside)
  | .reset families body, _, h => by
      simp only [decodePremise] at h
      obtain ⟨indices, decoded, remainder⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨target, inside, accepted⟩ := Option.bind_eq_some_iff.mp remainder
      cases accepted
      exact .reset decoded (sig.decodePremise_reads inside)
  | .empty families, _, h => by
      simp only [decodePremise] at h
      obtain ⟨indices, decoded, accepted⟩ := Option.bind_eq_some_iff.mp h
      cases accepted
      exact .empty decoded
  | .all _, _, h => by cases h

private theorem Signature.decodePremises_reads (sig : Signature) : ∀ {source target},
    source.mapM sig.decodePremise = some target → List.Forall₂ sig.ReadsPremise source target
  | [], _, h => by
      cases h
      exact .nil
  | first :: later, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨first', decoded, remainder⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨later', decodedLater, accepted⟩ := Option.bind_eq_some_iff.mp remainder
      cases accepted
      exact .cons (sig.decodePremise_reads decoded) (sig.decodePremises_reads decodedLater)

theorem Signature.decodeInstance_reads {sig : Signature} {source target}
    (h : sig.decodeInstance source = some target) : sig.ReadsInstance source target := by
  rcases source with ⟨prems, head⟩
  simp only [decodeInstance] at h
  obtain ⟨j, headRead, remainder⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, premsRead, accepted⟩ := Option.bind_eq_some_iff.mp remainder
  cases accepted
  exact ⟨headRead, sig.decodePremises_reads premsRead⟩

/-- The palette capture can contain only closed terms. Closed abstractions
are data here as well, even when a particular native observer cannot print them. -/
def closedValue (value : Term) : Bool :=
  locallyClosed 0 value && noMeta value && (namesOf value).isEmpty &&
    hoIsNormal value && !hoHasText value

abbrev Bindings := List (Nat × Term)

def substitution (values : Bindings) : HOSolution
  | .vLocal i => values.lookup i
  | _ => none

mutual

/-- A proposal is a one-sided match. The full rule will be written with
HO substitution and checked against the observed requests and replies. -/
def constrain : Term → Term → Bindings → Option Bindings
  | .loc i, value, values =>
    match values.lookup i with
    | none => if closedValue value then some ((i, value) :: values) else none
    | some expected => if expected = value then some values else none
  | .app head patterns, .app name children, values =>
    if head = name then constrainList patterns children values else none
  | .lam pattern, .lam body, values => constrain pattern body values
  | expected, value, values => if expected = value then some values else none

def constrainList : List Term → List Term → Bindings → Option Bindings
  | [], [], values => some values
  | pattern :: rest, value :: more, values => do
    constrainList rest more (← constrain pattern value values)
  | _, _, _ => none

end

/-- Locals bound by an `each` or an opening have empty names in the paper
reader and are overwritten at the binder. Bare wildcard slots hidden by
checks likewise need no captured value. -/
def checkedSolution (rule : PaperRule) (values : Bindings) :
    Option {τ : HOSolution // solWf rule.nlocals 0 τ} :=
  let complete := rule.localNames.zipIdx.foldl (fun found (name, i) =>
    if (name.isEmpty || rule.isWild i) && (found.lookup i).isNone then (i, .app "()" []) :: found else found) values
  let τ := substitution complete
  if good : (List.range rule.nlocals).all (fun i => (τ (.vLocal i)).any closedValue) then
    some ⟨τ, by
      intro i within
      have checked := List.all_eq_true.mp good i (List.mem_range.mpr within)
      cases h : τ (.vLocal i) with
      | none => simp [h] at checked
      | some value =>
        simp only [h, Option.any_some, closedValue, Bool.and_eq_true, List.isEmpty_iff] at checked
        obtain ⟨⟨⟨⟨scope, closed⟩, noNames⟩, normal⟩, noText⟩ := checked
        exact ⟨value, rfl, scope, closed, namesBelow_zero_iff.mpr noNames, normal, by simpa using noText⟩⟩
  else none

inductive Observation where
  | reply (judgment : Judgment)
  | empty
  deriving DecidableEq

mutual

def propose (sig : Signature) : PaperPrem → Bindings → List Observation →
    Option (Bindings × List Observation)
  | .atom name args, values, .reply value :: rest =>
    return (← constrain (.app name args) (← sig.encode value) values, rest)
  | .atom .., _, _ => none
  | .withAssump _ _ body, values, seen | .reset _ body, values, seen => proposeList sig body values seen
  | .empty _, values, .empty :: rest => some (values, rest)
  | .empty _, _, _ => none
  | .each member carrier collection child, values, seen => do
    let children ← members carrier (hoSW (substitution values) 0 collection)
    let rest ← children.foldlM (fun earlier item => do
      let (_, rest) ← propose sig child ((member, item) :: values) earlier
      return rest) seen
    return (values, rest)
  | .equal .., values, seen | .neq .., values, seen => some (values, seen)
  | .absent _, _, _ | .fresh .., _, _ => none

def proposeList (sig : Signature) : List PaperPrem → Bindings → List Observation →
    Option (Bindings × List Observation)
  | [], values, seen => some (values, seen)
  | premise :: later, values, seen => do
    let (values, rest) ← propose sig premise values seen
    proposeList sig later values rest

end

def collectMembers {store : Term → Prop} {famHead : String → String} {wild : Nat → Bool}
    {τ : HOSolution} {member : Nat} {body : PaperPrem}
    (visit : ∀ value, Option {ps // PremInst store famHead wild 0 (updLoc τ member value) body ps})
    (items : List Term) : Option {ps // EachPremInst store famHead wild 0 τ member body items ps} :=
  match items with
  | [] => some ⟨[], .nil⟩
  | first :: later => do
    let atFirst ← visit first
    let others ← collectMembers visit later
    return ⟨atFirst.val ++ others.val, .cons atFirst.property others.property⟩

theorem groundGroups {store : Term → Prop} {famHead : String → String} {wild : Nat → Bool}
    {τ : HOSolution} {source : List PaperPrem} {groups : List (List (ScopedPrem String Term))}
    (grounded : List.Forall₂ (PremInst store famHead wild 0 τ) source groups) :
    PremListInst store famHead wild 0 τ source groups.flatten := by
  induction grounded with
  | nil => exact .nil
  | cons first _ later => exact .cons first later

mutual

def instantiate (store : Term → Prop) (famHead : String → String) (wild : Nat → Bool)
    (τ : HOSolution) (p : PaperPrem) : Option {ps // PremInst store famHead wild 0 τ p ps} :=
  match p with
  | .atom head args => some ⟨[.req (.app head (args.map (hoSW τ 0)))], .atom⟩
  | .equal left right =>
    if h : writtenEqual wild τ left right = true then some ⟨[], .equal h⟩ else none
  | .neq left right =>
    if h : hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 left)
       (hoSW (hoMaskWilds wild τ) 0 right) = true then some ⟨[], .neq h⟩ else none
  | .absent _ | .fresh .. => none
  | .each member carrier collection body =>
    match observed : members carrier (hoSW τ 0 collection) with
    | none => none
    | some items => do
      let all ← collectMembers (fun item => instantiate store famHead wild (updLoc τ member item) body) items
      return ⟨all.val, .each observed all.property⟩
  | .withAssump family args body => do
    let inside ← instantiateGroups store famHead wild τ body
    return ⟨inside.val.flatten.map (.withAssump family (.app (famHead family) (args.map (hoSW τ 0)))),
      .withAssump (groundGroups inside.property)⟩
  | .reset families body => do
    let inside ← instantiateGroups store famHead wild τ body
    return ⟨inside.val.flatten.map (.reset families), .reset (groundGroups inside.property)⟩
  | .empty families => some ⟨[.empty families], .empty⟩

def instantiateGroups (store : Term → Prop) (famHead : String → String) (wild : Nat → Bool)
    (τ : HOSolution) (ps : List PaperPrem) : Option {gs // List.Forall₂ (PremInst store famHead wild 0 τ) ps gs} :=
  match ps with
  | [] => some ⟨[], .nil⟩
  | first :: rest => do
    let atFirst ← instantiate store famHead wild τ first
    let later ← instantiateGroups store famHead wild τ rest
    return ⟨atFirst.val :: later.val, .cons atFirst.property later.property⟩

end

def obligationObservation : ScopedPrem Nat Judgment → List Observation
  | .req judgment => [.reply judgment]
  | .withAssump _ _ body | .reset _ body => obligationObservation body
  | .empty _ => [.empty]
  | .all _ => []

abbrev Clauses := Array (Option PaperRule)
abbrev Snapshot := List Term

structure ObservedPremise where
  position : Nat
  replies : List Observation

private theorem mapM_preserves_flatten {α β : Type} (f : α → Option β)
    {original : List (List α)} {translated : List (List β)}
    (accepted : original.mapM (List.mapM f) = some translated) :
    original.flatten.mapM f = some translated.flatten := by
  induction original generalizing translated with
  | nil =>
    change some [] = some translated at accepted
    cases accepted
    rfl
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨first', selected, remained⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨later', later, exactList⟩ := Option.bind_eq_some_iff.mp remained
    cases exactList
    simp [List.mapM_append, selected, ih later]

private theorem read_in_order {α : Type} (groups : List α) (fallback : α) :
    (List.range groups.length).map (fun i => (groups[i]?).getD fallback) = groups := by
  apply List.ext_getElem
  · simp
  · intro index _ inBounds
    simp [List.getElem?_eq_getElem inBounds]

theorem flattened_permutation {α : Type} {groups : List (List α)} {positions : List Nat}
    (order : positions.Perm (List.range groups.length)) :
    ((positions.map fun i => (groups[i]?).getD []).flatten).Perm groups.flatten := by
  have arranged := order.map (fun i => (groups[i]?).getD [])
  rw [read_in_order] at arranged
  exact arranged.flatten

structure Instance (sig : Signature) (snapshot : Snapshot) (source : PaperRule) where
  rule : Rule
  origin : ∃ grounded canonical, InferInst (· ∈ snapshot) sig.familyHead source grounded ∧
    sig.decodeInstance grounded = some canonical ∧ rule.concl = canonical.concl ∧
    rule.prems.Perm canonical.prems

def checkInstance (sig : Signature) (snapshot : Snapshot) (source : PaperRule)
    (claim : Judgment) (seen : List ObservedPremise) : Option (Instance sig snapshot source) := do
  if infer : source.kind = .infer then
    match headForm : source.concls with
    | [head] => do
      let initial ← constrain head (← sig.encode claim) []
      let values ← seen.foldlM (fun before entry => do
        let premise ← source.prems[entry.position]?
        let (after, rest) ← propose sig premise before entry.replies
        if rest.isEmpty then some after else none) initial
      let solution ← checkedSolution source values
      let groups ← instantiateGroups (· ∈ snapshot) sig.familyHead source.isWild solution.val source.prems
      let groundedHead := hoSW solution.val 0 head
      let instance_ : ScopedInst String Term := ⟨groups.val.flatten, groundedHead⟩
      match projectedHead : sig.decode groundedHead, projectedGroups : groups.val.mapM (List.mapM sig.decodePremise) with
      | some conclusion, some written =>
        let positions := seen.map ObservedPremise.position
        if order : positions.Perm (List.range written.length) then
          let scheduled := positions.map (fun i => (written[i]?).getD [])
          if conclusion = claim ∧ scheduled.map (·.flatMap obligationObservation) = seen.map (·.replies) then
            some ⟨⟨scheduled.flatten, conclusion⟩, instance_, ⟨written.flatten, conclusion⟩,
              ⟨head, solution.val, 0, infer, headForm, solution.property, groundGroups groups.property, rfl⟩,
              by simp [Signature.decodeInstance, instance_, projectedHead, mapM_preserves_flatten _ projectedGroups],
              rfl, flattened_permutation order⟩
          else none
        else none
      | _, _ => none
    | _ => none
  else none

inductive Origin where
  | clause (index : Nat)
  | host

structure Witness where
  origin : Origin
  observed : List ObservedPremise

/-- Rule occurrences are decoded instances of the shared paper theory.
The numeric ports select representations of source judgments and families. -/
def rules (sig : Signature) (clauses : Clauses) (snapshot : Snapshot) (rule : Rule) : Prop :=
  ∃ source, PaperTheory (· ∈ snapshot) sig.familyHead (clauses.toList.filterMap id) source ∧
    sig.ReadsInstance source rule

def plan (sig : Signature) (clauses : Clauses) (snapshot : Snapshot) (witnesses : Array Witness) : Plan :=
  fun index (_, relation, input) output => do
    let witness ← witnesses[index]?
    let claim : Judgment := (relation, input, output)
    match witness.origin with
    | .clause index => do
      let some source ← clauses[index]? | none
      let instance_ ← checkInstance sig snapshot source claim witness.observed
      return (⟨instance_.rule, [], []⟩ : Production)
    | .host => do
      if !witness.observed.isEmpty then none else
        let actual ← snapshot.find? (fun fact => sig.decode fact == some claim)
        return ⟨← sig.decodeInstance ⟨[], actual⟩, [], []⟩

theorem plan_sound (sig : Signature) (clauses : Clauses) (snapshot : Snapshot) (witnesses : Array Witness)
    {rule : Rule} (accepted : ScopedCallReceipts.rules (plan sig clauses snapshot witnesses) rule) :
    ∃ canonical, rules sig clauses snapshot canonical ∧ rule.concl = canonical.concl ∧
      rule.prems.Perm canonical.prems := by
  obtain ⟨index, ⟨scope, relation, input⟩, output, production, found, rfl⟩ := accepted
  unfold plan at found
  obtain ⟨witness, _, picked⟩ := Option.bind_eq_some_iff.mp found
  cases origin : witness.origin with
  | clause index =>
    simp only [origin] at picked
    obtain ⟨source, selection, checked⟩ := Option.bind_eq_some_iff.mp picked
    cases source with
    | none => cases checked
    | some source =>
      obtain ⟨inst, _, produced⟩ := Option.bind_eq_some_iff.mp checked
      cases produced
      obtain ⟨grounded, canonical, authorized, exactTranslation, head, premises⟩ := inst.origin
      have member : some source ∈ clauses.toList := List.mem_of_getElem? (by simpa using selection)
      exact ⟨canonical,
        ⟨grounded, .inferRule (List.mem_filterMap.mpr ⟨some source, member, rfl⟩) authorized,
          Signature.decodeInstance_reads exactTranslation⟩,
        head, premises⟩
  | host =>
    simp only [origin] at picked
    split at picked
    · cases picked
    · obtain ⟨fact, available, projected⟩ := Option.bind_eq_some_iff.mp picked
      obtain ⟨grounded, translated, produced⟩ := Option.bind_eq_some_iff.mp projected
      cases produced
      exact ⟨grounded, ⟨⟨[], fact⟩, .storeFact (List.mem_of_find?_eq_some available),
        Signature.decodeInstance_reads translated⟩, rfl, .refl _⟩

section PremisePermutation

variable {R S : ScopedCalls.Rules}

private def RuleOrder (R S : ScopedCalls.Rules) : Prop :=
  ∀ rule, R rule → ∃ canonical, S canonical ∧
    rule.concl = canonical.concl ∧ rule.prems.Perm canonical.prems

mutual

/-- Scheduling changes the order in a positive proof receipt. Using the
written instance again preserves derivability. -/
private theorem restoreWritten (licensed : RuleOrder R S) {context : ScopedCalls.Context} {j : Judgment}
    (proof : SDerivable R context j) : SDerivable S context j :=
  match proof with
  | .assumption held => .assumption held
  | .rule (r := rule) applied prior => by
    obtain ⟨canonical, admitted, head, order⟩ := licensed rule applied
    rw [head]
    exact .rule admitted (fun p occurs => restorePremise licensed (prior p (order.mem_iff.mpr occurs)))

private theorem restorePremise (licensed : RuleOrder R S) {context : ScopedCalls.Context} {p : ScopedPrem Nat Judgment}
    (proof : SPremDerivable R context p) : SPremDerivable S context p :=
  match proof with
  | .req h => .req (restoreWritten licensed h)
  | .withAssump inside => .withAssump (restorePremise licensed inside)
  | .reset inside => .reset (restorePremise licensed inside)
  | .empty held => .empty held
  | .all excluded opened => .all excluded (fun i admissible => restorePremise licensed (opened i admissible))

end
end PremisePermutation

theorem check_sound {sig : Signature} {clauses : Clauses} {snapshot : Snapshot} {witnesses : Array Witness}
    (fresh : FreshChecks (plan sig clauses snapshot witnesses)) {previous : List Receipt} {charge : Work}
    {slices : List Slice} {request : Request} {value : Term} {paid : Nat}
    (checked : ScopedReturnReplay.check (plan sig clauses snapshot witnesses) fresh previous
      charge slices request value = some paid) :
    ScopedCalls.derives (rules sig clauses snapshot) request value :=
  restoreWritten (fun _ => plan_sound sig clauses snapshot witnesses)
    (ScopedReturnReplay.check_sound fresh checked)

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredGrounding
