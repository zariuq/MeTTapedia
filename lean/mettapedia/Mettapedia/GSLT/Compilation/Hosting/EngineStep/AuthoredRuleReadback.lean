module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper

/-!
# Source readback of authored paper call derivations

The numeric call representation retains the spelling of each source fact
through the signature. A proof at those ports reads back in its source
context. Assumptions, resets and empty tests follow their declared family
ports. Under a fresh premise, the two finite exception sets are combined.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredRuleReadback

open TCalcSpec (Term)
open TCalcSpec.Theory (ScopedPrem SDerivable SPremDerivable PremAgree resetFams)
open AuthoredGrounding (Signature Clauses Snapshot)
open RuleFileReader (PaperTheory)
open ScopedCalls (Judgment Context)

def ReadsContext (sig : Signature) (source : List (String × Term)) (target : Context) : Prop :=
  List.Forall₂ (fun a b => sig.decodeAssumption a.1 a.2 = some b) source target

private theorem indexedName {α : Type} (entries : Array α) (key : α → String) {left right : String} {i : Nat}
    (first : entries.findIdx? (fun entry => key entry == left) = some i)
    (second : entries.findIdx? (fun entry => key entry == right) = some i) : left = right := by
  obtain ⟨_, leftName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  obtain ⟨_, rightName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp second
  exact (beq_iff_eq.mp leftName).symm.trans (beq_iff_eq.mp rightName)

private theorem decodeParts (sig : Signature) {atom : Term} {j : Judgment}
    (read : sig.decode atom = some j) :
    ∃ name args port, atom = .app name args ∧ sig.portIndex name = some j.1 ∧
      sig.ports[j.1]? = some port ∧ j.2.1 = .app "arguments" (args.take port.inputs) ∧
      j.2.2 = .app "arguments" (args.drop port.inputs) := by
  cases atom with
  | app name args =>
      simp only [Signature.decode] at read
      obtain ⟨index, portName, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨port, portAt, projected⟩ := Option.bind_eq_some_iff.mp more
      split at projected
      · cases projected
      · cases projected
        exact ⟨name, args, port, rfl, portName, portAt, rfl, rfl⟩
  | _ => cases read

theorem decode_unique (sig : Signature) {a b : Term} {j : Judgment}
    (aRead : sig.decode a = some j) (bRead : sig.decode b = some j) : a = b := by
  obtain ⟨aName, aArgs, aPort, rfl, aAt, aSpec, aIn, aOut⟩ := decodeParts sig aRead
  obtain ⟨bName, bArgs, bPort, rfl, bAt, bSpec, bIn, bOut⟩ := decodeParts sig bRead
  have nameEq := indexedName sig.ports (·.name) aAt bAt
  have portEq := Option.some.inj (aSpec.symm.trans bSpec)
  subst bPort
  have takeEq := (Term.app.inj (aIn.symm.trans bIn)).2
  have dropEq := (Term.app.inj (aOut.symm.trans bOut)).2
  have argsEq : aArgs = bArgs := by
    calc
      aArgs = aArgs.take aPort.inputs ++ aArgs.drop aPort.inputs := (List.take_append_drop _ _).symm
      _ = bArgs.take aPort.inputs ++ bArgs.drop aPort.inputs := by rw [takeEq, dropEq]
      _ = bArgs := List.take_append_drop _ _
  rw [nameEq, argsEq]

private theorem assumptionParts {sig : Signature} {a : String × Term} {j : Nat × Judgment}
    (read : sig.decodeAssumption a.1 a.2 = some j) :
    sig.familyIndex a.1 = some j.1 ∧ sig.decode a.2 = some j.2 := by
  unfold Signature.decodeAssumption at read
  obtain ⟨_, named, more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, projected⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, fact, same⟩ := Option.bind_eq_some_iff.mp projected
  split at same
  · cases same
  · cases same
    exact ⟨named, fact⟩

private theorem readFamily_mem {sig : Signature} {family : String} {index : Nat}
    (read : sig.familyIndex family = some index) : ∀ {families : List String} {indices : List Nat},
    families.mapM sig.familyIndex = some indices → (family ∈ families ↔ index ∈ indices)
  | [], _, h => by cases h; simp
  | first :: later, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨next, firstRead, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, laterRead, accepted⟩ := Option.bind_eq_some_iff.mp more
      cases accepted
      have key : family = first ↔ index = next :=
        ⟨fun h => Option.some.inj (read.symm.trans (h ▸ firstRead)), fun h => by
          subst next
          exact indexedName sig.families (·.name) read firstRead⟩
      simp only [List.mem_cons, key, readFamily_mem read laterRead]

private theorem readsReset {sig : Signature} {families : List String} {indices : List Nat}
    (selection : families.mapM sig.familyIndex = some indices)
    {source target} (reads : ReadsContext sig source target) :
    ReadsContext sig (resetFams families source) (resetFams indices target) := by
  induction reads with
  | nil => exact .nil
  | @cons a b source target assumed _ ih =>
      have found := readFamily_mem (assumptionParts assumed).1 selection
      by_cases removed : a.1 ∈ families
      · simpa only [resetFams, List.filter_cons, removed, found.mp removed, decide_true, Bool.not_true,
          Bool.false_eq_true, ite_false] using ih
      · have kept : b.1 ∉ indices := fun present => removed (found.mpr present)
        have both : ReadsContext sig (a :: resetFams families source) (b :: resetFams indices target) :=
          .cons assumed ih
        simpa only [resetFams, List.filter_cons, removed, kept, decide_false, Bool.not_false,
          ite_true] using both

private theorem relatedLeft {α β : Type} {relation : α → β → Prop} {source target}
    (paired : List.Forall₂ relation source target) {a : α} (member : a ∈ source) :
    ∃ b ∈ target, relation a b := by
  induction paired with
  | nil => simp at member
  | @cons x y _ _ edge _ ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨y, List.mem_cons_self, edge⟩
      · obtain ⟨b, found, licensed⟩ := ih later
        exact ⟨b, List.mem_cons_of_mem _ found, licensed⟩

private theorem relatedRight {α β : Type} {relation : α → β → Prop} {source target}
    (paired : List.Forall₂ relation source target) {b : β} (member : b ∈ target) :
    ∃ a ∈ source, relation a b :=
  relatedLeft (List.Forall₂.flip (R := fun b a => relation a b) paired) member

/-- Port choice is determined by the source. Beneath `all`, two readbacks
agree outside the union of their finite exceptions. -/
theorem projections_agree {sig : Signature} {source : ScopedPrem String Term} {first second}
    (left : sig.ReadsPremise source first) (right : sig.ReadsPremise source second) : PremAgree first second := by
  induction left generalizing second with
  | req read =>
      cases right with
      | req other => exact Option.some.inj (read.symm.trans other)
  | withAssump read inside ih =>
      cases right with
      | withAssump other body =>
          have same := Option.some.inj (read.symm.trans other)
          exact ⟨congrArg Prod.fst same, congrArg Prod.snd same, ih body⟩
  | reset read inside ih =>
      cases right with
      | reset other body => exact ⟨Option.some.inj (read.symm.trans other), ih body⟩
  | empty read =>
      cases right with
      | empty other => exact Option.some.inj (read.symm.trans other)
  | all excluded inside ih =>
      cases right with
      | all extra other =>
          exact ⟨excluded ++ extra, fun n outside =>
            ih n (fun denied => outside (List.mem_append_left _ denied))
              (other n (fun denied => outside (List.mem_append_right _ denied)))⟩

theorem projections_derivable_iff {sig : Signature} {source : ScopedPrem String Term} {first second}
    (left : sig.ReadsPremise source first) (right : sig.ReadsPremise source second)
    (rules : ScopedCalls.Rules) (ctx : Context) :
    SPremDerivable rules ctx first ↔ SPremDerivable rules ctx second :=
  ⟨fun h => h.agree (projections_agree left right), fun h => h.agree (projections_agree right left)⟩

mutual

/-- A derivation at extracted judgment ports has a source conclusion and a
derivation in the written paper theory. -/
theorem judgment_readback (sig : Signature) (clauses : Clauses) (store : Snapshot)
    {source : List (String × Term)} {target : Context} {j : Judgment}
    (ctx : ReadsContext sig source target)
    (proof : SDerivable (AuthoredGrounding.rules sig clauses store) target j) :
    ∃ atom, sig.decode atom = some j ∧
      SDerivable (PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id)) source atom :=
  match proof with
  | .assumption member => by
      obtain ⟨a, owned, read⟩ := relatedRight ctx member
      exact ⟨a.2, (assumptionParts read).2, .assumption (by simpa using owned)⟩
  | .rule admitted children => by
      obtain ⟨instance_, sourceRule, head, premises⟩ := admitted
      refine ⟨instance_.concl, head, .rule sourceRule ?_⟩
      intro premise member
      obtain ⟨read, used, edge⟩ := relatedLeft premises member
      exact premise_readback sig clauses store ctx edge (children read used)

theorem premise_readback (sig : Signature) (clauses : Clauses) (store : Snapshot)
    {source : List (String × Term)} {target : Context} {a : ScopedPrem String Term} {b : ScopedPrem Nat Judgment}
    (ctx : ReadsContext sig source target) (read : sig.ReadsPremise a b)
    (proof : SPremDerivable (AuthoredGrounding.rules sig clauses store) target b) :
    SPremDerivable (PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id)) source a :=
  match proof with
  | .req holds => by
      cases read with
      | req decoded =>
          obtain ⟨_, same, sourceProof⟩ := judgment_readback sig clauses store ctx holds
          exact .req (decode_unique sig same decoded ▸ sourceProof)
  | .withAssump inside => by
      cases read with
      | withAssump assumption body =>
          exact .withAssump (premise_readback sig clauses store (.cons assumption ctx) body inside)
  | .reset inside => by
      cases read with
      | reset families body => exact .reset (premise_readback sig clauses store (readsReset families ctx) body inside)
  | .empty missing => by
      cases read with
      | empty selection =>
          refine .empty (fun a member inFamily => ?_)
          obtain ⟨b, known, edge⟩ := relatedLeft ctx member
          exact missing b known ((readFamily_mem (assumptionParts edge).1 selection).mp inFamily)
  | .all excluded opened => by
      cases read with
      | all readExcluded readOpened =>
          refine .all (excluded ++ readExcluded) (fun n fresh => ?_)
          exact premise_readback sig clauses store ctx
            (readOpened n (fun denied => fresh (List.mem_append_right _ denied)))
            (opened n (fun denied => fresh (List.mem_append_left _ denied)))

end

/-- A set-valued runtime context may reorder or deduplicate assumptions.
Read them at their authored positions after transporting their membership. -/
theorem judgment_readback_set (sig : Signature) (clauses : Clauses) (store : Snapshot)
    {source : List (String × Term)} {target represented : Context} {j : Judgment}
    (context : ReadsContext sig source represented)
    (same : ScopedCallReceipts.sameContext target represented = true)
    (proof : SDerivable (AuthoredGrounding.rules sig clauses store) target j) :
    ∃ atom, sig.decode atom = some j ∧
      SDerivable (PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id)) source atom := by
  obtain ⟨toAuthored, toRuntime⟩ := (ScopedCallReceipts.sameContext_iff target represented).mp same
  exact judgment_readback sig clauses store context (proof.congr toAuthored toRuntime)

/-- Coverage of the written rule occurrences by the installed signature. -/
def CoversSource (sig : Signature) (clauses : Clauses) (store : Snapshot) : Prop :=
  ∀ instance_, PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id) instance_ →
    ∃ target, sig.ReadsInstance instance_ target

mutual

theorem judgment_transfer (sig : Signature) (clauses : Clauses) (store : Snapshot)
    (covered : CoversSource sig clauses store) {source : List (String × Term)} {target : Context} {atom : Term}
    (ctx : ReadsContext sig source target)
    (proof : SDerivable (PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id)) source atom) :
    ∃ j, sig.decode atom = some j ∧ SDerivable (AuthoredGrounding.rules sig clauses store) target j :=
  match proof with
  | .assumption member => by
      obtain ⟨b, owned, read⟩ := relatedLeft ctx member
      exact ⟨b.2, (assumptionParts read).2, .assumption (by simpa using owned)⟩
  | .rule admitted children => by
      obtain ⟨instance_, head, premises⟩ := covered _ admitted
      refine ⟨instance_.concl, head, .rule ⟨_, admitted, head, premises⟩ ?_⟩
      intro premise member
      obtain ⟨read, used, edge⟩ := relatedRight premises member
      exact premise_transfer sig clauses store covered ctx edge (children read used)

theorem premise_transfer (sig : Signature) (clauses : Clauses) (store : Snapshot)
    (covered : CoversSource sig clauses store) {source : List (String × Term)} {target : Context}
    {a : ScopedPrem String Term} {b : ScopedPrem Nat Judgment}
    (ctx : ReadsContext sig source target) (read : sig.ReadsPremise a b)
    (proof : SPremDerivable (PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id)) source a) :
    SPremDerivable (AuthoredGrounding.rules sig clauses store) target b :=
  match proof with
  | .req holds => by
      cases read with
      | req decoded =>
          obtain ⟨_, same, nativeProof⟩ := judgment_transfer sig clauses store covered ctx holds
          exact .req (Option.some.inj (same.symm.trans decoded) ▸ nativeProof)
  | .withAssump inside => by
      cases read with
      | withAssump assumption body =>
          exact .withAssump (premise_transfer sig clauses store covered (.cons assumption ctx) body inside)
  | .reset inside => by
      cases read with
      | reset families body =>
          exact .reset (premise_transfer sig clauses store covered (readsReset families ctx) body inside)
  | .empty missing => by
      cases read with
      | empty selection =>
          refine .empty (fun b member inFamily => ?_)
          obtain ⟨a, known, edge⟩ := relatedRight ctx member
          exact missing a known ((readFamily_mem (assumptionParts edge).1 selection).mpr inFamily)
  | .all excluded opened => by
      cases read with
      | all readExcluded readOpened =>
          refine .all (excluded ++ readExcluded) (fun n fresh => ?_)
          exact premise_transfer sig clauses store covered ctx
            (readOpened n (fun denied => fresh (List.mem_append_right _ denied)))
            (opened n (fun denied => fresh (List.mem_append_left _ denied)))

end

/-- Coverage gives both directions of derivability at the declared ports. -/
theorem derivation_iff {sig : Signature} {clauses : Clauses} {store : Snapshot} {source target}
    {atom : Term} {j : Judgment}
    (covered : CoversSource sig clauses store) (context : ReadsContext sig source target)
    (decoded : sig.decode atom = some j) :
    SDerivable (AuthoredGrounding.rules sig clauses store) target j ↔
      SDerivable (PaperTheory (· ∈ store) sig.familyHead (clauses.toList.filterMap id)) source atom := by
  constructor
  · intro nativeProof
    obtain ⟨_, read, proof⟩ := judgment_readback sig clauses store context nativeProof
    exact decode_unique sig read decoded ▸ proof
  · intro sourceProof
    obtain ⟨_, read, proof⟩ := judgment_transfer sig clauses store covered context sourceProof
    exact Option.some.inj (read.symm.trans decoded) ▸ proof

open ScopedCallReceipts (FreshChecks Receipt) in
open ScopedReturnReplay (Slice Work) in
/-- A checked authored return can be read back as a derivation on the
original term and family names. -/
theorem checked_from_text {text : String} {paper : AuthoredPaper.Paper}
    (parsed : AuthoredPaper.read text = .ok paper) (capture : AuthoredPaper.Capture paper)
    {witnesses : Array AuthoredGrounding.Witness}
    (fresh : FreshChecks (AuthoredGrounding.plan paper.signature paper.clauses capture.facts witnesses))
    {previous : List Receipt} {charge : Work} {slices : List Slice} {request : ScopedCalls.Request}
    {sourceCtx : List (String × Term)} {value : Term} {paid : Nat}
    (context : ReadsContext paper.signature sourceCtx request.1)
    (checked : ScopedReturnReplay.check (AuthoredGrounding.plan paper.signature paper.clauses capture.facts witnesses)
      fresh previous charge slices request value = some paid) :
    ∃ atom, paper.signature.decode atom = some (request.2.1, request.2.2, value) ∧
      SDerivable (PaperTheory (· ∈ capture.facts) paper.signature.familyHead
        (paper.clauses.toList.filterMap id)) sourceCtx atom := by
  obtain ⟨loaded, readback, proof⟩ := AuthoredPaper.checked_from_text parsed capture fresh checked
  have same := Except.ok.inj (readback.symm.trans parsed)
  subst loaded
  exact judgment_readback paper.signature paper.clauses capture.facts context proof

#print axioms judgment_readback
#print axioms judgment_readback_set
#print axioms premise_readback
#print axioms projections_derivable_iff
#print axioms derivation_iff
#print axioms checked_from_text

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredRuleReadback
