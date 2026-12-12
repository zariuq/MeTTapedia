module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalTrans
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalTrans
import all Mathlib.Data.List.Sort
import all Init.Data.List.Sort.Impl

/-! # Ordinary Transform publication for REFL, MK_COMB, DEDUCT, and policy AXIOM

Extends the literal graph-port Transform correspondence of `HOLNativePhysical`
(`EQ_MP`) and `HOLNativePhysicalTrans` (`ASSUME`, resident `TRANS`) to the
remaining core non-binder rules:
  * `REFL` over a resident reflexive equality spine (`t = t`),
  * `AXIOM` over an immutable receiver-pinned grant row (`grantRow slot term`)
    and Boolean term check (exact unconditional two-way correspondence),
  * `MK_COMB` over resident applications (`l = fn arg`, `r = fn' arg'`) and
    resident equality (`l = r`),
  * `DEDUCT` (`deductAntisym`) over a resident equality (`p.concl = q.concl`),
    with mutual hypothesis discharge and grant-support union.

No rule writes `grantRow` facts; the receiver's grant vector stays read-only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalCore

open HOLNativeTermGraph
open HOLNativeInference (Parts Origin Primitive)
open HOLNativePhysical (EqualityMatch ports present ports_sound ports_complete)
open HOLNativePhysicalTrans (UniqueKeys stagePorts Staged staged_dest staged_closed
  staged_mkEq published_parts uniqueKeys_of_nodup)
abbrev PhysCanonical := HOLNativePhysicalTrans.Canonical
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Scoped.Physical (Store bag)
open IndexedOccurrences (label)

inductive InterfaceRow where
  | grantRow (slot term : Id)
  | namedRow (slot : Id) (row : NamedNode)
  deriving DecidableEq

abbrev CoreData := Sum HOLNativePhysical.Fact InterfaceRow

inductive Command where
  | beta (redex candidate : Id) (origin : Origin)
  | refl (term candidate : Id) (origin : Origin)
  | mkComb (first second leftApp rightApp candidate : Id) (origin : Origin)
  | deduct (first second candidate : Id) (origin : Origin)
  | «axiom» (slot : Id) (origin : Origin)
  | issued (pc : Id) (rule : Primitive) (parents : List Id) (origin : Origin)
  deriving DecidableEq

abbrev Fact := Sum CoreData Command

def isCoreData : CoreData → Bool
  | .inl f => HOLNativePhysical.isData f
  | .inr _ => true

def presentCore (g : Graph) (grants : Array Id) (issued : Id → Option Parts) : CoreData → Prop
  | .inl f => present g issued f
  | .inr (.grantRow slot term) => grants[slot]? = some term
  | .inr (.namedRow slot row) => g.named[slot]? = some row

def inputs (cmd : Command) (pc : Id) : List Fact :=
  [.inr cmd, .inl (.inl (.cursor pc))]

def clause (cmd : Command) (pc : Id) (reads : List CoreData) (issued : Parts)
    (rule : Primitive) (parents : List Id) (origin : Origin) : RuleInstance Fact :=
  ⟨inputs cmd pc, reads.map Sum.inl, [], [],
    [.inl (.inl (.cursor (pc + 1))), .inl (.inl (.theoremRow pc issued)),
     .inr (.issued pc rule parents origin)]⟩

abbrev Fires (s : Store Fact) (r : RuleInstance Fact) :=
  ∃ after : Store Fact,
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
      (GroundAtomEffects.action Fact) label r s after

structure Snapshot (g : Graph) (grants : Array Id) (issued : Id → Option Parts)
    (s : Store Fact) (cmd : Command) (pc : Nat) : Prop where
  consistent : (GroundAtomEffects.action Fact).Consistent s.equations
  ready : (↑(inputs cmd pc) : Multiset Fact) ≤ bag s
  inventory : ∀ f, isCoreData f →
    (Sum.inl f ∈ bag s - ↑(inputs cmd pc) ↔ presentCore g grants issued f)

theorem fires_iff {g grants issued s cmd pc} (state : Snapshot g grants issued s cmd pc)
    (reads : List CoreData) (out op ps origin) (data : ∀ f ∈ reads, isCoreData f) :
    Fires s (clause cmd pc reads out op ps origin) ↔
      ∀ f ∈ reads, presentCore g grants issued f := by
  let rule := clause cmd pc reads out op ps origin
  constructor
  · rintro ⟨after, pick, valid, rfl⟩ f m
    have haveReads := (GroundAtomEffects.admits_of_valid valid).reads
    exact (state.inventory f (data f m)).mp (haveReads (.inl f) (by simpa [clause] using m))
  · intro seen
    have admits : GroundAtomEffects.Admits rule (bag s) := by
      refine ⟨state.ready, ?_, by simp [rule, clause, SubstitutionAction.Models],
        by simp [rule, clause]⟩
      intro f m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp m
      exact (state.inventory k (data k hk)).mpr (seen k hk)
    obtain ⟨after, step, _⟩ := (GroundAtomEffects.step_exists_iff label s rule state.consistent
      IndexedOccurrences.supply (GroundAtomEffects.output rule (bag s))).mpr ⟨admits, rfl⟩
    exact ⟨after, step⟩

theorem effect {s after : Store Fact} {cmd pc reads out op ps origin}
    (fired : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
      (GroundAtomEffects.action Fact) label (clause cmd pc reads out op ps origin) s after) :
    bag after = bag s - ↑(inputs cmd pc) +
      ↑([Sum.inl (.inl (.cursor (pc + 1))), Sum.inl (.inl (.theoremRow pc out)),
         .inr (.issued pc op ps origin)] : List Fact) := by
  obtain ⟨_, valid, rfl⟩ := fired
  exact GroundAtomEffects.output_of_valid valid

private theorem resident_by {α β} [DecidableEq β] {key : α → β} {rows : Array α}
    (unique : UniqueKeys key rows) {i : Nat} {row : α} (atId : rows[i]? = some row)
    (new : α) (same : key row = key new) : internBy key rows new = (rows, i) := by
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp atId
  have found : rows.findIdx? (fun y => decide (key y = key new)) = some i := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨lt, by simp [eq, same], ?_⟩
    intro j h positive
    have jl : j < rows.size := Nat.lt_trans h lt
    have atJ : rows[j]? = some rows[j] := Array.getElem?_eq_getElem jl
    exact (Nat.ne_of_lt h) (unique j i _ _ atJ atId ((of_decide_eq_true positive).trans same.symm))
  simp [internBy, found]

private theorem stored_term {g : Graph} (canon : PhysCanonical g) {i row} (atId : g.terms[i]? = some row)
    (new : TermNode) (same : row.key = new.key) : putNode g new = (g, i) := by
  simp [putNode, resident_by canon.terms atId new same]

theorem data_stagePorts (ops : Builtins) (root l r : Id) (dk : TyKey) (w : EqualityMatch) :
    ∀ f ∈ (stagePorts ops root l r dk w).map Sum.inl, isCoreData f := by
  intro f hf
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
  simp [stagePorts, ports, isCoreData, HOLNativePhysical.isData] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem data_ports (ops : Builtins) (root l r : Id) (w : EqualityMatch) :
    ∀ f ∈ (ports ops root l r w).map Sum.inl, isCoreData f := by
  intro f hf
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
  simp [ports, isCoreData, HOLNativePhysical.isData] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem presentCore_stagePorts_iff {g grants issued root l r dk w} :
    (∀ f ∈ (stagePorts g.ops root l r dk w).map Sum.inl, presentCore g grants issued f) ↔
      ∀ d ∈ stagePorts g.ops root l r dk w, present g (fun _ => none) d := by
  constructor
  · intro h d hd
    have hd' := h (.inl d) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    simp only [stagePorts, ports, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [presentCore, present] using hd'
  · intro h f hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
    have hd' := h d hd
    simp only [stagePorts, ports, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [presentCore, present] using hd'

private theorem presentCore_ports_iff {g grants issued root l r w} :
    (∀ f ∈ (ports g.ops root l r w).map Sum.inl, presentCore g grants issued f) ↔
      ∀ d ∈ ports g.ops root l r w, present g issued d := by
  constructor
  · intro h d hd
    exact h (.inl d) (List.mem_map.mpr ⟨d, hd, rfl⟩)
  · intro h f hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
    exact h d hd

/-! ## 1. Resident REFL -/

def reflReads (ops : Builtins) (t c : Id) (dk : TyKey) (w : EqualityMatch) : List CoreData :=
  (stagePorts ops c t t dk w).map Sum.inl

def reflRule (ops : Builtins) (pc t c : Id) (origin : Origin) (dk : TyKey) (w : EqualityMatch) :
    RuleInstance Fact :=
  clause (.refl t c origin) pc (reflReads ops t c dk w) ⟨[], c, []⟩ (.refl t) [] origin

def ReflAllowed (g : Graph) (pc t c : Id) (origin : Origin) (s : Store Fact) : Prop :=
  ∃ dk w, Fires s (reflRule g.ops pc t c origin dk w)

theorem refl_iff {g grants issued s pc t c origin}
    (snapshot : Snapshot g grants issued s (.refl t c origin) pc) :
    ReflAllowed g pc t c origin s ↔ Staged g c t t := by
  constructor
  · rintro ⟨dk, w, step⟩
    have seen := (fires_iff snapshot _ _ _ _ _ (data_stagePorts g.ops c t t dk w)).mp step
    exact ⟨dk, w, presentCore_stagePorts_iff.mp seen⟩
  · rintro ⟨dk, w, staged⟩
    refine ⟨dk, w, (fires_iff snapshot _ _ _ _ _ (data_stagePorts g.ops c t t dk w)).mpr ?_⟩
    exact presentCore_stagePorts_iff.mpr staged

theorem refl_sound (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) (t c : Id) (origin : Origin) (s : Store Fact)
    (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.refl t c origin) n.proofs.size)
    (allowed : ReflAllowed n.graph n.proofs.size t c origin s) :
    HOLNativeInference.stepWith ops grants n ⟨.refl t, [], origin⟩ =
      some (HOLNativeInference.publish n n.graph ⟨[], c, []⟩ ⟨.refl t, [], origin⟩) := by
  have staged := (refl_iff snapshot).mp allowed
  simp [HOLNativeInference.stepWith, HOLNativeInference.fireWith, staged_mkEq canon staged]

theorem refl_resident_iff (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {t c : Id} {origin : Origin} {s : Store Fact}
    (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.refl t c origin) n.proofs.size)
    (candidate : Staged n.graph c t t) :
    ReflAllowed n.graph n.proofs.size t c origin s ↔
      HOLNativeInference.stepWith ops grants n ⟨.refl t, [], origin⟩ =
        some (HOLNativeInference.publish n n.graph ⟨[], c, []⟩ ⟨.refl t, [], origin⟩) := by
  refine ⟨refl_sound ops grants n t c origin s canon snapshot, ?_⟩
  intro _
  exact (refl_iff snapshot).mpr candidate

theorem refl_published (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {t c : Id} {origin : Origin} {s : Store Fact}
    (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.refl t c origin) n.proofs.size)
    (allowed : ReflAllowed n.graph n.proofs.size t c origin s) :
    ∃ after, HOLNativeInference.stepWith ops grants n ⟨.refl t, [], origin⟩ = some after ∧
      HOLNativeInference.view after n.proofs.size = some ⟨[], c, []⟩ ∧
      ∃ node, after.proofs[n.proofs.size]? = some node ∧
        node.rule = .refl t ∧ node.parents = [] ∧ node.origin = origin := by
  have ran := refl_sound ops grants n t c origin s canon snapshot allowed
  have vp := published_parts n n.graph ⟨[], c, []⟩ ⟨.refl t, [], origin⟩
  have hcanon : HOLNativeInference.canonicalSet [] = [] := by
    simp [HOLNativeInference.canonicalSet]
  rw [hcanon] at vp
  exact ⟨_, ran, vp, (HOLNativeInference.step_publishes ops grants ran).2⟩

theorem refl_wrong_candidate {g grants issued s pc t c origin l' r'}
    (snapshot : Snapshot g grants issued s (.refl t c origin) pc)
    (actual : destEq? g c = some (l', r')) (wrong : (t, t) ≠ (l', r')) :
    ¬ ReflAllowed g pc t c origin s := by
  intro ok
  have staged := (refl_iff snapshot).mp ok
  exact wrong (Option.some.inj ((staged_dest staged).symm.trans actual))

theorem refl_open_refused {g grants issued s pc t c origin}
    (snapshot : Snapshot g grants issued s (.refl t c origin) pc)
    (notClosed : closedB g t = false) :
    ¬ ReflAllowed g pc t c origin s := by
  intro ok
  obtain ⟨_, w, rows⟩ := (refl_iff snapshot).mp ok
  have ht := rows (.term t ⟨w.leftKey, w.domain, 0⟩) (by simp [stagePorts, ports])
  simp [closedB, present] at notClosed ht
  simp [ht] at notClosed

/-! ## 2. Policy-Gated AXIOM (Unconditional Two-Way Correspondence) -/

def axiomReads (ops : Builtins) (slot t ty : Id) (key : TermKey) : List CoreData :=
  [.inr (.grantRow slot t),
   .inl (.term t ⟨key, ty, 0⟩),
   .inl (.typeRow ty (.op ops.boolOp []))]

def axiomRule (ops : Builtins) (pc slot t ty : Id) (key : TermKey) (origin : Origin) :
    RuleInstance Fact :=
  clause (.axiom slot origin) pc (axiomReads ops slot t ty key) ⟨[], t, [slot]⟩ (.axiom slot) [] origin

def AxiomAllowed (g : Graph) (pc slot t : Id) (origin : Origin) (s : Store Fact) : Prop :=
  ∃ ty key, Fires s (axiomRule g.ops pc slot t ty key origin)

private theorem data_axiomReads (ops : Builtins) (slot t ty : Id) (key : TermKey) :
    ∀ f ∈ axiomReads ops slot t ty key, isCoreData f := by
  intro f hf
  simp [axiomReads] at hf
  rcases hf with rfl | rfl | rfl <;> rfl

theorem axiom_iff {g grants issued s pc slot t origin}
    (snapshot : Snapshot g grants issued s (.axiom slot origin) pc) :
    AxiomAllowed g pc slot t origin s ↔
      grants[slot]? = some t ∧ HOLNativeInference.isBoolean g t = true := by
  constructor
  · rintro ⟨ty, key, step⟩
    have seen := (fires_iff snapshot _ _ _ _ _ (data_axiomReads g.ops slot t ty key)).mp step
    simp only [axiomReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      presentCore, present] at seen
    obtain ⟨hgrant, htm, hty⟩ := seen
    exact ⟨hgrant, by simp [HOLNativeInference.isBoolean, htm, hty]⟩
  · rintro ⟨hgrant, hbool⟩
    unfold HOLNativeInference.isBoolean at hbool
    split at hbool <;> try contradiction
    rename_i key ty nodeAt
    split at hbool <;> try contradiction
    rename_i sym typeAt
    change (sym == g.ops.boolOp) = true at hbool
    have same := beq_iff_eq.mp hbool
    subst sym
    refine ⟨ty, key, (fires_iff snapshot _ _ _ _ _ (data_axiomReads g.ops slot t ty key)).mpr ?_⟩
    simp [axiomReads, presentCore, present, hgrant, nodeAt, typeAt]

theorem axiom_issue_exact (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) (slot t : Id) (origin : Origin) (s : Store Fact)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.axiom slot origin) n.proofs.size) :
    AxiomAllowed n.graph n.proofs.size slot t origin s ↔
      grants[slot]? = some t ∧
        HOLNativeInference.stepWith ops grants n ⟨.axiom slot, [], origin⟩ =
          some (HOLNativeInference.publish n n.graph ⟨[], t, [slot]⟩ ⟨.axiom slot, [], origin⟩) := by
  rw [axiom_iff snapshot]
  cases hg : grants[slot]? with
  | none => simp [HOLNativeInference.stepWith, HOLNativeInference.fireWith, hg]
  | some v =>
    by_cases hv : v = t
    · subst hv
      cases hb : HOLNativeInference.isBoolean n.graph v <;>
        simp [HOLNativeInference.stepWith, HOLNativeInference.fireWith, hg, hb]
    · simp [hv]

theorem axiom_issue (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) (slot : Id) (origin : Origin) (s : Store Fact)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.axiom slot origin) n.proofs.size) :
    (∃ t, AxiomAllowed n.graph n.proofs.size slot t origin s) ↔
      (HOLNativeInference.stepWith ops grants n ⟨.axiom slot, [], origin⟩).isSome := by
  simp only [axiom_iff snapshot]
  cases hg : grants[slot]? with
  | none => simp [HOLNativeInference.stepWith, HOLNativeInference.fireWith, hg]
  | some v =>
    cases hb : HOLNativeInference.isBoolean n.graph v <;>
      simp [HOLNativeInference.stepWith, HOLNativeInference.fireWith, hg, hb]

theorem axiom_published (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {slot t : Id} {origin : Origin} {s : Store Fact}
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.axiom slot origin) n.proofs.size)
    (allowed : AxiomAllowed n.graph n.proofs.size slot t origin s) :
    ∃ after, HOLNativeInference.stepWith ops grants n ⟨.axiom slot, [], origin⟩ = some after ∧
      HOLNativeInference.view after n.proofs.size = some ⟨[], t, [slot]⟩ ∧
      ∃ node, after.proofs[n.proofs.size]? = some node ∧
        node.rule = .axiom slot ∧ node.parents = [] ∧ node.origin = origin := by
  have ran := ((axiom_issue_exact ops grants n slot t origin s snapshot).mp allowed).2
  have vp := published_parts n n.graph ⟨[], t, [slot]⟩ ⟨.axiom slot, [], origin⟩
  have h1 : HOLNativeInference.canonicalSet [] = [] := by
    simp [HOLNativeInference.canonicalSet]
  have h2 : HOLNativeInference.canonicalSet [slot] = [slot] := by
    simp [HOLNativeInference.canonicalSet]; rfl
  rw [h1, h2] at vp
  exact ⟨_, ran, vp, (HOLNativeInference.step_publishes ops grants ran).2⟩

/-! ## 3. Resident Application Staging & MK_COMB -/

structure AppMatch where
  fnKey : TermKey
  argKey : TermKey
  fnTy : Id
  domTy : Id
  codTy : Id
  deriving DecidableEq

def appStagePorts (ops : Builtins) (app fn arg : Id) (w : AppMatch) : List CoreData :=
  [.inl (.term app ⟨.app fn arg, w.codTy, 0⟩),
   .inl (.term fn ⟨w.fnKey, w.fnTy, 0⟩),
   .inl (.term arg ⟨w.argKey, w.domTy, 0⟩),
   .inl (.typeRow w.fnTy (.op ops.fnOp [w.domTy, w.codTy]))]

def StagedApp (g : Graph) (app fn arg : Id) : Prop :=
  ∃ w : AppMatch, ∀ f ∈ appStagePorts g.ops app fn arg w, presentCore g #[] (fun _ => none) f

private theorem data_appStagePorts (ops : Builtins) (app fn arg : Id) (w : AppMatch) :
    ∀ f ∈ appStagePorts ops app fn arg w, isCoreData f := by
  intro f hf
  simp [appStagePorts] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

private theorem presentCore_appStagePorts_iff {g grants issued app fn arg w} :
    (∀ f ∈ appStagePorts g.ops app fn arg w, presentCore g grants issued f) ↔
      ∀ f ∈ appStagePorts g.ops app fn arg w, presentCore g #[] (fun _ => none) f := by
  constructor <;> intro h f hf
  · have h' := h f hf
    simp [appStagePorts] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simpa [presentCore, present] using h'
  · have h' := h f hf
    simp [appStagePorts] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simpa [presentCore, present] using h'

theorem stagedApp_mkApp {g app fn arg} (canon : PhysCanonical g) (ok : StagedApp g app fn arg) :
    mkApp g fn arg = some (g, app) := by
  obtain ⟨w, rows⟩ := ok
  simp only [appStagePorts, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    presentCore, present] at rows
  obtain ⟨appAt, fnAt, argAt, tyAt⟩ := rows
  simp [mkApp, closedB, appCode, fnAt, argAt, tyAt,
    stored_term canon appAt ⟨.app fn arg, w.codTy, 0⟩ rfl]

structure MkCombMatch where
  fnL : Id
  fnR : Id
  argL : Id
  argR : Id
  fnSpine : EqualityMatch
  argSpine : EqualityMatch
  leftApp : AppMatch
  rightApp : AppMatch
  resultSpine : EqualityMatch
  codKey : TyKey

def mkCombReads (ops : Builtins) (i j l r c : Id) (p q : Parts) (w : MkCombMatch) : List CoreData :=
  [.inl (.theoremRow i p), .inl (.theoremRow j q)] ++
    ((ports ops p.conclusion w.fnL w.fnR w.fnSpine).map Sum.inl ++
    ((ports ops q.conclusion w.argL w.argR w.argSpine).map Sum.inl ++
    (appStagePorts ops l w.fnL w.argL w.leftApp ++
    (appStagePorts ops r w.fnR w.argR w.rightApp ++
     (stagePorts ops c l r w.codKey w.resultSpine).map Sum.inl))))

def mkCombRule (ops : Builtins) (pc i j l r c : Id) (origin : Origin) (p q : Parts)
    (w : MkCombMatch) : RuleInstance Fact :=
  clause (.mkComb i j l r c origin) pc (mkCombReads ops i j l r c p q w)
    (HOLNativePhysical.conclusion p q c) .mkComb [i, j] origin

def MkCombAllowed (g : Graph) (pc i j l r c : Id) (origin : Origin) (p q : Parts)
    (s : Store Fact) : Prop :=
  ∃ w, Fires s (mkCombRule g.ops pc i j l r c origin p q w)

private theorem data_mkCombReads (ops : Builtins) (i j l r c : Id) (p q : Parts)
    (w : MkCombMatch) : ∀ f ∈ mkCombReads ops i j l r c p q w, isCoreData f := by
  intro f hf
  simp only [mkCombReads, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with (rfl | rfl) | h1 | h2 | h3 | h4 | h5
  · rfl
  · rfl
  · exact data_ports ops p.conclusion w.fnL w.fnR w.fnSpine f h1
  · exact data_ports ops q.conclusion w.argL w.argR w.argSpine f h2
  · exact data_appStagePorts ops l w.fnL w.argL w.leftApp f h3
  · exact data_appStagePorts ops r w.fnR w.argR w.rightApp f h4
  · exact data_stagePorts ops c l r w.codKey w.resultSpine f h5

theorem mkComb_iff {g grants issued s pc i j l r c origin}
    (snapshot : Snapshot g grants issued s (.mkComb i j l r c origin) pc) (p q : Parts) :
    MkCombAllowed g pc i j l r c origin p q s ↔
      issued i = some p ∧ issued j = some q ∧
        ∃ fnL fnR argL argR,
          destEq? g p.conclusion = some (fnL, fnR) ∧
          destEq? g q.conclusion = some (argL, argR) ∧
          StagedApp g l fnL argL ∧ StagedApp g r fnR argR ∧ Staged g c l r := by
  constructor
  · rintro ⟨w, step⟩
    have seen := (fires_iff snapshot _ _ _ _ _ (data_mkCombReads g.ops i j l r c p q w)).mp step
    unfold mkCombReads at seen
    simp only [List.forall_mem_append] at seen
    obtain ⟨hthm, hfn, harg, happL, happR, hres⟩ := seen
    refine ⟨hthm (.inl (.theoremRow i p)) (by simp), hthm (.inl (.theoremRow j q)) (by simp),
      w.fnL, w.fnR, w.argL, w.argR,
      ports_sound g issued w.fnSpine (presentCore_ports_iff.mp hfn),
      ports_sound g issued w.argSpine (presentCore_ports_iff.mp harg),
      ⟨w.leftApp, presentCore_appStagePorts_iff.mp happL⟩,
      ⟨w.rightApp, presentCore_appStagePorts_iff.mp happR⟩,
      ⟨w.codKey, w.resultSpine, presentCore_stagePorts_iff.mp hres⟩⟩
  · rintro ⟨hi, hj, fnL, fnR, argL, argR, hfn, harg, ⟨al, hal⟩, ⟨ar, har⟩, ⟨dk, res, hres⟩⟩
    obtain ⟨wf, hwf⟩ := ports_complete g issued hfn
    obtain ⟨wa, hwa⟩ := ports_complete g issued harg
    let w : MkCombMatch := ⟨fnL, fnR, argL, argR, wf, wa, al, ar, res, dk⟩
    refine ⟨w, (fires_iff snapshot _ _ _ _ _ (data_mkCombReads g.ops i j l r c p q w)).mpr ?_⟩
    simp only [mkCombReads, List.forall_mem_append]
    refine ⟨?_, presentCore_ports_iff.mpr hwf, presentCore_ports_iff.mpr hwa,
      presentCore_appStagePorts_iff.mpr hal, presentCore_appStagePorts_iff.mpr har,
      presentCore_stagePorts_iff.mpr hres⟩
    simpa [presentCore, present] using And.intro hi hj

theorem mkComb_sound (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) (i j l r c : Id) (origin : Origin) (p q : Parts)
    (s : Store Fact) (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.mkComb i j l r c origin) n.proofs.size)
    (allowed : MkCombAllowed n.graph n.proofs.size i j l r c origin p q s) :
    HOLNativeInference.stepWith ops grants n ⟨.mkComb, [i, j], origin⟩ =
      some (HOLNativeInference.publish n n.graph (HOLNativeInference.binaryParts p q c)
        ⟨.mkComb, [i, j], origin⟩) := by
  obtain ⟨hi, hj, fnL, fnR, argL, argR, hfn, harg, hal, har, hres⟩ := (mkComb_iff snapshot p q).mp allowed
  simp [HOLNativeInference.stepWith, hi, hj, List.mapM_cons, HOLNativeInference.fireWith,
    hfn, harg, stagedApp_mkApp canon hal, stagedApp_mkApp canon har, staged_mkEq canon hres]

theorem mkComb_resident_iff (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {i j l r c origin p q s fnL fnR argL argR}
    (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.mkComb i j l r c origin) n.proofs.size)
    (first : HOLNativeInference.view n i = some p) (second : HOLNativeInference.view n j = some q)
    (fnEq : destEq? n.graph p.conclusion = some (fnL, fnR))
    (argEq : destEq? n.graph q.conclusion = some (argL, argR))
    (appL : StagedApp n.graph l fnL argL) (appR : StagedApp n.graph r fnR argR)
    (resEq : Staged n.graph c l r) :
    MkCombAllowed n.graph n.proofs.size i j l r c origin p q s ↔
      HOLNativeInference.stepWith ops grants n ⟨.mkComb, [i, j], origin⟩ =
        some (HOLNativeInference.publish n n.graph (HOLNativeInference.binaryParts p q c)
          ⟨.mkComb, [i, j], origin⟩) := by
  refine ⟨mkComb_sound ops grants n i j l r c origin p q s canon snapshot, ?_⟩
  intro _
  exact (mkComb_iff snapshot p q).mpr ⟨first, second, fnL, fnR, argL, argR, fnEq, argEq, appL, appR, resEq⟩

theorem mkComb_published (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {i j l r c origin p q s} (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.mkComb i j l r c origin) n.proofs.size)
    (allowed : MkCombAllowed n.graph n.proofs.size i j l r c origin p q s) :
    ∃ after, HOLNativeInference.stepWith ops grants n ⟨.mkComb, [i, j], origin⟩ = some after ∧
      HOLNativeInference.view after n.proofs.size = some (HOLNativePhysical.conclusion p q c) ∧
      ∃ node, after.proofs[n.proofs.size]? = some node ∧
        node.rule = .mkComb ∧ node.parents = [i, j] ∧ node.origin = origin := by
  have ran := mkComb_sound ops grants n i j l r c origin p q s canon snapshot allowed
  exact ⟨_, ran, published_parts .., (HOLNativeInference.step_publishes ops grants ran).2⟩

theorem mkComb_wrong_result {g grants issued s pc i j l r c origin p q l' r'}
    (snapshot : Snapshot g grants issued s (.mkComb i j l r c origin) pc)
    (actual : destEq? g c = some (l', r')) (wrong : (l, r) ≠ (l', r')) :
    ¬ MkCombAllowed g pc i j l r c origin p q s := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, staged⟩ := (mkComb_iff snapshot p q).mp ok
  exact wrong (Option.some.inj ((staged_dest staged).symm.trans actual))

/-! ## 4. Resident DEDUCT (deductAntisym) -/

def deductHyps (p q : Parts) : List Id :=
  p.hypotheses.filter (· != q.conclusion) ++ q.hypotheses.filter (· != p.conclusion)

def deductConclusion (p q : Parts) (c : Id) : Parts :=
  ⟨HOLNativeInference.canonicalSet (deductHyps p q), c,
   HOLNativeInference.canonicalSet (p.grants ++ q.grants)⟩

def deductReads (ops : Builtins) (i j c : Id) (p q : Parts) (dk : TyKey) (w : EqualityMatch) :
    List CoreData :=
  [.inl (.theoremRow i p), .inl (.theoremRow j q)] ++
    (stagePorts ops c p.conclusion q.conclusion dk w).map Sum.inl

def deductRule (ops : Builtins) (pc i j c : Id) (origin : Origin) (p q : Parts)
    (dk : TyKey) (w : EqualityMatch) : RuleInstance Fact :=
  clause (.deduct i j c origin) pc (deductReads ops i j c p q dk w)
    (deductConclusion p q c) .deductAntisym [i, j] origin

def DeductAllowed (g : Graph) (pc i j c : Id) (origin : Origin) (p q : Parts)
    (s : Store Fact) : Prop :=
  ∃ dk w, Fires s (deductRule g.ops pc i j c origin p q dk w)

private theorem data_deductReads (ops : Builtins) (i j c : Id) (p q : Parts) (dk : TyKey)
    (w : EqualityMatch) : ∀ f ∈ deductReads ops i j c p q dk w, isCoreData f := by
  intro f hf
  simp only [deductReads, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with (rfl | rfl) | h
  · rfl
  · rfl
  · exact data_stagePorts ops c p.conclusion q.conclusion dk w f h

theorem deduct_iff {g grants issued s pc i j c origin}
    (snapshot : Snapshot g grants issued s (.deduct i j c origin) pc) (p q : Parts) :
    DeductAllowed g pc i j c origin p q s ↔
      issued i = some p ∧ issued j = some q ∧ Staged g c p.conclusion q.conclusion := by
  constructor
  · rintro ⟨dk, w, step⟩
    have seen := (fires_iff snapshot _ _ _ _ _ (data_deductReads g.ops i j c p q dk w)).mp step
    unfold deductReads at seen
    simp only [List.forall_mem_append] at seen
    exact ⟨seen.1 (.inl (.theoremRow i p)) (by simp), seen.1 (.inl (.theoremRow j q)) (by simp),
      ⟨dk, w, presentCore_stagePorts_iff.mp seen.2⟩⟩
  · rintro ⟨hi, hj, ⟨dk, w, staged⟩⟩
    refine ⟨dk, w, (fires_iff snapshot _ _ _ _ _ (data_deductReads g.ops i j c p q dk w)).mpr ?_⟩
    simp only [deductReads, List.forall_mem_append]
    refine ⟨?_, presentCore_stagePorts_iff.mpr staged⟩
    simpa [presentCore, present] using And.intro hi hj

theorem deduct_sound (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) (i j c : Id) (origin : Origin) (p q : Parts)
    (s : Store Fact) (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.deduct i j c origin) n.proofs.size)
    (allowed : DeductAllowed n.graph n.proofs.size i j c origin p q s) :
    HOLNativeInference.stepWith ops grants n ⟨.deductAntisym, [i, j], origin⟩ =
      some (HOLNativeInference.publish n n.graph
        (HOLNativeInference.unionParts p q (deductHyps p q) c)
        ⟨.deductAntisym, [i, j], origin⟩) := by
  obtain ⟨hi, hj, staged⟩ := (deduct_iff snapshot p q).mp allowed
  simp [HOLNativeInference.stepWith, hi, hj, List.mapM_cons, HOLNativeInference.fireWith,
    deductHyps, staged_mkEq canon staged]

theorem deduct_resident_iff (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {i j c origin p q s} (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.deduct i j c origin) n.proofs.size)
    (first : HOLNativeInference.view n i = some p) (second : HOLNativeInference.view n j = some q)
    (candidate : Staged n.graph c p.conclusion q.conclusion) :
    DeductAllowed n.graph n.proofs.size i j c origin p q s ↔
      HOLNativeInference.stepWith ops grants n ⟨.deductAntisym, [i, j], origin⟩ =
        some (HOLNativeInference.publish n n.graph
          (HOLNativeInference.unionParts p q (deductHyps p q) c)
          ⟨.deductAntisym, [i, j], origin⟩) := by
  refine ⟨deduct_sound ops grants n i j c origin p q s canon snapshot, ?_⟩
  intro _
  exact (deduct_iff snapshot p q).mpr ⟨first, second, candidate⟩

theorem deduct_published (ops : HOLNativeInference.BindingOps) (grants : Array Id)
    (n : HOLNativeInference.State) {i j c origin p q s} (canon : PhysCanonical n.graph)
    (snapshot : Snapshot n.graph grants (HOLNativeInference.view n) s (.deduct i j c origin) n.proofs.size)
    (allowed : DeductAllowed n.graph n.proofs.size i j c origin p q s) :
    ∃ after, HOLNativeInference.stepWith ops grants n ⟨.deductAntisym, [i, j], origin⟩ = some after ∧
      HOLNativeInference.view after n.proofs.size = some (deductConclusion p q c) ∧
      ∃ node, after.proofs[n.proofs.size]? = some node ∧
        node.rule = .deductAntisym ∧ node.parents = [i, j] ∧ node.origin = origin := by
  have ran := deduct_sound ops grants n i j c origin p q s canon snapshot allowed
  exact ⟨_, ran, published_parts .., (HOLNativeInference.step_publishes ops grants ran).2⟩

theorem deduct_wrong_candidate {g grants issued s pc i j c origin p q l' r'}
    (snapshot : Snapshot g grants issued s (.deduct i j c origin) pc)
    (actual : destEq? g c = some (l', r')) (wrong : (p.conclusion, q.conclusion) ≠ (l', r')) :
    ¬ DeductAllowed g pc i j c origin p q s := by
  intro ok
  obtain ⟨_, _, staged⟩ := (deduct_iff snapshot p q).mp ok
  exact wrong (Option.some.inj ((staged_dest staged).symm.trans actual))

/-! ## 5. Finite Realizable Store Construction -/

def indexed {α : Type} (a : Array α) (make : Id → α → CoreData) : List CoreData :=
  (List.range a.size).filterMap fun i => a[i]?.map (make i)

private theorem indexed_mem {α : Type} (a : Array α) (make : Id → α → CoreData) (f : CoreData) :
    f ∈ indexed a make ↔ ∃ i val, a[i]? = some val ∧ make i val = f := by
  simp only [indexed, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, _, x, found, eq⟩; exact ⟨i, x, found, eq⟩
  · rintro ⟨i, x, found, eq⟩; exact ⟨i, (Array.getElem?_eq_some_iff.mp found).1, x, found, eq⟩

def coreRows (g : Graph) (grants : Array Id) (theorems : Array Parts) : List CoreData :=
  indexed g.terms (fun i r => .inl (.term i r)) ++
  indexed g.types (fun i r => .inl (.typeRow i r)) ++
  indexed theorems (fun i r => .inl (.theoremRow i r)) ++
  indexed grants (fun i r => .inr (.grantRow i r)) ++
  indexed g.named (fun i r => .inr (.namedRow i r))

theorem coreRows_iff (g : Graph) (grants : Array Id) (theorems : Array Parts)
    (f : CoreData) (kind : isCoreData f) :
    f ∈ coreRows g grants theorems ↔ presentCore g grants (fun i => theorems[i]?) f := by
  rcases f with d | gRow
  · cases d <;> simp [coreRows, indexed_mem, presentCore, present, isCoreData,
      HOLNativePhysical.isData] at kind ⊢
  · cases gRow <;> simp [coreRows, indexed_mem, presentCore]

theorem snapshot_exists (g : Graph) (grants : Array Id) (theorems : Array Parts)
    (cmd : Command) (pc : Id) :
    ∃ s : Store Fact, Snapshot g grants (fun i => theorems[i]?) s cmd pc := by
  let data : List Fact := (coreRows g grants theorems).map Sum.inl
  let reserved : Multiset Fact := ↑(inputs cmd pc)
  obtain ⟨world, labels⟩ := IndexedOccurrences.realize (reserved + (↑data : Multiset Fact))
  let s : Store Fact := ⟨[], world⟩
  have before : bag s = reserved + ↑data := labels
  refine ⟨s, ⟨⟨(), by simp [s, SubstitutionAction.Models]⟩, ?_, ?_⟩⟩
  · rw [before]; exact Multiset.le_add_right _ _
  · intro f kind
    change Sum.inl f ∈ bag s - reserved ↔ _
    rw [before, add_tsub_cancel_left]
    simpa [data] using coreRows_iff g grants theorems f kind

/-! ## 6. Positive & Negative Finite Controls -/

namespace Controls
open Mettapedia.Languages.OpenTheory (Name)

/-
Types:
  0 : bool                         (.op 1 [])
  1 : bool -> bool                 (.op 0 [0, 0])
  2 : bool -> bool -> bool         (.op 0 [0, 1])
  3 : (bool -> bool) -> bool       (.op 0 [1, 0])
  4 : (bool -> bool) -> (bool -> bool) -> bool  (.op 0 [1, 3])
Terms:
  0 : a : bool
  1 : b : bool
  2 : x : bool
  3 : f : bool -> bool
  4 : g : bool -> bool
  5 : (=) : bool -> bool -> bool             (const 0 2)
  6 : (=) : (bool -> bool) -> (bool -> bool) -> bool  (const 0 4)
  7 : (=) a : bool -> bool                   (app 5 0)
  8 : a = a : bool                           (app 7 0)
  9 : a = b : bool                           (app 7 1)
 10 : (=) b : bool -> bool                   (app 5 1)
 11 : b = a : bool                           (app 10 0)
 12 : (=) f : (bool -> bool) -> bool         (app 6 3)
 13 : f = g : bool                           (app 12 4)
 14 : f a : bool                             (app 3 0)
 15 : g b : bool                             (app 4 1)
 16 : (=) (f a) : bool -> bool               (app 5 14)
 17 : f a = g b : bool                       (app 16 15)
 18 : open bound 0 : bool                    (bound 0 0, need = 1)
-/
def ka := TermKey.free (.global "a") 0
def kb := TermKey.free (.global "b") 0
def kx := TermKey.free (.global "x") 0
def kf := TermKey.free (.global "f") 1
def kg := TermKey.free (.global "g") 1

def coreGraph : Graph := {
  types := #[.op 1 [], .op 0 [0, 0], .op 0 [0, 1], .op 0 [1, 0], .op 0 [1, 3]]
  terms := #[
    ⟨ka, 0, 0⟩,           -- 0: a : bool
    ⟨kb, 0, 0⟩,           -- 1: b : bool
    ⟨kx, 0, 0⟩,           -- 2: x : bool
    ⟨kf, 1, 0⟩,           -- 3: f : bool -> bool
    ⟨kg, 1, 0⟩,           -- 4: g : bool -> bool
    ⟨.const 0 2, 2, 0⟩,   -- 5: (=)_bool
    ⟨.const 0 4, 4, 0⟩,   -- 6: (=)_{bool->bool}
    ⟨.app 5 0, 1, 0⟩,     -- 7: (=) a
    ⟨.app 7 0, 0, 0⟩,     -- 8: a = a
    ⟨.app 7 1, 0, 0⟩,     -- 9: a = b
    ⟨.app 5 1, 1, 0⟩,     -- 10: (=) b
    ⟨.app 10 0, 0, 0⟩,    -- 11: b = a
    ⟨.app 6 3, 3, 0⟩,     -- 12: (=) f
    ⟨.app 12 4, 0, 0⟩,    -- 13: f = g
    ⟨.app 3 0, 0, 0⟩,     -- 14: f a
    ⟨.app 4 1, 0, 0⟩,     -- 15: g b
    ⟨.app 5 14, 1, 0⟩,    -- 16: (=) (f a)
    ⟨.app 16 15, 0, 0⟩,   -- 17: f a = g b
    ⟨.bound 0 0, 0, 1⟩    -- 18: open term (need = 1)
  ]
}

/- Grants: slot 0 -> a (valid closed bool), slot 1 -> f (function, non-bool),
           slot 2 -> open bound 0 (not closed) -/
def coreGrants : Array Id := #[0, 3, 18]

/- Issued theorems:
   0: {b} ⊢ a          (grants [8])
   1: {a, x} ⊢ b       (grants [2])
   2: {a} ⊢ a          (grants [])
   3: {x} ⊢ f = g      (grants [5])
   4: {a} ⊢ a = b      (grants [1])
-/
def thA  : Parts := ⟨[1], 0, [8]⟩
def thB  : Parts := ⟨[0, 2], 1, [2]⟩
def thAA : Parts := ⟨[0], 0, []⟩
def thFG : Parts := ⟨[2], 13, [5]⟩
def thAB : Parts := ⟨[0], 9, [1]⟩
def coreThms : Array Parts := #[thA, thB, thAA, thFG, thAB]
def tag : Origin := ("core", 0)

theorem canonical : PhysCanonical coreGraph :=
  ⟨uniqueKeys_of_nodup (by decide +kernel),
   uniqueKeys_of_nodup (by decide +kernel),
   by decide +kernel⟩

private theorem stagedAA : Staged coreGraph 8 0 0 := by
  refine ⟨.op 1 [], ⟨7, 5, 2, 0, 1, 0, 0, 0, 0, ka, ka⟩, ?_⟩
  simp [stagePorts, ports, present, coreGraph]

private theorem stagedAB : Staged coreGraph 9 0 1 := by
  refine ⟨.op 1 [], ⟨7, 5, 2, 0, 1, 0, 0, 0, 0, ka, kb⟩, ?_⟩
  simp [stagePorts, ports, present, coreGraph]

private theorem stagedFaGb : Staged coreGraph 17 14 15 := by
  refine ⟨.op 1 [], ⟨16, 5, 2, 0, 1, 0, 0, 0, 0, .app 3 0, .app 4 1⟩, ?_⟩
  simp [stagePorts, ports, present, coreGraph]

private theorem stagedAppFA : StagedApp coreGraph 14 3 0 := by
  refine ⟨⟨kf, ka, 1, 0, 0⟩, ?_⟩
  simp [appStagePorts, presentCore, present, coreGraph]

private theorem stagedAppGB : StagedApp coreGraph 15 4 1 := by
  refine ⟨⟨kg, kb, 1, 0, 0⟩, ?_⟩
  simp [appStagePorts, presentCore, present, coreGraph]

/-- Positive REFL: issues `∅ ⊢ a = a` with zero hypotheses and zero grants. -/
theorem refl_commit :
    ∃ s after dk w,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action Fact) label
        (reflRule coreGraph.ops 5 0 8 tag dk w) s after ∧
      bag after = bag s - ↑(inputs (.refl 0 8 tag) 5) +
        ↑([Sum.inl (.inl (.cursor 6)), Sum.inl (.inl (.theoremRow 5 ⟨[], 8, []⟩)),
           .inr (.issued 5 (.refl 0) [] tag)] : List Fact) := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.refl 0 8 tag) 5
  obtain ⟨dk, w, after, ok⟩ := (refl_iff hs).mpr stagedAA
  exact ⟨s, after, dk, w, ok, effect ok⟩

/-- Negative REFL: resident `a = b` (handle 9) cannot be published as `REFL a`. -/
theorem refl_wrong_candidate_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.refl 0 9 tag) 5 ∧
      ¬ ReflAllowed coreGraph 5 0 9 tag s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.refl 0 9 tag) 5
  exact ⟨s, hs, refl_wrong_candidate hs (l' := 0) (r' := 1) (by decide +kernel) (by decide)⟩

/-- Negative REFL: open term `bound 0` (handle 18, `need = 1`) is refused. -/
theorem refl_open_term_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.refl 18 8 tag) 5 ∧
      ¬ ReflAllowed coreGraph 5 18 8 tag s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.refl 18 8 tag) 5
  exact ⟨s, hs, refl_open_refused hs (by decide +kernel)⟩

/-- Positive AXIOM: valid closed Boolean grant slot 0 commits `∅ ⊢ a` with support `[0]`. -/
theorem axiom_commit :
    ∃ s after ty key,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action Fact) label
        (axiomRule coreGraph.ops 5 0 0 ty key tag) s after ∧
      bag after = bag s - ↑(inputs (.axiom 0 tag) 5) +
        ↑([Sum.inl (.inl (.cursor 6)), Sum.inl (.inl (.theoremRow 5 ⟨[], 0, [0]⟩)),
           .inr (.issued 5 (.axiom 0) [] tag)] : List Fact) := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.axiom 0 tag) 5
  obtain ⟨ty, key, after, ok⟩ := (axiom_iff hs).mpr ⟨rfl, by decide +kernel⟩
  exact ⟨s, after, ty, key, ok, effect ok⟩

/-- Negative AXIOM: out-of-bounds grant slot 99 is refused for every candidate term. -/
theorem axiom_out_of_bounds_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.axiom 99 tag) 5 ∧
      ∀ t, ¬ AxiomAllowed coreGraph 5 99 t tag s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.axiom 99 tag) 5
  refine ⟨s, hs, fun t ok => ?_⟩
  have h := ((axiom_iff hs).mp ok).1
  simp [coreGrants] at h

/-- Negative AXIOM: grant slot 1 points to function `f : bool -> bool` (non-Boolean) -> refused. -/
theorem axiom_non_boolean_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.axiom 1 tag) 5 ∧
      ∀ t, ¬ AxiomAllowed coreGraph 5 1 t tag s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.axiom 1 tag) 5
  refine ⟨s, hs, fun t ok => ?_⟩
  obtain ⟨hg, hb⟩ := (axiom_iff hs).mp ok
  have ht : t = 3 := by simpa [coreGrants] using hg.symm
  subst ht
  have bad : HOLNativeInference.isBoolean coreGraph 3 = false := by decide +kernel
  simp [bad] at hb

/-- Negative AXIOM: grant slot 2 points to open term `bound 0` (`need = 1`) -> refused. -/
theorem axiom_open_term_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.axiom 2 tag) 5 ∧
      ∀ t, ¬ AxiomAllowed coreGraph 5 2 t tag s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.axiom 2 tag) 5
  refine ⟨s, hs, fun t ok => ?_⟩
  obtain ⟨hg, hb⟩ := (axiom_iff hs).mp ok
  have ht : t = 18 := by simpa [coreGrants] using hg.symm
  subst ht
  have bad : HOLNativeInference.isBoolean coreGraph 18 = false := by decide +kernel
  simp [bad] at hb

/-- Negative AXIOM: cannot forge a different resident Boolean term `b` (1) from grant slot 0 (`a`). -/
theorem axiom_wrong_term_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.axiom 0 tag) 5 ∧
      ¬ AxiomAllowed coreGraph 5 0 1 tag s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.axiom 0 tag) 5
  refine ⟨s, hs, fun ok => ?_⟩
  have h := ((axiom_iff hs).mp ok).1
  simp [coreGrants] at h

/-- Positive MK_COMB: `{x} ⊢ f = g` (handle 3, grant [5]) and `{a} ⊢ a = b` (handle 4, grant [1])
    commit `{a, x} ⊢ f a = g b` with merged grants `[1, 5]` and ordered parents `[3, 4]`. -/
theorem mkComb_commit :
    ∃ s after w,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action Fact) label
        (mkCombRule coreGraph.ops 5 3 4 14 15 17 tag thFG thAB w) s after ∧
      bag after = bag s - ↑(inputs (.mkComb 3 4 14 15 17 tag) 5) +
        ↑([Sum.inl (.inl (.cursor 6)),
           Sum.inl (.inl (.theoremRow 5 ⟨[0, 2], 17, [1, 5]⟩)),
           .inr (.issued 5 .mkComb [3, 4] tag)] : List Fact) := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.mkComb 3 4 14 15 17 tag) 5
  obtain ⟨w, after, ok⟩ := (mkComb_iff hs thFG thAB).mpr
    ⟨rfl, rfl, 3, 4, 0, 1, by decide +kernel, by decide +kernel, stagedAppFA, stagedAppGB, stagedFaGb⟩
  have result : HOLNativePhysical.conclusion thFG thAB 17 = ⟨[0, 2], 17, [1, 5]⟩ := by
    simp only [HOLNativePhysical.conclusion, HOLNativeInference.canonicalSet, thFG, thAB,
      List.mergeSort_eq_insertionSort]
    decide +kernel
  refine ⟨s, after, w, ok, ?_⟩
  rw [← result]
  exact effect ok

/-- Negative MK_COMB: swapping premises `(a = b)` as function equality and `(f = g)` as arg equality
    is refused because `a : bool` is not a function type (cannot stage `AppMatch`). -/
theorem mkComb_domain_mismatch_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.mkComb 4 3 14 15 17 tag) 5 ∧
      ¬ MkCombAllowed coreGraph 5 4 3 14 15 17 tag thAB thFG s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.mkComb 4 3 14 15 17 tag) 5
  refine ⟨s, hs, fun ok => ?_⟩
  obtain ⟨_, _, fnL, fnR, argL, argR, hfn, harg, ⟨wApp, hwApp⟩, _, _⟩ :=
    (mkComb_iff hs thAB thFG).mp ok
  have h1 : destEq? coreGraph thAB.conclusion = some (0, 1) := by decide +kernel
  have hfnL : fnL = 0 := congrArg Prod.fst (Option.some.inj (hfn.symm.trans h1))
  subst hfnL
  have hfnRow := hwApp (.inl (.term 0 ⟨wApp.fnKey, wApp.fnTy, 0⟩)) (by simp [appStagePorts])
  have htyRow := hwApp (.inl (.typeRow wApp.fnTy (.op coreGraph.ops.fnOp [wApp.domTy, wApp.codTy])))
    (by simp [appStagePorts])
  simp [presentCore, present, coreGraph] at hfnRow htyRow
  have hty0 : wApp.fnTy = 0 := hfnRow.2.symm
  rw [hty0] at htyRow
  simp at htyRow

/-- Negative MK_COMB: wrong resident equality candidate `a = a` (8) refused for `f a = g b`. -/
theorem mkComb_wrong_result_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.mkComb 3 4 14 15 8 tag) 5 ∧
      ¬ MkCombAllowed coreGraph 5 3 4 14 15 8 tag thFG thAB s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.mkComb 3 4 14 15 8 tag) 5
  exact ⟨s, hs, mkComb_wrong_result hs (l' := 0) (r' := 0) (by decide +kernel) (by decide)⟩

/-- Positive DEDUCT: `{b} ⊢ a` (handle 0, grant [8]) and `{a, x} ⊢ b` (handle 1, grant [2])
    mutually discharge `b` and `a`, keeping `{x} ⊢ a = b` with grants `[2, 8]` and parents `[0, 1]`. -/
theorem deduct_mutual_discharge_commit :
    ∃ s after dk w,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action Fact) label
        (deductRule coreGraph.ops 5 0 1 9 tag thA thB dk w) s after ∧
      bag after = bag s - ↑(inputs (.deduct 0 1 9 tag) 5) +
        ↑([Sum.inl (.inl (.cursor 6)),
           Sum.inl (.inl (.theoremRow 5 ⟨[2], 9, [2, 8]⟩)),
           .inr (.issued 5 .deductAntisym [0, 1] tag)] : List Fact) := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.deduct 0 1 9 tag) 5
  obtain ⟨dk, w, after, ok⟩ := (deduct_iff hs thA thB).mpr ⟨rfl, rfl, stagedAB⟩
  have result : deductConclusion thA thB 9 = ⟨[2], 9, [2, 8]⟩ := by
    simp only [deductConclusion, deductHyps, HOLNativeInference.canonicalSet, thA, thB,
      List.mergeSort_eq_insertionSort]
    decide +kernel
  refine ⟨s, after, dk, w, ok, ?_⟩
  rw [← result]
  exact effect ok

/-- Positive repeated-parent DEDUCT: citing `{a} ⊢ a` (handle 2) twice discharges `a` completely
    to `∅ ⊢ a = a` with ordered parents `[2, 2]`. -/
theorem deduct_repeated_self_commit :
    ∃ s after dk w,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action Fact) label
        (deductRule coreGraph.ops 5 2 2 8 tag thAA thAA dk w) s after ∧
      bag after = bag s - ↑(inputs (.deduct 2 2 8 tag) 5) +
        ↑([Sum.inl (.inl (.cursor 6)),
           Sum.inl (.inl (.theoremRow 5 ⟨[], 8, []⟩)),
           .inr (.issued 5 .deductAntisym [2, 2] tag)] : List Fact) := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.deduct 2 2 8 tag) 5
  obtain ⟨dk, w, after, ok⟩ := (deduct_iff hs thAA thAA).mpr ⟨rfl, rfl, stagedAA⟩
  have result : deductConclusion thAA thAA 8 = ⟨[], 8, []⟩ := by
    simp only [deductConclusion, deductHyps, HOLNativeInference.canonicalSet, thAA]
    decide +kernel
  refine ⟨s, after, dk, w, ok, ?_⟩
  rw [← result]
  exact effect ok

/-- Negative DEDUCT: resident reversed equality `b = a` (handle 11) is refused for `DEDUCT 0 1`. -/
theorem deduct_swapped_candidate_refused :
    ∃ s : Store Fact,
      Snapshot coreGraph coreGrants (fun i => coreThms[i]?) s (.deduct 0 1 11 tag) 5 ∧
      ¬ DeductAllowed coreGraph 5 0 1 11 tag thA thB s := by
  obtain ⟨s, hs⟩ := snapshot_exists coreGraph coreGrants coreThms (.deduct 0 1 11 tag) 5
  exact ⟨s, hs, deduct_wrong_candidate hs (l' := 1) (r' := 0) (by decide +kernel) (by decide)⟩

end Controls

#print axioms refl_iff
#print axioms refl_sound
#print axioms refl_resident_iff
#print axioms refl_published
#print axioms axiom_iff
#print axioms axiom_issue_exact
#print axioms axiom_issue
#print axioms axiom_published
#print axioms stagedApp_mkApp
#print axioms mkComb_iff
#print axioms mkComb_sound
#print axioms mkComb_resident_iff
#print axioms mkComb_published
#print axioms deduct_iff
#print axioms deduct_sound
#print axioms deduct_resident_iff
#print axioms deduct_published
#print axioms Controls.refl_commit
#print axioms Controls.refl_wrong_candidate_refused
#print axioms Controls.refl_open_term_refused
#print axioms Controls.axiom_commit
#print axioms Controls.axiom_out_of_bounds_refused
#print axioms Controls.axiom_non_boolean_refused
#print axioms Controls.axiom_open_term_refused
#print axioms Controls.axiom_wrong_term_refused
#print axioms Controls.mkComb_commit
#print axioms Controls.mkComb_domain_mismatch_refused
#print axioms Controls.mkComb_wrong_result_refused
#print axioms Controls.deduct_mutual_discharge_commit
#print axioms Controls.deduct_repeated_self_commit
#print axioms Controls.deduct_swapped_candidate_refused

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalCore
