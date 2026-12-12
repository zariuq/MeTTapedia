module

public import Mettapedia.Languages.MeTTa.OSLFCore.Atomspace
public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateStableCommon
public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaSound
public import Mettapedia.Languages.MeTTa.HE.RecursiveExecution

/-!
# HE↔PeTTa Operational Bridge Fragments

Small-step/trace bridge relations for the currently theorem-backed operational
fragments.

The pure constructor-call fragment constructs paths of the retained HE
machine and completed runs of the PeTTa machine from independent source
clause/body derivations. A fixed equation traversal preserves the full answer
list. The public completed bag forgets that order and retains multiplicity;
its storage-permutation law is restricted to this pure fragment.

The key scope boundary is honest:

- state has a local model here, but no nonempty stable-common identity
  fragment: PeTTa named state and HE native state have different contracts
- shared atomspace interface: `match`, `get-atoms`, `add-atom`, `remove-atom`
- explicit handles are allowed as long as the handle itself is already in the
  stable/common fragment
- allocation of new spaces is modeled by `SpaceAllocStep` with
  translation-preservation theorems for both directions

The proof strategy is intentionally lightweight: where a fragment is admitted
as stable-common identity, the executable translators are already identity on
that validated fragment, so translation preservation of the operational
relations reduces to those fixed-point theorems. The state fixed-point lemmas
below are therefore vacuous until a genuine common state contract is added.

## References

- G. D. Plotkin, *A Structural Approach to Operational Semantics*,
  Journal of Logic and Algebraic Programming 60–61:17–139, 2004.
- J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*,
  LICS 2002; P. W. O'Hearn, *Resources, Concurrency, and Local Reasoning*, TCS 375(1–3), 2007
  (store handle non-interference and fresh-handle disjointness).
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Translation

open scoped Classical
open Mettapedia.Languages.MeTTa.OSLFCore (Atom Atomspace Bindings)

abbrev StateStore := List (Atom × Atom)
abbrev SpaceStore := List (Atom × Atomspace)

structure StateConfig where
  store : StateStore
  fresh : List Atom
deriving Repr

structure SpaceConfig where
  store : SpaceStore

inductive StateObservation where
  | allocated (ref : Atom)
  | value (val : Atom)
  | effect
deriving Repr

inductive SpaceObservation where
  | effect
  | values (vals : List Atom)
deriving Repr

def lookupState : StateStore → Atom → Option Atom
  | [], _ => none
  | (ref, val) :: rest, target =>
      if ref == target then some val else lookupState rest target

def updateState : StateStore → Atom → Atom → StateStore
  | [], _, _ => []
  | (ref, old) :: rest, target, val =>
      if ref == target then (ref, val) :: rest else (ref, old) :: updateState rest target val

def insertState (store : StateStore) (ref val : Atom) : StateStore :=
  (ref, val) :: store

def lookupSpace : SpaceStore → Atom → Option Atomspace
  | [], _ => none
  | (ref, space) :: rest, target =>
      if ref == target then some space else lookupSpace rest target

def updateSpace : SpaceStore → Atom → Atomspace → SpaceStore
  | [], _, _ => []
  | (ref, space) :: rest, target, newSpace =>
      if ref == target then (ref, newSpace) :: rest else (ref, space) :: updateSpace rest target newSpace

def stateKeys (store : StateStore) : List Atom :=
  store.map Prod.fst

def spaceKeys (store : SpaceStore) : List Atom :=
  store.map Prod.fst

/-- Sequential non-interference for builtin state: no duplicate live state
handles, no duplicate future fresh handles, and no fresh token collides with the
current store. -/
def SequentialStateNonInterference (cfg : StateConfig) : Prop :=
  cfg.fresh.Nodup ∧
    (stateKeys cfg.store).Nodup ∧
    ∀ ref, ref ∈ cfg.fresh → lookupState cfg.store ref = none

/-- Sequential non-interference for named spaces: the current handle map has no
duplicate keys, so reads and updates target a unique space. -/
def SequentialSpaceNonInterference (cfg : SpaceConfig) : Prop :=
  (spaceKeys cfg.store).Nodup

/-! ### Generic association-store lemmas (`StateStore` and `SpaceStore`) -/

private def lookupAssoc {α : Type _} : List (Atom × α) → Atom → Option α
  | [], _ => none
  | (ref, val) :: rest, target => if ref == target then some val else lookupAssoc rest target

private def updateAssoc {α : Type _} : List (Atom × α) → Atom → α → List (Atom × α)
  | [], _, _ => []
  | (ref, old) :: rest, target, val =>
      if ref == target then (ref, val) :: rest else (ref, old) :: updateAssoc rest target val

private theorem lookupState_eq_assoc (s : StateStore) (t : Atom) :
    lookupState s t = lookupAssoc s t := by
  induction s with
  | nil => rfl
  | cons h r ih => cases h; simp [lookupState, lookupAssoc, ih]

private theorem updateState_eq_assoc (s : StateStore) (t v : Atom) :
    updateState s t v = updateAssoc s t v := by
  induction s with
  | nil => rfl
  | cons h r ih => cases h; simp [updateState, updateAssoc, ih]

private theorem lookupSpace_eq_assoc (s : SpaceStore) (t : Atom) :
    lookupSpace s t = lookupAssoc s t := by
  induction s with
  | nil => rfl
  | cons h r ih => cases h; simp [lookupSpace, lookupAssoc, ih]

private theorem updateSpace_eq_assoc (s : SpaceStore) (t : Atom) (v : Atomspace) :
    updateSpace s t v = updateAssoc s t v := by
  induction s with
  | nil => rfl
  | cons h r ih => cases h; simp [updateSpace, updateAssoc, ih]

private theorem atom_beq_false_of_ne {a b : Atom} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b)
  · rfl
  · exact False.elim (h (Atom.eq_of_beq_eq_true hbeq))

private theorem updateAssoc_preserves_keys {α : Type _} (store : List (Atom × α)) (ref : Atom) (val : α) :
    (updateAssoc store ref val).map Prod.fst = store.map Prod.fst := by
  induction store with
  | nil => rfl
  | cons head rest ih =>
      rcases head with ⟨ref', old⟩
      cases h : (ref' == ref) <;> simp [updateAssoc, h, ih]

private theorem lookupAssoc_some_of_mem {α : Type _} {store : List (Atom × α)} {ref : Atom} {val : α}
    (hmem : (ref, val) ∈ store) : ∃ out, lookupAssoc store ref = some out := by
  induction store with
  | nil => cases hmem
  | cons head rest ih =>
      rcases head with ⟨ref', val'⟩
      rcases List.mem_cons.mp hmem with hEq | htail
      · cases hEq; exact ⟨val, by simp [lookupAssoc]⟩
      · obtain ⟨out, hout⟩ := ih htail
        cases hbeq : (ref' == ref)
        · exact ⟨out, by simp [lookupAssoc, hbeq, hout]⟩
        · exact ⟨val', by simp [lookupAssoc, hbeq]⟩

private theorem lookupAssoc_none_not_mem_keys {α : Type _} {store : List (Atom × α)} {ref : Atom}
    (h : lookupAssoc store ref = none) : ref ∉ store.map Prod.fst := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨⟨ref', val'⟩, hp, hpref⟩
  dsimp at hpref; subst hpref
  rcases lookupAssoc_some_of_mem hp with ⟨out, hout⟩
  rw [h] at hout; cases hout

private theorem lookupAssoc_update_of_ne {α : Type _} (store : List (Atom × α)) (target key : Atom)
    (newVal : α) (hneq : target ≠ key) :
    lookupAssoc (updateAssoc store target newVal) key = lookupAssoc store key := by
  induction store with
  | nil => rfl
  | cons head rest ih =>
      rcases head with ⟨curRef, curVal⟩
      cases hcur : (curRef == target)
      · simp [updateAssoc, lookupAssoc, hcur, ih]
      · have hEq := Atom.eq_of_beq_eq_true hcur; subst hEq
        simp [updateAssoc, lookupAssoc, atom_beq_false_of_ne hneq]

private theorem nonInterference_alloc {α : Type _} {store : List (Atom × α)} {fresh freshTail : List Atom}
    {ref : Atom} (init : α)
    (hni : fresh.Nodup ∧ (store.map Prod.fst).Nodup ∧ ∀ r ∈ fresh, lookupAssoc store r = none)
    (hfresh : fresh = ref :: freshTail) (hmiss : lookupAssoc store ref = none) :
    freshTail.Nodup ∧ (((ref, init) :: store).map Prod.fst).Nodup ∧
      ∀ r ∈ freshTail, lookupAssoc ((ref, init) :: store) r = none := by
  have hfreshAll : (ref :: freshTail).Nodup := hfresh ▸ hni.1
  obtain ⟨hrefNotMem, htailNodup⟩ := List.nodup_cons.mp hfreshAll
  refine ⟨htailNodup, List.nodup_cons.mpr ⟨lookupAssoc_none_not_mem_keys hmiss, hni.2.1⟩, ?_⟩
  intro ref' href'
  have hold := hni.2.2 ref' (hfresh ▸ List.mem_cons_of_mem ref href')
  have hneq : ref ≠ ref' := fun hEq => hrefNotMem (hEq ▸ href')
  simp [lookupAssoc, atom_beq_false_of_ne hneq, hold]

private theorem translateHEList_id_of_forall {P : Atom → Prop}
    (hfix : ∀ a s, P a → translateHE a s = (a, s)) :
    ∀ (ops : List Atom) (s : Nat), (∀ a ∈ ops, P a) → translateHE.translateHEList ops s = (ops, s)
  | [], _, _ => rfl
  | x :: xs, s, hprog => by
      simp [translateHE.translateHEList, hfix x s (hprog x List.mem_cons_self),
        translateHEList_id_of_forall hfix xs s (fun a ha => hprog a (List.mem_cons_of_mem _ ha))]

private theorem translatePeTTaList_id_of_forall {P : Atom → Prop}
    (hfix : ∀ a s, P a → translatePeTTa a s = (a, s)) :
    ∀ (ops : List Atom) (s : Nat), (∀ a ∈ ops, P a) →
      translatePeTTa.translatePeTTaList ops s = (ops, s)
  | [], _, _ => rfl
  | x :: xs, s, hprog => by
      simp [translatePeTTa.translatePeTTaList, hfix x s (hprog x List.mem_cons_self),
        translatePeTTaList_id_of_forall hfix xs s (fun a ha => hprog a (List.mem_cons_of_mem _ ha))]

/-- A small-step operational relation for the builtin state fragment.

    Positive example:
    - `(change-state! &counter 1)` updates the unique `&counter` cell and emits
      an abstract `effect` observation.

    Negative example:
    - concurrent aliasing is not modeled here; the relation is intentionally
      sequential and relies on `SequentialStateNonInterference`.
-/
inductive StateStep : StateConfig → Atom → StateConfig → StateObservation → Prop where
  | newState
      (cfg : StateConfig) (init ref : Atom) (freshTail : List Atom)
      (hinit : isStableCommonForm init = true)
      (hfresh : cfg.fresh = ref :: freshTail)
      (hmiss : lookupState cfg.store ref = none) :
      StateStep cfg
        (.expression [.symbol "new-state", init])
        { store := insertState cfg.store ref init, fresh := freshTail }
        (.allocated ref)
  | getState
      (cfg : StateConfig) (stateRef val : Atom)
      (href : isStableCommonForm stateRef = true)
      (hlookup : lookupState cfg.store stateRef = some val) :
      StateStep cfg
        (.expression [.symbol "get-state", stateRef])
        cfg
        (.value val)
  | changeState
      (cfg : StateConfig) (stateRef old val : Atom)
      (href : isStableCommonForm stateRef = true)
      (hval : isStableCommonForm val = true)
      (hlookup : lookupState cfg.store stateRef = some old) :
      StateStep cfg
        (.expression [.symbol "change-state!", stateRef, val])
        { store := updateState cfg.store stateRef val, fresh := cfg.fresh }
        .effect

inductive StateTrace : StateConfig → List Atom → StateConfig → List StateObservation → Prop where
  | nil (cfg : StateConfig) :
      StateTrace cfg [] cfg []
  | cons
      {cfg cfg1 cfg2 : StateConfig}
      {cmd : Atom} {rest : List Atom}
      {obs : StateObservation} {obsRest : List StateObservation}
      (hstep : StateStep cfg cmd cfg1 obs)
      (hrest : StateTrace cfg1 rest cfg2 obsRest) :
      StateTrace cfg (cmd :: rest) cfg2 (obs :: obsRest)

/-- State programs admitted to the stable-common identity bridge.

    This predicate is intentionally empty through `isSharedStateFragment` while
    PeTTa named state and HE native state remain separate operational
    contracts.
-/
def SharedStateProgram (ops : List Atom) : Prop :=
  ∀ a, a ∈ ops → isSharedStateFragment a = true

theorem stateStep_preserves_nonInterference
    {cfg cfg' : StateConfig} {cmd : Atom} {obs : StateObservation}
    (hcfg : SequentialStateNonInterference cfg)
    (hstep : StateStep cfg cmd cfg' obs) :
    SequentialStateNonInterference cfg' := by
  cases hstep with
  | newState init ref freshTail _ hfresh hmiss =>
      simpa [SequentialStateNonInterference, stateKeys, insertState, lookupState_eq_assoc] using
        nonInterference_alloc init
          (by simpa [SequentialStateNonInterference, stateKeys, lookupState_eq_assoc] using hcfg)
          hfresh (by simpa [lookupState_eq_assoc] using hmiss)
  | getState => exact hcfg
  | changeState stateRef old val _ _ hlookup =>
      refine ⟨hcfg.1, ?_, ?_⟩
      · simpa [stateKeys, updateState_eq_assoc, updateAssoc_preserves_keys] using hcfg.2.1
      · intro ref' href'
        have hnone := hcfg.2.2 ref' href'
        have hneq : stateRef ≠ ref' := fun hEq => by subst hEq; rw [hlookup] at hnone; cases hnone
        simpa [lookupState_eq_assoc, updateState_eq_assoc,
          lookupAssoc_update_of_ne cfg.store stateRef ref' val hneq] using hnone

theorem translateHE_preserves_stateStep
    {cfg cfg' : StateConfig} {cmd : Atom} {obs : StateObservation} {s : Nat}
    (hcmd : isSharedStateFragment cmd = true)
    (hstep : StateStep cfg cmd cfg' obs) :
    StateStep cfg (translateHE cmd s).1 cfg' obs := by
  simpa [translateHE_id_of_sharedStateFragment cmd s hcmd] using hstep

theorem translatePeTTa_preserves_stateStep
    {cfg cfg' : StateConfig} {cmd : Atom} {obs : StateObservation} {s : Nat}
    (hcmd : isSharedStateFragment cmd = true)
    (hstep : StateStep cfg cmd cfg' obs) :
    StateStep cfg (translatePeTTa cmd s).1 cfg' obs := by
  simpa [translatePeTTa_id_of_sharedStateFragment cmd s hcmd] using hstep

theorem translateHE_preserves_stateTrace
    {cfg cfg' : StateConfig} {ops : List Atom} {obs : List StateObservation} {s : Nat}
    (hprog : SharedStateProgram ops)
    (htrace : StateTrace cfg ops cfg' obs) :
    StateTrace cfg (translateHE.translateHEList ops s).1 cfg' obs ∧
      (translateHE.translateHEList ops s).2 = s := by
  have hfix := translateHEList_id_of_forall (P := fun a => isSharedStateFragment a = true)
    translateHE_id_of_sharedStateFragment ops s hprog
  exact ⟨by simpa [hfix] using htrace, by simpa using congrArg Prod.snd hfix⟩

theorem translatePeTTa_preserves_stateTrace
    {cfg cfg' : StateConfig} {ops : List Atom} {obs : List StateObservation} {s : Nat}
    (hprog : SharedStateProgram ops)
    (htrace : StateTrace cfg ops cfg' obs) :
    StateTrace cfg (translatePeTTa.translatePeTTaList ops s).1 cfg' obs ∧
      (translatePeTTa.translatePeTTaList ops s).2 = s := by
  have hfix := translatePeTTaList_id_of_forall (P := fun a => isSharedStateFragment a = true)
    translatePeTTa_id_of_sharedStateFragment ops s hprog
  exact ⟨by simpa [hfix] using htrace, by simpa using congrArg Prod.snd hfix⟩

noncomputable def atomspaceSnapshot (space : Atomspace) : List Atom :=
  space.toList

noncomputable def atomspaceMatchOutputs (space : Atomspace) (pat tmpl : Atom) : List Atom :=
  (space.query pat).toList.map fun entry => entry.2.apply tmpl

/-- Fresh handle schedule for space allocation: a list of unused space handles. -/
structure SpaceAllocConfig where
  store : SpaceStore
  fresh : List Atom

/-- Sequential non-interference for space allocation: fresh handles don't
    collide with existing handles. -/
def SequentialSpaceAllocNonInterference (cfg : SpaceAllocConfig) : Prop :=
  cfg.fresh.Nodup ∧
    (spaceKeys cfg.store).Nodup ∧
    ∀ ref, ref ∈ cfg.fresh → lookupSpace cfg.store ref = none

/-- Small-step operational relation for the shared explicit-handle atomspace
fragment, now including `new-space` allocation.

    Positive examples:
    - `(new-space)` allocates a fresh handle bound to an empty space
    - `(add-atom &bag (edge a b))`
    - `(match &self (edge $x $y) ($x $y))`
-/
inductive SpaceStep : SpaceConfig → Atom → SpaceConfig → SpaceObservation → Prop where
  | addAtom
      (cfg : SpaceConfig) (handle payload : Atom) (space : Atomspace)
      (hhandle : isSharedAtomSpaceHandle handle = true)
      (hpayload : isStableCommonForm payload = true)
      (hlookup : lookupSpace cfg.store handle = some space) :
      SpaceStep cfg
        (.expression [.symbol "add-atom", handle, payload])
        { store := updateSpace cfg.store handle (space.add payload) }
        .effect
  | removeAtom
      (cfg : SpaceConfig) (handle payload : Atom) (space : Atomspace)
      (hhandle : isSharedAtomSpaceHandle handle = true)
      (hpayload : isStableCommonForm payload = true)
      (hlookup : lookupSpace cfg.store handle = some space) :
      SpaceStep cfg
        (.expression [.symbol "remove-atom", handle, payload])
        { store := updateSpace cfg.store handle (space.remove payload) }
        .effect
  | getAtoms
      (cfg : SpaceConfig) (handle : Atom) (space : Atomspace)
      (hhandle : isSharedAtomSpaceHandle handle = true)
      (hlookup : lookupSpace cfg.store handle = some space) :
      SpaceStep cfg
        (.expression [.symbol "get-atoms", handle])
        cfg
        (.values (atomspaceSnapshot space))
  | matchSpace
      (cfg : SpaceConfig) (handle pat tmpl : Atom) (space : Atomspace)
      (hhandle : isSharedAtomSpaceHandle handle = true)
      (hpat : isStableCommonForm pat = true)
      (htmpl : isStableCommonForm tmpl = true)
      (hlookup : lookupSpace cfg.store handle = some space) :
      SpaceStep cfg
        (.expression [.symbol "match", handle, pat, tmpl])
        cfg
        (.values (atomspaceMatchOutputs space pat tmpl))

/-- Small-step relation for `new-space` allocation.
    Mirrors `StateStep.newState`: consumes a fresh handle from the schedule,
    inserts an empty space into the store, and emits a handle observation.

    This is a separate relation from `SpaceStep` because allocation requires
    the fresh-handle schedule (`SpaceAllocConfig`), while query/mutation
    operations work on the fixed store (`SpaceConfig`). -/
inductive SpaceAllocStep :
    SpaceAllocConfig → Atom → SpaceAllocConfig → SpaceObservation → Prop where
  | newSpace
      (cfg : SpaceAllocConfig) (ref : Atom) (freshTail : List Atom)
      (hfresh : cfg.fresh = ref :: freshTail)
      (hmiss : lookupSpace cfg.store ref = none) :
      SpaceAllocStep cfg
        (.expression [.symbol "new-space"])
        { store := (ref, Atomspace.empty) :: cfg.store, fresh := freshTail }
        (.values [ref])

/-- Allocation preserves non-interference: fresh handles remain disjoint
    from the store after consuming one. -/
theorem spaceAllocStep_preserves_nonInterference
    {cfg cfg' : SpaceAllocConfig} {cmd : Atom} {obs : SpaceObservation}
    (hcfg : SequentialSpaceAllocNonInterference cfg)
    (hstep : SpaceAllocStep cfg cmd cfg' obs) :
    SequentialSpaceAllocNonInterference cfg' := by
  cases hstep with
  | newSpace ref freshTail hfresh hmiss =>
      simpa [SequentialSpaceAllocNonInterference, spaceKeys, lookupSpace_eq_assoc] using
        nonInterference_alloc Atomspace.empty
          (by simpa [SequentialSpaceAllocNonInterference, spaceKeys, lookupSpace_eq_assoc] using hcfg)
          hfresh (by simpa [lookupSpace_eq_assoc] using hmiss)

theorem translateHE_preserves_spaceAllocStep
    {cfg cfg' : SpaceAllocConfig} {cmd : Atom} {obs : SpaceObservation} {s : Nat}
    (hstep : SpaceAllocStep cfg cmd cfg' obs) :
    SpaceAllocStep cfg (translateHE cmd s).1 cfg' obs := by
  cases hstep with
  | newSpace ref freshTail hfresh hmiss =>
      simpa [translateHE, translateHE.translateHEList] using
        SpaceAllocStep.newSpace cfg ref freshTail hfresh hmiss

theorem translatePeTTa_preserves_spaceAllocStep
    {cfg cfg' : SpaceAllocConfig} {cmd : Atom} {obs : SpaceObservation} {s : Nat}
    (hstep : SpaceAllocStep cfg cmd cfg' obs) :
    SpaceAllocStep cfg (translatePeTTa cmd s).1 cfg' obs := by
  cases hstep with
  | newSpace ref freshTail hfresh hmiss =>
      simpa [translatePeTTa, translatePeTTa.translatePeTTaList] using
        SpaceAllocStep.newSpace cfg ref freshTail hfresh hmiss

inductive SpaceTrace : SpaceConfig → List Atom → SpaceConfig → List SpaceObservation → Prop where
  | nil (cfg : SpaceConfig) :
      SpaceTrace cfg [] cfg []
  | cons
      {cfg cfg1 cfg2 : SpaceConfig}
      {cmd : Atom} {rest : List Atom}
      {obs : SpaceObservation} {obsRest : List SpaceObservation}
      (hstep : SpaceStep cfg cmd cfg1 obs)
      (hrest : SpaceTrace cfg1 rest cfg2 obsRest) :
      SpaceTrace cfg (cmd :: rest) cfg2 (obs :: obsRest)

def SharedAtomSpaceProgram (ops : List Atom) : Prop :=
  ∀ a, a ∈ ops → isSharedAtomSpaceFragment a = true

theorem spaceStep_preserves_nonInterference
    {cfg cfg' : SpaceConfig} {cmd : Atom} {obs : SpaceObservation}
    (hcfg : SequentialSpaceNonInterference cfg)
    (hstep : SpaceStep cfg cmd cfg' obs) :
    SequentialSpaceNonInterference cfg' := by
  cases hstep with
  | addAtom | removeAtom =>
      simpa [SequentialSpaceNonInterference, spaceKeys, updateSpace_eq_assoc,
        updateAssoc_preserves_keys] using hcfg
  | getAtoms | matchSpace => exact hcfg

theorem translateHE_preserves_spaceStep
    {cfg cfg' : SpaceConfig} {cmd : Atom} {obs : SpaceObservation} {s : Nat}
    (hcmd : isSharedAtomSpaceFragment cmd = true)
    (hstep : SpaceStep cfg cmd cfg' obs) :
    SpaceStep cfg (translateHE cmd s).1 cfg' obs := by
  simpa [translateHE_id_of_sharedAtomSpaceFragment cmd s hcmd] using hstep

theorem translatePeTTa_preserves_spaceStep
    {cfg cfg' : SpaceConfig} {cmd : Atom} {obs : SpaceObservation} {s : Nat}
    (hcmd : isSharedAtomSpaceFragment cmd = true)
    (hstep : SpaceStep cfg cmd cfg' obs) :
    SpaceStep cfg (translatePeTTa cmd s).1 cfg' obs := by
  simpa [translatePeTTa_id_of_sharedAtomSpaceFragment cmd s hcmd] using hstep

theorem translateHE_preserves_spaceTrace
    {cfg cfg' : SpaceConfig} {ops : List Atom} {obs : List SpaceObservation} {s : Nat}
    (hprog : SharedAtomSpaceProgram ops)
    (htrace : SpaceTrace cfg ops cfg' obs) :
    SpaceTrace cfg (translateHE.translateHEList ops s).1 cfg' obs ∧
      (translateHE.translateHEList ops s).2 = s := by
  have hfix := translateHEList_id_of_forall (P := fun a => isSharedAtomSpaceFragment a = true)
    translateHE_id_of_sharedAtomSpaceFragment ops s hprog
  exact ⟨by simpa [hfix] using htrace, by simpa using congrArg Prod.snd hfix⟩

theorem translatePeTTa_preserves_spaceTrace
    {cfg cfg' : SpaceConfig} {ops : List Atom} {obs : List SpaceObservation} {s : Nat}
    (hprog : SharedAtomSpaceProgram ops)
    (htrace : SpaceTrace cfg ops cfg' obs) :
    SpaceTrace cfg (translatePeTTa.translatePeTTaList ops s).1 cfg' obs ∧
      (translatePeTTa.translatePeTTaList ops s).2 = s := by
  have hfix := translatePeTTaList_id_of_forall (P := fun a => isSharedAtomSpaceFragment a = true)
    translatePeTTa_id_of_sharedAtomSpaceFragment ops s hprog
  exact ⟨by simpa [hfix] using htrace, by simpa using congrArg Prod.snd hfix⟩

private theorem sharedAtomSpaceFragment_of_default
    (a : Atom) (h : isDefaultAtomSpaceSharedFragment a = true) :
    isSharedAtomSpaceFragment a = true := by
  have hself : isSharedAtomSpaceHandle (.symbol "&self") = true := by
    simp [isSharedAtomSpaceHandle, isStableCommonForm]
  cases defaultAtomSpaceSharedFragment_has_operational_bridge a h with
  | matchSelf _ _ hpat htmpl => simp [isSharedAtomSpaceFragment, hself, hpat, htmpl]
  | getAtomsSelf => simp [isSharedAtomSpaceFragment, hself]
  | addAtomSelf _ hpayload | removeAtomSelf _ hpayload =>
      simp [isSharedAtomSpaceFragment, hself, hpayload]

/-- The proof-backed operational reading of `&self` is just the shared-handle
theory specialized to the distinguished default handle. -/
theorem translateHE_preserves_defaultAtomSpaceStep
    {cfg cfg' : SpaceConfig} {cmd : Atom} {obs : SpaceObservation} {s : Nat}
    (hcmd : isDefaultAtomSpaceSharedFragment cmd = true)
    (hstep : SpaceStep cfg cmd cfg' obs) :
    SpaceStep cfg (translateHE cmd s).1 cfg' obs :=
  translateHE_preserves_spaceStep (sharedAtomSpaceFragment_of_default cmd hcmd) hstep

theorem translatePeTTa_preserves_defaultAtomSpaceStep
    {cfg cfg' : SpaceConfig} {cmd : Atom} {obs : SpaceObservation} {s : Nat}
    (hcmd : isDefaultAtomSpaceSharedFragment cmd = true)
    (hstep : SpaceStep cfg cmd cfg' obs) :
    SpaceStep cfg (translatePeTTa cmd s).1 cfg' obs :=
  translatePeTTa_preserves_spaceStep (sharedAtomSpaceFragment_of_default cmd hcmd) hstep

/-! ## Module Import Formalization

A module is a list of atoms loaded from a `.metta` file.
`!(import! &self M)` expands M's atoms into the importing space. -/

/-- A module is a list of atoms (the contents of a .metta file). -/
abbrev ModuleAtoms := List Atom

/-- All atoms in a module are stable common forms (no dialect-specific constructs). -/
def StableCommonModule (atoms : ModuleAtoms) : Prop :=
  ∀ a, a ∈ atoms → isStableCommonForm a = true

/-- Import a module into a space by adding all atoms. -/
noncomputable def importModule (space : Atomspace) (atoms : ModuleAtoms) : Atomspace :=
  atoms.foldl (fun s a => s.add a) space

/-- Translating a stable-common module with translateHE is identity. -/
theorem translateHE_stableCommonModule_id
    (atoms : ModuleAtoms) (s : Nat) (hmod : StableCommonModule atoms) :
    (translateHE.translateHEList atoms s).1 = atoms :=
  congrArg Prod.fst (translateHEList_id_of_forall (P := fun a => isStableCommonForm a = true)
    translateHE_id_of_stableCommonForm atoms s hmod)

/-- Translating a stable-common module with translatePeTTa is identity. -/
theorem translatePeTTa_stableCommonModule_id
    (atoms : ModuleAtoms) (s : Nat) (hmod : StableCommonModule atoms) :
    (translatePeTTa.translatePeTTaList atoms s).1 = atoms :=
  congrArg Prod.fst (translatePeTTaList_id_of_forall (P := fun a => isStableCommonForm a = true)
    translatePeTTa_id_of_stableCommonForm atoms s hmod)

/-- Import commutativity for HE. -/
theorem importModule_translateHE_commutes
    (space : Atomspace) (atoms : ModuleAtoms) (s : Nat) (hmod : StableCommonModule atoms) :
    importModule space (translateHE.translateHEList atoms s).1 = importModule space atoms := by
  rw [translateHE_stableCommonModule_id atoms s hmod]

/-- Import commutativity for PeTTa. -/
theorem importModule_translatePeTTa_commutes
    (space : Atomspace) (atoms : ModuleAtoms) (s : Nat) (hmod : StableCommonModule atoms) :
    importModule space (translatePeTTa.translatePeTTaList atoms s).1 = importModule space atoms := by
  rw [translatePeTTa_stableCommonModule_id atoms s hmod]

end Mettapedia.Languages.MeTTa.Translation

namespace Mettapedia.Languages.MeTTa.Translation.PureConstructor

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi
open PeTTa.SpaceSemantics (Program)

/-- General finite recursive source work constructs both maintained machine
executions, including nested argument alternatives and recursive clause
bodies. The source tree, not a fixed evaluation bound, supplies completion. -/
theorem Evaluation.recursive_machine_pair {program : Program} {bindings : MORK.Subst}
    {expression : Atom} {answers : List Atom}
    (source : Evaluation program bindings expression answers) (programCode : CodeProgram program)
    (plain : program.declarations = []) (policy : HE.Spec.Eval.Completed.Policy)
    (live : List Atom) (scope : List String) (frame : HE.Spec.Eval.Completed.Frame)
    (input : HE.Spec.Eval.Entry.Value) (code : CodeRel program [] input)
    (image : input.erase = MORK.applySubst bindings expression) (state : PeTTa.Effects.State) :
    ∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
          (.atom live scope input Atom.undefinedType frame))
        ⟨equationSpace program,.returning [],[],results⟩ ∧
      results.map (fun result => result.1.erase) = answers ∧
      (∀ result ∈ results, RecursiveTransport.SafeResult program result) ∧
      (∀ result ∈ results, HE.Spec.Bindings.ScopeObservation.BindingTheoryEquivAt
        (HE.EquationScope.visibleNames live input.erase frame.bindings) frame.bindings result.2.bindings) ∧
      ∃ fuel, PeTTa.Eval.run program fuel {state,control := .evaluate bindings expression} =
        .complete state answers [] [] := by
  obtain ⟨results,completed,erased,safe⟩ :=
    RecursiveTransport.he_evaluation source programCode plain policy live scope frame input code image
  exact ⟨results,(HE.RecursiveExecution.Contextual.task_source_iff_finished
    (dispatch := noForeign) (lookup := HE.Spec.Eval.Completed.rawLookup) (policy := policy)
    (equationSpace program) (.atom live scope input Atom.undefinedType frame) results).mp completed,
    erased,safe,
    RecursiveTransport.he_evaluation_caller_observations source programCode plain policy live scope frame input code image completed,
    (PeTTa.Eval.completed_run_iff_derivation _ _ _ _ _ _).mpr (source.petta_source plain state)⟩

/-- For the same fixed equation traversal, every completed HE answer list
agrees with the actual PeTTa machine, in both directions. This stronger
presentation law does not make list order the public HE answer observer.
The independent finite source tree supplies admission for this fragment. -/
theorem Evaluation.recursive_machine_observation_iff {program : Program} {bindings : MORK.Subst}
    {expression : Atom} {answers : List Atom}
    (source : Evaluation program bindings expression answers) (programCode : CodeProgram program)
    (plain : program.declarations = []) (policy : HE.Spec.Eval.Completed.Policy)
    (live : List Atom) (scope : List String) (frame : HE.Spec.Eval.Completed.Frame)
    (input : HE.Spec.Eval.Entry.Value) (code : CodeRel program [] input)
    (image : input.erase = MORK.applySubst bindings expression) (state : PeTTa.Effects.State)
    (observed : List Atom) :
    (∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
          (.atom live scope input Atom.undefinedType frame))
        ⟨equationSpace program,.returning [],[],results⟩ ∧
      results.map (fun result => result.1.erase) = observed) ↔
    ∃ fuel, PeTTa.Eval.run program fuel {state,control := .evaluate bindings expression} =
      .complete state observed [] [] := by
  constructor
  · rintro ⟨results,path,erased⟩
    have completed := (HE.RecursiveExecution.Contextual.task_source_iff_finished
      (dispatch := noForeign) (lookup := HE.Spec.Eval.Completed.rawLookup) (policy := policy)
      (equationSpace program) (.atom live scope input Atom.undefinedType frame) results).mpr path
    have actual := RecursiveTransport.he_evaluation_exact source programCode plain policy live scope frame input code image completed
    exact (source.petta_completed_iff plain state state observed [] []).mpr
      ⟨rfl,erased.symm.trans actual.1,rfl,rfl⟩
  · intro completed
    have same := ((source.petta_completed_iff plain state state observed [] []).mp completed).2.1
    obtain ⟨results,path,erased,_safe,_bindings,_petta⟩ := source.recursive_machine_pair programCode plain policy live scope frame input code image state
    exact ⟨results,path,erased.trans same.symm⟩

/-- Completed public HE answers are a bag. The retained path and source
completion remain explicit; an unfinished prefix cannot certify this view. -/
theorem Evaluation.recursive_machine_bag_iff_source {program : Program} {bindings : MORK.Subst}
    {expression : Atom} {answers : List Atom}
    (source : Evaluation program bindings expression answers) (programCode : CodeProgram program)
    (plain : program.declarations = []) (policy : HE.Spec.Eval.Completed.Policy)
    (live : List Atom) (scope : List String) (frame : HE.Spec.Eval.Completed.Frame)
    (input : HE.Spec.Eval.Entry.Value) (code : CodeRel program [] input)
    (image : input.erase = MORK.applySubst bindings expression) (observed : Multiset Atom) :
    (∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
          (.atom live scope input Atom.undefinedType frame))
        ⟨equationSpace program,.returning [],[],results⟩ ∧
      (results.map (fun result => result.1.erase) : Multiset Atom) = observed) ↔
    (answers : Multiset Atom) = observed := by
  constructor
  · rintro ⟨results,path,observed⟩
    have completed := (HE.RecursiveExecution.Contextual.task_source_iff_finished
      (dispatch := noForeign) (lookup := HE.Spec.Eval.Completed.rawLookup) (policy := policy)
      (equationSpace program) (.atom live scope input Atom.undefinedType frame) results).mpr path
    have exactAnswers := (RecursiveTransport.he_evaluation_exact source programCode plain policy
      live scope frame input code image completed).1
    simpa only [exactAnswers] using observed
  · intro observed
    obtain ⟨results,path,erased,_safe,_bindings,_petta⟩ :=
      source.recursive_machine_pair programCode plain policy live scope frame input code image PeTTa.Effects.empty
    exact ⟨results,path,by simpa only [erased] using observed⟩

/-- The HE bag agrees with the bag view of a completed PeTTa traversal.
PeTTa's retained ordered execution is still present on the right. -/
theorem Evaluation.recursive_machine_bag_iff {program : Program} {bindings : MORK.Subst}
    {expression : Atom} {answers : List Atom}
    (source : Evaluation program bindings expression answers) (programCode : CodeProgram program)
    (plain : program.declarations = []) (policy : HE.Spec.Eval.Completed.Policy)
    (live : List Atom) (scope : List String) (frame : HE.Spec.Eval.Completed.Frame)
    (input : HE.Spec.Eval.Entry.Value) (code : CodeRel program [] input)
    (image : input.erase = MORK.applySubst bindings expression) (state : PeTTa.Effects.State)
    (observed : Multiset Atom) :
    (∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
          (.atom live scope input Atom.undefinedType frame))
        ⟨equationSpace program,.returning [],[],results⟩ ∧
      (results.map (fun result => result.1.erase) : Multiset Atom) = observed) ↔
    ∃ fuel answers, PeTTa.Eval.run program fuel {state,control := .evaluate bindings expression} =
      .complete state answers [] [] ∧ (answers : Multiset Atom) = observed := by
  constructor
  · rintro ⟨results,path,observed⟩
    obtain ⟨fuel,completed⟩ := (source.recursive_machine_observation_iff programCode plain policy
      live scope frame input code image state (results.map (fun result => result.1.erase))).mp
        ⟨results,path,rfl⟩
    exact ⟨fuel,_,completed,observed⟩
  · rintro ⟨fuel,answers,completed,observed⟩
    obtain ⟨results,path,erased⟩ := (source.recursive_machine_observation_iff programCode plain policy
      live scope frame input code image state answers).mpr ⟨fuel,completed⟩
    exact ⟨results,path,by simpa only [erased] using observed⟩

/-- Permuting stored equation copies preserves every completed HE answer
bag on the declared recursive pure fragment. The source proof transports
finite completion rather than assuming the reordered computation terminates.
Typed selection and effectful schedules are outside this law. -/
theorem Evaluation.recursive_machine_storage_permutation {program other : Program}
    {bindings : MORK.Subst} {expression : Atom} {answers : List Atom}
    (source : Evaluation program bindings expression answers) (programCode : CodeProgram program)
    (same : program.equations.Perm other.equations)
    (plain : program.declarations = []) (otherPlain : other.declarations = [])
    (policy : HE.Spec.Eval.Completed.Policy) (live : List Atom) (scope : List String)
    (frame : HE.Spec.Eval.Completed.Frame) (input : HE.Spec.Eval.Entry.Value)
    (code : CodeRel program [] input) (image : input.erase = MORK.applySubst bindings expression)
    (observed : Multiset Atom) :
    (∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
          (.atom live scope input Atom.undefinedType frame))
        ⟨equationSpace program,.returning [],[],results⟩ ∧
      (results.map (fun result => result.1.erase) : Multiset Atom) = observed) ↔
    (∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace other)
          (.atom live scope input Atom.undefinedType frame))
        ⟨equationSpace other,.returning [],[],results⟩ ∧
      (results.map (fun result => result.1.erase) : Multiset Atom) = observed) := by
  obtain ⟨otherAnswers,⟨otherSource⟩,reordered⟩ := source.perm_program same
  rw [source.recursive_machine_bag_iff_source programCode plain policy live scope frame input code image,
    otherSource.recursive_machine_bag_iff_source (programCode.perm_program same) otherPlain policy
      live scope frame input (code.perm_program same) image]
  have sameBag : (answers : Multiset Atom) = (otherAnswers : Multiset Atom) := Quot.sound reordered
  rw [sameBag]

/-- Every completed path of the admitted recursive HE machine preserves
the caller's declared binding observer, not only its erased answers. -/
theorem Evaluation.recursive_machine_caller_observations {program : Program} {bindings : MORK.Subst}
    {expression : Atom} {answers : List Atom}
    (source : Evaluation program bindings expression answers) (programCode : CodeProgram program)
    (plain : program.declarations = []) (policy : HE.Spec.Eval.Completed.Policy)
    (live : List Atom) (scope : List String) (frame : HE.Spec.Eval.Completed.Frame)
    (input : HE.Spec.Eval.Entry.Value) (code : CodeRel program [] input)
    (image : input.erase = MORK.applySubst bindings expression)
    {results : List HE.Spec.Eval.Completed.Result}
    (path : HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
      (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
        (.atom live scope input Atom.undefinedType frame))
      ⟨equationSpace program,.returning [],[],results⟩) :
    ∀ result ∈ results, HE.Spec.Bindings.ScopeObservation.BindingTheoryEquivAt
      (HE.EquationScope.visibleNames live input.erase frame.bindings) frame.bindings result.2.bindings := by
  have completed := (HE.RecursiveExecution.Contextual.task_source_iff_finished
    (dispatch := noForeign) (lookup := HE.Spec.Eval.Completed.rawLookup) (policy := policy)
    (equationSpace program) (.atom live scope input Atom.undefinedType frame) results).mpr path
  exact RecursiveTransport.he_evaluation_caller_observations source programCode plain policy live scope frame input code image completed

/-- Completed common source work constructs both maintained machine
executions. The HE path retains the actual logical caller and publication
history; the PeTTa run preserves the whole pure world and ordered answers. -/
theorem ClauseScan.passive_machine_pair {program : Program} {head : String}
    {values : List Atom} {selected : List ClauseWork} {answers : List Atom}
    (source : ClauseScan head values 0 program.equations selected)
    (bodies : Bodies program selected answers) (plain : program.declarations = [])
    (range : RangeRestricted program) (defined : DefinedHead program head) (nonempty : selected ≠ [])
    (valueData : ∀ value ∈ values, Value program value)
    (safeData : ∀ value ∈ values, NoErrorSymbol value)
    (closed : HE.Spec.Type.Presentation.TypeSubst.typeVars (.expression (.symbol head::values)) = [])
    (ground : MORK.isGroundAtom (.expression (.symbol head::values)) = true)
    (passive : ∀ item ∈ selected, Value program (MORK.applySubst item.2.1 item.2.2) ∧
      NoErrorSymbol (MORK.applySubst item.2.1 item.2.2))
    (policy : HE.Spec.Eval.Completed.Policy) (live : List Atom) (scope : List String)
    (frame : HE.Spec.Eval.Completed.Frame) (state : PeTTa.Effects.State) :
    ∃ results, HE.RecursiveMachine.Contextual.Steps noForeign HE.Spec.Eval.Completed.rawLookup policy
        (HE.RecursiveTasks.Contextual.Configuration.initial (equationSpace program)
          (.atom live scope (HE.Spec.Eval.Entry.Value.ofAtom (.expression (.symbol head::values)))
            Atom.undefinedType frame))
        ⟨equationSpace program,.returning [],[],results⟩ ∧
      results.map (fun result => result.1.erase) = answers ∧
      (∀ result ∈ results, HE.Spec.Bindings.ScopeObservation.BindingTheoryEquivAt
        (HE.EquationScope.visibleNames (Atom.undefinedType::live)
          (.expression (.symbol head::values)) frame.bindings) frame.bindings result.2.bindings) ∧
      ∃ fuel, PeTTa.Eval.run program fuel
        {state,control := .evaluate [] (.expression (.symbol head::values))} =
        .complete state answers [] [] := by
  obtain ⟨results,he,erased,retained,petta⟩ := source.passive_completed_pair bodies plain range defined nonempty
    valueData safeData closed ground passive policy live scope frame state
  exact ⟨results,(HE.RecursiveExecution.Contextual.task_source_iff_finished
    (dispatch := noForeign) (lookup := HE.Spec.Eval.Completed.rawLookup) (policy := policy)
    (equationSpace program) (.atom live scope
      (HE.Spec.Eval.Entry.Value.ofAtom (.expression (.symbol head::values))) Atom.undefinedType frame) results).mp he,
    erased,retained,(PeTTa.Eval.completed_run_iff_derivation _ _ _ _ _ _).mpr petta⟩

end Mettapedia.Languages.MeTTa.Translation.PureConstructor
