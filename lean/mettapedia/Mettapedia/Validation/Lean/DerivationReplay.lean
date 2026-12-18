module

public import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct

/-!
# Replay of shared derivations from LeanLogic

A Transform proof or a higher-order evaluator supplies the ordered
applications. Each node is interpreted in its caller's context.
The export supplies the environment and target independently.
Successful replay gives a derivation of that judgment, with every
constant and equation licensed by its public hypotheses.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.DerivationReplay

open Lean4Lean
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding

/-- Addresses are zero-based in the compact equality DAG. An assumption
is read at its de Bruijn position. The level comparison backing SortEq
carries both levels, which are checked again by the universe procedure. -/
inductive Step where
  | var (index : Nat)
  | sortEq (left right : VLevel)
  | const (name : Lean.Name) (left right : List VLevel)
  | defeq (declaration index : Nat) (levels : List VLevel)
  | symm (p : Nat)
  | trans (p q : Nat)
  | app (fn arg : Nat)
  | lam (domain body : Nat)
  | pi (domain body : Nat)
  | conv (types term : Nat)
  | beta (body arg : Nat)
  | eta (fn : Nat)
  | proofIrrel (prop first second : Nat)

abbrev Cited (env : VEnv) (U : Nat) (hs : List Term) (Γ : List VExpr) (a b T : VExpr) :=
  { d : LeanHypothetical.Derives env U (leanSeq Γ (eqJ a b T)) // AllCitedInFacts hs d }

private structure Entry (env : VEnv) (U : Nat) (hs : List Term) (Γ : List VExpr) where
  left : VExpr
  right : VExpr
  type : VExpr
  proof : Cited env U hs Γ left right type

variable {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}

private def Entry.expect (d : Entry env U hs Γ) (a b T : VExpr) :
    Option (Cited env U hs Γ a b T) :=
  match d with
  | ⟨x, y, A, p⟩ =>
    if h : x = a then
      if k : y = b then
        if l : A = T then some (h ▸ k ▸ l ▸ p) else none
      else none
    else none

private theorem citedEta {e A B : VExpr} (d : Cited env U hs Γ e e (.forallE A B)) :
    AllCitedInFacts hs (etaD d.val) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr d.property
  | ⟨k+1, h⟩ => exact absurd (show k+1 < 1 from h) (by omega)

private theorem citedIrrel {p x y : VExpr} (a : Cited env U hs Γ p p (.sort .zero))
    (b : Cited env U hs Γ x x p) (c : Cited env U hs Γ y y p) :
    AllCitedInFacts hs (proofIrrelD a.val b.val c.val) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr a.property
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr b.property
  | ⟨2, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr c.property
  | ⟨k+3, h⟩ => exact absurd (show k+3 < 3 from h) (by omega)

abbrev ReadGraph {C : Type} (Result : C → Type) :=
  StateT (Array (Option (Σ Γ : C, Result Γ))) Option

/-- Each address denotes one result at one exact telescope. Only the
last node can be the root. Reject forward links and unreachable nodes.
The supplied operation determines the context of each child. -/
def readGraphCache {C S : Type} [DecidableEq C] (Result : C → Type)
    (step : (Γ : C) → ((Δ : C) → Nat → ReadGraph Result (Result Δ)) →
      S → ReadGraph Result (Result Γ))
    (root : C) (dag : Array S) : Option (Result root × Array (Option (Σ Γ : C, Result Γ))) := do
  let (d, cache) ← (visit dag.size root (dag.size - 1)).run (Array.replicate dag.size none)
  guard (cache.all Option.isSome)
  return (d, cache)
where
  visit : Nat → (Γ : C) → Nat → ReadGraph Result (Result Γ)
    | 0, _, _ => failure
    | k+1, Γ, i => do
      let some node := dag[i]? | failure
      let some prior := (← get)[i]? | failure
      if let some ⟨Δ,d⟩ := prior then
        if eq : Δ = Γ then return eq ▸ d
        else failure
      let d ← step Γ (fun Δ j => do
        guard (j < i)
        visit k Δ j) node
      modify fun cache => cache.setIfInBounds i (some ⟨Γ,d⟩)
      return d

/-- The result at the root. -/
def readGraph {C S : Type} [DecidableEq C] (Result : C → Type)
    (step : (Γ : C) → ((Δ : C) → Nat → ReadGraph Result (Result Δ)) →
      S → ReadGraph Result (Result Γ))
    (root : C) (dag : Array S) : Option (Result root) :=
  (readGraphCache Result step root dag).map (·.1)

private abbrev Read (env : VEnv) (U : Nat) (hs : List Term) :=
  ReadGraph (Entry env U hs)

/-- The packet carries an address. Only the environment supplies the equation. -/
abbrev EquationLookup (env : VEnv) := Nat → Nat → Option {df : VDefEq // env.defeqs df}

private def applyStep (hc : LeanCore.EnvClosed env) (eqs : EquationLookup env) (U : Nat) (hs : List Term) (Γ : List VExpr)
    (child : (Δ : List VExpr) → Nat → Read env U hs (Entry env U hs Δ)) (step : Step) :
    Read env U hs (Entry env U hs Γ) := do
  match step with
  | .var i =>
    let some ⟨A, x⟩ := lookupVar Γ i | failure
    return ⟨.bvar i, .bvar i, A, ⟨varD x, allCited_varD x⟩⟩
  | .sortEq l m =>
    let some ⟨w⟩ := proveLevelEquiv U l m | failure
    let d := levelD (env := env) (n := Γ.length) (H := hyps Γ) w.1 w.2.1 w.2.2
    return ⟨.sort l, .sort m, .sort (.succ l),
      ⟨sortEqD d, allCited_sortEqD (allCited_levelD w.1 w.2.1 w.2.2)⟩⟩
  | .const c ls ms =>
    let some ⟨ci, ⟨found⟩⟩ := lookupConst env c | failure
    let some ⟨⟨wf,wf',equiv⟩⟩ := proveLevelsEquiv U ls ms | failure
    if len : ls.length = ci.uvars then
      if lic : declarationApart c ci ∈ hs then
        return ⟨.const c ls, .const c ms, ci.type.instL ls,
          ⟨constD hc found wf wf' len equiv, allCited_constD hc found wf wf' len equiv lic⟩⟩
      else failure
    else failure
  | .defeq i j ls =>
    let some ⟨df,found⟩ := eqs i j | failure
    let some ⟨wf⟩ := proveLevelsWF U ls | failure
    if len : ls.length = df.uvars then
      if lic : equationApart df ∈ hs then
        return ⟨df.lhs.instL ls,df.rhs.instL ls,df.type.instL ls,
          ⟨extraD hc found wf len,allCited_extraD hc found wf len lic⟩⟩
      else failure
    else failure
  | .symm i =>
    let a ← child Γ i
    return ⟨a.right, a.left, a.type, ⟨symmD a.proof.val, allCited_symmD a.proof.property⟩⟩
  | .trans i j =>
    let a ← child Γ i
    let b ← child Γ j
    let some q := b.expect a.right b.right a.type | failure
    return ⟨a.left, b.right, a.type,
      ⟨transD a.proof.val q.val, allCited_transD a.proof.property q.property⟩⟩
  | .app i j =>
    let f ← child Γ i
    let .forallE A B := f.type | failure
    let some p := f.expect f.left f.right (.forallE A B) | failure
    let arg ← child Γ j
    let some q := arg.expect arg.left arg.right A | failure
    return ⟨.app f.left arg.left, .app f.right arg.right, B.inst arg.left,
      ⟨appD p.val q.val, allCited_appD p.property q.property⟩⟩
  | .lam i j =>
    let a ← child Γ i
    let .sort u := a.type | failure
    let some p := a.expect a.left a.right (.sort u) | failure
    let b ← child (a.left :: Γ) j
    return ⟨.lam a.left b.left, .lam a.right b.right, .forallE a.left b.type,
      ⟨lamD p.val b.proof.val, allCited_lamD p.property b.proof.property⟩⟩
  | .pi i j =>
    let a ← child Γ i
    let .sort u := a.type | failure
    let some p := a.expect a.left a.right (.sort u) | failure
    let b ← child (a.left :: Γ) j
    let .sort v := b.type | failure
    let some q := b.expect b.left b.right (.sort v) | failure
    return ⟨.forallE a.left b.left, .forallE a.right b.right, .sort (.imax u v),
      ⟨piD p.val q.val, allCited_piD p.property q.property⟩⟩
  | .conv i j =>
    let a ← child Γ i
    let .sort u := a.type | failure
    let some p := a.expect a.left a.right (.sort u) | failure
    let b ← child Γ j
    let some q := b.expect b.left b.right a.left | failure
    return ⟨b.left, b.right, a.right, ⟨convD p.val q.val, allCited_convD p.property q.property⟩⟩
  | .beta i j =>
    let x ← child Γ j
    let some q := x.expect x.left x.left x.type | failure
    let b ← child (x.type :: Γ) i
    let some p := b.expect b.left b.left b.type | failure
    return ⟨.app (.lam x.type b.left) x.left, b.left.inst x.left, b.type.inst x.left,
      ⟨betaD p.val q.val, allCited_betaD p.property q.property⟩⟩
  | .eta i =>
    let f ← child Γ i
    let .forallE A B := f.type | failure
    let some p := f.expect f.left f.left (.forallE A B) | failure
    return ⟨.lam A (.app f.left.lift (.bvar 0)), f.left, .forallE A B,
      ⟨etaD p.val, citedEta p⟩⟩
  | .proofIrrel i j k =>
    let prop ← child Γ i
    let some p := prop.expect prop.left prop.left (.sort .zero) | failure
    let x ← child Γ j
    let some q := x.expect x.left x.left prop.left | failure
    let y ← child Γ k
    let some r := y.expect y.left y.left prop.left | failure
    return ⟨x.left, y.left, prop.left, ⟨proofIrrelD p.val q.val r.val, citedIrrel p q r⟩⟩

/-- The caller supplies the target and the local telescope. -/
def readProof (env : VEnv) (hc : LeanCore.EnvClosed env) (eqs : EquationLookup env)
    (U : Nat) (hs : List Term) (Γ : List VExpr) (a b T : VExpr) (dag : Array Step) :
    Option (Cited env U hs Γ a b T) := do
  let d ← readGraph (Entry env U hs) (applyStep hc eqs U hs) Γ dag
  d.expect a b T

theorem readProof_sound {hc : LeanCore.EnvClosed env} {eqs : EquationLookup env}
    {Γ : List VExpr} {a b T : VExpr} {dag : Array Step}
    (ok : (readProof env hc eqs U hs Γ a b T dag).isSome) :
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ a b T)) ∧
    env.IsDefEq U Γ a b T := by
  obtain ⟨d, _⟩ := Option.isSome_iff_exists.mp ok
  have src : LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ a b T)) :=
    ⟨leanRows, LeanLogicSource.rules_read, ⟨d.val⟩⟩
  exact ⟨src, (LeanLogicSource.derivable_iff env U hc Γ a b T).mp src⟩

/-! ## Reading the public statements incrementally -/

open ArenaStatement WorldHypBridge GSLTEquivalence InductiveAdmission

/-- Only the admitted world and reserved labels cross the declaration
boundary. The equation index preserves source order, including all
equations of an inductive block. -/
structure Prefix where
  history : Array AdmittedEntry
  labels : List String
  closed : ∀ e ∈ history.toList, AdmittedEntryClosed e

def Prefix.entries (p : Prefix) := p.history.toList

def Prefix.empty : Prefix := ⟨#[],[],by simp⟩

def Prefix.next (p : Prefix) (s : PublicDeclStatement) (e : AdmittedEntry)
    (he : AdmittedEntryClosed e) : Prefix where
  history := p.history.push e
  labels := s.allLabels ++ p.labels
  closed := by
    intro x h
    simp only [Array.toList_push,List.mem_append,List.mem_singleton] at h
    rcases h with old | rfl
    · exact p.closed x old
    · exact he

def Prefix.environment (p : Prefix) := envOfDeclHistory p.entries

theorem Prefix.envClosed (p : Prefix) : LeanCore.EnvClosed p.environment :=
  envClosed_of_declHistory p.closed

/-- Equation addresses use the ordinal of the declaration and then the
position within it. Adding auxiliary equations to one block cannot shift
the addresses of equations from another declaration. -/
def Prefix.equation? (p : Prefix) (i j : Nat) : Option VDefEq :=
  p.history[i]?.bind fun e => e.defEqs[j]?

theorem Prefix.licensed (p : Prefix) {i j : Nat} {df : VDefEq}
    (h : p.equation? i j = some df) : p.environment.defeqs df := by
  obtain ⟨e,he,hd⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨e,Array.mem_toList_iff.mpr (Array.mem_of_getElem? he),List.mem_of_getElem? hd⟩

def Prefix.lookup (p : Prefix) : EquationLookup p.environment := fun i j =>
  match h : p.equation? i j with
  | none => none
  | some df => some ⟨df,p.licensed h⟩

theorem Prefix.lookup_iff (p : Prefix) (i j : Nat) (df : VDefEq) :
    (∃ h, p.lookup i j = some ⟨df,h⟩) ↔
      ∃ e, p.entries[i]? = some e ∧ e.defEqs[j]? = some df := by
  simp only [entries,Array.getElem?_toList]
  change _ ↔ ∃ e, p.history[i]? = some e ∧ (fun x : AdmittedEntry => x.defEqs[j]?) e = some df
  rw [← Option.bind_eq_some_iff]
  change _ ↔ p.equation? i j = some df
  unfold lookup
  split
  · simp_all
  · rename_i v hv
    conv_rhs => rw [hv]
    constructor
    · rintro ⟨_,eq⟩
      exact congrArg some (congrArg Subtype.val (Option.some.inj eq))
    · intro eq
      cases eq
      exact ⟨p.licensed hv,rfl⟩

def Prefix.build (p : Prefix) (blocks : BlockMap) :=
  buildDeclStatementsWithBlocksAux blocks p.entries p.labels

variable {blocks : BlockMap} {d : ArenaDecl} {s : PublicDeclStatement}

/-- A statement constructed before seeing the rest of the input is exactly
the head of the batch construction. This includes errors in the suffix. -/
theorem Prefix.cons (p : Prefix) (h : p.build blocks [d] = .ok [s])
    {entry : AdmittedEntry} (found : AdmittedEntry.ofDeclWithBlocks blocks d = some entry)
    (valid : AdmittedEntryClosed entry) (ds : List ArenaDecl) :
    p.build blocks (d :: ds) = ((p.next s entry valid).build blocks ds).map (s :: ·) := by
  unfold Prefix.build at *
  rw [buildDeclStatementsWithBlocksAux] at h ⊢
  cases hs : mkPublicDeclStatementWithBlocks blocks p.entries d with
  | error e => simp [hs] at h
  | ok t =>
    simp only [hs,found] at h ⊢
    split_ifs at h
    simp only [buildDeclStatementsWithBlocksAux,Except.ok.injEq,List.cons.injEq] at h
    obtain ⟨rfl,_⟩ := h
    simp only [*, Prefix.next]
    simp only [Prefix.entries, Array.toList_push]
    cases buildDeclStatementsWithBlocksAux blocks (p.history.toList ++ [entry])
      (t.allLabels ++ p.labels) ds <;> rfl

theorem Prefix.statement (p : Prefix) (h : p.build blocks [d] = .ok [s]) :
    s.decl = d ∧ mkPublicDeclStatementWithBlocks blocks p.entries d = .ok s := by
  refine ⟨(List.cons.inj (buildDeclStatementsWithBlocksAux_spec h).1).1,?_⟩
  rw [build,buildDeclStatementsWithBlocksAux] at h
  cases hs : mkPublicDeclStatementWithBlocks blocks p.entries d with
  | error e => simp [hs] at h
  | ok t =>
    cases he : AdmittedEntry.ofDeclWithBlocks blocks d with
    | none => simp [hs,he] at h
    | some e =>
      simp only [hs,he] at h
      split_ifs at h
      simpa [buildDeclStatementsWithBlocksAux] using h

/-- Both the statement of a theorem and its proof see only declarations
that have already been admitted. Every let has its own cited prefix. -/
theorem Prefix.earlier (p : Prefix) (h : p.build blocks [d] = .ok [s]) :
    (∀ e ∈ s.cited, e ∈ p.entries) ∧
    (∀ f, s.formation? = some f → ∀ e ∈ f.cited, e ∈ p.entries) ∧
    (∀ l ∈ s.letClaims, ∀ e ∈ l.cited, e ∈ p.entries) := by
  have mk := (p.statement h).2
  cases d <;> simp only [mkPublicDeclStatementWithBlocks] at mk
  case induct b =>
    split at mk
    · contradiction
    split at mk
    · cases mk
      simp
    contradiction
  case quot q =>
    split at mk
    · cases mk
      simp
    contradiction
  all_goals
    split at mk
    · contradiction
    cases mk
    refine ⟨fun _ m => citedDeclAdmitted_mem m, ?_, ?_⟩
    case refine_2 =>
      intro l hl x m
      obtain ⟨⟨ob,i⟩,_,rfl⟩ := List.mem_map.mp hl
      exact citedLetAdmitted_mem m
    intro f hf
    cases hf
  exact fun _ m => citedDeclTypeAdmitted_mem m

private theorem ready {p : Prefix} {xs : List AdmittedEntry} {hs : List Term} {k : Nat}
    (facts : hs = xs.flatMap AdmittedEntry.facts)
    (bounds : ∀ e ∈ xs, e.binderBound ≤ k) (prior : ∀ e ∈ xs, e ∈ p.entries) :
    ∀ f ∈ hs, WorldHypReady (pubCtx k) f := by
  subst hs
  intro f hf
  obtain ⟨e,mem,m⟩ := List.mem_flatMap.mp hf
  exact admittedEntry_facts_worldHypReady (p.closed _ (prior e mem)) (bounds e mem) f m

theorem Prefix.readyAll (p : Prefix) (h : p.build blocks [d] = .ok [s]) :
    (∀ f ∈ s.facts, WorldHypReady (pubCtx s.bound) f) ∧
    (∀ fc, s.formation? = some fc → ∀ f ∈ fc.facts, WorldHypReady (pubCtx fc.bound) f) ∧
    (∀ lc ∈ s.letClaims, ∀ f ∈ lc.facts, WorldHypReady (pubCtx lc.factsBound) f) := by
  obtain ⟨_,facts,_,bounds,_,forms,_,lets⟩ :=
    (buildDeclStatementsWithBlocksAux_spec h).2 s List.mem_cons_self
  obtain ⟨prior,pf,pl⟩ := p.earlier h
  refine ⟨ready (p := p) facts bounds prior,?_,?_⟩
  · intro fc hf
    obtain ⟨_,facts',_,bounds',_⟩ := forms fc hf
    exact ready (p := p) facts' bounds' (pf fc hf)
  · intro lc hl
    obtain ⟨facts',_,_,_,bounds',_⟩ := lets lc hl
    exact ready (p := p) facts' bounds' (pl lc hl)

end Mettapedia.Validation.Lean.DerivationReplay
